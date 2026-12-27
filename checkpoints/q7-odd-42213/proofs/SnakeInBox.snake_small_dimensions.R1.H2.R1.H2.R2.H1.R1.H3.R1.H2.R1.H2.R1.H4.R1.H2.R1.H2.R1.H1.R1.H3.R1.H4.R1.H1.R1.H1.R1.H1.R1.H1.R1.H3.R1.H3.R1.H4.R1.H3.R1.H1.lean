import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s2720959 : Store4 := (node (node (node (node (node (lf 57349) (lf 12282405033) (lf 1826911) (lf 3473749)) (node (lf 82209907429036952849072136) (lf 106115691372703) (lf 1117019166727536808) (lf 138548129792016)) (node (lf 1318945) (lf 1477224663142137864) (lf 16577781975) (lf 12080144436)) (node (lf 7315234829) (lf 5839151123) (lf 3244301) (lf 15772221512))) (node (node (lf 13221798021) (lf 12819341499) (lf 140202833862863) (lf 3506533)) (node (lf 2080563219) (lf 12953575601) (lf 15906480301) (lf 138548935098396)) (node (lf 106113677910161) (lf 1679437) (lf 1711436586065690684) (lf 109963377180726)) (node (lf 91277957943850287122137102) (lf 1540282755446358086) (lf 3522845) (lf 14362173526))) (node (node (lf 1122313) (lf 139101174472891) (lf 15101206689) (lf 3391859)) (node (lf 118209782210711) (lf 55530505183301) (lf 130857723101360) (lf 136350046027806)) (node (lf 10773132750418740527108) (lf 6375989319) (lf 1148555359906676926) (lf 123158187999296)) (node (lf 11879686289) (lf 123709622493385) (lf 3391797) (lf 139653278580836))) (node (node (lf 112710479126669) (lf 35738356244535) (lf 1612345298024710182) (lf 3383707)) (node (lf 1286173) (lf 56630687948871) (lf 2056371) (lf 12886278208)) (node (lf 1450153) (lf 12396576851988690042896) (lf 1729450434685042752) (lf 15302418532)) (node (lf 1482805) (lf 14698586269) (lf 3522881) (lf 1482805)))) (node (node (node (lf 1597573) (lf 16711606441) (lf 69825498701911) (lf 3408215)) (node (lf 7674638256168252833928) (lf 140200686117023) (lf 1007723) (lf 11275567132)) (node (lf 4362346527) (lf 745551) (lf 2040025) (lf 117659824472116)) (node (lf 15906349229) (lf 14698602707) (lf 3277079) (lf 117661971955796))) (node (node (lf 2617319431) (lf 33539064504349) (lf 122610245099679) (lf 3424615)) (node (lf 3691241495) (lf 869299194305052832) (lf 69826438291503) (lf 98966650126366)) (node (lf 123705863938193) (lf 7315497029) (lf 16980484285) (lf 125356540198966)) (node (lf 16040452263) (lf 122609976533143) (lf 3309863) (lf 139652339056726))) (node (node (lf 4899086345) (lf 106115557138605) (lf 1876069) (lf 3449251)) (node (lf 18790744086) (lf 55531042086981) (lf 811059) (lf 12080021539)) (node (lf 1026919682631073957) (lf 16040730831) (lf 8523849825) (lf 15772155968)) (node (lf 12953460881) (lf 1117015867454554312) (lf 3359031) (lf 138553901154406))) (node (node (lf 918828892453707908) (lf 69823350956087) (lf 1892581) (lf 3211649)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 16980582645) (lf 14228455508)) (node (lf 10994736881380318609442) (lf 14027448465) (lf 3227907) (lf 1597547)) (node (lf 169328347856932) (lf 15101239453) (lf 3408201) (lf 169328347856932)))) (node (node (node (lf 106662426886276) (lf 16711688361) (lf 69825364451415) (lf 3318163)) (node (lf 99516339626131) (lf 140200551833759) (lf 2056427) (lf 10469531676)) (node (lf 6509830173) (lf 1794253) (lf 17114833147) (lf 12080472116)) (node (lf 3288719399) (lf 186922681647172) (lf 3490073) (lf 14227955796))) (node (node (lf 9597689991) (lf 68723839311925) (lf 140202699579551) (lf 3195245)) (node (lf 5838921751) (lf 680003) (lf 17114718415) (lf 13087522846)) (node (lf 1008894837821505680) (lf 1679557) (lf 8523735135) (lf 136351656640566)) (node (lf 1369129474381430828) (lf 9076770979996205891734) (lf 3260715) (lf 15772418144))) (node (node (lf 756683911430455428) (lf 139101174472877) (lf 1603340847750594596) (lf 3187075)) (node (lf 1269787) (lf 117111478853765) (lf 2056437) (lf 14362001443)) (node (lf 10846928735012479320070) (lf 16040845519) (lf 8523620417) (lf 13423370312)) (node (lf 3557187603) (lf 8255135771) (lf 3506487) (lf 16912449643))) (node (node (lf 113810124972175) (lf 34638307647519) (lf 16711999657) (lf 86871082516496)) (node (lf 52231030431767) (lf 8486466157489704943750) (lf 16980549813) (lf 15436415078)) (node (lf 1925295) (lf 15101206729) (lf 3326211) (lf 16913031292)) (node (lf 34638307581975) (lf 16980287693) (lf 3195211) (lf 34638307581975)))) (node (node (node (lf 4630585349) (lf 4228358203) (lf 140202833862875) (lf 3539297)) (node (lf 810733704834072708) (lf 35738356260897) (lf 13429788191944845393964) (lf 117658213859356)) (node (lf 6510092321) (lf 1925327) (lf 17114816699) (lf 139650057355316)) (node (lf 3154436111) (lf 22817710148) (lf 3375389) (lf 139652204838996))) (node (node (lf 11208351879) (lf 68723570810909) (lf 1585320401457250336) (lf 3244399)) (node (lf 84023517546408279781031942) (lf 1728707) (lf 140203773452463) (lf 123155906297886)) (node (lf 417827) (lf 1695823) (lf 140203773386943) (lf 13087801408)) (node (lf 11879702673) (lf 119311441764553) (lf 3457327) (lf 15301697636))) (node (node (lf 42333143965709) (lf 139100905906333) (lf 9003074083391570215076) (lf 3416479)) (node (lf 102815008792731) (lf 47834058006599) (lf 2023635) (lf 16912449571)) (node (lf 1035923583082487942) (lf 53331750412305) (lf 8120967233) (lf 14362894422)) (node (lf 12148170899) (lf 15101288661) (lf 3277119) (lf 138555109113976))) (node (node (lf 927837191354310790) (lf 106115691405495) (lf 15369576617) (lf 109960827043856)) (node (lf 8191210140627843104918) (lf 44535120437257) (lf 16712130775) (lf 16912810108)) (node (lf 7315267629) (lf 5839167571) (lf 3547567) (lf 117661166649416)) (node (lf 12282388631) (lf 1008926177527169180) (lf 3342673) (lf 12282388631))))) (node (node (node (node (lf 9518817198302440767492) (lf 16711606453) (lf 53332690034775) (lf 3490133)) (node (lf 7674638247921714299016) (lf 140200686117047) (lf 893035) (lf 139647641436176)) (node (lf 2214846493) (lf 13490512009) (lf 16577650871) (lf 13087703092)) (node (lf 12685025453) (lf 14430150867) (lf 3326221) (lf 136352864600136))) (node (node (lf 7231862348606289805445) (lf 12819325107) (lf 123710025097375) (lf 3539301)) (node (lf 3691175955) (lf 12953575585) (lf 139104127590573) (lf 139648446742556)) (node (lf 123705863954577) (lf 5436448837) (lf 139105067180221) (lf 116560447045686)) (node (lf 11879702695) (lf 1540282755446358038) (lf 3178789) (lf 15772336214))) (node (node (lf 4899020807) (lf 103916399665309) (lf 1013431976446263456) (lf 3252619)) (node (lf 118209782145159) (lf 55531042054213) (lf 1007715) (lf 138549069316126)) (node (lf 10773348923200854310916) (lf 7449862223) (lf 1148553160883421374) (lf 125357211287616)) (node (lf 106114751733905) (lf 136904298930389) (lf 3424565) (lf 15435915366))) (node (node (lf 112711552868493) (lf 69823350956091) (lf 1612349146650951718) (lf 3441023)) (node (lf 1279039888305635340) (lf 56630687883271) (lf 1859763) (lf 1376323)) (node (lf 1384585) (lf 123709085573321) (lf 3162371) (lf 15436636262)) (node (lf 33538661834789) (lf 16980336797) (lf 3547567) (lf 33538661834789)))) (node (node (node (lf 1204359) (lf 12953493673) (lf 53332690001951) (lf 3473751)) (node (lf 1812127763) (lf 140200551866551) (lf 1941739) (lf 98966515908636)) (node (lf 6509830175) (lf 12175328519692063703106) (lf 2056315) (lf 123157382692916)) (node (lf 15906218125) (lf 14430134419) (lf 3375385) (lf 123159530176596))) (node (node (lf 2617434119) (lf 68723570860085) (lf 140202699612319) (lf 3457383)) (node (lf 5838725143) (lf 1597507) (lf 69826438094895) (lf 100066161770526)) (node (lf 123708011454621) (lf 5167947789) (lf 1139548161054703804) (lf 126456051843126)) (node (lf 16040583343) (lf 9076798002144061571270) (lf 3162411) (lf 125359358771296))) (node (node (lf 9740205138888510980100) (lf 106115557138589) (lf 55531981545509) (lf 3473785)) (node (lf 18790662152) (lf 55531042021381) (lf 679987) (lf 12214255651)) (node (lf 1368103) (lf 14966972615) (lf 8523849793) (lf 136352327729216)) (node (lf 1466419) (lf 6376087635) (lf 3408183) (lf 139653412798566))) (node (node (lf 9961593105864873598982) (lf 69823350956079) (lf 2040039) (lf 3244417)) (node (lf 1302559) (lf 118211393151111) (lf 16712114389) (lf 14362673238)) (node (lf 1433773) (lf 123709085556937) (lf 3252619) (lf 16643981379)) (node (lf 169328817643556) (lf 16980385997) (lf 3457353) (lf 169328817643556)))) (node (node (node (lf 1089541) (lf 105565331554472) (lf 69825364418639) (lf 3408225)) (node (lf 117110136283283) (lf 140200551768223) (lf 1941613) (lf 13087506460)) (node (lf 53330676293661) (lf 1925325) (lf 16980599003) (lf 15772057652)) (node (lf 4228259887) (lf 22817710162) (lf 3522841) (lf 15772319828))) (node (node (lf 10134560903) (lf 68723839311901) (lf 140202699514015) (lf 3342701)) (node (lf 47832446984211) (lf 811075) (lf 17114718383) (lf 109961766567966)) (node (lf 1008911880453079196) (lf 1941709) (lf 8523735103) (lf 138550679928886)) (node (lf 1369121227842879504) (lf 9076798002144061472918) (lf 3309867) (lf 136354475212896))) (node (node (lf 900812293645844612) (lf 139101174472861) (lf 1603336999258325028) (lf 3219847)) (node (lf 50029859676187) (lf 8412634141899923931268) (lf 2007251) (lf 15033172003)) (node (lf 10847144907794593103878) (lf 8781650092566125265038) (lf 8389599329) (lf 14227767363)) (node (lf 3691405331) (lf 1827035) (lf 3522871) (lf 16913358972))) (node (node (lf 113811198713999) (lf 69823216672815) (lf 2040037) (lf 11275468816)) (node (lf 52231030431759) (lf 1646665) (lf 16443416757) (lf 1376363)) (node (lf 128655344124076) (lf 123709085524113) (lf 3350935) (lf 17046683715)) (node (lf 1396149973036711974) (lf 14295867549) (lf 3244363) (lf 1396149973036711974)))) (node (node (node (lf 4630814725) (lf 4094124083) (lf 123710025162959) (lf 3391845)) (node (lf 954862087519248530) (lf 4362575905) (lf 16980484325) (lf 123155772080156)) (node (lf 88521357631633) (lf 1794243) (lf 9372081034554964132026) (lf 105565330604086)) (node (lf 7449468967) (lf 9002984002601856041108) (lf 3391773) (lf 123159664394326))) (node (node (lf 13355835527) (lf 95509714830349899919622172) (lf 15101321377) (lf 3285391)) (node (lf 118208171532435) (lf 1859779) (lf 9372022478413690945710) (lf 125354929586206)) (node (lf 1351717) (lf 5436465223) (lf 1148555360443678942) (lf 109964048269376)) (node (lf 11879686313) (lf 136903762043093) (lf 3178801) (lf 15772450916))) (node (node (lf 9887797121270329483268) (lf 7084401006900703232156) (lf 1892455) (lf 3441021)) (node (lf 981871590655615122) (lf 56630151028807) (lf 2023603) (lf 17046683683)) (node (lf 1384615) (lf 53331750395977) (lf 1729451534465302592) (lf 15033172035)) (node (lf 12550856883) (lf 16980386011) (lf 3350935) (lf 139654620758136))) (node (node (lf 26939175837705) (lf 106115691405471) (lf 2040009) (lf 123154966773776)) (node (lf 8191210140627843104910) (lf 1477224663142154308) (lf 17114783975) (lf 17047027838)) (node (lf 4094009381) (lf 6107603027) (lf 3383707) (lf 123158724870216)) (node (lf 12819292311) (lf 1135030266031145116) (lf 3375445) (lf 12819292311))))) (node (node (node (node (lf 1106053) (lf 12953510057) (lf 69825498701915) (lf 3539285)) (node (lf 7674638256168252850316) (lf 106115691307167) (lf 909419) (lf 86871887822876)) (node (lf 53328528793629) (lf 7969930299079227113608) (lf 2039929) (lf 109963242962996)) (node (lf 15906250925) (lf 14698586323) (lf 3293455) (lf 138551887888456))) (node (node (lf 1105927) (lf 9224227824150620029082) (lf 140202833862815) (lf 3359079)) (node (lf 5838659603) (lf 12953559201) (lf 9298226494919463764140) (lf 10603487262)) (node (lf 123708011454623) (lf 7315529805) (lf 16980598973) (lf 117659958689846)) (node (lf 12819243183) (lf 1540278906820018198) (lf 3227941) (lf 136353804124246))) (node (node (lf 1140924421) (lf 139100906021045) (lf 6913040483) (lf 3375481)) (node (lf 819742003734659206) (lf 46734143692805) (lf 1007699) (lf 139648580960286)) (node (lf 95119098552453) (lf 14027448519) (lf 9408965512754617893054) (lf 126456722931776)) (node (lf 12953460905) (lf 136904298930377) (lf 3506485) (lf 15772467302))) (node (node (lf 112711552835717) (lf 35738356211759) (lf 16040911047) (lf 3539327)) (node (lf 1279055281669775386) (lf 98530627489893313900199942) (lf 1728691) (lf 1597608)) (node (lf 483373) (lf 15101206735) (lf 3187075) (lf 876611)) (node (lf 1387141674136125476) (lf 15101239501) (lf 3178821) (lf 1387141674136125476)))) (node (node (node (lf 1597575) (lf 16711688373) (lf 69825498701903) (lf 3490135)) (node (lf 10134659219) (lf 140200551866527) (lf 1958123) (lf 100066027552796)) (node (lf 2214830097) (lf 1695949) (lf 8523833403) (lf 125356405981236)) (node (lf 8707709976289488437388) (lf 1744981) (lf 3408153) (lf 125358553464916))) (node (node (lf 4764917767) (lf 35738221977645) (lf 140202699579599) (lf 3539303)) (node (lf 3691175943) (lf 565315) (lf 13503584176538449985582) (lf 105563719991326)) (node (lf 123708011454609) (lf 7315496973) (lf 2089087) (lf 12214689846)) (node (lf 8781505959783715618958) (lf 8191327264458147414166) (lf 3195179) (lf 126458870415456))) (node (node (lf 92918464454789) (lf 139101174472885) (lf 59930162274341) (lf 3506553)) (node (lf 153933775552520) (lf 97926681079912863791333380) (lf 1666398938913718322) (lf 12885426211)) (node (lf 56628540203047) (lf 16040714439) (lf 8523817057) (lf 138551351017536)) (node (lf 3691421747) (lf 6376087579) (lf 3424567) (lf 16643981419))) (node (node (lf 113809185431687) (lf 34638576148511) (lf 1892553) (lf 3342721)) (node (lf 52231030448159) (lf 8486430125394151096454) (lf 16980549861) (lf 15033761888)) (node (lf 1532077) (lf 15101206733) (lf 3260675) (lf 16644595832)) (node (lf 9002857884217955877012) (lf 15101173917) (lf 3490121) (lf 9002857884217955877012)))) (node (node (node (lf 872488965) (lf 136351657132200) (lf 69825364418591) (lf 3490145)) (node (lf 99516339626117) (lf 7084410014100092207262) (lf 68726792429645) (lf 109961632350236)) (node (lf 4362346513) (lf 1695939) (lf 16980598971) (lf 136351522422836)) (node (lf 7449485359) (lf 186922681647172) (lf 3244315) (lf 136353669906516))) (node (node (lf 11208302727) (lf 33538661785629) (lf 8265145767599913156766) (lf 3162479)) (node (lf 47832447049751) (lf 1614019) (lf 16040714415) (lf 116558836432926)) (node (lf 303139) (lf 1679501) (lf 8523604031) (lf 139650191573046)) (node (lf 11879702697) (lf 9076798001593970114710) (lf 3326251) (lf 138553498501216))) (node (node (lf 1155085) (lf 103915996946589) (lf 15906676933) (lf 3277179)) (node (lf 10404369013426501148690) (lf 8412670172895966150788) (lf 2007219) (lf 1925155)) (node (lf 100617059377319) (lf 1712209) (lf 8389599297) (lf 14228676692)) (node (lf 12282405043) (lf 1794259) (lf 3277117) (lf 17046683755))) (node (node (lf 113811198828687) (lf 69823216672799) (lf 1876169) (lf 98965710602256)) (node (lf 105014166282391) (lf 40136939708425) (lf 9298276040562678857908) (lf 1925288)) (node (lf 1417261) (lf 15101206673) (lf 3416479) (lf 17047249022)) (node (lf 1396149973036711958) (lf 16980287645) (lf 3293515) (lf 1396149973036711958)))) (node (node (node (lf 9463472261) (lf 3959840795) (lf 140202833862871) (lf 3424613)) (node (lf 954862087519248516) (lf 11806208975238779502624) (lf 16980484301) (lf 125354795368476)) (node (lf 106113677910173) (lf 1925339) (lf 2072701) (lf 12214362166)) (node (lf 4228243471) (lf 1761367) (lf 3440925) (lf 125358687682646))) (node (node (lf 13355901063) (lf 106115557187765) (lf 15101272273) (lf 3482023)) (node (lf 118209782145171) (lf 1613893) (lf 1958125) (lf 126454441230366)) (node (lf 55528894341157) (lf 6376005711) (lf 1148555360443678910) (lf 116561118134336)) (node (lf 106114751766673) (lf 123709622509769) (lf 3244337) (lf 136354743648356))) (node (node (lf 95117487743109) (lf 9298010295745849426076) (lf 1612349146651181126) (lf 3539325)) (node (lf 981886983818403986) (lf 56630687899719) (lf 2056419) (lf 12080971828)) (node (lf 11342749833) (lf 53331750395921) (lf 1729451534465105984) (lf 15033983072)) (node (lf 12282388627) (lf 15101288605) (lf 3408193) (lf 139654889193596))) (node (node (lf 44531361882121) (lf 140200686117051) (lf 2039977) (lf 15771762704)) (node (lf 8191210140627843072142) (lf 1477220814650114056) (lf 17114783959) (lf 100067638165556)) (node (lf 7315234853) (lf 5704933395) (lf 3178761) (lf 126457259802696)) (node (lf 9076653868811560468630) (lf 1135026967093543068) (lf 3391829) (lf 9076653868811560468630))))) (node (node (node (node (lf 1204357) (lf 16711688375) (lf 53332690001999) (lf 3359063)) (node (lf 7674638256168252850312) (lf 140200686117039) (lf 876643) (lf 10469269532)) (node (lf 2214846481) (lf 745549) (lf 3080313) (lf 116560312827956)) (node (lf 12684992677) (lf 14295916691) (lf 3457297) (lf 139651399532616))) (node (node (lf 1543577607) (lf 1548349) (lf 140202699612375) (lf 3408231)) (node (lf 2080563207) (lf 12953460897) (lf 1957999) (lf 11275583518)) (node (lf 106113677893777) (lf 5436448781) (lf 16980549869) (lf 123157516910646)) (node (lf 11745419407) (lf 1540282755446259734) (lf 3211559) (lf 138552827412566))) (node (node (lf 4899020805) (lf 139100906021021) (lf 1053968771944571074) (lf 3408249)) (node (lf 153933775552520) (lf 55530236715013) (lf 811091) (lf 1376291)) (node (lf 99517413499013) (lf 14966989007) (lf 8523849849) (lf 12885778496)) (node (lf 11879653521) (lf 1117012018962530504) (lf 3522869) (lf 136354877866086))) (node (node (lf 112711552966797) (lf 35738356211743) (lf 131407143297191) (lf 3178881)) (node (lf 1279055281669775372) (lf 118211393167559) (lf 9224480056518695862450) (lf 13423149128)) (node (lf 876591) (lf 123709085573265) (lf 3195139) (lf 1925187)) (node (lf 169328817643570) (lf 16980386005) (lf 3211591) (lf 169328817643570)))) (node (node (node (lf 1597587) (lf 16711590057) (lf 53332689936415) (lf 3539287)) (node (lf 7748434236364146507923) (lf 140200551833775) (lf 1925347) (lf 105563585773596)) (node (lf 4362346525) (lf 1679555) (lf 114248139091603012690067514) (lf 126455917625396)) (node (lf 1433647) (lf 186922681647172) (lf 3473689) (lf 126458065109076))) (node (node (lf 4765048839) (lf 35738221977629) (lf 122609976598687) (lf 3178861)) (node (lf 5838659591) (lf 581699) (lf 17114718439) (lf 10603749406)) (node (lf 864779649745649808) (lf 1712333) (lf 8523833439) (lf 15772074038)) (node (lf 35737416622097) (lf 9076798002144061571222) (lf 3244331) (lf 15033262176))) (node (node (lf 110510650499205) (lf 106115557073053) (lf 1603340847750594628) (lf 3539321)) (node (lf 18790744072) (lf 112713432342661) (lf 2023669) (lf 1597475)) (node (lf 56628540137479) (lf 13893165199) (lf 8523817025) (lf 139650862661696)) (node (lf 3959857203) (lf 6107586587) (lf 3473719) (lf 16644923512))) (node (node (lf 96217938927759) (lf 69823216705591) (lf 1892521) (lf 85771570872336)) (node (lf 52228882915351) (lf 8486466154191170060422) (lf 16980549845) (lf 15302197348)) (node (lf 1532079) (lf 14027432081) (lf 3293443) (lf 16912449603)) (node (lf 1499191) (lf 16980385949) (lf 3162443) (lf 1499191)))) (node (node (node (lf 2483101701) (lf 136352328237224) (lf 123710025195735) (lf 3514795)) (node (lf 117110136283269) (lf 1581121) (lf 13429720636300764741676) (lf 116558702215196)) (node (lf 6509830161) (lf 1794255) (lf 17114816731) (lf 138550545711156)) (node (lf 4228243495) (lf 186922681647172) (lf 3277083) (lf 138552693194836))) (node (node (lf 13355786375) (lf 68723570810925) (lf 1843297) (lf 3211631)) (node (lf 47832446984199) (lf 1630403) (lf 140203773452495) (lf 117658348077086)) (node (lf 319523) (lf 15906480269) (lf 14093884496544365527102) (lf 12885450816)) (node (lf 12953460911) (lf 123709622509781) (lf 3440943) (lf 139653010145376))) (node (node (lf 15944059559941) (lf 139100905971885) (lf 15369543845) (lf 3391869)) (node (lf 87421711769747) (lf 1630279) (lf 2056439) (lf 16643981347)) (node (lf 127005338443943) (lf 53331750412361) (lf 8389402689) (lf 14362001475)) (node (lf 12550840499) (lf 2056411) (lf 3162431) (lf 17047576702))) (node (node (lf 783713206245908614) (lf 96114251527134608856825886) (lf 1876137) (lf 13087408144)) (node (lf 8191075032088930599054) (lf 44535120453641) (lf 17114800375) (lf 16644374648)) (node (lf 3288702989) (lf 1728595) (lf 3514795) (lf 116561655005256)) (node (lf 1396146124410372118) (lf 16980222109) (lf 3342667) (lf 1396146124410372118)))) (node (node (node (lf 10000343173) (lf 8254873627) (lf 123710025162911) (lf 3457381)) (node (lf 1237015) (lf 12953575613) (lf 16980484269) (lf 136349911810076)) (node (lf 123705863954589) (lf 1053962173398220994) (lf 8389500989) (lf 13087719478)) (node (lf 7449600047) (lf 52232641470487) (lf 3490077) (lf 126458199326806))) (node (node (lf 13356032135) (lf 106115557187741) (lf 15101272225) (lf 3359091)) (node (lf 118208171532423) (lf 46734412161093) (lf 1958065) (lf 10604077086)) (node (lf 55528894275589) (lf 7449747535) (lf 1148555360443547838) (lf 117660629778496)) (node (lf 12953460909) (lf 136904298930391) (lf 3375413) (lf 138553766936676))) (node (node (lf 95118293082253) (lf 1564735) (lf 1612349146651181094) (lf 3359103)) (node (lf 981886983952621714) (lf 56629748359175) (lf 2056403) (lf 12215189558)) (node (lf 1384613) (lf 53331750363153) (lf 1729451534196670528) (lf 15301640259)) (node (lf 837769598330101906) (lf 16980336853) (lf 3506497) (lf 837769598330101906))) (node (node (lf 82209907356971112272592904) (lf 106115691372719) (lf 1646761) (lf 136349106503696)) (node (lf 8191210140077751713934) (lf 1477224663142154248) (lf 17114783927) (lf 105565196386356)) (node (lf 7315365933) (lf 6107619411) (lf 3178765) (lf 13422649416)) (node (lf 12953510069) (lf 1135030265628426396) (lf 3424597) (lf 12953510069))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe82287c4890a1d 0x101c1d047df85ba 0xfd434f440785c2 0x1f8e1bc83a28fc3) (w 0x1f9613e828702e5 0xe9a3f3c6590c35 0x1fa62c5857b0c0e 0x102c1d347eb819a)) (q (w 0x1fbe0e681e68fdb 0x1fc627e842d0755 0x17223f9c6610c0d 0x7d42c587f58cc2) (w 0x195a3fbc1cd0192 0x168c0a146578cb2 0x1fe600185630aca 0x20a3fdc0b10191))) (q (q (w 0x1a618f806900da 0x1b626c84df0a75 0xe8c3fec7f30b15 0x200626583a28fff) (w 0x2d4401c1cd03e9 0x201e1bc8392900b 0x197a404c4fd075d 0x13641d9465f8cc2)) (q (w 0x106c17383ad875a 0x136611781e68767 0x2ac3f6480b8996 0x1d3409286c28fdb) (w 0xa140b9480d8f6a 0x111422e427b84f6 0x166e32c859a901f 0x181e30386610bf5)))) (q (q (q (w 0x4943a543918722 0x1672408c7b30d82 0x39c409c5c30c92 0x19642ee41e583ca) (w 0x15ec31f84cc902b 0x170e32485c28c7f 0x1c641c184311011 0x205e38486a90e0e)) (q (w 0x182a40cc2890a7d 0x16fa40dc62b0c7a 0x131c229481d8fea 0x208632c85fc903f) (w 0x170230ac6170c29 0x35240ac29d102a 0x17fa1e8c3d1043e 0x208e2ce85ff8c92))) (q (q (w 0x14aa412c0e7072e 0xba41d648278a22 0xf3421c4829883a 0x6740cc81f29057) (w 0x20b60e681e88333 0x135626a84e10a55 0x17d22bbc5770b3d 0x5a418585b30c22)) (q (w 0x20be17480108b3f 0x16d60b485730b69 0x20c62e086590c8d 0x1702419c4c908a5) (w 0x1db400848358cb2 0x180c30b85c48edb 0x20e61ca81e9106f 0xe5430f863d0c01))))) (q (q (q (q (w 0x5ca41ec4531077 0x132c1cb483f8516 0x180e30b86029083 0x1892417c2b7105d) (w 0x16cc0b446258cc2 0x19861a684ba8b67 0x196a358c6b10021 0x9a40f948438c92)) (q (w 0x211e26581e6908b 0x1732424c5110a75 0x190c2b445cd8c92 0x213600185af1097) (w 0x213e122825702e5 0xc2c001884b0be5 0x17f432c85e89097 0x214e0e681f290a3))) (q (q (w 0x91e123825902e5 0x113a2b8c5730ae1 0x17f430d838f098e 0x185c30645738aea) (w 0x139a30dc5d10c1b 0x89c15448558a26 0x216630d83a690af 0x5ca42dc5170869)) (q (w 0x186c0fb485d8a32 0x17b630b85ec8c37 0x33c2c9c5790b25 0x2186161838e90bf) (w 0xa32dc5ff0cb5 0xe4a2b4c56b0ad2 0x218e0f4856b8996 0x219638282c30e19)))) (q (q (q (w 0x171a2e9c5790ba5 0x21340b445798af2 0x16be2d781688b8f 0xc2a426c4c903e5) (w 0x8f40b945f38be6 0x9541218172847b 0x219e11787ee8487 0x17062e086590b19)) (q (w 0x1fda434c84103d1 0x17aa435c0a904ea 0x21b62c785eb8c7a 0xe62437c10b10d5) (w 0x19ca438c5750bfa 0x154437048738092 0x464088868e90eb 0x21e6410858c90ef))) (q (q (w 0x158e2b285630005 0x15962ba85fd0725 0xe922bac7f30b7d 0x2c42fec7fb0ffa) (w 0x186c1d2487b86f2 0x2176248885c8c37 0x21f61c988790191 0x7a243fc8790725)) (q (w 0x892440c1350272 0xde443e488383b6 0x221e288853c910b 0x33a444c0ab0d55) (w 0x17240fb488b808e 0x21b4066457b8af6 0x1bac20486fa8b93 0xe1c0ee84e690db)))))) (q (q (q (q (q (w 0x223e1c183ae911b 0x79a11ec2490479 0x13242284891903a 0xb7420a83a69127) (w 0xe94263845c912b 0x22660378086912f 0x1872428c8510601 0xe2c1d8461d9086)) (q (w 0x14fa421c503017a 0x226e2818283083a 0x1f8c44ec6070725 0x9343e9823c913f) (w 0x8fc1278172847b 0x2286212853e847f 0x118243fc87f018d 0x181c1d248a3898e))) (q (q (w 0x22961bc82dd100e 0xe5e1cb865b0a41 0x110a315c63d0c55 0x106c221465b883e) (w 0x18f430f48a786ca 0x228e45183a48c3f 0x22a61d387f30c89 0x223a06cc0d90449)) (q (w 0x126c295488f876e 0x22b62a387969157 0xa457c4af0a75 0x10741d645718ae2) (w 0xa3e147883e9163 0x202241fc44508bd 0x178c2f048b3883a 0x22d622284608bc3)))) (q (q (q (w 0x217429e48b785ba 0x18a632486289173 0x1926128824102e5 0x9760b5816f04b9) (w 0x217244fc379113d 0x22ee2a1853f0966 0x14fa45ec4dd08b1 0x22fe42e8173051a)) (q (w 0x15062a084d70a85 0x150e3c282c30f7d 0x12ea28dc4910a35 0xadc17844bb891a) (w 0xbb615b82ec85e3 0xb52223c2bb088d 0xad416942d5856a 0xece1de83b285a7))) (q (q (w 0x1292177c2b705dd 0x123433044a58916 0x126624184988cc3 0x54224bc483092d) (w 0x4dc0a94151826e 0xb3615682cc82a7 0x502172c2af05c9 0x12142564141826a)) (q (w 0x50e09a8142895b 0x2252414c3bd1051 0x3403448958156 0x4d609a87f880d3) (w 0xa2b7c56f0005 0x15b400145678ace 0x15b62d581688007 0x5a22d5c5ad02d1))))) (q (q (q (q (w 0x16e40d041698b62 0x6862db81a08b5b 0xc2a2d8c5ef0615 0x17d418545b78be2) (w 0xc2e2fb830a8b73 0x143a266c6410999 0x1964266450f8caa 0x161e31e8586899b)) (q (w 0x16422d6c63d0b59 0x178c2d045918c2e 0x175e32885d68b43 0x15b22f1c6510c69) (w 0x19442d8456d8ca2 0x17be32986308b63 0x16aa2b3c6530acd 0x194c2db45ab8ca6))) (q (q (w 0x169632185a48b6f 0x5a2001c63b0005 0x18442c241698c76 0x15be308856e8b0b) (w 0x160a2dcc6110b71 0xc5400845838bb6 0xae615c8010862b 0x4215ac2b50021)) (q (w 0x1da400845db8d9e 0xaae15580108be3 0x4215bc2b70021 0xc3c00842bb8576) (w 0xc6e18d8010861f 0x422fac6e50021 0x1d4400845f78ec2 0x185e3aa80108c23)))) (q (q (q (w 0x42318c7390021 0x1dd400846358ee2 0x18f63ac80108c77 0x42320c71f0021) (w 0x1d7400846438ec6 0x194e38180108ca3 0x4232ac6770021 0x3c18f40118d26)) (q (w 0x26004831e801f 0x1a2006c00d063d 0x73c2e34069800a 0x3c3b6431f83a2) (w 0x171e3e78009001a 0x196613380b503e9 0x19de20c84210019 0x1c3a349c83103cd))) (q (q (w 0xa52367c70505ba 0x1444424853f0356 0x15542a787dc8dcb 0xb2c02b88248e07) (w 0xdf41bd884a8e3f 0x1d462a487da8e73 0x33c3aac8790731 0x208442081e68eb3)) (q (w 0x144429f475d906a 0x1d8e05185688ec3 0x23a06cc1d701b1 0x35c0ec838b0176) (w 0xc2c4408f8122 0x74c0fa40918172 0x1d8206bc0a30173 0x1d820e9c4fd0862))))))) (q (q (q (q (q (q (w 0x6c1cc458989fa 0x1cd414486aa8ed3 0xa0414186c48ee3 0x28406447718ee2) (w 0xd4421385c68eeb 0x1fe627e88870b12 0xe4c418c4cb03e9 0x16342c588210fea)) (q (w 0x1622420c0a90192 0x1fc2425c4310512 0xf7c2e348c185ce 0x171a461c8270666) (w 0x18c2462c42f0852 0x231e004800d001e 0x1f5c004800d0c75 0x232e14482a89193))) (q (q (w 0x18ea3b1c0ad0ec5 0x2a40fa48cd8186 0x9dc0b485d8919f 0x97c15445d98432) (w 0xf861f085c691a3 0x234e15882ad071d 0x1f9246ac49f104d 0x47446548d7893e)) (q (w 0x16c4317849891b3 0x9ec15445b18906 0x12660bc84988c5f 0x212246dc3f50d45) (w 0xa443b048dd895e 0xb6016846091bf 0x6460ca8191107d 0xe4c1cc82c90e71)))) (q (q (q (w 0x159432348e191a6 0xd0c22e48e38996 0xb21a0c3410687 0x217c327402d8056) (w 0x191c283485f8a0e 0x141a473c57311cb 0x193a474c5910c9a 0x23ae28380cd0b26)) (q (w 0xa4427e84310a7d 0x1d3c38d88ed8a22 0x1b0a477c74d0d5a 0x18ba478c7dd0862) (w 0x1f5c34186c50242 0x209c24588d68c5f 0x23ce222844e91af 0x18ca47ac1ff0d99))) (q (q (w 0x120e24184990b6a 0xc0224cc4af0a81 0x15343e0463386be 0x23e62c880c891ef) (w 0x193247dc54d0e9d 0x6dc0b948fd8bda 0x231e3a488c691ff 0xc9619183250ae5)) (q (w 0x24062ac85530e99 0x1f7436188f11031 0xd842c185f89033 0x3221b0c32700b6) (w 0x141c32785838b26 0x2122481c0a90bf3 0x18ac32549058962 0x95c46a49078a0e))))) (q (q (q (q (w 0xccc413425789e2 0x242e00782b69213 0x47445d81bf0551 0x127c0c6490d8512) (w 0x3431e405f80be 0x243e3d1800f0012 0x160e32780a90b05 0x140c17480c30761)) (q (w 0x95c147853e9223 0xe0c1da49138a22 0x245e1bd838e922b 0x24661fb83e30b8d) (w 0xc0248dc7e51175 0x3341af858f0bd6 0x6dc3f288b8923b 0xb1c17e41b7837e))) (q (q (w 0x1e5416187589173 0x72409082a8923f 0x248e19d84389243 0xf82492c5490fb1) (w 0xcc416943e187e6 0x6ac45f49278736 0x24a612b85891092 0x5cc427849f0a55)) (q (w 0x18b62e9862c9257 0x17ca496c2931175 0x2322202c40d080a 0x231a464c7d7001e) (w 0x10c4357492f87c6 0x6fc47f49318ee6 0x24ce12b87e491ff 0x242a49ac7e7089d)))) (q (q (q (w 0x111a174c2e705d2 0xf5c28d4447891e 0x146e259853c891f 0x242e0dc806f0109) (w 0x24de25982930a79 0xd0a319c0490c65 0x1254227434385b6 0x234c3a942c18582)) (q (w 0x2a413381f4892b 0x5340f949398996 0x53c0fb493b84ca 0x16bc2b78763127b) (w 0xcec22e493f8b66 0x18dc256433f867e 0x21c00e80848c6f 0x250621383aa803b))) (q (q (w 0xe624a1c17d0281 0xd3417649458596 0xc441fd446588ca 0xd8c22143fb87fe) (w 0xbc24a3c42307ff 0x13ac1cd42f18696 0x252e27f88869293 0xe5e26184c7072d)) (q (w 0x20ea261c4c50a41 0xe5c290844f098a 0x13ec25781b6872f 0x6a423381589077) (w 0x179416641a9807e 0xb0c1cc42cd8ac6 0x17960be85b088cf 0x25361d3881b08b9)))))) (q (q (q (q (q (w 0x11824a7c5a50be5 0x13dc3b0481b9036 0x254e161883c92a3 0x225a4aac0d101c9) (w 0x56244bc7f30c4a 0xdc422141a38346 0x4e40f94957877a 0x2c41d241f3826e)) (q (w 0x256e3fa864492b3 0x23e60f388f90b89 0x3224aec1110eb1 0x2586088895f8eaa) (w 0x3224b1c821071d 0x46406449658222 0x25a641b81e692cf 0xa1c4b5c4b30a81))) (q (q (w 0x1b8a4b6c54d0ee6 0x1914283496f8416 0x3f24b9c7f312e3 0x13ec457497580ea) (w 0x25de41088e4915f 0x10842a048d391a6 0x2415549798962 0xcbc1b282ab801e)) (q (w 0x13b4455497b8ece 0x23f647e85069157 0x25d24bec97312b1 0x25f43ab49758846) (w 0x12c4219854092fb 0xd8603e836092ff 0x14444c0c2510a55 0x24da4c1c4a309da)))) (q (q (q (w 0x43c4af49858a22 0xd9c22149878162 0x188e2bc86229313 0xd2e1d7834b0761) (w 0x262e27c83bb075d 0x20124c6c1cd119d 0x4442fe498f8ba6 0x17f605882b1055e)) (q (w 0x15024c8c3310735 0x129c22e49938962 0x265e13a898c932b 0x110a4ccc47d0dc5) (w 0xf41d7499b8246 0xe0c1dd803d8756 0x124066499d89f2 0xbae17583b4933f))) (q (q (w 0x1dca4d0c23903cd 0x13f449449a38a9a 0x135c26f803c934b 0x26a60e689a0934f) (w 0xf1a4d5c41d12ad 0xedc4be49ad87d2 0x15541f3876e92fb 0x26c64698752935f)) (q (w 0x25f424a49af935e 0x1c7415882af12ee 0x25ee006897a892b 0x25be4d7896f0e6d) (w 0x25ea155c00d0555 0x25ee19783650ece 0x1302155c7670555 0xfa44d8497d834a))))) (q (q (q (q (w 0x1abc448898c935f 0x110c2a0812504be 0x1cdc3b984210962 0xaac2aa85470472) (w 0xf641f2897b0ede 0x1c740e6849507ce 0x1a444d8896f0e02 0xd242a04495935e)) (q (w 0x9a40fa46af868e 0x25ee212899a92df 0x125624a89990ed5 0x22aa4cdc3890079) (w 0x18404449af8a22 0x234c3b5406186de 0x24d430448d39332 0x13f420087570742))) (q (q (w 0x1f9425888870a82 0x124c24f875f0556 0x209c45583f107be 0xac43b382af0a22) (w 0x268c27782b3055a 0x12543ad88d30ea6 0x25b2155c9990ed6 0x324054854d1262)) (q (w 0x17f42e287570b22 0x1a440e6811103ce 0x93432482530e02 0x1d9c3b782ab044e) (w 0x1dac24a875b0e3a 0x1d6c2a987371332 0x15644cc876b092a 0x26643b584950eb6)))) (q (q (q (w 0xaae17683aa849b 0xeba159c6af0981 0x140c0fe44958712 0x1a460cd84ac8bfb) (w 0x14ea380c4ff11bd 0x1084482471d883a 0x13fc14881fc8eaf 0x13e02783048eb7)) (q (w 0x7da3afc0b10e35 0x3c30b47679002 0x234e3c9800d0012 0x54206cc28d01b1) (w 0x237e22e84610336 0x32482c1251195 0x252a498c36306d6 0x20040fa4935851e))) (q (q (w 0x1fcc3fa80b11297 0x266608180c892db 0x250218fc31f03cd 0x1b5a4a0c4fd0712) (w 0x27c2fc49a38aaa 0x26ce4bb83929363 0x19dc00780090bb5 0x244c1f583db0842)) (q (w 0x1b6c36986d909fe 0x1b542a785590aaa 0x176e47a82030dae 0x97c27e841d0ec1) (w 0x4dc42281f30db6 0x1fd44b841f38272 0x7dc05886d08cef 0x4de09c813703e6)))))))) (q (q (q (q (q (q (q (w 0x1a9427e841d1251 0x3243fd80a90da2 0x1b6c1f78687021e 0x17442c886d50a9e) (w 0x4de2ed86cb026e 0x4e6366820b0d8d 0x83c3634137826e 0x4de09b86d703e7)) (q (w 0x4dc36985590271 0x221a09bc1f30dae 0x268a09cc4af09f6 0x4de09b86d903e6) (w 0x4de09b820b0d99 0x1b1a0f9c10d019d 0x22043644137826e 0x20d44724137826e))) (q (q (w 0x1a1e25986488bb7 0x110a352c47d0d8d 0x176c09b46c786ea 0x209a09bc6a50dae) (w 0xe0c4c546a589d2 0x1b2e27b853e8d93 0x24aa366c4ef1185 0x1c04e46d189e2)) (q (w 0x1d74323409b8136 0x1a4e3498506813b 0xe3a369c13f03d1 0x1b561bc82c310a2) (w 0x227a166c1370599 0x11f437046d78162 0x1fd43f987668db3 0xe0405283a48db7)))) (q (q (q (w 0x188c229476785ba 0x1ff43f1462383d2 0x2c445247fd8192 0x64c426845e908b) (w 0x115c1694193832a 0x1172010c9910042 0x1eaa0cac44505ba 0x13fc27342d391ee)) (q (w 0xa40a844578a22 0x141c4ad81f48053 0xb741d241518152 0x13f41c483b4874b) (w 0x21462a388c8909b 0x22062a9854d0fb9 0xed2461c5470f6d 0x2282472c4fd083a))) (q (q (w 0xdc1d648f58512 0xb4402740338066 0x13e09180f6806f 0x33207bc1cf03cd) (w 0x158a0e7c0ab0212 0x4dc0014563826e 0x159e09b85668007 0x15c239cc1370e71)) (q (w 0x4dc2b44571826e 0x15be09b856e8ad3 0x16d22d9c1370b65 0x4dc2d745b5826e) (w 0x15b609b856c8b5f 0x5a22d5c1370b55 0x4dc4704169826e 0x24609b809091c3))))) (q (q (q (q (w 0x120a2cfc1370b3d 0x4dc2ec4483826e 0x1d8e09b87628bb3 0xc7a47bc137127d) (w 0xf4c21a4137826e 0x15bc2d48152863f 0x12c2b1857c9227 0x15f627b88488097)) (q (w 0x1ff2494c44512a5 0x34328492b8162 0x24fe3d8800f0012 0xaa24a9c5710615) (w 0x2f41d7495b824e 0x221a4b8c38b0a06 0x43434246878d0e 0x614154498b820e))) (q (q (w 0x2ac3fe41858312 0x5bc12d49918212 0xafc4a9416f82d6 0x73405881f492a7) (w 0x26ce1bc89b29347 0x191c2bc882110c5 0x151c3e948638c9e 0x1244277852a936b)) (q (w 0x154c49f49b78916 0x1f3c18e83190626 0x1244278852a8627 0x164c06543198916) (w 0x26741c182aa863b 0x13dc29e49b989f2 0x26f62c889989377 0x5c43e9823d0631)))) (q (q (q (w 0x8f60e286f482e3 0x26d218cc0b1074d 0x26d6161879307ce 0xe8a4dfc3810999) (w 0x15643d849c18166 0x8f42ac87489387 0x271e1bc8860938b 0x1bd24e4c5550fa5)) (q (w 0x20c44ac49cb88de 0x193c2e980b11063 0x1f3a4e6c6450fe6 0x5fc22849cf8a9e) (w 0x13f438e417f82f6 0x228a228c48d0922 0x1f3a05bc2e3016e 0x124637a89c508fa))) (q (q (w 0x1c7627f82911141 0x2722450c4770de9 0x228e11e874907ce 0x1e4c23f89c70f01) (w 0x141c32388211146 0x1ec422887a30dea 0x124645087bb0922 0x1f3c451c47d0de9)) (q (w 0x228c4e744918922 0x12443eb823d0e92 0x12463f983a4847b 0x237c4e2c56f0b51) (w 0x27263018806938f 0xec17649cf8b8a 0xc7618e864e93a3 0x228c3e782270d25)))))) (q (q (q (q (q (w 0x26dc233879293a7 0x81439781cd13a6 0x1c4c28386471042 0x1f3c3c087d302e2) (w 0x228c18941719146 0x12447e82fe8627 0xdd43d1867d05ba 0x1e041aa831308a2)) (q (w 0x11fc23b87bb02e2 0x228c3e789cb0f8a 0x8f4245848d0982 0x15343e741718dea) (w 0x1d240b887d71146 0x26d43e743138f62 0x22843dd44519146 0x19342f6830108a2))) (q (q (w 0xd540b887d70a0e 0x19f402488a30f9e 0x13041b8878106ea 0x5c611e848b091a) (w 0xc4a228c22703cd 0xc620b8c74902e2 0x250c22743138812 0xb0c3ae431988a6)) (q (w 0x1f3c2aa81708e27 0xf9c3c9472f9146 0x19f402483010586 0x17b44e1835506ea) (w 0x1e043dd85070c9a 0x1bd4260847f08ee 0x12340b8872f0fa6 0x228c3e7823d0916)))) (q (q (q (w 0x294057857082e3 0x54c2d585a6847b 0x9ac13185b282a7 0x9ae1ba84c084c7) (w 0x102c05a88010cb1 0x2de0a780b68917 0x12360cb819f08bd 0x13622d3c2c3103d)) (q (w 0x15e441085ab8ad6 0x1bd621287008cfb 0x3f401c81a702b1 0xe608f875b0522) (w 0xe20acc2c9071d 0xa442a04039884a 0x1cbe2578425034f 0x1ae23a4c5470e99))) (q (q (w 0x85a3c0c11d0256 0x151c37c479383de 0x1ec62a986f88f47 0x8ee11d81690ba9) (w 0x22ea2eac5470e31 0xaa23ddc90d049e 0xb6418547c584a6 0x2bc052823d059a)) (q (w 0x154c38b42af855e 0x8b409e81ea85b3 0x1f3e2ac86fe83d7 0x122624484870c7d) (w 0x1e123a4c54f0e91 0x151c38b47d38a8e 0x207e0b889348faf 0x1a52147c171051d))))) (q (q (q (q (w 0x67403548a187de 0x13fc141876080d7 0x228e3948743033b 0x23f638d87010d59) (w 0x14fa194c329092d 0x39224bc4ff0506 0x1bfa10ec21d0436 0x243638c86fd033a)) (q (w 0x1f92059c0b30171 0x5c40b940b982e2 0x1a60b8806882e7 0x91a13dc17104f5) (w 0x5c4121424782e2 0x8fe0b8823e8487 0x213a324c1710c91 0x5c445f47e582e2))) (q (q (w 0x260b88008909f 0x3a006c1710019 0x5c44d2400f82e2 0x6de0b881b6917f) (w 0x246a368c1710da1 0x5c447f491b82e2 0x24ce0b8893291ff 0xba241dc1711075)) (q (w 0x5c449842e982e2 0x5c60b886869263 0x1902343c0090ca5 0x18d249ac009001e) (w 0x12dc4244943801e 0x181c1d244b789f6 0x2364259823e8c0f 0x236614481c50a82)))) (q (q (q (w 0x1a1e007800d0d0d 0x269627f828f1175 0x17d6004800f0be9 0x213a4dac20b0df5) (w 0xa4c4b54937926e 0x136c0eb86e492d7 0x237e01688de936f 0x250e004800d1285)) (q (w 0x270e221847f078d 0xa340b949cb86ca 0x8cc34449d38526 0x275e25987e493ab) (w 0x1a4640786911169 0x1502229c44508a5 0xfbc34448b5894e 0xfdc1f1893e93b3))) (q (q (w 0x5ca4edc69b0962 0x26624eec1b50376 0x40c2fc49df8156 0x81439a49e18156) (w 0x14ea4f2c6fb13c7 0xd4421a49e7869a 0x231a4f4c761110e 0x13024f5c42b0866)) (q (w 0x9143f289dd0966 0x144424e852b065e 0x34008424589e2 0x221a4f6c009001e) (w 0x24fa25cc4fb0972 0x1d0227dc42b0866 0x17d24f7c6ed040a 0x3449a45f5801a))))))) (q (q (q (q (q (q (w 0x6c1168134926b 0x27c613c8172845b 0x27c24f9c2c505f9 0x153438549f184fe) (w 0x254e162895293eb 0xc124fbc17b0285 0xa21b5c36b059e 0x1644124029938a)) (q (w 0xf742e349c58592 0x110c1f6836513f3 0x5cc42e80d893f7 0x73c4b1858c81b3) (w 0x27f616183790092 0x108420c83ed0b8d 0x1fea4ffc12913f6 0xde41ca887990f2))) (q (q (w 0x206e40d89589403 0x21e2501c10f10f9 0x1a7c1bc8393021e 0x281625a84c090f3) (w 0xfbc503ca030d3d 0x282e21585c69413 0x181e1bc860710c1 0x101c18580b70ae1)) (q (w 0x63e0c78172880f 0x1aa4365c2890d95 0x109408f89fa941b 0x27fc33f89fd0d82) (w 0xe741c68783078e 0x26cc43c87db0f66 0x58c0b0808690f3 0x19d61ba867482c3)))) (q (q (q (w 0x1a92496c92d109d 0x80439849fd893e 0x1f1a507c20f1366 0x2822508c401115e) (w 0x2c43ec87b306f2 0x284e23b87bc9413 0x27e243cc9b310f2 0x10842e349f987da)) (q (w 0x11fc43c4a158832 0x26cc105874b0a96 0x283c105874b1412 0x82c3a54a099366) (w 0x28664d98557142f 0x1fcc3038a110fc5 0x1f8e1bc88610bf6 0x1e0a505c4331415))) (q (q (w 0x1ef43f18a1188fe 0x1f6c28880b108ee 0x282450c87d90aa2 0xfe23f1c9b3141e) (w 0x1f8c50b43f987a6 0x28323f1c20f1366 0x1c52504c4010816 0x1f8e4d987e308fa)) (q (w 0x28361ed83eb0d0d 0x19fa507c0430195 0x273c3f74a17822a 0xe4c41b84d8939f) (w 0x286e2e989a29433 0x1762225c44b0729 0x155c3ec45d9832e 0x287e2a587da943b))))) (q (q (q (q (w 0x1c4c5094a219366 0x19fc08a80c90b1a 0xde4501869f13fe 0xe7417983c70462) (w 0x56c3ad4a03871a 0x1094148853f09c2 0x280c04f80ab0d82 0xbcc43c873109fe)) (q (w 0x1ecc510852d0fc6 0x1f644d98a111366 0x1d2c2ab89b30e96 0x27e20adc9b30fb2) (w 0x25a23adc9fb0846 0x1a7c43cc3930472 0x81439881cd0eb6 0x105444f475b824a))) (q (q (w 0x1f6c3ad86c10156 0xbcc1e389b306f2 0x1f1a3adc38d073a 0x1cc42a084af108a) (w 0x25a61028289084a 0x100433f81071255 0x21f24fdc9fb13fe 0x1cc44fd869f0206)) (q (w 0x27ee0558379040a 0x4b433f804910fd 0x1b0405589fb0202 0x26cc1bc875b12d2) (w 0xe341ce82f3078e 0x25a611387ee8eb7 0x71410288cb0e62 0x1b5415782fe9197)))) (q (q (q (w 0x16402b882b018e 0x394024835f0c66 0x1a7c33f823901ce 0x232c080811d0242) (w 0x18142d085790b26 0x15243ed86010bd6 0xde41c988210c26 0x26cc3f1875b0f66)) (q (w 0x21fc17b843880b3 0x2ac205810b0fda 0x1fcc30980590d82 0x1ecc1c985fb1042) (w 0x1f8c4d983790eb6 0x31e102873080b3 0x26cc3ec80591421 0x3b44c7405982b6))) (q (q (w 0xe4c44f887d0c0a 0x3220adc0ab06f2 0x11f402c42af8212 0x268c2b285ca80b3) (w 0x21f41bc82990acb 0x1ccc0588379139e 0xa6450d46338412 0x273c1ca8a010c0a)) (q (w 0x1fda14cc3790586 0x17621cac10904ce 0x102c4c846d5846e 0x21fe03880868eb7) (w 0x8b60f3822d03d1 0x171a465c3ef0d3d 0x25ba4c7c3db07d6 0xfbc02c4991839a)))))) (q (q (q (q (q (w 0x27ee1fb8a0a939f 0x27fe1f78a190d3d 0x1eca251c4a3104d 0xa724e7c9b3139e) (w 0x3dc13185b5035e 0x164441a85df03d6 0x177e087822f0b1a 0x32406780450479)) (q (w 0x271418585b90bbe 0x104c087822f06f2 0x2554027423d8822 0x27c30280710b42) (w 0xfac50383930b8e 0x100411e867f07b6 0x43c117876b06f2 0x108c4e5404f8d3e))) (q (q (w 0xe341ed83eb0b8e 0x98c14e423d873a 0x33c0f580e700f6 0x17842c985790b42) (w 0xe4c38f86050ade 0x48c33f810f045e 0x1ff405280af047a 0xde437a87db009e)) (q (w 0x1f8c3d9876b00b2 0x26cc4e7869f021e 0x1b040558a06809f 0x26cc1bc89cf009e) (w 0x26cc3988551009f 0x1f6c4fd8700847b 0x26cc3988059047a 0xcec17b8360847b)))) (q (q (q (w 0x100400a83a10872 0x1c0406781eb01ce 0x15e42d087f30c26 0x17ec41087db0b26) (w 0x8bc1c985510c0a 0x1641bc823d0d3e 0x1cc402781190fc6 0x1d6c360423d9366)) (q (w 0x26cc398804f047a 0x1eca027c9b31426 0x8f60e6837913fe 0x2c411e811910f9) (w 0x26cc02c8379009e 0x97c42b404f8fc6 0x268c3f781c300b3 0x4342e985790cfe))) (q (q (w 0x21f41c9869f0c0a 0x1ecc1bc812507de 0x56c360423d8162 0x5ec11d415b847a) (w 0x98e088887c847b 0x102436088d90fb5 0xbfa17bc4010816 0x16a446f433b86be)) (q (w 0x294057856f0c4e 0x1114303813f12c6 0xb741bc89290586 0xabe05582ae815f) (w 0x24ba1b0c25f0ac9 0x102444f43a187ee 0x104e2bc89688823 0x227c20083610a7d))))) (q (q (q (q (w 0xde41b0c51109ee 0x1594208874e8acb 0x824108875f0e36 0x231c08089468b53) (w 0x1ab41f583db10fa 0xde41e2889f082a 0x16e4422873a8b73 0x1c6c2d487410ebe)) (q (w 0x16a63f182110412 0x8442d484710e89 0x11c41b0874e88e3 0x844104871b0ebe) (w 0x27a21b0c3790fc6 0x260c05c44718172 0xa7e14f81708b53 0x1d820dbc4bf036d))) (q (q (w 0x12fe288853d06a2 0x1b7a2dcc4090dad 0x16e610385b906c2 0xfac2efc3db0be9) (w 0x1a9c09289470e3f 0x1d7e1e286d7082a 0x1b7c3af88450dcd 0x1d7e23586f10dda)) (q (w 0x1d7a3f1c2ad12a5 0x16e61b085b9040e 0x1b7a2b2c0b10ac9 0x1bec2b2875f840e) (w 0x1c622b2c5b906c2 0x282444f47fd841a 0x16e43fe8511041a 0x1bf23fec0b10aca)))) (q (q (q (w 0x15943fe820d040e 0x1a2408188848acb 0x23d435380ab07de 0x1bec376851109ee) (w 0x15961b085b90aca 0x91c12c84b3103d 0xd842b286e0848f 0x1f94251884e86c3)) (q (w 0x32a251c7610526 0x49435345658b82 0x1ff646b81388b73 0x10e2422c3d30b8d) (w 0x98c34f485786be 0x1e0a0adc15b05ee 0x82c37b426388da 0x94405c84b885ef))) (q (q (w 0x11d43de44b98c92 0x227e1058714910b 0x2c41bc815b0dad 0x1bdc1028731113e) (w 0x34308415b86c2 0x234236bc00f0012 0x27dc3f7489f8202 0x235e2d188d1905a)) (q (w 0x1d2a0adc9b302b5 0x56e0ad83611366 0x14fa0dcc1b91131 0x207c14784b1108a) (w 0x1444413849f093a 0x282c380436189fe 0x226623d86e6908b 0x11ac37848d98dee))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c0f780af11bf 0x2bc14c86de815f 0x1bba057c6dd02b6 0x2364057829988e6) (w 0x13ec38040af8dee 0x10ac21986d689f7 0x24a608c892a91b3 0x24220c3c18708b1)) (q (w 0x109c426445989d2 0xac61588738909b 0x120a39cc431117d 0xab4166417982f2) (w 0x120e1dd89b8859b 0x13ea06cc24301b1 0x7544db42438dea 0xe56054839483ab))) (q (q (w 0x1eea0c9c14d0325 0x80c05744fb8512 0x2cc16584068deb 0x97c377838f02b2) (w 0x20843fa87f30c4a 0x16342c587610946 0x259c20084030d4e 0x56c1bc89290eb6)) (q (w 0x2762059c0b10de6 0x2cc43d86ed021e 0xb7427b815b09d2 0x1bec44c86f10dbe) (w 0x2bc23586f5049a 0x56610186de8167 0x56437684091251 0x261c4ec440782b6)))) (q (q (q (w 0x56414c815b0586 0x2bc0598899080e 0x12406740af88fa 0x13840fe40b3822a) (w 0x18b4230440789ae 0xd844eb881e8947 0x1bda316c25709e2 0x2bc0ad87cd009e)) (q (w 0x2be08780c8809f 0x186a0adc57b0b15 0x15ee058881b0992 0x3c006884f0d61) (w 0x212425884b30012 0x116446c46f589ee 0x1acc4c289370fca 0x1d6e12b84f70a22))) (q (q (w 0xa523ddc46b0f59 0x26cc027481b8442 0x1e2c1f78696809f 0x2943ff80c89133) (w 0x1fa406440a58702 0xf7c1f885f48fd3 0x22fe14184be8fff 0x234a46cc07101f9)) (q (w 0x171a494c3db07d6 0x24be1ef892b87e2 0x27b20d2c1a502e5 0x16ca4a9c3df07e2) (w 0x20ca2d9c229046a 0x20ce09f86d3058e 0x244a0fec1db03f9 0x1b6c1d182730702))))) (q (q (q (q (w 0x7bc12687f312da 0xfd43c549138162 0x2c405789670d36 0x114422c4955809e) (w 0x254425f842b127e 0x196412f86b90f6e 0x20d43fa89a31322 0x734058858d0b16)) (q (w 0x12e625c87fc92c7 0xc4a3fec02f074d 0x1fcc36d8913005e 0x244a017c4090162) (w 0x1fcc05886db0ffa 0x1ff608a899e8627 0x15f2444c0b11111 0xfc434349138866))) (q (q (w 0xe044e0496987be 0x260e2b785b28703 0x22fa4c2c22f0fc1 0x8d42ec48bf89fe) (w 0x1fd43f789a303ee 0x3242c6858b106a 0x24ba4c3c0b1039a 0x8d40f349939326)) (q (w 0x25b4138826d0b6a 0x277c2c6858b106a 0xa0c0b845b5839a 0x16d20b8c4ff06c2) (w 0x8640f345b58816 0x7dc0cb85b504ee 0x162c41a87f51346 0x2c40e680c90b1a)))) (q (q (q (w 0x175c08881710e62 0x156c34f86670cda 0x13bc28e829707ea 0x19620b8c7cd0a5a) (w 0x9de0e689851122 0x10e430c857903cd 0x5cc24f84c106aa 0x1504149828d13ba)) (q (w 0x26141ef85c70962 0x9dc3608a0b039a 0x5a4287429387e2 0xe7c0bb863f043e) (w 0x264c12f81f5053a 0x177449d80e701ca 0x171441a87f50aee 0x14b428e81e70b7e))) (q (q (w 0x7343e389850f9a 0x100c23b87bd088a 0x9dc3608a0b0526 0x1d2c08983f10f8e) (w 0x5de3f086f702e2 0x27a210fc3470981 0xa4e27f827787be 0x21221cfc3f1108a)) (q (w 0x60c49784b1043e 0xd8427f828f093e 0x5dc398839f09de 0x1bda0bbc437073a) (w 0x17e20bbc17708de 0x7bc44483618222 0x3242e087ee873f 0x143e08585f88807)))))) (q (q (q (q (q (w 0x22241fa839f0d0a 0x2c41b0439f83de 0x16d64bf87fe8ab7 0xfd434745d78512) (w 0x15e43f7466d93c2 0x89c342c5070c9e 0x26164f0868c908b 0x114440f88891001)) (q (w 0x15e412886490966 0x114632287f30c9e 0x2e44f484ff1309 0x114441383df093e) (w 0xfd4277839d0a0e 0x1aaa228c4370816 0xe7422887710526 0x10d2149c52d086e))) (q (q (w 0x15041ef85290566 0x14a40c1821e8567 0x23e2294c84908a3 0x26160e680b10222) (w 0x15c1ae806b00fd 0x23dc2cf8585008a 0x53c170837f0b66 0x161c1d383a304e6)) (q (w 0x1fd43f9896d0db6 0x294064858b0b1e 0x19fc4c282350452 0x40408e81210d3e) (w 0x73420487cd0ed6 0x2592022c0b101d6 0xfd44b6869f0b16 0x2c402282a904be)))) (q (q (q (w 0x852022c409038a 0x20040f3405783c2 0x16342c588350fe6 0x1fe055899900d7) (w 0x322170c2050ded 0x6440bc406b80d6 0xd76170873082f3 0x161610289850e61)) (q (w 0x89c129869f0dee 0x413981528b3f 0x162c017896d0db6 0x44411a82290192) (w 0x116c20487cd0b0a 0x610287310162 0x153446d89e10d89 0x4444c389e282a7))) (q (q (w 0x1f5414b83f50d46 0x15340a986fb01d6 0x1f6c2a8874a82a7 0x16142ac88fa8b0b) (w 0x268c4de85d08b0b 0x12cc1594801816a 0xa4e1cf82928567 0x192405c88ff0565)) (q (w 0x24d2128c2510482 0x8141ef89530ab6 0xa244bf83f107ea 0x5c60b882930bae) (w 0xa4e05a88a90a0d 0x20120a9c17102a5 0xace13a80b510b2 0x1cc413a88010fc1))))) (q (q (q (q (w 0x1f6c36086f7040a 0x1f1c02280c6873f 0xfd434f86f70002 0x54c3ed839f0b3e) (w 0x19b4356400182e2 0xfd42ad868e808b 0x11407589eb11fa 0x42c2855907e2)) (q (w 0x6000858502ee 0x11605a81050bf1 0x31e1fa86a90d16 0x7bc444850f0d4d) (w 0x17e2063c0c70416 0x1aac34681051112 0x127c063847109fe 0xe74128882707be))) (q (q (w 0x41fa843709de 0x54e4da8718818f 0x31e2a68001018e 0x19142e987f31295) (w 0x159a0b8c5070c9e 0x1143474177858e 0x9da022c6ad07ea 0x1c6c27f8251851e)) (q (w 0x1bfc2c28257008a 0x421b839d018e 0x82c2eb40458ab2 0xfc44bf83df0d0e) (w 0x153400081530512 0xa344bf40c7808a 0xf7c36888c702a7 0x14441f889eb12d6)))) (q (q (q (w 0x11406386ff0b0a 0x122a022c0010ab2 0x2552063c7f50fe6 0x1b0421b80c70b16) (w 0x1d2c38a862d0e62 0x19fc0248782858f 0x11c62c582ae873f 0x438a82f7058d)) (q (w 0xbdc2c242c7808a 0x11438a82c705ef 0x54c0b942c78002 0x95c505896b125e) (w 0x4022871507e2 0x11438a82f7058e 0x10d445d40018002 0x1a9424f83df0172))) (q (q (w 0x2e2022c4f7053e 0x12fc27b829f13fa 0x13dc21b839d008a 0x76c22b40458002) (w 0x2ac205806a82a7 0x2400681130d62 0xf7c4a988c7001e 0x89c1f88213048e)) (q (w 0x5bc40d827683b7 0xe740ed820907ea 0x19020b7c4f7086e 0x97c14786f51002) (w 0x10d40078009001a 0xfd41ef895313d2 0xe740b786a5093e 0x5be1f884f7086e))))))) (q (q (q (q (q (q (w 0x76e24f81830981 0x91c163c47d0425 0x12fc11081db04b6 0x12c42be834709ee) (w 0x11410941db82de 0x5bc27b84bf051e 0x1140ed86a5093e 0x5be000847d0002)) (q (w 0x1a1c25884510af9 0x8841f8825b07be 0xa3c24f83f50d4a 0x1140b78277058e) (w 0x427b8437073a 0x5be4c28688808b 0x76e0b5816d0529 0xa244bf82110ffd))) (q (q (w 0x231c258857c848f 0x12c4489425b93d6 0xa3414881de84ef 0x8244c2893483bf) (w 0x254c12d822f0b6a 0xae427381df07ea 0x2400682bb09ee 0x9dc007851109de)) (q (w 0x9dc34383f107be 0x41f8824707be 0x23dc0174045808a 0x1b6c4b686d3032e) (w 0x16342c588350fea 0x8a405880a50192 0x1bbc0b78111046a 0x1bec43686f30d12)))) (q (q (q (w 0x7bc12681cd073a 0x1b74239875f07ea 0x1bea017c0450002 0xbe022802f10ea) (w 0xba022c5c905fd 0x128a017c00108fa 0x29630d81f7098e 0x5be16e80b10fd1)) (q (w 0x100420589370d4d 0x95c27b851102de 0x5be10683f510ee 0x1d6c063858b12cd) (w 0x2c436c847b02de 0x31e0ac88df041a 0x2962bd84cb0149 0x1bea0acc3f11191))) (q (q (w 0x31e000802f018e 0x31c2a8820d0db1 0xba063c02f0002 0x600080c7041e) (w 0x1302017c3e70dda 0x23fc50240c786a2 0x9420b7c2410c92 0x77e1f884ff0486)) (q (w 0x12c427f8529103d 0x91e33b88528487 0x5c2128c419115d 0x8143934171816a) (w 0x9de144897e84b7 0x1c9c41f85331345 0x52c0ab81550f5a 0x12d41428075035a))))) (q (q (q (q (w 0x55613b87b7038a 0x2c44d1889f0bf1 0x96c283864f0ba6 0x174c31281550c92) (w 0x278432786450d72 0x1a6c3d5870b0a0e 0xfc41ef893f07ea 0xbc1058001038a)) (q (w 0x23520aac0010f66 0x55e27781df0486 0x1c9c0efc0b10805 0xe743858157045e) (w 0x17e20abc741021e 0x207c39380b1021e 0x24fc0ab84b104ae 0xfc41fa83df0d36))) (q (q (w 0x5543a0854f0f6e 0x24fa0aac0010f66 0x5520abc3df07e2 0x267a017c02f08ee) (w 0x10541594155821a 0xbe1f3802e8487 0x22d2052c0b10149 0x19144e6889704be)) (q (w 0x23404c425b8162 0xace44889a2852b 0xb740ca8531074d 0x174430685cf0c56) (w 0xbc38589a30f76 0xaee13480010162 0x2c408789630191 0x1d0410886ec858f)))) (q (q (q (w 0x1eda17bc001005e 0x1c2c15d82c709ee 0x1bb41078001005e 0x41fa869b005e) (w 0x1c9c10486ec8577 0x1eac01782f70576 0x11cc000877b0002 0x6017847b005e)) (q (w 0x2017c4bb0981 0x13c374400187ce 0x10041d342bb8002 0x19143f980b104b6) (w 0xb1e16e850704b7 0x156439e84b90f1e 0x4027854d0f32 0xbdc102872285ef))) (q (q (w 0x13c2ac873d0576 0xa4c35a42f78002 0x212444384010512 0x19143128195094e) (w 0xb74000804f0a0e 0xbfe237878e8527 0x133c10287230526 0x1cf43cc82bb05ee)) (q (w 0x13c00085590a9a 0xa4c23e87948527 0x43bb878d0f16 0x110a149c2bb009e) (w 0x1ad217bc3650846 0x24a20b8c25f02e2 0x108425b43518eae 0xe040bb82fa882b)))))) (q (q (q (q (q (w 0x66c2568343067e 0x11140ca88b7016e 0x18942f682ff05ba 0x178c322864d0fe6) (w 0x157433486670a0e 0x43a9851d052e 0x130205bc52d009e 0x27740b98365093e)) (q (w 0x25ac2a0828d1252 0x132c1d24177884a 0x5dc35a80b50cb2 0x40278195094e) (w 0x5dc2008170816b 0x1e3c25788af0272 0x174c3f98625016a 0x1cf4283864f0c8a))) (q (q (w 0x40278511016e 0x14cc44b40b5886e 0x191405882dd139a 0x14d44198312816f) (w 0x174c2bc87e71346 0x193c3238645016e 0x1cf410587070a0e 0x405a87990a9e)) (q (w 0xdb446940b5809e 0x127c0dd84190982 0x654253881f1092 0x1e3c28386450c4a) (w 0x1c8c27f846f0eae 0x2de000804f016a 0x1e642a782050e79 0x405a8723016e)))) (q (q (q (w 0x1ddc3ca82bb009e 0xa4c02780010f1a 0x2de27b8350816b 0x1cf411788911321) (w 0x2dc3cc82111132 0x82439181cd0162 0x2de0278001086e 0x405b820f0e0d)) (q (w 0xa4c05a82bb009e 0x423b82ba8003 0x79a000c2bb08fe 0x4e43e140b58b66) (w 0x6543e140b78faa 0x66c31b4171890a 0x5c40ca88b70b6e 0x5de16e825a82e3))) (q (q (w 0xa3635f87010e59 0x22e2149c5b90dc1 0x1d9c4e342bb808e 0x7c4231431385ba) (w 0x3320f8c625112e 0x220a1a1c0ab0206 0x222c2b7435184f2 0x1fcc31283128703)) (q (w 0x10741de83aa8627 0x10742a987ae8847 0x2dc25787d10a82 0x1f5439687a10506) (w 0x15643a340b78f86 0x155446e87d0886b 0x1d1c21a87af083a 0x1cb43d08503016e))))) (q (q (q (q (w 0x11ac3e687c30faa 0x241c22e40b78f86 0x114610486f2886b 0x1d1c22bc2050de5) (w 0x11443e6855908c7 0x242f8448b8e5a 0x25c424a83eb001a 0xa2251c41d0a06)) (q (w 0x1894067845f008e 0x191405380a10b26 0x1dfc28385f90c9e 0x4240fd84a3077a) (w 0x1f4414685890eae 0x1bcc10487cd0aaa 0x1d94243848502ce 0x115c3a3841d0a06))) (q (q (w 0xeaa014c72d0faa 0x1eba0b3c383076e 0x2dc3d0848b0052 0x2de4d883b28053) (w 0x11443e6854f08c5 0x114626983aa851b 0x3b607680f10191 0xa6396828d0051)) (q (w 0x16a078c8470725 0xf4176428d865a 0x115e27e88f4865b 0xeaa20cc419092d) (w 0xf9c374446385ce 0xb0c4794485840a 0x122e1a684c0890f 0x1baa251c4670f39)))) (q (q (q (w 0x121402784ad840a 0x12de02786ea896b 0x118e20d83bd08c5 0x119a170c20705c1) (w 0x1b9c37784bf92ee 0x14a61708205090a 0x262c33789990ce1 0x141c32785930bf2)) (q (w 0x8140ff86dc8a63 0x169411a81428ab7 0x132c1bd85f30d26 0xe641c982c5057e) (w 0x141c32388631042 0x1a2437386e30672 0x7bc01483db0bea 0xfbc1f5844905c2))) (q (q (w 0x121402782050a52 0xddc43e45298ab6 0x17d41d98463013e 0x140c10283db07d6) (w 0x4042428529096a 0xef420d83fe890b 0xfbc4cc89ec87ff 0x107c04f85930d62)) (q (w 0x141c1d583b10c9e 0x3c00482e90572 0x12141f583ff001a 0x14a41de850307b6) (w 0x17d2170c2e1096a 0x13c469448587d6 0x13f442444b5921e 0xd1400682ec8a53)))))))) (q (q (q (q (q (q (q (w 0xdb61b686868abb 0x11422bdc41b1311 0x13f42114451899e 0x107c09289568847) (w 0x19044cb86b10afb 0x107c062459f85c2 0xf6c10585f48b4b 0x167e33b859f0ca6)) (q (w 0x13e41d585a50761 0x18ec18a859f0b8e 0xef41ed82e905c2 0xc1423a82d48b3f) (w 0x106c1f380338066 0xba42cf8931001a 0xca2cfc3bd07b6 0xae4498800d0836))) (q (q (w 0xf6c174859f0706 0x24019c3eb077a 0x14062459f801e 0x16d600089248b4b) (w 0x2960a782e30149 0x324067802711c1 0x6415842e3928a 0x33c1cc8393004e)) (q (w 0xae41d545b78192 0x153c31d45b9856e 0xe941e581708b93 0x1f9c3f986250582) (w 0x1142c6858b067a 0x111422d87eb019a 0x734159404585ba 0x1fcc40583a482e3)))) (q (q (q (w 0x2bc2c6858b106a 0xcf600087088567 0xbee19f82db05f5 0xed21e5c37d0725) (w 0x137c25885cf85da 0x175e27e853f0a82 0x1b4a2f1c34505d9 0x4fc41a87e71126)) (q (w 0x15d62ba89588be3 0x196a2f9c41d111d 0x3142f1862b824a 0x1502316c3af0756) (w 0xbb4316834d0506 0xeaa316c41d09fa 0x252231bc4f9077e 0x42c06446538776))) (q (q (w 0x18de20e86368cb3 0x199e425819d0189 0x1f62336c4170079 0xb7c15846718002) (w 0xb0c18082fd064a 0x117c31481a085bf 0xde42ba87ee8343 0x1f9c2d3838e88bf)) (q (w 0x10c189438f9042 0x841cd4313808e 0x15d609289468043 0x10c0a7815b0199) (w 0x56e1c18652829f 0x169e05d80bf0c75 0x1572314c15f0df5 0x157622183d907ca))))) (q (q (q (q (w 0x2332329c5db1059 0xf6400446a5817a 0x1b46381874e8d57 0x184a36dc4170929) (w 0x2237ac6190cfa 0x1a1a174c2e905ce 0xd1e1e98347065e 0x249a1e9c3d90d0d)) (q (w 0x229c5064703852a 0xdb61b2836c8e5b 0x18da3a9c47d0db9 0x119626f89a708ca) (w 0x146a1e9c3e507a5 0x10c427d4287850e 0x27c05488168a37 0x1d6e3a987148c6f))) (q (q (w 0x21323b2c5530e15 0xcfc21c476785ae 0xcc40c384808f77 0x140c13c81fc830f) (w 0x25044cd82ec83fb 0x11c02185688903 0x1c6429487168f87 0x1cb23f0c54d0aa6)) (q (w 0x1f82396c43d0882 0x1f861a3833d0692 0xcf43f0872d0e15 0x97c42086a88e5b) (w 0x1bfc27e87611096 0x15342ac8719121a 0x1c2c3458111067a 0x25a450683e30e0e)))) (q (q (q (w 0xcbc1a3872d0d0e 0x1cb61ec836c8d0f 0xdb41eb88af0ba9 0x1d943438717068e) (w 0x1d921a3c6870e2e 0xf5e343871706e2 0x25041ea866d0bc5 0x1c6421e836d09fa)) (q (w 0x1c5c2a985470e16 0xd1e1eb83470d0e 0x1d921b6c06d0fe1 0x1c1c34387170e5a) (w 0x1d6c1a387091366 0xd241a2836c868f 0xeec1c183aa8693 0xb449e436d89f2))) (q (q (w 0xdce1b9897a805b 0x256a1eac47f0db9 0x10b429443d78392 0xcf416c443d8962) (w 0xd1e1a3844285b3 0x246a16cc39d05b1 0x724135452989fa 0x17561f387d684d7)) (q (w 0xada1a3c41d068d 0xdb44ce86c9011a 0x1d4c4fa8714811b 0xc0402486748d0f) (w 0x1cb608b899e8ceb 0x3c23adc4fd0a35 0x184c41086190af2 0x1e2421e89288ec3)))))) (q (q (q (q (q (w 0x1e5c3cc878b0002 0x1d962aa854f0ab2 0x60e11081830349 0x69605080a70ad1) (w 0x1ea2110c4c70c45 0x151c3cc47e18a8e 0x1f863f087a68fe3 0x2152400c5470c75)) (q (w 0x12dc37448058712 0x1e5402787a4896f 0x206e1f285f4902f 0x4b42bd481f87b2) (w 0x17ce27e85f29067 0x168c2b1837d10c1 0x171a41fc043008e 0x24a2423c3d907ca))) (q (q (w 0xf9c0ab485587ce 0x21660c0828c82af 0x19b220cc5170831 0x10b41a4466d8712) (w 0xe3e161838e8693 0x8b20a7c0ad029d 0x18b4177422d855a 0x94628b8250855b)) (q (w 0x17d2177c5470f95 0x2f42e7462d87da 0x14a2e7c5030016 0x1cfa436c0070016) (w 0x21d63a5873d1366 0x86610d821903e9 0x13b424d88bd1155 0x13f420e803c8437)))) (q (q (q (w 0x13b62bc84d8807b 0x1be232dc32f0cb5 0xd2422148838002 0xde41c883a48693) (w 0xcb619684508723 0x1be21d2c2110e99 0x21c42e5474d88fa 0x222e10687529113)) (q (w 0xe638e84e10071 0x17e238ec3c506e5 0x26cc3ec488f8202 0x145c215853e9123) (w 0x1be431988908857 0xe9637c8891074a 0x1be41d2820f0ea5 0xdf43f1420f9122))) (q (q (w 0x18ce1cc839306f6 0xb0c31086030731 0x62c19b84a48c43 0x1fd43f988308317) (w 0xcb6269832c866f 0x249a269c0070189 0xb7a046c383011a 0x101c2a242df85f6)) (q (w 0xcf421e8a0c880f 0x156438b87190e16 0x1c5419ec5550a9e 0x59c38445458ea6) (w 0x101a367c2d70d9e 0x117423084a70296 0x2ac1d3440789fe 0x1bfc10286dc88bb))))) (q (q (q (q (w 0xb6438a44618a8a 0x143a16cc70b0ea6 0x212c354850f8152 0x1c6437e85530e2e) (w 0x11843a987150d0e 0x1f3c16c87090e16 0xb663a987150e16 0x1d4c38a833d0dfd)) (q (w 0x13041aa8674867b 0x1c3443284870926 0xe622a2c70505b2 0x203c367870710ca) (w 0x19d638782d90e1a 0xedc1a38637111d 0x1d4c38a82d9073a 0xe3438c84610dfa))) (q (q (w 0x1a2c4f086a8868f 0xcf41e983e904ee 0x1c243a9871505b2 0x19d21a3c719068e) (w 0x208427e84a708ee 0x1914312847f0c8e 0x1c2420e846f0a0e 0x1c643a987151366)) (q (w 0xd1c16c87070dba 0xf4c23b854487a7 0x19343f385ed08fe 0x1c3c0e285070c8e) (w 0x1b743a9871508de 0xcf619e83470e0e 0xd1e31980ad141d 0x193c32385931042)))) (q (q (q (w 0x1c4450683390a0e 0x1c1423086fd05b2 0x1d4c38a870707aa 0x1d4c38a833d0fae) (w 0x1d4c38a833d0baa 0x41c47542d985b2 0xd3c4e8433d8092 0x5be0b7852a869f)) (q (w 0xf4e1ed83eb0969 0x128a1eac855071a 0x191c35788210b52 0x1e241e385070886) (w 0x14141ea842107ce 0x10541e943d58ef2 0x1baa1e9c79f07ce 0xb8a1eac3d508fe))) (q (q (w 0x1a644878339021e 0x1e841ed83ef07d6 0x11d43ce83e70f12 0x193c32385931042) (w 0x60c29544158a0e 0x124c2a084c1099e 0x108425883650eae 0xfac3c4890f090e)) (q (w 0x191c3f383e707b6 0x1de4288879d0a0e 0x60c2604415882a 0x108425883650a82) (w 0x22ac1ed83eb121e 0x243a230c5110936 0x10541e9449b87d6 0xf4e1ea873f08c2))))))) (q (q (q (q (q (q (w 0xb6428382390139 0x1a6416186eb0416 0x243c1ec83dd0f12 0xdc41b2832f0ef2) (w 0xfa44d08698813b 0x243c21089c287ab 0x26a434c83ed07ba 0x141c327857907aa)) (q (w 0x81416c8725039a 0x1e9c04e85050416 0x155439f879d0dd6 0x1c9204ec3d30f4e) (w 0x11dc37543d3895a 0x54204ec09d07ab 0x73414486b704be 0xa0c392893305b2))) (q (q (w 0x1c9442282a882a3 0x82c10281c505b2 0x1cfc3d381510dd6 0x2743cd85590aa6) (w 0x5461ed890e813b 0x105617088450e49 0x4fc40180ad11c1 0x191c43185d31042)) (q (w 0xce43d085070c9e 0x128c23b879c8947 0x1e241ed83eb096a 0xaa412f82e10e4a) (w 0xf9c3758415038a 0xb6410586ea882b 0x1cfc3cd87a7082a 0x1ea42a7854d0a8e)))) (q (q (q (w 0x2a4447409d813a 0x128e09286b7082b 0x12b61708725013a 0xa24293821f063d) (w 0x12e4257883b115e 0x10e210fc5110272 0x1854171833f0682 0x19342c988210c4a)) (q (w 0x141c32786470c8a 0x27408087a1088a 0x15343d4821f0f3e 0x87e25687890f36) (w 0x87e10f83d50f39 0x9dc35b84150139 0x87c1f883df121e 0x12b43cd854d0f52))) (q (q (w 0x82c16c421f87a6 0x154c251879a8417 0xf4c10f87a7013a 0x15541f587a6863f) (w 0xc7c39f85590f36 0x5464bc8150867f 0x734117881503cd 0x274c0e3812e8683)) (q (w 0x1d5c26783ef11aa 0x5440c183db121e 0x1ea42aa87a7067e 0x1cfc2ac879b0a9e) (w 0x13fc10b809d063e 0xcfc1ed890f0eae 0x15643cd854f0f52 0xc7c39f85550f4e))))) (q (q (q (q (w 0xf6c24d41518a0a 0xc7c28287928307 0x15641f3879a867f 0xc7c39f85550f4e) (w 0x124c16188e687a7 0x12c423f84c10ef2 0x1e241ed8441121e 0x1e7419f824507a6)) (q (w 0x1e6c0a8809d08c2 0x1ea42aa87a70ab2 0xb6418f873f0a9e 0x1c9421d89a482a3) (w 0x27416c825702a2 0x153c3d485590f36 0xc7c39f85550f4e 0x13fc3ab818282a3))) (q (q (w 0x15643cd85550f4e 0xc7c39f854f0f52 0x1cfc2ed84d88307 0x9160a881cd063e) (w 0x1a6408f83950d6d 0x1cfc2ac879b048a 0x1c940a8809d063e 0x6f4154409d8306)) (q (w 0x10fc404411f8492 0x1e5a0a8c42501f2 0x17620c1c7a7041e 0x7dc1d1848901da) (w 0x2c44d182370822 0x174c1bc81cd0fde 0x1fcc30285790b26 0xe620dec8070bf6)))) (q (q (q (w 0x10c436542458652 0x11ec10886e6863f 0xcfe265887c8653 0x12a40a681930b59) (w 0x8f20c9c2730332 0x7dc0fa8219032e 0x13f42138494832f 0x2e442e82248433)) (q (w 0x7444df422582e6 0xfc01a83048747 0xfe19984a4806b 0xf4e20d816707f9) (w 0x12ec330830d062e 0xb9c20d835287ab 0xff619984c086a7 0xecc36d84bb0012))) (q (q (w 0x140c0fd827f0542 0xa861b883bd08da 0xf640fc84f509cd 0xd4c00483890db6) (w 0x614247812d00ee 0xb8401f833302da 0xef43158503000a 0x111c15084bd03fe)) (q (w 0xfe1b8846d08ea 0xf5425d812b114d 0x140c170803f0982 0xfe1b883bd08da) (w 0xf7445383ed0011 0x27c47540778256 0x8c0208303075a 0xf9419a81490136)))))) (q (q (q (q (q (w 0x8e1de8475059e 0x8c00489b10db5 0x1dc10285030876 0xaa40b58101077a) (w 0xfc1de807704ba 0x8e15081ff05c2 0xc3418b82e707a5 0x10418e8506807f)) (q (w 0x27c1d4800906d6 0x68c22181fd082e 0x1401182a711fe 0x1dc01f846d040a) (w 0xb842818371077a 0x4044d888b28047 0x107444d895709be 0x1ba2011c3bd0046))) (q (q (w 0x81404e803f9366 0x1fc204dc02300ef 0x26a0a4c09d1366 0x25e4004409b87ca) (w 0x1b0a0b5c2830832 0x2ac37d81f98a8e 0x49409687e10a62 0x141b882f10886)) (q (w 0x81417083e902d6 0x19ba0fec3c108da 0x2ac1a180cd1316 0x3340fc86c4819b) (w 0x104283864f0b26 0xc142ba82e1013a 0xb4435581fd006e 0x5ac1b883c107d2)))) (q (q (q (w 0x60c0b58148806f 0x8c04d803705c2 0x5240c140238652 0x26cc469403785c2) (w 0xa0c20c8979121e 0x164c4ef4037806e 0x141c1b9864f0d62 0xadc23f830500a2)) (q (w 0x3400789ed056a 0xdc4141841912f2 0x1be42a386fa8137 0xfa404d82e108fe) (w 0x8c04e80370782 0x18d420e8800806f 0xba204dc3bd0b72 0xef405e88430db6))) (q (q (w 0xecc00640cd8a06 0x140c1de80c30cda 0xb84066809a8293 0x8c01b81490a06) (w 0x17f41988034806f 0x244427280c306e2 0x12840174035877a 0x9e44f8827f11fe)) (q (w 0x30c4148035005f 0xba01ac30d06e2 0x6a41fe402f861a 0xbc2fe88430346) (w 0xdc41c583bd1166 0xd418781dd017a 0xbba017c20508b6 0x1f24187838b1166))))) (q (q (q (q (w 0xef4170846d006a 0x30c05e830e806b 0x1e3a017c02f006a 0x1da01ac79f1366) (w 0x8c01b802f07ca 0xbe2a387868047 0x25e436b40378506 0xdc01780778832)) (q (w 0x8c1f282e10f0a 0xa0c1f68076806f 0x8c1708785005e 0x141c4718692805f) (w 0xb843c2823900ef 0xbc34a855b0eee 0x87a011c023006e 0x43cd402f8002))) (q (q (w 0x26e10886de806f 0xca205ec5570379 0x62425240c385e6 0x76404981ec8293) (w 0x7dc36a81e682d7 0x2c42e885c51346 0x88c4a841a3839a 0x6a62748427100a)) (q (w 0x6f637382c30dd1 0x1be20ecc0090571 0x10cc29d41dd93aa 0x7f620e808c83f3) (w 0x7b20eec1dd0dc1 0x14ec03684e10042 0x7fe2ab86f88043 0x1b4a0ecc00d03b1)))) (q (q (q (w 0x87e02380cf0b82 0x196a110c2211071 0x117c375425d824a 0x6f44af42798dd2) (w 0x15944d0427f8dd2 0xa9e08184028543 0x13dc29f84650a81 0xcb2167c41d077e)) (q (w 0xb46268845113ce 0x1a9c1488425080d 0x132404f80ab0c4a 0x201c43c88a50bf6) (w 0xb74027874d06f2 0x1a9a177c46b0de2 0x11ac04f80ab0072 0xbbc3448039914a))) (q (q (w 0x1bc2177c46b0de2 0x18b201cc46b0072 0xbc61df857b07ba 0xc0e33988730675) (w 0x6f434489610dd9 0x120c27d82cf0dd2 0x11ac21882770512 0x11cc377847b09f2)) (q (w 0x19cc439891c863b 0x97c3fb82d8865b 0x93c19683d7041a 0xca44b0810b0d12) (w 0x41c1ba8672865b 0x97c15187f70886 0xefc10682cf05b2 0x11ec161832d0dda)))))))))) (q (q (q (w 0x1a9c23986ef0652 0xcb627c891b063a 0x1b24046899d09a5 0xcb437484eb0776) (w 0xc7423d847303de 0x49c42b8672811b 0x8e430c82a90d12 0x97c2018593044e)) (q (w 0xfc43fb86f90192 0x1bb42fa82d90216 0x109c216820d0d4e 0x6dc194831d083a) (w 0x17d2093c40109ee 0x15c4185833907e6 0x145c26683a306fe 0x97c34489bb0a16))) (q (q (w 0xb640e689a31342 0x29437986e3041a 0xb0415d846b0de2 0x174c2bc87e70bd6) (w 0x129c30786090c16 0xb7437c894d074e 0xca409386eb0002 0x1bc423986ef088a)) (w 0x2963af840108d6 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2072663),(1,1805979735667294212),(4,119860593524869),(6,119860593524871),(7,119860593524883),(8,702641815212294172),(14,7674638256168252850309),(16,347128892969724888748794257529934626332820),(17,1013416031312355400),(20,7181353014),(22,108210298300759652438523911),(23,139102583791737),(25,628950012817067022547109953668),(26,1035945576267456614),(27,139103255052384),(28,5172631011079569695828372515102793),(30,9408852906269715611783),(31,116559507824727),(34,20937876489859058136833828505998508040),(37,21763099804354644795244548),(39,16979255381),(43,136351657033781),(44,869291495843684413),(47,76471494859125663271723153),(48,7563957791726800871560),(52,4422080338314117699579800034803847),(53,3468379732013882802198),(54,140203706269907),(59,66526158225461),(63,3468379732013882794013),(70,631424683859137699625751207958),(71,968373436358566035),(72,212945636025492529259076435972),(77,136902151159862),(78,14362288214),(82,77078208483401145089589270),(87,153935990202390),(89,153936527368209),(90,122112871452837652644347933),(91,8302003220902126231584),(92,140200686117036),(94,4612122915425703354421),(97,16711753921),(99,1062972121566273712),(102,8302003219252859297939),(107,170428463505427),(108,9408654724793481027741),(118,153938003746847),(120,1531393203801391157),(123,169328817692725),(143,7121298995898500776081),(154,30225580658762184805892100),(155,6247244621162532862840330510188548),(156,140204712976574),(160,1315079681447600132),(161,1315106069726666756),(164,1135037413527748797),(167,3800358072196891148295),(168,631417430045943075170761785494),(169,77078356151936474907369655),(170,1261048029784490001),(171,139102516789344),(172,9372085520011240259710),(173,1121514519011033236),(176,936841641964216462),(179,9076811516241478590662),(180,1806001728584532012),(181,9002970478057132163219),(183,76473782561670215486791873),(184,391847256468676661),(185,12483674284),(187,13909993506112669294647),(188,886402548850594464692928200753),(191,1603336999258267693),(193,138552828133500),(194,1067459227310989472),(195,41211017361652903183780462132112761000),(197,138554371768461),(199,12483657775),(200,1612345298225864751),(201,1052357243690982082456530075695),(202,13208364209366677250121),(203,51510100117918976274520047852777078806),(204,1396146124410445839),(206,1148557008100139191),(208,272377942098479825194458595342),(209,8681183309035657821827841908973598),(210,1787965338030366724),(211,1148548761762848927),(212,631425893781221123969055908027),(220,7674633752569565028488),(222,954873083440439365),(231,1261055728781877256),(233,1148557007630352543),(234,77078356052838589461323934),(236,981900731069595794),(237,864796144030818462),(238,1135012670489198653),(239,391846156621488160),(242,18135842874291025558609932),(245,1387164214929825837),(248,124825649622825273462874167),(249,153933574184968),(252,9408965512754617770143),(254,42374193289819158959735749826343141508),(255,138549740183617),(261,12953395252),(263,138546787311701),(268,1148538315999994006),(269,1139536612960993444),(270,1279054733189054493),(271,3726571094802541314053),(272,3726625146244608442404),(274,77076142290419659933319322),(278,762601289891228060355339108358),(285,307041168638452088749129302044),(286,307041168638452088749129244700),(287,106115557081245),(289,4685864846376405737503),(290,13430760969463954841644),(291,544969643463712806),(294,1491011),(296,140203236532443),(299,140204712566957),(301,13909993506112669270071),(302,8302007728900069138591),(305,136354944974920),(309,1071986468787331217),(315,140201625657503),(316,64685353525513138028863541),(317,106115691282591),(319,7822320299544078974998),(323,1148555360443310255),(326,9887945740058032709636),(327,140200551833772),(329,1013402285940146206),(330,810733704968315012),(332,16711483492),(335,1148557009710751933),(336,4611924736697375571976),(339,2213857015963790319638),(341,4990042282019735149658621567631494),(342,42373807876991340754220011892117749894),(343,153937466892319),(344,32039670540121858879045636),(345,31133049917344037193621526),(346,108311694327940),(347,109411205955716),(348,116008275722372),(355,9408384469777471053879),(358,30225949719762040749342724),(359,9408960997608574746814),(360,631423778013390785985061249224),(361,1144039664711049316),(362,1026937276964839556),(364,1474612),(367,38094378702795274047779567731378992022468639653892),(368,139103321989303),(369,102769025321361848742297632),(370,12027664488512367419398),(372,981902929958609095),(373,74357129229057803783684231),(374,1035941177416278150),(375,5172631011079569695789889473814581),(376,75263934274210125023781009),(379,1013428677307007135),(381,108210962383546307593183300),(383,116559574777940),(385,12101820796262211461190),(391,112709740839044),(393,1022569605905532875519182684169),(394,113809252466820),(396,107605171299158485925003268),(397,120406322233476),(399,9408965514402341593247),(402,1878056575655616589),(404,16711688264),(411,15237402456538739040278),(414,544975689166798865),(415,46732666994710),(416,19647332212729983858376733),(417,1261055726500159496),(419,102769025321353052179472439),(420,77077323035183658147897504),(421,9076770979996205965462),(423,126457260597391),(424,9224241334949502181530),(430,136352394838070),(432,66526963277846),(438,1121518367436087494),(448,122414069741461540117299206),(455,1878056575655551012),(456,3800421139085892550678),(458,35737819324447),(459,114852565035852489783017532),(463,1117002668415320073),(464,1139523968308584512),(466,1134975281657454645),(470,999917878962077846),(473,1013428127551529110),(485,22817710099),(488,1270082716897075218),(491,869299194304897169),(496,1117009819401953400),(508,1008928926306238620),(509,138553499222172),(511,1013428127551529120),(513,270246217769025558),(514,119688342092277903713206338),(521,238056951439413),(524,1148541614736023735),(529,9408852905719624179910),(533,1148553159608090783),(538,544996034964373574),(542,140204712845519),(547,15436906723),(549,12544240888116390019109),(552,1103503968993730758),(553,1603338098971279396),(555,9408965501208202059935),(556,1148557009912176828),(558,1540282755446259743),(559,3210116313280722427957),(561,9076811512392852299977),(563,186923755413577),(568,226505234325535),(576,5172623584951930333818784113606856),(577,75264118773201901591314632),(578,1139534415414280360),(579,13134568225872584286281),(581,1062963875161890992),(582,1612345298024652847),(584,15237474523479968129046),(587,1148555358832697527),(588,140203236507838),(594,1135037413527748780),(602,9335034403677772824780),(603,139102583947432),(607,66527232172105),(609,1711436585125961788),(617,819742003734560901),(618,139104060145843),(620,1387144422915194909),(630,1950094376336506909),(637,9408947485158948462749),(647,66526963490847),(653,9408947481310657765533),(660,1148539965200146604),(672,140203706269886),(673,9298185943824139460677),(686,569520428339955512702639071392),(689,1751936540138848260),(691,1769950938648330244),(692,1787965337157812228),(693,22817710131),(694,1751958533056086060),(695,1823994134176776196),(697,1878060425020088388),(699,3514653),(700,3547445),(702,1013428127148810399),(705,207261633085471),(706,139654621298785),(707,3481873),(708,1148557008100319422),(712,3514649),(713,3547417),(717,3416349),(719,5152358504997523792227912499404993),(720,3547421),(722,819742003734659205),(723,9371914350785645805694),(725,12545173125541331902493),(727,1783483730447679532),(728,37480722203628425615786028),(729,14905446626656480772125),(730,1116962534630105175),(731,102769025321353052179496992),(732,74357129233564148096352388),(737,3449141),(739,1117012568181407864),(740,9371603588666186735681),(742,3449143),(743,569519521387309359252769267859),(745,3547447),(747,631418941461494533986939224198),(751,1139534414608957608),(752,3547457),(753,1035942826683719814),(754,37480722203628425615786021),(757,3481929),(758,3514697),(759,3219821),(760,1878060425019826181),(761,1148541614467752086),(762,119860593524904),(763,1026900988382969956),(764,8120434710),(767,3449173),(769,3514709),(771,3800484190580992712726),(774,3514711),(776,900800198816596040),(778,3514721),(779,954843394345042004),(781,26297162157928486757777430),(782,3121509),(783,3481957),(784,196269604249673),(785,3726683693039764258852),(786,3383655),(788,17047003262),(789,8302007728900270465183),(791,628931877564538085322099245072),(792,864771401797632064),(793,12544263398417475641350),(794,1134987379439861884),(797,1143994578694602878),(798,963850593599782998),(799,1860053722890649650),(800,819735405523927094),(801,1035908187637710950),(804,139101174472878),(808,1008886589873487968),(809,66524144902180),(810,657604719426961424),(811,3416445),(812,153938137702422),(813,8302007728900068868255),(815,3383679),(819,631425892784957314253785809030),(824,136347764326487),(827,2547833),(830,15976758415610691887133),(834,66524480462901),(840,110629920931005530200719430),(841,66524480446514),(850,9371914363979785339006),(856,711649014467035166),(867,1013431976445870225),(870,77078356169943726322843768),(872,1144052856703139961),(873,1387164214124494853),(875,981897982156275784),(876,16711680064),(882,631425893670432554441829171358),(890,1589817402068475933),(896,1148557008100057247),(897,40546078795684046724134862921820987524),(905,15385039467770274086965),(910,9408960997607634886801),(911,139103322095784),(918,1261061226876813329),(919,1148544913673478303),(924,1148557007630278815),(932,138551351042169),(934,16913473660),(936,1144050653183541345),(938,18858287172),(940,46733807845384),(941,1148536115432775837),(942,1878047778421571637),(943,136902151045174),(944,194069507047477),(945,1787965339640979460),(946,116556353404993),(947,1148538315932352583),(948,186922681278469),(950,1116972980930379896),(952,869299739899117598),(954,153933775626259),(960,869283249305419806),(977,138549740429433),(984,138549740380257),(989,886471457400929049475419856928),(993,1787969188669833225),(994,9334921800490532733085),(1001,1135017065783959624),(1007,12618036868861838114889),(1010,139100905971886),(1011,3416421),(1012,423386198426517526),(1013,3468379737510031573000),(1014,1540284404713701407),(1015,169328817659957),(1017,3383639),(1018,3383607),(1019,279253417023766550),(1020,77078356169944825700270200),(1021,153937466810400),(1022,1261048032200409105),(1023,139102516789416),(1024,9371603588666186768505),(1025,1396149973036736534),(1026,76473634987712128990503090),(1027,22817726549),(1029,1387154319325175837),(1030,9297884160865784561694),(1031,1612349146651205702),(1032,9150310206077084893214),(1033,2531613),(1035,1139547059529613432),(1036,623997346740324037168890609694),(1037,1013429777221664936),(1038,2548021),(1039,123709354000552),(1040,3416405),(1041,2793757),(1042,25692699239116720486719500),(1043,1148557009576886460),(1045,12986944727088527310875),(1046,169328482099236),(1047,968384434159108228),(1049,8302007728900203356305),(1050,3416373),(1051,2793781),(1054,3726683702387559399460),(1055,102769504914180970155360265),(1056,382840056878202911),(1059,1117016416941883512),(1060,1148557009711120606),(1061,1148557007630377119),(1062,1148538315932745878),(1063,9408947485157673500831),(1064,9371927887426607882361),(1065,1396149973036736550),(1068,1207024624592855044),(1069,77078282274886538522902686),(1071,8120434696),(1072,1531279404348096585),(1073,207263646523428),(1075,1387144423049437213),(1076,12545173125541533229092),(1077,571987392802848799),(1078,109962438271113),(1079,572010482681421855),(1080,27985092676),(1081,92368641007625),(1082,1117010369560707136),(1083,105563586043937),(1085,391859901523484704),(1086,46734747369494),(1087,62871780364728738858016904),(1088,139654889152609),(1089,11275305047),(1090,136352931709028),(1091,1148557009711120574),(1092,20871553092),(1093,16711688244),(1094,75566940623001156706558099),(1098,12618144960200697258015),(1101,9408965501208202059959),(1102,23019036754),(1104,1139534414205222940),(1105,77078356079876674463203382),(1106,463918596079820822),(1107,1013428677844263072),(1109,139105000005820),(1110,1135023662853726292),(1111,140204511650014),(1112,9408852906269715513494),(1113,9408852906269715611798),(1119,1148557007093506231),(1120,9408812373322977894601),(1121,1144037459044016224),(1122,9150589481488032718968),(1123,981897982156210240),(1124,1144034165945630846),(1125,1139547060267057180),(1127,1396149973036711967),(1128,11364509455475548790788),(1129,981901280825409620),(1130,1148557009576493229),(1131,14316060564863114977284),(1132,67103020796430335752716433),(1133,1144053407868239900),(1136,102762605831897403118108676),(1138,9408852905719624155286),(1140,2302073),(1142,1148557007630295199),(1143,64986846921532349673291806),(1144,9298163434072474353694),(1145,1603340847884836932),(1147,421967749342159459622661963987299036446724),(1148,270245118056071190),(1151,12953534641),(1152,138551350992993),(1153,66524144730143),(1154,9408852893623519674527),(1156,1148557009576632508),(1157,7674633752569565028492),(1162,9076798001594171441302),(1163,186923084324932),(1164,1139547058992291960),(1165,1148553159809441964),(1167,74961222776081747202539528),(1168,869299194304913553),(1169,12986944728737727963168),(1173,9335169513865684303992),(1174,1148553159809269919),(1175,1139547059462455416),(1177,1148557006153965749),(1179,9408965512753543741599),(1180,1396161518579933215),(1181,11437445232199360462895),(1183,1008926177124515936),(1185,1135026966690889852),(1186,186923755413509),(1191,10810269458237556883522),(1192,1148557009912316094),(1196,1540278906820018231),(1198,436895897662758920),(1199,46733807845398),(1200,436895897662758934),(1205,140202632143007),(1207,11437553318590417354774),(1209,2809977),(1210,68009715161149554038136982),(1212,140202833731774),(1213,9408852906269245431953),(1214,1071986467646464175),(1215,140201625632927),(1216,9335178535360133603501),(1217,2150098844510337046311130433110020),(1222,1396149973036736543),(1223,1139547060267761784),(1226,1612420065151172678),(1227,1396185707164639263),(1228,153933708501014),(1232,1387177408264028189),(1233,1396163717401862197),(1234,140202632208556),(1236,1387177408398270493),(1237,1148541614467653792),(1238,9150598489787470512285),(1239,140204712960188),(1240,10134429728),(1241,8120885333),(1245,1148555360645005502),(1252,28790415445),(1261,9408979019704268750876),(1263,153937466613789),(1264,66526292205597),(1266,139650929770550),(1271,123157584019520),(1273,12101446958458664452101),(1276,1117016416471720056),(1290,9408956494009484279928),(1291,1116971880478679073),(1294,1135043453593067585),(1295,1144050653183541313)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720959,get4 s2720959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9fa093c24b05b1 0x1bbc36f80a9014a 0xbcc0858473040e 0x1a9c20e86ed0652) (w 0x15b446b41b78862 0x5340de82c50b8a 0x8dc30d83911392 0x9e41bc83a50456)) (q (w 0xbcc37986e9096e 0x1bac16e80b1039a 0x1a9c20084fa8497 0x216a13cc7ed074e) (w 0x6b44dd806f00e6 0x93c11f891b0966 0x7dc12f814b07ae 0x2c427b81cd1346))) (q (q (w 0x1cb4339888b0392 0x9e430785d30b26 0x11ac37882dd09ee 0x1bb437580b10652) (w 0x25440d186f880e7 0x1644200840b04be 0xb643fd87e90fee 0x1cc3448111041a)) (q (w 0x14b414b86f30dda 0xca423586f105ba 0x1b1a039c6eb0162 0xa8420188730202) (w 0x2941f386f90472 0x1bc40e6824b0786 0x1bac058832908d6 0x92a052c88b00e6)))) (q (q (q (w 0x1a2410682d907d2 0x11ac3788073014a 0xeba039c75f0652 0x1a9c18f84df0a12) (w 0x1b7c046809f0152 0x13dc03981b7040e 0x64c28685ae80e7 0x1d8c2e986250c7e)) (q (w 0x4fc30285fb0c02 0x6f441e8861027a 0xbcc37986e3088a 0x2182046c6e9039a) (w 0x208431285eb05be 0x11142c6858b0b1e 0xb6c1ad82b0814b 0x119a0a5c2fd0602))) (q (q (w 0x52c2f481a39042 0x294065808d015a 0x734311813f0de6 0x1ba417981bd088a) (w 0xe040c985b2811b 0xb6405181cd0fde 0x1894103820d0136 0x18042e985930af2)) (q (w 0x258402186050bf6 0x1ba40de895d08ce 0x1bec17986f30dc6 0xca423586f100e6) (w 0x248418140a58222 0x79c1b6822705ae 0x31441a85eb085e 0x1412f858d0b1e))))) (q (q (q (q (w 0x1c0c3fb80c9000e 0x7343ff834b013e 0x83444581110dbe 0xe0c1dd8689040e) (w 0x437584f907ea 0x1be427486ed05e6 0x9ea065c3290892 0x4ec0e4892100be)) (q (w 0x21bc11088730d4e 0x26c16c81cd011a 0x1cc37d8207041a 0xbcc0de846b0de2) (w 0x1a2412983290dd2 0x1be437680cb014a 0x1bec37685490532 0x229c2fa408d80e6))) (q (q (w 0x265c353829304ba 0x1bbc16188710b96 0x12dc1df847307b6 0x1bec19483e70dd2) (w 0x1b7c14b808d00e6 0x26e10682d9040e 0xd541ba88730601 0x17a44cb86a70c56)) (q (w 0x1bbc16188710b96 0xe3412583bf08e6 0x1bec194846b0de2 0x81c36f808d00e6) (w 0x17d2052c20d05b2 0xa4c1ec83e505ee 0x206a065c2970d4e 0x1bac09583dd114e)))) (q (q (q (w 0x18344d088950d12 0x265c2e585d1106a 0x29437483c30196 0xb640e6809b0df2) (w 0x1bc4103820d0dbe 0x1cc37d832908d6 0xe0c2314073811a 0x4fc311408d89f2)) (q (w 0x26cc375409b8596 0x1ec2052c0730dee 0x29403986f71096 0x1a9c0828582814b) (w 0x1cc37b8507014a 0x1be421e87fe814b 0x52e03986f70aa6 0x6b637585531105))) (q (q (w 0x1ba403986f70296 0x1cc0d686f6836f 0x1bec05281b6835b 0xf8c21e85f4814b) (w 0x1ec41fa84b707ee 0x29403986f70d12 0x437540a58df6 0x22fc2fa41b79096)) (q (w 0x154c37c83f707c6 0x6f636f80730dee 0x18542db8923101d 0x19342c988210c4a) (w 0x141c32786470c8a 0x1a9c3778321020a 0x22ac20083f9094e 0x67444381b70de2)))))) (q (q (q (q (q (w 0x1ba409c829f0a22 0x1bcc2a9814b0df2 0x13fc21b80730dee 0x6f434486df0506) (w 0x67621988d88297 0x6de26884df0735 0x1bec052814b0359 0x110c210881e814b)) (q (w 0x6b6055833c8297 0x6b43538277103d 0x1bb41db86eb0df6 0x29433980730dee) (w 0x3a41a18688837b 0xa240c480df0d4e 0x207a06fc0b904fa 0x7c06f80e992f2))) (q (q (w 0x104436803100a6 0x11a40c58089010a 0x412884af04d6 0x6f40e4812d06ea) (w 0x141c32785930dce 0x1bb41db86eb0df6 0x7e03986f7014a 0x96c36f828301d1)) (q (w 0x141c00f86f105ba 0x1cc37b83b70dd6 0x1b9c37d80a50dda 0xdd4096814a803f) (w 0xc637d80a50dda 0x14e0a58365103d 0x19cc06581ad0dd5 0x294376801f0062)))) (q (q (q (w 0x21603986f70dce 0x2142f9809f0679 0x7c06580310ce6 0x29437680730dee) (w 0x217a00fc6e70df6 0x1bdc3738049020e 0x61c2fa403180e6 0xaa40c284d109ba)) (q (w 0xa0c44d89790932 0x107429481bf0832 0x7c37489b30dd6 0x1bb409680730dee) (w 0x852042c6fb014a 0x15ac46740cb823e 0x174c41080cb04be 0x1b7c283864f0c8e))) (q (q (w 0xc4339812d010a 0x26cc375841d0a52 0x1bec03986f70dd2 0xc605286ed003e) (w 0x3042e780dd02a1 0x10ac26f8249042a 0x9dc48284fb0932 0xc4353828908ae)) (q (w 0x14a40df816d09fa 0x1ba44d986eb083a 0x1bb403986f7003e 0x52a00fc6fb014a) (w 0x26ac37540318782 0xdc401886e91366 0x8c48186de8063 0xa5c149810105e6))))) (q (q (q (q (w 0x1bdc37d801f0062 0x7e05286ed00e6 0x7c37585471105 0x1e8a011c0730dee) (w 0x1cc37b801f0e3e 0x1cc2fc86f68063 0x229c1d9809f0202 0x8e01183bd0062)) (q (w 0xc64c6881d1351 0x1324263844b03d1 0x191c410864f0af2 0x2961b78088810b) (w 0xf141e0803f0ded 0x7841778212807f 0x2c41c840c180e6 0x30416c82030dbe))) (q (q (w 0x306161846b0de2 0x1d62065c12905e1 0x1b843398873022a 0x37e37382c300e6) (w 0x1a24353810f1081 0x37c065837512f6 0xb6410186df08f6 0x152c37d85570dda)) (q (w 0x11cc37780730dc2 0x1bb423d82cf04be 0x1b842a586fb0aae 0x129c40740cb80e6) (w 0x22c445982d700da 0x1d74109862703f6 0xb3c06581e10462 0xb0c06086eb083a)))) (q (q (q (w 0x1bc437484730dde 0x1bb423d86e708d6 0x1b842a586fb0aae 0x3d426940c180e6) (w 0xf40fe82cf03f6 0x11cc23d80530be6 0x1cc370854b0df6 0x1ba41c184eb077e)) (q (w 0x32c1f386f88197 0xd2c24240cb8dd2 0x37e27c83bf07b6 0x69407385810519) (w 0x48c29586a7044e 0x19cc023849302fa 0x2cc06480cf090e 0x18042c985a10c3e))) (q (q (w 0x1a2441e88610c0a 0x13a403986e10dc6 0xb0c23586f1088a 0x4041bb84df0dce) (w 0x47e453848481d3 0xefc1ed83ef01d2 0x257a074c4730dde 0x37c04f811f0202)) (q (w 0x11cc37782c301d2 0x32c37383db077e 0x30437c40df88f6 0x32c1c680df0183) (w 0x406040cb877e 0xcdc23840c18dd6 0x48c35380df84ce 0x1b8c058804510e6))))))) (q (q (q (q (q (q (w 0x40416e80730dc2 0x3a623586f10df2 0x52e148897f103d 0x114344812910e5) (w 0x52c35380ab0566 0x3a436f820305b2 0x14c23981010dde 0x1b8c23d86e70182)) (q (w 0x152c37d846b0de2 0x1b8437580010df2 0x22744ac405380e6 0xde423586f105ba) (w 0x222060c6eb0dd2 0x1540e083750246 0x25ac42786730082 0x2cc06780e7084a))) (q (q (w 0x2ac2c985a10d4e 0x43c40388a50c0a 0x1b7c01c868903ba 0xf0c37386e90182) (w 0x1bec27b8053007e 0x1bac00086f90a96 0x1cc370846b0de2 0x10f424240398196)) (q (w 0x1be401fc6fb07b6 0xe437b85550a9e 0x2a4474815480a7 0x4b414986890ce6) (w 0x1b7c08f86e70256 0x1be417083db0046 0x14c370801f0a8e 0xd1a011c0390dee)))) (q (q (q (w 0x164c41083390de6 0x1b9c283864f0c8e 0xfac2ef82e10dbe 0x1ba41de854f0dc2) (w 0xe437b8023076e 0x7c3704023807e 0xfe2aa8547003f 0x1be400080230dd5)) (q (w 0x8e01c86f7007e 0x1bb42ac854d003d 0x25f429e401f8046 0x8740bc40398966) (w 0x187c14e84d9090e 0x17842bc85a10c4a 0x119c30285fb0c02 0x1bc412f84730dde))) (q (q (w 0x11ec373851d08d6 0xb6408982270642 0x144419780390fca 0x116400086eb09f2) (w 0xfdc34483f10dd2 0x1b842a886fb093a 0x1bdc01186ed00e6 0x34c2d8403f803e)) (q (w 0x187c0f580e5090e 0x181430085790b42 0x11cc377811308ce 0x1004353843906ae) (w 0x1bd401f895103a6 0x44c01c87e505b2 0x89c1fb832f0d12 0xfc424e84590dd2))))) (q (q (q (q (w 0x11ac37886e30642 0x1bec28884f90a3a 0x1b8423d86e70aa2 0x1bdc01186ed00e6) (w 0xfe00086eb003e 0x201430281cb09d9 0x1b9c377844708ce 0x11ec21e84830dd2)) (q (w 0x109c1f1868908d6 0x1cc37085510df6 0x1bac27c80230dda 0x7c37b84e90002) (w 0x6ac3f282d908e6 0x13e4213884912a2 0x4375843d0bea 0x1cc37085510df6))) (q (q (w 0x8c376801f0dee 0x111c0d4817280a7 0x6ac029847311aa 0x17d421389511092) (w 0x10f427c84e908d6 0x1cc37085510df6 0x7c37b80230dda 0x7fc01f80010dd6)) (q (w 0x7c37b80730dc2 0x24b2011c0230dda 0x109c240403f8862 0xa442154053862e) (w 0x30612a82d880e7 0xb62065c14705b1 0x7b416c40d38492 0x2660f0809881d3)))) (q (q (q (w 0xb6204ac09505b1 0x25c16c40938126 0x44e27882d8812f 0xb6208fc4f305b1) (w 0x75c16c412d8402 0x52e3f282d8828f 0xb62047c08f05b1 0x1ce416c415184ae)) (q (w 0x5b649982d882ab 0xb620bcc1d505b1 0x78414a40d981b2 0x61e0f08702830b) (w 0xb620b5c16b05b1 0x5c43440218042 0x1240f941898032 0x6a610886ea8317))) (q (q (w 0x51e28c814709cd 0x24520d5c2af0e95 0x18741cb41ad89fa 0xee446041bd91e6) (w 0x450e41c18706 0x7e23f801e8393 0x1b043ec82750061 0x7c398869f0fb6)) (q (w 0x23423f86f6803f 0xc61f283d9001e 0xa940b585470c51 0x11fc10b86f90886) (w 0x106c05d8451003e 0xba404681c106c6 0xc41de83e9019a 0xf941ec800f0766)))))) (q (q (q (q (q (w 0x1e8c37b401f87ce 0x11ec1f3847f0df6 0x108c42840318382 0x340048943056e) (w 0x7c23d8031108e 0xe0c1f383d907ca 0xb5c4ca806c803f 0xef420e88b11166)) (q (w 0x145c213853a8063 0x13c107408d89fa 0xf941ec88c6809f 0x5ae20e8348819b) (w 0x70641a882101e1 0x180c32e84c30725 0x1e920eac5c50af2 0x67c12341a98352))) (q (q (w 0x2740d4419f8336 0x75e3a486d08353 0x77644088c30f69 0x7661c3838503b1) (w 0x3a20f0ca150885 0x253a060c0c10196 0x6c0a1837b057e 0x208443183930732)) (q (w 0xac40140cb8c8e 0xc8c2db402b90a6 0x174c0cb40e98732 0x240c349864f0206) (w 0x73405485070ca6 0xffc1f588c88287 0x404064419787b6 0x141c3278593032e)))) (q (q (q (w 0x11ec3ed86c50152 0x242dc41e78afa 0x10f41f5800f001a 0xf6c0f384fd083a) (w 0xf9c40b41e7877a 0x30e0f3802f0186 0x135c26f843b0755 0xf6c2cf41e78a56)) (q (w 0xc1423f805083d7 0x20cc01982d50016 0xef40f5836305ce 0x1c2d241ed803e) (w 0x14422a830483e7 0xcc0f6800b08f2 0xecc419862b03e6 0x12740f582e706c6))) (q (q (w 0xef4061852d03de 0x79c292816e8067 0xd8c20d83ff08a2 0xce01983bd05ce) (w 0x14b401983eb03d5 0x40d440338186 0x1c40b040338066 0x40c465405186ce)) (q (w 0x11dc02b40c390d6 0x5be0f7847302c3 0x1ef40d4c2110045 0xb0c444416f82de) (w 0x7ae237802283cf 0x25d407d80bb01b9 0x1f14120864900ea 0x71420d83170552))))) (q (q (q (q (w 0x10dc408881700eb 0xf9c01186c1052e 0x147421b856081f7 0x200c3b1866b052e) (w 0x111404d80fb04be 0x9340f381eb0f8e 0xf9c3ca81cd03de 0x3ee019878302de)) (q (w 0x162412f81e7119d 0x106c07d80c30fb6 0xcc40b87950f06 0x6a40b783e7039a) (w 0x1a4c36989828187 0x28c1f787910d2e 0xb42bc81ef049a 0x212c3cc8193088a))) (q (q (w 0x192c32785d307ce 0x30c28386450c4a 0x97c03a402d839a 0x193c2e9802d1006) (w 0xbc09280c30a0e 0xf9c35a82ff0186 0x30c28281ef00ae 0x30c14b851d0286)) (q (w 0x1e32016c3e70f22 0x14402b407582c2 0xb403a4051824a 0x30c28283e703de) (w 0x14140f78160805b 0x68c32340578186 0x1d43dc834680eb 0x193c32385931042)))) (q (q (q (w 0xb419c80570a0e 0xcc450802d8186 0x434028867880af 0x50c359850503de) (w 0x30c28e82970efe 0x14602b802d0066 0x62405188e10269 0x14442f85f9004e)) (q (w 0x191c0bd85791042 0x141c34986530c9e 0xce40e681ef049a 0xb43bb80c30efe) (w 0x263c016c3e70066 0xf6c46940518352 0xb0c10d85f680af 0x24007800d057a))) (q (q (w 0x4ec1ed83990dae 0xcc3f7882d044e 0x20843278579005a 0x15c02885070c8e) (w 0xb61f3802d07d6 0xb4019c20b0045 0x1c41b4801c805b 0x1460968022803b)) (q (w 0x15e05180ad0ac5 0x1d639189b30e49 0x39a061c47d0045 0x714011405580aa) (w 0xfc41ef800c81f7 0x7a4264817e821b 0x24fa096c23d0476 0x6320a1c42f0852)))))))) (q (q (q (q (q (q (q (w 0x2e41544161837e 0x5ee24f898082df 0x111c0ec815302e5 0x13bc09c849d0966) (w 0x54e08486c08273 0x26320bfc10f0d3d 0x71639a81bf8cee 0x7664f083e90d19)) (q (w 0x79e170802d0c81 0x19020f6c0010c79 0x26bc41381391206 0x13f4358829f110e) (w 0x1db4000863d1096 0x4405c81110352 0xc5428883f502f6 0x18d40f3865109de))) (q (q (w 0x79c2a686508273 0x4e609c863b0c6a 0x7b20bdc3f50c69 0x4e42e382b502b6) (w 0x18d418783150636 0x56c04c888a82b7 0xc5409c85c702f6 0x1db209cc30f0636)) (q (w 0xf9c32880c30ab2 0x4e631a81390c62 0x1b5c0adc47f0045 0x5ee18a830f0636) (w 0x3140f6c2050045 0x18ec27e884b0762 0xadc2ac854d0c62 0x18d418d84b50572)))) (q (q (q (w 0x4e41e48315061e 0x141421b817b05e6 0x43c1f7801083ef 0xadc472809f0bf2) (w 0xc3c18d84b50572 0x79c3188139062a 0x172431a81f70ca2 0x7dc32881e70c62)) (q (w 0x30c2e3410f8c6a 0xc54187831b021e 0x4e62a685b4821f 0x50a039c4ff00e5) (w 0x13f40294143883e 0x17e12c805e80a7 0xb4201fc4fd007d 0x6ec01141e7899e))) (q (q (w 0x5160a280228377 0x8a0e1c1c30045 0x82401141f788ee 0x71e0e3802283f7) (w 0x8a0dac1b50045 0x58c011404d809a 0x57e0af802282c7 0x82011c15d0045)) (q (w 0x154c0874021823e 0x1db42aa810e82bb 0x7fe2a3810e83fb 0x43c0d485570c61) (w 0x80e0ae86508403 0x2084431844d0731 0xb0c0bd42058c8e 0x2143f38205089e))))) (q (q (q (q (w 0x7dc2fb85070c8e 0x1ac420f85b8810b 0x7ec3188641072a 0x80432883bf0352) (w 0x5ee042876d09f2 0x1db2100c2e50d21 0x7f20aec0c302ba 0x7fc3b641fd8186)) (q (w 0x6140db41ff8186 0x107445988af07d2 0xe0c15a81ff0c76 0x19440bd8617076e) (w 0xab40b3418582ba 0x7c1c184fd083a 0x18c40c28801076e 0x185c0ae865103fa))) (q (q (w 0x30c3b6810f02f6 0x109403f86b082bb 0x57431e85470c76 0x1db408782390802) (w 0x1fe1f480110186 0x18ec24b86850c81 0x30c11c876d0a8e 0xfa404c8011036e)) (q (w 0x1fe15a810f00fe 0x18c204cc0c30ed9 0x190203fc07f03fa 0x19020bdc7ef03da) (w 0x18f412f82811346 0x3ec154418582ba 0x6142bc817b044e 0x164c4ef86b10ba6)))) (q (q (q (w 0x155431885070c9e 0x1db421f83e90022 0x18f4087807f0786 0x4604c820302ba) (w 0x1954308871d0c75 0x1ac408a82dd04d2 0xe540ef845f02e2 0x57431e846b0c86)) (q (w 0x185c2ab86510462 0x190203fc10f0022 0x6a4318807f03f6 0x44042861680ff) (w 0x4403f876c8023 0xa2424c85d68023 0x1554019863080ff 0x21604c8011021e))) (q (q (w 0x193c2bc818913e5 0x19342f686471042 0x2960e380a48133 0x138426880950181) (w 0x238417c82cc812b 0x165c06a83091056 0xe04580270006 0x16f2060c1550b09)) (q (w 0x24ec00a81b30ec6 0xd040e680cf00f6 0x5d43e385cb0b1a 0x22bc0e0873104be) (w 0x144438081d3126e 0x161406084fd0862 0xe3440b876b0e96 0xd6402d407b8d82)))))) (q (q (q (q (q (w 0xc20281650872 0xe641c9832b0562 0x1fbc2bf85c50c06 0x9c04885630ad2) (w 0x1d840e0858d019e 0x204c3f740038116 0x9c001809101ce 0x22c0e0858d019e)) (q (w 0x79426588248007 0x5600b8019002a 0x16742ff85c301e1 0x33c00a800301ca) (w 0x14da001c1c10b1a 0x23440cd82e3081a 0x197c2ff85c310a6 0x9cc2cc859d0fea))) (q (q (w 0x119c13187c6802f 0x17344298135029a 0x16cc13982350bfe 0x12ac29b40198ade) (w 0xe6419585b7080a 0x2460f587c68117 0x18142e98853029a 0x15a400c86630116)) (q (w 0x662b785b304e6 0x171432f86030115 0x640f440c18b7e 0x15bc2d982730182) (w 0x199404540198ad2 0x22e2e585d31042 0x6423581a90e89 0x8bc0458853029a)))) (q (q (q (w 0x16bc139854d039a 0x14da00cc229046a 0x174c32f88530336 0xf342db86050bf6) (w 0x38c06a8309060e 0x9cc2ca80170032 0x5e11482350b5e 0x101402d807d0871)) (q (w 0x14bc21c40198b02 0x184c0718019064e 0xe4c30288210b42 0x33c00b84c507a2) (w 0x14da00bc595046a 0xb24262819b080a 0xe641c98853026a 0x20843fa865f03d2))) (q (q (w 0x5c2c6858b106a 0x15c2d785a304e6 0x28c05681cd0ec6 0x35200bc2350452) (w 0x20dc4a24019879e 0xa02dc1cd0da6 0xe0548111002e 0x5e0dd81b502e5)) (q (w 0x1e0c3d282dd08b9 0x165c0c081688117 0x13141be80190a42 0x8cc1c980e501ce) (w 0x98436081550fb2 0x1f6c0fa826504ce 0x166c3e6833f12de 0x219c2c587f50cae))))) (q (q (q (q (w 0x208440387a5106a 0x1a7c0bf80c90b1a 0x2b62aa89ee8033 0x3da060c37d11ed) (w 0x4b434940d58456 0x200c4cc826d04e2 0x164c2e980a9039a 0x191c3f3864f0af2)) (q (w 0x22ac3d580330a0e 0x212c27e86b9053e 0x147414b87af0a22 0x40c48140e3806e) (w 0x3de1a2848a81e3 0x14541d5893f11fe 0x14ac26b84df0a26 0x4b60ad877a821f))) (q (q (w 0xaf410d87ab0586 0x20b4113813b0732 0x191c41085790fde 0x4d601985070c9e) (w 0x19ec32881210039 0xed40c580bf0176 0x23fc1dc80f70ef6 0x135c28a8143021e)) (q (w 0xe0c29583f102ae 0x761fa869b09de 0x248433d818b0259 0x89c00e849f04f6) (w 0x1e2c1fa869b0fde 0x15e44cb86b9026a 0x141c32785d30b26 0xdc07187b70066)))) (q (q (q (w 0x2ee06383b4803b 0x74063c1ed0e4d 0x38e1138076803b 0x1ae2087c4fd053d) (w 0x49c01f869b01e2 0x1fbc0f6872701a6 0x1c9c283864f0af2 0x4b2069c22703da)) (q (w 0xaa433d8781067a 0x200c12f80fb07ae 0x15e44d0869b0ba6 0x3c60e685070c9e) (w 0x3c4054851b0d71 0x73427e89a10d36 0xcc283864f0af2 0x31e3da80d3018e))) (q (q (w 0x141c12d82dd0259 0x1c9a069c1eb0f5a 0x31c3cd80d3015a 0x7600e81dd0f6a) (w 0x17e405480510e4d 0xdc0aa86b90212 0xcbc01c40ad8f6a 0x144424e89090296)) (q (w 0x2b43a040398226 0x16ac1ef878a815b 0x191c2bc882113b6 0xdc04685070c9e) (w 0x193c33e8646818f 0x24fc1f8878b0a0e 0x34e01b843d018e 0x24fc06983f70d35))))))) (q (q (q (q (q (q (w 0x10f43a080ad018e 0x153c3db87b5006e 0x7600e87410aaa 0x52c46384b30119) (w 0x43c21e84fd0072 0x2b603b873c806f 0xdc087822707be 0xfc405640c7935e)) (q (w 0x10f411380c7118e 0x2b64d78037021e 0x10d2063c3c900a5 0x21dc4d8884d05ae) (w 0x34e1d0808d094e 0x1cf40ad84bf0e75 0x111406988c707e2 0x34e21e80ad0e86))) (q (q (w 0x34e06981eb0e89 0x245c09e82fb0b61 0xe3c2b986250bda 0x191c322864d1042) (w 0x5ba078c2c3088a 0x58c0b080830262 0xcbc19a80fb02be 0x1e4087849d07ee)) (q (w 0x13f42888079850e 0x10f4069884b0213 0xf7c0ad80c681a7 0x34c0078427115e) (w 0x10f42888505010a 0x97c33b8802818f 0x312069c09f0b12 0x27400380d30862)))) (q (q (q (w 0x143c35640c58002 0x10f427e851100f2 0x10f421384310012 0x6b41e483ac80f3) (w 0x141403c815b05da 0x10f40844079887a 0x114c17d85e481a7 0x1e2084c445090e)) (q (w 0x404e80c7018a 0x34a03cc01d0ab2 0x199c42640c59096 0x240ad842705da) (w 0x10f403c871b018a 0x404e80c7000e 0x203a03cc01d0ab2 0x17e4312809f0ece))) (q (q (w 0x1ab4283810b0c8a 0x125c45184a70e8a 0x1444213808d00e6 0x38c0c6407383de) (w 0x269403281450376 0x1961f8873d093a 0x238402583590871 0x29c05088210c2a)) (q (w 0x217c323864d01e2 0x194200850706c2 0x23bc39e868f020a 0x4c39b87430e8a) (w 0xfdc1f8832103de 0x31421e80730012 0x7bc01480730012 0x31c056843d00f2))))) (q (q (q (q (w 0x15642a98001013a 0x5e2032c01d0a9a 0x2421388050a52 0x55408981510072) (w 0x10f427e844700ca 0x404e80c7015a 0x1960f5801d0ab2 0xcd4112815f02c1)) (q (w 0x12741fb84d501b6 0x1444143884b0622 0x1ad2039c10f09fa 0x1df203cc723037e) (w 0xb5c417880f08ce 0x18940fa809f109a 0x191c32285d31042 0x2860e685070c9e))) (q (q (w 0x4fc470840f0f75 0x218c41086250c2a 0x141c32386450c9a 0x1a34053c105088a) (w 0x284014872b0ee2 0x7ac01280050016 0x2342538511092e 0xf8c2c4816d04be)) (q (w 0x4144204005884e 0x1435d88a30d3a 0x144424b884b00f2 0xf8c2c4816d04be) (w 0x1cc006842707be 0x194005843d0a9a 0x1564000809d015a 0x88c3724005803a)))) (q (q (q (w 0xfe44028589134a 0x1274293803f001a 0xfe21e84fd093e 0x6440a6848d0341) (w 0x15a42d78199033e 0x70431283cb0452 0x191409e85d31042 0x194c04d864f0c8e)) (q (w 0x1ce22281cd0a0e 0x1a3c03980a711dd 0x1d1c39b80250742 0x2b43a181eb0e8a) (w 0x10f40864025887a 0x209c1d0803e80e7 0x1cf40128113006e 0x7ac223800500e6))) (q (q (w 0x27421e80ad00ca 0x154c2ac854d0002 0x20d44164005803a 0x9b4138823d0b1a) (w 0x2a442088f90192 0x7b439981cd0216 0x1d6c36180e10fa2 0xfec019838d0306)) (q (w 0x154c0028901071a 0x3fa012c01d0ab2 0x14640d680dd0076 0xa243ad842b017e) (w 0x2c361881911e2 0x5dc04e850f09fa 0x1e140f685070e66 0x154c2a6890102b6)))))) (q (q (q (q (q (w 0x1f22005c5530f2e 0x942a9800b03d6 0x1fa005c01d000a 0x1cca012c6c311e2) (w 0xd84350403783da 0x1b0c012875b013e 0x15340bb809d0a1e 0x154c3c285071202)) (q (w 0x7ac0ad87c9006e 0x1400589010aa6 0x44446d4005803a 0xe0c4d8834a8017) (w 0x16bc1a8818e804b 0x240c0d280db0e6a 0x8a411a862f01d6 0xd8442f86930092))) (q (q (w 0x4c01283b90f0e 0x3ec3ea8773000e 0x223400840078d46 0xda448180690e6a) (w 0x10402486830c5e 0x3ec1dc878710be 0x240c36240139192 0xd2c35285a70e6a)) (q (w 0x72c27180070026 0x1e464838309b6 0x18e40c585e70401 0x28c3b1862f0ace) (w 0x140c3e587351206 0x111a009c7730a02 0x189400984e703d6 0x191c32285930be2)))) (q (q (q (w 0x17e428380270c9e 0x232419c800710be 0x124c24f849d07be 0x4455852b05a6) (w 0x3ec005838309de 0x1e6401983f50d46 0x143a781dd005e 0x1e00e854d0ab2)) (q (w 0x89c34981cd13c9 0x15643a78033000e 0x1e00e854d000a 0x1a42009c0f70175) (w 0x18bc17a81a50c72 0x124c24f852311e6 0x1dcc19c83690026 0x1a0c04f804709ae))) (q (q (w 0x1f9c31281590092 0x217c2fc86470c8a 0xb4c3e587870a0e 0x144c0fb81eb02b6) (w 0xe0c00580fb000e 0x15643a7802f0f32 0x742a6800503ba 0x119c0ad8786800f)) (q (w 0xb4c28386471042 0x1534002800703ee 0x3c0424005803a 0xf6c003c009001a) (w 0x1421e800b87d6 0x1f02009c001013a 0x762a78787097e 0x65c08080b70015))))) (q (q (q (q (w 0x153c3cc81f7003a 0x140098001013a 0xb417087228027 0x12fc3a1401d8e7a) (w 0x74012c73b03ee 0x32a017c0050026 0x20840e08467046a 0xeaa01bc5070c8e)) (q (w 0xdc019403b81ee 0xa412687210d1a 0xce4017802d05c2 0x7400083ef0016) (w 0x1ca2009c0050026 0x40405b401d897e 0x274009800b07fe 0x141f380050002))) (q (q (w 0x217c021822c8027 0xf2c14d81e30586 0x15e403b88630732 0x141c32388210c9e) (w 0xc0441f81408053 0x245c0be8109064a 0x150c1c78573128a 0x20843c2876f0f7e)) (q (w 0x17b401481f70fce 0x191c322864d0c4a 0x1d943e487850a0e 0xaaa014c0130aaa) (w 0xbe27e841d007a 0x9601480250e79 0x27c31284450061 0x11d42fc86450f7e)))) (q (q (q (w 0x75c4d581010a0e 0x15543e48013000a 0xc2014c013004a 0x141c32286251362) (w 0x40423a8743088a 0x4c0eb80051356 0x9601280290e8a 0x940c1855510e9)) (q (w 0x26c2012c0130a0a 0xbc0b585f30202 0x9400f83b70706 0xa600981d7000a) (w 0xa404e82c703ad 0xc600985550f92 0x73c25381a70d85 0x164c3128313032a))) (q (q (w 0x141c222864f0c8a 0x2740eb81f70f7e 0x1ccc3e4876f0052 0xc62aa80130062) (w 0x1094361897308b9 0x1e1416e80310802 0x75c00285550f92 0xc6014809d0026)) (q (w 0x1ab201bc2c70e35 0x25e4347829113c2 0x9400280cd07d2 0x27439d8745006e) (w 0x4c0eb80310052 0x2032012c1eb02b6 0x89c15481011206 0x10dc39981cd0d26))))))))) (q (q (q (q (q (q (q (w 0x9414b8013000a 0x1e5c25f87be8053 0x1ccc0df86c28063 0x15041a6802e806f) (w 0x10741c183b702ce 0x97c1448036807f 0x9407d80130052 0x3c00680108087)) (q (w 0x7439140098012 0x1a5c0d1869c801b 0x191c2bc89a907da 0x7dc00685070c9e) (w 0x13f429f85170012 0x144bc8043083a 0xd41638074801f 0x1a52007c00f013a))) (q (q (w 0x89c11c818d00ce 0x194c34984a10276 0x14fc29485170012 0x73404e841d09fa) (w 0x3c3bb87211366 0x9407d800512f2 0x7dc006400f8086 0xb6c04c88f6801b)) (q (w 0x1af4319814d01aa 0x233c06b86bf0d6a 0x174c2bc88210056 0x91c283864f0c8e) (w 0x10c126800d039a 0x2e40ba828904be 0x1aca006c025001e 0xa240068721037e)))) (q (q (q (w 0x36012800f04be 0x3600680330049 0x59c01f82a30ab9 0x1420e84fd076e) (w 0x22007c00d004a 0xf94002897907b2 0x1dc2004c005001a 0x193c2e989a303b2)) (q (w 0x3429680050a0e 0x9412f800f013a 0x7ac01280330012 0x361f280068013) (w 0x2601281ed0011 0x1cd435185791351 0xa428385470c9e 0x1cd420982a8801f))) (q (q (w 0x141c2a3812b0c9e 0x940028029001e 0x22b43cc400f8012 0x1f4c3c340118026) (w 0x3a00ec0090026 0xc2007c02501f6 0x1da447b402983ee 0x1fbc0a680d5046e)) (q (w 0x73412380d7105a 0x151c3ea87350f96 0x15e44108029049a 0x141c32786470ba6) (w 0x7400480110026 0x1a02007c00f04be 0x62c36182271242 0x1a844cb81cd0d26))))) (q (q (q (q (w 0x9400987dd0e66 0x193c2c985d3003a 0x1a8a008c0090a0e 0x442a387351352) (w 0x24283864f0af2 0x46007800507d2 0x196c1ec88a7000d 0x1b1200ec3b7024a)) (q (w 0x4c01b8547038a 0x151c3b840098012 0x7404e89a30e66 0x193c2e9800901d6) (w 0x9400980050a0e 0xcc008825f001e 0x7b40124005804a 0xf640064005800a))) (q (q (w 0x12004c3b7114e 0x1a002c15b03d6 0x1a006c9790856 0x12c4260400f80e2) (w 0x4e21380068023 0x1a00ec0a90cb1 0x9621e8039011a 0x162421e80390025)) (q (w 0x145c003401389fa 0x107427e89790a7e 0xae05f82ea8053 0xfa40fb81f3030d) (w 0xe0c0f3803f01ea 0x13f41db85f3003e 0x13404140318012 0x7dc097818700ba)))) (q (q (q (w 0xa3c1488283002e 0x242f980310516 0x178c1a7803f03ce 0xfa427e8167007a) (w 0xedc00f838303d6 0x1840078086803f 0x94c1eb400f8236 0x3c1b480068063)) (q (w 0x9ea007c1c700c2 0xc4007802300be 0x1ef2007c1c307c6 0x107400f402383ee) (w 0xdbc46240318fb6 0xd603781b901fa 0xde01682e10e61 0x1fd447b801b1059))) (q (q (w 0x6e1be8235106a 0x89c32480551215 0xd7c33f89210242 0x166c30c843906aa) (w 0x1fdc2c685930a6a 0x21bc36081110192 0x18940c980b4807f 0x162c2c788350fea)) (q (w 0x1922021c1cd0b1a 0x1044908121006a 0x10c0c580cf0cfe 0xfc04f80a30ade) (w 0x21bc360876b0f9a 0xd60e68111029e 0x231407b84d70769 0x27c1f8892f0a56)))))) (q (q (q (q (q (w 0x9ec3fb8649093e 0x13bc1c1825f050a 0x1e0c10f80348087 0x10c0fb87bd039a) (w 0x1a7c088886f0d82 0x257201ac15b01f6 0xfa021c2c5008e 0x10c00187f704be)) (q (w 0x4443b587cd073a 0x9bc139801a807f 0x23e443e858d0b16 0x4444b080c90fee) (w 0x16c442401b839a 0xfc3c1801b0006 0x1f341ce80350f2a 0x21f2001c69f0ed6))) (q (q (w 0x9b411a87f50182 0x23e42c5805b04e2 0x26643de87950fee 0x1b0445586cd0152) (w 0x212c288829f087a 0x1f3400187db09fa 0x73434f81110ed6 0x4840ad839e8007)) (q (w 0x10c414480d101f2 0x15dc36080cf01ca 0x171404f80a90b22 0x15244d088f90fb6) (w 0x44400187d90472 0x1f1c1ae81cd0d3e 0xf22001c1eb0f66 0x27c07b83ad02b6)))) (q (q (q (w 0x9ec08b87f7093e 0xaa42e3867f04be 0x4741f188c5001e 0x94c07d87b307ea) (w 0x1fe2007c00307ee 0x21bc3fb87db04be 0x3c36080a90216 0xd743d9800307ee)) (q (w 0xc3ad8750801f 0x6e00787d90f66 0xd7c04080f30871 0x19fc0858783073e) (w 0x15b42dd81b102b6 0x9c42c3861907ae 0x8dc2c7859304be 0x3243fb82270456))) (q (q (w 0x42c14b87cd0806 0x1ecc00d86c10152 0xd7400787d90006 0x3e21e892e8007) (w 0x1d2c2ab85850fb2 0x15dc03d80e68037 0x1f6405480358b8a 0x1e542ab801910ce)) (q (w 0x1d2c11781190036 0xcd405240198d3e 0x10f410c81330b8e 0x27c020858511da) (w 0x62c06480cf0cfe 0x155c0e087d90b1a 0x1cc400d87950792 0x46434f822f0032))))) (q (q (q (q (w 0x1e0c3d980030e96 0x1f6421e89188033 0x6400dc5570b0a 0x66001874b0f66) (w 0x8bc433801d0069 0x763a581190192 0x6bc2ce85c3026d 0x269414e80e502ea)) (q (w 0x8bc20080ed01de 0x39a01ac0cf004e 0xd6403e80e91046 0x1dd402580350872) (w 0x7439888ed0d82 0x3240678027002a 0x1d840e085dd0b1a 0x16143ec800f0f2a))) (q (q (w 0x1dac3e6822f0aae 0x3e179874b0232 0x64007801b0d3d 0xe001874b0f66) (w 0x243ca84670045 0x1fd421b89971022 0x26842e286030b7e 0x1d2c01b87d9039a)) (q (w 0x9140ea400f8006 0x17bc0ba879508ce 0x1074334891b003e 0x3c3ed855f09fa) (w 0x8e44d085c50c06 0x1d2c01b87d9086e 0x242007c1cd0006 0x187c3f7851f090e)))) (q (q (q (w 0xe6430286010af2 0x1f640fb87bd0586 0x4ac0048795006e 0x1d2c3c1800f0d3e) (w 0x56c3a5835d0006 0xc1f387948013 0xc42a58008801f 0x216447940158006)) (q (w 0x1f0c0f585810f8e 0x12426c80e703a2 0x15e42d0861f008e 0xb0c30286010eb2) (w 0x8bc3c1876b08ce 0x3c00a87d88033 0x7dc3de80190f2a 0x3e004869f02fe))) (q (q (w 0xa00ac3e90005 0x124c008401987de 0xdd40e381bd13f2 0x2cc0f5867f0f8e) (w 0x1c4c2a5858d0fb6 0x8c400a87950586 0x7dc3de80190fb2 0x1e0c0048003001e)) (q (w 0x1e92001c0c302b6 0x3e00180098ce2 0x23e42c584cb0921 0x2ac11882970356) (w 0x1e92008c0030f4a 0x24aa00ac0030fd2 0x5420487db04ee 0x1ecc34f83df0222))))))) (q (q (q (q (q (q (w 0xc3d2803707ea 0xfa434f40158e96 0x16fc29981f08033 0x73411c89a102e2) (w 0x1ecc3c182dd0032 0xd7400187a50272 0x543ec874b0fb6 0xc3d287c705ba)) (q (w 0x211c3d9401b8f06 0x1e9411c81df0222 0xf8434f401d8006 0x6c1ae8277003a) (w 0x1f1c16e80150fb2 0xc3c1874b0f4a 0x3ec02c401583d6 0x171440889a30fde))) (q (q (w 0x1cc44e480bd0ba2 0xc3d2804f0e96 0x1d2c00a879503da 0x2c41ae401581d6) (w 0xc3d2874b002a 0x2ac064401582b6 0x1e9400a86c10216 0x22c30785930006)) (q (w 0x54360840b0f8e 0x56c0f580030f4a 0x7611c82a68037 0xc3d280ab0032) (w 0xdc3ec80150d82 0x6600d87b30e96 0xb7400c887b0f29 0x7e00187a50f06)))) (q (q (q (w 0x641e383ed03c1 0x7c083867f06ea 0x1f6c00e869f0256 0x5436080ab0486) (w 0x6c3d980370fb2 0xc3d282dd0e96 0x1d2c3e3835d0f06 0x1aa00ac15b03d6)) (q (w 0x6605581030472 0x543d985570011 0x6543de40098006 0x1f1c2a084a703ee) (w 0x152c3ed81eb0522 0x10043c1858b0c4a 0x5fc3d281df0e62 0x5400782310006))) (q (q (w 0xa44031800c8037 0x152c3ed89a509fe 0x48c1ba81c70112 0x62c067867f0082) (w 0x100400487830036 0x1e9434f81df0e62 0x3c118800302fe 0x44048401b802a)) (q (w 0x1e0c0bf801b0d82 0x1cc2008c015001e 0x8c400187a503be 0x3a00dc015001e) (w 0x3200ec0150a96 0x3627f829107da 0x3400fc01d0fb5 0x9e00480110036))))) (q (q (q (q (w 0xc61ba89ad12f5 0x9c08a867f003e 0x4400480150006 0x1dac0228022803f) (w 0x152c05587830122 0x3c00187a5002a 0x9e4d684428047 0x8c1cf83750252)) (q (w 0x4400f86c102a6 0x100400a80090006 0xc450b801a8023 0x1cbc50f400d801a) (w 0x1fcc40587df0f8e 0x1cc42c6858b106a 0x640ef80cf0d82 0x1e0c3d2869f02fe))) (q (q (w 0x3c11880090006 0x1f6a00dc011002a 0x54001801d001a 0x242006c01b0012) (w 0x54c05587eb05ba 0x1e0c3d2800d0d82 0x3600880150006 0xa440ce8847078d)) (q (w 0x1cc404f812312f6 0x640ef806b0d82 0xc3d2869f02fe 0x4400a800f0462) (w 0x1f6c006839f06ea 0x9a007c009003a 0x3c0948061142a 0xdd40e3801d0fb6)))) (q (q (q (w 0x240068041073e 0x1eca001c15b0006 0x30c001400987d2 0x36217802a8007) (w 0xea001c0050005 0x3e00381490836 0xca005c0710015 0x563a580118006)) (q (w 0x1e5200cc4b103f1 0xc049401b800a 0x7e0018096803b 0x47a011c0030225) (w 0xc04740278006 0xc600181548057 0x362019c00302f1 0xc18c40358006))) (q (q (w 0x860018020806f 0x14201dc003028d 0xc01c403f8006 0x10e00180948073) (w 0x92009c0030025 0x143d940038006 0xd64b58034804b 0x1f62025c0050029)) (q (w 0x14b42c2404d8e9a 0x7c042404f804a 0x34042401d803a 0x44027400d8086) (w 0x30c3de40118186 0x1ef200fc1f7000a 0xfbc0264043800a 0x1fd449c8860809f)))))) (q (q (q (q (w 0x2bc2c6858b1042 0xf9c3ca804f0d3e 0x30c0ad87830152 0x2c043404f809a) (w 0xe7c1ba81c70246 0x1d640ad80c30082 0xf9c0bf87950586 0x1e0c02786c107de)) (q (w 0x7c02680c302b6 0x1d2a005c011000a 0x134016800b0db2 0x1cc2005c011000a) (w 0x1400580c3007e 0x30c00280150a96 0x460fb80428017 0x14e400380331009))) (q (q (w 0xc009843d0072 0x111c14b84fd0046 0x1e943ec87db08b6 0x1f6c01881f70016) (w 0x2c00287a50fb2 0x600287d90002 0x3c01040038aae 0x59c1a6830d002e)) (q (w 0xf400e84fd083a 0x14c0fb83b70706 0xe0c1db803b005e 0x147422d8447004e) (w 0x940ad84fd0002 0x143ed87a50006 0x1ff2007c1f70016 0x4e05482c30eaa)))) (q (q (q (w 0x12c40ed84a50981 0x71c1f689f90052 0x3ac009867f06ea 0x1cc428e8011052e) (w 0x56c3c187a50002 0x143ed800f0036 0x2c0fb8003004a 0x64036800c8027)) (q (w 0xfb401a80070962 0x4c360802b07ba 0xc012841d09fa 0x2c00287db0f4a) (w 0xdc02b85a28007 0x247c310804712be 0x6c161800302fe 0x1cc40ad8783001e))) (q (q (w 0x44222824d000a 0xb7405880de8007 0x1cc40ad87830006 0x1240224007800a) (w 0x5fa006c00b022a 0x21fa004c1190012 0x11409188470082 0x7243d98375038e)) (q (w 0x1b04006867f0012 0x1e0c303801b000e 0x1439880b102b6 0x93400880010006) (w 0x14048803f0016 0x61804b0186 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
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
  intro h10 h12 h20 h28 h44 h58 h59 h64 h81 h92 h110 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720959 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u92 Z1422 92),Z2382,Z3712⟩,⟨Z378,Z1585,(R u116 Z2697 116),Z3916⟩,⟨Z777,(R (R Z1844 u44 44) u52 52),(R u121 Z3039 121),Z4036⟩,⟨(R u21 Z1086 21),(R u57 Z2080 57),Z3375,Z4109⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1475 85),Z2416,Z3782⟩,⟨(R u12 Z513 12),(R u92 Z1637 92),(R u120 Z2795 120),Z3959⟩,⟨Z811,Z1905,(R (R Z3183 u46 46) u58 58),Z4053⟩,⟨Z1154,(R (R Z2191 u44 44) u59 59),Z3458,Z4127⟩⟩,⟨⟨Z141,Z1530,(R u110 Z2476 110),Z3835⟩,⟨Z557,Z1724,(R (R u120 Z2909 120) u128 128),Z3978⟩,⟨(R Z904 u20 20),(R u37 Z1969 37),(R Z3261 u128 128),Z4070⟩,⟨(R u120 Z1224 120),Z2260,Z3564,Z4147⟩⟩,⟨⟨Z288,Z1554,(R (R Z2618 u52 52) u59 59),Z3881⟩,⟨Z671,Z1782,(R u121 Z2941 121),(R Z4019 u20 20)⟩,⟨(R u116 (R u92 Z1033 92) 116),(R Z2034 u56 56),(R u64 (R Z3290 u56 56) 64),Z4088⟩,⟨Z1288,(R u110 Z2362 110),Z3619,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u92 Z1429 92),Z2388,Z3718⟩,⟨Z405,Z1589,(R u37 (R u21 Z2720 21) 37),(R Z3943 u20 20)⟩,⟨(R u12 Z783 12),(R u37 Z1879 37),(R u116 (R u92 Z3098 92) 116),Z4040⟩,⟨(R u85 Z1111 85),(R u121 Z2102 121),Z3427,Z4114⟩⟩,⟨⟨(R u1 Z91 1),Z1506,Z2421,Z3787⟩,⟨(R u12 Z518 12),(R Z1656 u128 128),Z2824,Z3964⟩,⟨Z818,(R u37 Z1911 37),(R u110 Z3204 110),Z4057⟩,⟨(R u85 Z1168 85),Z2214,Z3505,Z4132⟩⟩,⟨⟨(R u12 Z159 12),Z1537,Z2541,Z3861⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1729,(R u57 Z2927 57),Z3983⟩,⟨(R Z931 u81 81),(R u101 Z1987 101),(R u64 Z3267 64),Z4074⟩,⟨(R u120 Z1228 120),(R Z2275 u76 76),Z3572,Z4152⟩⟩,⟨⟨(R Z298 u69 69),Z1560,(R u120 (R u116 Z2674 116) 120),Z3888⟩,⟨Z718,Z1800,(R u121 Z2973 121),(R Z4023 u20 20)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u120 Z2047 120),Z3321,Z4093⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R u110 Z2368 110),Z3653,(R (R (R Z1312 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u92 Z1438 92),Z2394,Z3756⟩,⟨Z491,Z1598,(R u101 (R u85 Z2746 85) 101),Z3947⟩,⟨(R u12 Z790 12),(R u101 Z1891 101),(R u121 Z3132 121),Z4044⟩,⟨(R u21 Z1130 21),(R (R (R Z2139 u10 10) u44 44) u46 46),Z3437,Z4118⟩⟩,⟨⟨(R u65 Z115 65),Z1513,Z2427,Z3811⟩,⟨(R u12 Z522 12),(R u37 (R u1 Z1677 1) 37),(R u120 Z2840 120),Z3968⟩,⟨(R Z825 u76 76),(R u110 (R u101 Z1936 101) 110),(R u64 Z3219 64),Z4062⟩,⟨(R (R Z1204 u20 20) u56 56),Z2220,Z3522,Z4136⟩⟩,⟨⟨(R Z188 u76 76),Z1541,(R (R Z2563 u52 52) u58 58),Z3866⟩,⟨Z618,Z1753,(R u121 Z2931 121),Z3997⟩,⟨(R Z957 u20 20),(R u101 Z1998 101),(R u64 Z3274 64),Z4080⟩,⟨(R u57 Z1245 57),(R u37 Z2296 37),Z3578,Z4158⟩⟩,⟨⟨Z335,Z1570,(R u116 Z2682 116),Z3897⟩,⟨Z743,Z1817,(R u121 Z2979 121),(R Z4027 u20 20)⟩,⟨(R u85 Z1068 85),(R u120 Z2054 120),Z3327,Z4100⟩,⟨Z1358,(R u110 Z2372 110),Z3663,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1449 21),Z2411,Z3764⟩,⟨(R Z506 u76 76),Z1609,(R Z2777 u56 56),Z3951⟩,⟨(R u12 Z796 12),(R u101 Z1896 101),(R u121 Z3144 121),Z4049⟩,⟨(R u21 Z1141 21),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),Z3451,Z4123⟩⟩,⟨⟨(R u65 Z126 65),Z1519,(R (R Z2457 u44 44) u46 46),Z3821⟩,⟨Z538,(R u101 (R u65 Z1703 65) 101),Z2850,Z3972⟩,⟨(R u21 (R u1 Z847 1) 21),Z1958,Z3257,Z4066⟩,⟨(R u120 Z1218 120),Z2251,Z3540,Z4142⟩⟩,⟨⟨Z262,Z1546,Z2592,Z3875⟩,⟨Z647,Z1770,(R u121 Z2937 121),Z4013⟩,⟨(R Z985 u81 81),Z2020,(R u64 Z3283 64),Z4084⟩,⟨(R u121 Z1271 121),(R u110 Z2356 110),Z3610,Z4165⟩⟩,⟨⟨(R Z352 u69 69),Z1580,(R u116 Z2689 116),Z3906⟩,⟨Z773,Z1831,(R u121 Z3028 121),(R Z4032 u20 20)⟩,⟨(R u21 Z1080 21),(R u57 Z2067 57),Z3339,Z4104⟩,⟨(R u92 Z1370 92),(R u110 Z2377 110),Z3696,(R u92 Z1370 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u92 Z1424 92),Z2383,Z3713⟩,⟨Z402,Z1586,(R u37 (R u21 Z2710 21) 37),Z3917⟩,⟨(R u12 Z778 12),(R u116 Z1854 116),(R u121 Z3041 121),Z4037⟩,⟨(R u85 Z1104 85),(R u121 Z2093 121),Z3380,Z4111⟩⟩,⟨⟨Z87,(R u85 Z1484 85),Z2417,Z3783⟩,⟨(R u12 Z515 12),(R u92 Z1638 92),Z2797,Z3960⟩,⟨Z812,(R u37 Z1906 37),Z3193,Z4054⟩,⟨(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),Z3488,Z4128⟩⟩,⟨⟨(R u12 Z150 12),Z1532,(R Z2486 u128 128),Z3854⟩,⟨Z558,Z1726,(R u57 Z2923 57),Z3979⟩,⟨(R Z906 u20 20),(R u37 Z1972 37),(R Z3262 u128 128),Z4071⟩,⟨Z1225,Z2261,Z3566,Z4148⟩⟩,⟨⟨Z289,Z1557,(R (R Z2619 u52 52) u59 59),Z3883⟩,⟨(R (R Z693 u10 10) u46 46),Z1785,(R u121 Z2943 121),(R Z4020 u20 20)⟩,⟨(R u116 (R u92 Z1035 92) 116),Z2042,Z3317,Z4090⟩,⟨Z1293,(R u110 Z2365 110),Z3620,Z1293⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 Z1431 92),Z2389,Z3721⟩,⟨(R u1 Z417 1),Z1592,(R u101 (R u85 Z2736 85) 101),Z3944⟩,⟨(R u12 Z784 12),(R u37 (R Z1888 u5 5) 37),Z3105,Z4041⟩,⟨(R u85 Z1112 85),(R u121 Z2106 121),Z3432,Z4115⟩⟩,⟨⟨(R u1 Z102 1),Z1507,Z2424,Z3789⟩,⟨(R u12 Z519 12),Z1659,Z2826,Z3965⟩,⟨Z819,(R u37 Z1912 37),(R Z3206 u128 128),Z4058⟩,⟨(R u85 Z1170 85),Z2217,Z3517,Z4133⟩⟩,⟨⟨(R Z164 u20 20),Z1538,Z2551,Z3862⟩,⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z1732,(R u57 Z2928 57),Z3985⟩,⟨Z936,(R u101 Z1995 101),(R u64 Z3268 64),Z4076⟩,⟨Z1235,(R u37 Z2287 37),Z3574,Z4153⟩⟩,⟨⟨(R Z326 u5 5),Z1562,(R u120 (R u116 Z2678 116) 120),Z3889⟩,⟨Z724,Z1809,(R u121 Z2975 121),(R Z4024 u20 20)⟩,⟨(R u85 Z1060 85),Z2048,Z3322,Z4097⟩,⟨(R (R (R Z1314 u10 10) u28 28) u58 58),(R u110 Z2369 110),Z3656,(R (R (R Z1314 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨Z35,(R u92 (R Z1441 u76 76) 92),Z2399,Z3759⟩,⟨Z495,Z1599,Z2753,Z3948⟩,⟨Z793,(R u101 Z1892 101),(R u121 Z3137 121),Z4045⟩,⟨(R u21 Z1131 21),(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),Z3439,Z4119⟩⟩,⟨⟨(R u65 Z116 65),Z1516,Z2428,Z3817⟩,⟨Z528,(R u37 (R u1 Z1678 1) 37),(R u120 Z2841 120),Z3969⟩,⟨(R Z826 u76 76),(R u110 (R u101 Z1939 101) 110),(R u64 Z3220 64),Z4063⟩,⟨(R (R Z1205 u20 20) u56 56),Z2221,Z3524,Z4138⟩⟩,⟨⟨(R Z191 u76 76),Z1542,(R (R Z2565 u52 52) u58 58),Z3868⟩,⟨Z622,Z1761,(R u121 Z2933 121),Z3999⟩,⟨(R Z959 u20 20),Z2009,(R u64 Z3276 64),Z4081⟩,⟨(R u57 Z1251 57),(R u110 (R u101 Z2304 101) 110),Z3579,Z4159⟩⟩,⟨⟨Z336,Z1571,(R u120 (R u116 Z2684 116) 120),(R Z3900 u20 20)⟩,⟨Z744,Z1818,(R u121 Z2982 121),(R Z4028 u20 20)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),Z2055,Z3328,Z4101⟩,⟨(R (R Z1363 u28 28) u59 59),(R u110 Z2373 110),Z3665,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1452 21),Z2413,Z3776⟩,⟨(R Z508 u76 76),(R u64 Z1622 64),(R u120 Z2790 120),Z3952⟩,⟨Z805,(R u101 Z1898 101),Z3155,Z4050⟩,⟨(R u21 Z1142 21),Z2167,Z3452,Z4124⟩⟩,⟨⟨(R u65 Z127 65),Z1524,(R u110 Z2465 110),Z3823⟩,⟨Z551,(R u101 (R u65 Z1704 65) 101),Z2858,Z3973⟩,⟨Z883,(R u37 Z1959 37),(R Z3258 u128 128),Z4067⟩,⟨(R u120 Z1221 120),Z2252,Z3545,Z4143⟩⟩,⟨⟨(R Z270 u5 5),Z1547,Z2594,Z3876⟩,⟨(R Z666 u69 69),Z1771,(R u121 Z2938 121),Z4015⟩,⟨(R u116 (R u92 Z1024 92) 116),Z2022,(R u64 (R Z3286 u56 56) 64),Z4085⟩,⟨(R u121 Z1274 121),(R u110 Z2358 110),Z3613,Z4166⟩⟩,⟨⟨Z365,Z1582,(R u120 (R u116 Z2690 116) 120),Z3909⟩,⟨Z774,(R (R Z1839 u44 44) u52 52),(R u121 Z3036 121),(R Z4033 u20 20)⟩,⟨(R u21 Z1081 21),(R u57 Z2070 57),Z3341,Z4105⟩,⟨(R u92 Z1373 92),(R u110 Z2378 110),Z3707,(R u92 Z1373 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u92 Z1425 92),Z2385,Z3715⟩,⟨Z403,Z1587,(R u37 (R u21 Z2716 21) 37),Z3940⟩,⟨Z781,Z1866,Z3052,Z4038⟩,⟨(R u85 Z1106 85),(R u121 Z2096 121),Z3388,Z4112⟩⟩,⟨⟨Z88,Z1496,Z2418,Z3784⟩,⟨(R u12 Z516 12),(R u92 Z1644 92),Z2804,Z3961⟩,⟨Z813,(R u37 Z1908 37),(R u110 Z3194 110),Z4055⟩,⟨(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),Z3491,Z4130⟩⟩,⟨⟨(R u12 Z152 12),Z1533,(R u57 Z2490 57),Z3858⟩,⟨(R Z559 u76 76),Z1727,(R u57 Z2924 57),Z3980⟩,⟨Z921,(R u101 Z1985 101),Z3263,Z4072⟩,⟨(R u120 Z1226 120),Z2266,Z3569,Z4149⟩⟩,⟨⟨Z292,Z1558,(R u116 Z2626 116),Z3886⟩,⟨(R (R Z694 u10 10) u46 46),Z1787,(R u121 Z2944 121),(R Z4021 u20 20)⟩,⟨(R u21 Z1046 21),(R u120 Z2045 120),Z3318,Z4091⟩,⟨(R (R Z1309 u10 10) u28 28),(R u110 Z2366 110),Z3632,(R (R Z1309 u10 10) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u92 Z1433 92),Z2390,Z3722⟩,⟨(R u65 Z434 65),Z1595,(R u101 (R u85 Z2742 85) 101),Z3945⟩,⟨(R u12 Z788 12),(R u101 Z1889 101),(R u57 Z3118 57),Z4042⟩,⟨Z1128,Z2117,Z3433,Z4116⟩⟩,⟨⟨(R u1 Z103 1),Z1511,Z2425,Z3792⟩,⟨(R u12 Z520 12),(R u37 (R u1 Z1666 1) 37),(R Z2830 u56 56),Z3966⟩,⟨Z823,(R u37 Z1915 37),Z3211,Z4059⟩,⟨Z1180,Z2218,Z3519,Z4134⟩⟩,⟨⟨Z179,Z1539,Z2560,Z3863⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),Z1735,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3987⟩,⟨Z954,(R u101 Z1996 101),(R u64 Z3270 64),Z4077⟩,⟨(R u57 Z1239 57),(R u37 Z2291 37),Z3575,Z4156⟩⟩,⟨⟨Z333,Z1565,(R u120 (R u116 Z2679 116) 120),Z3892⟩,⟨Z734,Z1814,(R u121 Z2977 121),(R Z4025 u20 20)⟩,⟨(R u85 Z1062 85),(R u120 Z2051 120),Z3323,Z4098⟩,⟨Z1339,(R u110 Z2370 110),Z3658,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u92 (R Z1444 u76 76) 92),Z2401,Z3762⟩,⟨Z502,Z1600,Z2770,Z3949⟩,⟨(R u12 Z794 12),(R u101 Z1894 101),(R u121 Z3138 121),Z4047⟩,⟨(R u21 Z1133 21),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3445,Z4121⟩⟩,⟨⟨(R u65 Z117 65),Z1517,Z2430,Z3818⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),(R u120 Z2842 120),Z3970⟩,⟨(R u21 (R u1 Z836 1) 21),(R u110 (R u101 Z1940 101) 110),(R u64 Z3221 64),Z4064⟩,⟨(R u120 Z1215 120),Z2222,Z3525,Z4139⟩⟩,⟨⟨Z247,Z1543,(R u116 Z2579 116),Z3870⟩,⟨(R Z644 u5 5),Z1763,(R u121 Z2934 121),Z4006⟩,⟨Z967,Z2011,(R u64 Z3277 64),Z4082⟩,⟨(R u121 Z1265 121),(R u110 (R u101 Z2307 101) 110),Z3602,Z4160⟩⟩,⟨⟨Z346,Z1572,(R u120 (R u116 Z2685 116) 120),Z3901⟩,⟨Z756,Z1822,Z2998,(R Z4029 u20 20)⟩,⟨Z1076,(R u120 Z2057 120),Z3331,Z4102⟩,⟨(R (R Z1364 u28 28) u59 59),(R u110 Z2374 110),Z3668,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1464 21),Z2414,Z3778⟩,⟨(R Z511 u76 76),(R Z1627 u28 28),(R u120 Z2793 120),Z3953⟩,⟨Z806,(R u101 Z1901 101),Z3158,Z4051⟩,⟨(R u21 Z1143 21),Z2170,Z3454,Z4125⟩⟩,⟨⟨(R u65 Z129 65),Z1527,(R u110 Z2472 110),Z3830⟩,⟨Z554,Z1712,(R u120 (R u116 Z2886 116) 120),Z3974⟩,⟨Z901,(R u37 Z1960 37),(R Z3259 u128 128),Z4068⟩,⟨Z1222,Z2254,Z3547,Z4145⟩⟩,⟨⟨Z285,Z1551,(R (R Z2615 u52 52) u59 59),Z3879⟩,⟨(R Z669 u69 69),Z1773,(R u121 Z2939 121),(R Z4017 u20 20)⟩,⟨(R u92 Z1029 92),Z2026,(R u64 (R Z3288 u56 56) 64),Z4086⟩,⟨(R u121 Z1277 121),(R u110 Z2359 110),Z3615,Z4167⟩⟩,⟨⟨Z366,Z1583,(R u120 (R u116 Z2691 116) 120),Z3913⟩,⟨Z775,(R (R Z1842 u44 44) u52 52),(R u121 Z3037 121),Z4034⟩,⟨(R u21 Z1083 21),(R u57 Z2074 57),Z3351,Z4107⟩,⟨Z1393,(R u110 Z2380 110),Z3708,Z1393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u92 Z1427 92),Z2387,Z3716⟩,⟨Z404,Z1588,(R u37 (R u21 Z2719 21) 37),Z3941⟩,⟨(R u12 Z782 12),(R u37 Z1875 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4039⟩,⟨(R u85 Z1107 85),(R u121 Z2100 121),Z3395,Z4113⟩⟩,⟨⟨(R u1 Z90 1),Z1500,Z2420,Z3786⟩,⟨(R u12 Z517 12),(R u92 Z1649 92),Z2806,(R Z3963 u20 20)⟩,⟨Z817,(R u37 Z1909 37),(R u110 Z3201 110),Z4056⟩,⟨(R u85 Z1167 85),(R (R Z2195 u44 44) u59 59),Z3500,Z4131⟩⟩,⟨⟨(R u12 Z156 12),Z1536,(R Z2537 u81 81),Z3859⟩,⟨(R (R u12 (R Z587 u10 10) 12) u44 44),Z1728,(R u57 Z2926 57),(R Z3981 u20 20)⟩,⟨Z926,(R u101 Z1986 101),(R u64 Z3265 64),Z4073⟩,⟨(R u120 Z1227 120),(R Z2273 u76 76),Z3570,Z4151⟩⟩,⟨⟨Z293,Z1559,Z2639,Z3887⟩,⟨(R (R Z697 u10 10) u46 46),Z1796,(R u121 Z2945 121),(R Z4022 u20 20)⟩,⟨(R u21 Z1052 21),Z2046,Z3319,Z4092⟩,⟨(R (R (R Z1311 u10 10) u28 28) u58 58),(R u110 Z2367 110),Z3644,(R (R (R Z1311 u10 10) u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u92 Z1435 92),Z2391,Z3724⟩,⟨Z455,Z1597,(R u101 (R u85 Z2745 85) 101),Z3946⟩,⟨(R u12 Z789 12),(R u101 Z1890 101),Z3129,Z4043⟩,⟨Z1129,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3436,Z4117⟩⟩,⟨⟨(R u1 Z104 1),Z1512,Z2426,Z3810⟩,⟨(R u12 Z521 12),(R u37 (R u1 Z1672 1) 37),(R u120 Z2837 120),Z3967⟩,⟨(R Z824 u76 76),(R u110 (R u101 Z1933 101) 110),(R u64 Z3214 64),Z4060⟩,⟨Z1190,Z2219,Z3521,Z4135⟩⟩,⟨⟨Z180,Z1540,(R (R Z2562 u52 52) u58 58),Z3864⟩,⟨(R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44),Z1751,(R u121 Z2930 121),Z3990⟩,⟨Z956,(R u101 Z1997 101),(R u64 Z3271 64),Z4078⟩,⟨(R u57 Z1242 57),(R u37 Z2294 37),Z3577,Z4157⟩⟩,⟨⟨Z334,Z1566,(R u120 (R u116 Z2680 116) 120),Z3896⟩,⟨Z737,Z1815,(R u121 Z2978 121),(R Z4026 u20 20)⟩,⟨(R u85 Z1066 85),(R u120 Z2053 120),Z3325,Z4099⟩,⟨Z1341,(R u110 Z2371 110),Z3661,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u92 (R Z1445 u76 76) 92),Z2409,Z3763⟩,⟨Z505,Z1606,(R Z2776 u56 56),Z3950⟩,⟨(R u12 Z795 12),(R u101 Z1895 101),(R u121 Z3143 121),Z4048⟩,⟨(R u21 Z1140 21),(R (R (R Z2142 u10 10) u46 46) u58 58),Z3446,Z4122⟩⟩,⟨⟨(R u65 Z118 65),Z1518,Z2435,Z3820⟩,⟨Z532,(R u101 (R u65 Z1698 65) 101),Z2849,Z3971⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1941 101),(R Z3237 u59 59),Z4065⟩,⟨(R u120 Z1217 120),Z2250,Z3539,Z4140⟩⟩,⟨⟨Z258,Z1544,(R u116 Z2583 116),Z3874⟩,⟨Z645,Z1765,(R u121 Z2935 121),Z4011⟩,⟨Z969,Z2016,(R u64 Z3280 64),Z4083⟩,⟨(R u121 Z1268 121),(R u110 (R u101 Z2310 101) 110),Z3606,Z4161⟩⟩,⟨⟨(R Z347 u69 69),Z1577,(R u120 (R u116 Z2686 116) 120),Z3905⟩,⟨Z772,Z1825,(R u121 Z3026 121),(R Z4031 u20 20)⟩,⟨(R u21 Z1079 21),Z2064,Z3337,Z4103⟩,⟨(R (R Z1365 u28 28) u59 59),(R u110 Z2375 110),Z3670,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1467 21),Z2415,Z3780⟩,⟨Z512,(R u92 Z1633 92),(R u120 Z2794 120),Z3958⟩,⟨Z807,(R u101 (R Z1904 u69 69) 101),(R u64 Z3173 64),Z4052⟩,⟨(R u21 Z1144 21),Z2183,Z3456,Z4126⟩⟩,⟨⟨(R u65 Z130 65),Z1529,(R u110 Z2474 110),Z3833⟩,⟨Z556,Z1723,(R u120 (R u116 Z2892 116) 120),Z3975⟩,⟨Z903,(R u37 Z1961 37),(R Z3260 u128 128),Z4069⟩,⟨(R u120 Z1223 120),Z2255,Z3563,Z4146⟩⟩,⟨⟨Z287,Z1553,(R (R Z2616 u52 52) u59 59),Z3880⟩,⟨(R Z670 u69 69),Z1775,(R u121 Z2940 121),(R Z4018 u20 20)⟩,⟨(R u116 (R u92 Z1030 92) 116),Z2029,(R u64 (R Z3289 u56 56) 64),Z4087⟩,⟨(R Z1282 u81 81),(R u110 Z2361 110),Z3618,(R Z1282 u81 81)⟩⟩,⟨⟨Z375,Z1584,(R u120 (R u116 Z2692 116) 120),Z3915⟩,⟨Z776,(R (R Z1843 u44 44) u52 52),(R u121 Z3038 121),Z4035⟩,⟨(R u21 Z1085 21),(R u57 Z2076 57),Z3372,Z4108⟩,⟨(R u92 Z1421 92),(R u110 Z2381 110),Z3710,(R u92 Z1421 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
