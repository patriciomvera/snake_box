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
private def s2755667 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138550545711156) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288719375) (lf 14027432081) (lf 8523735135)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12953510069) (lf 16980385997) (lf 3408169)) (node (lf 1286173) (lf 96114251527134608856825886) (lf 1053968771944571074) (lf 3539285)) (node (lf 3557138469) (lf 98531217821735768159698950) (lf 1941681) (lf 123154966773776))) (node (node (node (lf 13221601413) (lf 13087801408) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 22817710162) (lf 8523817025)) (node (node (lf 117108525670533) (lf 139653412798566) (lf 117108525670533) (lf 117108525670533)) (lf 1548349) (lf 53332690034719) (lf 3375413)) (node (lf 86441664369572614550798358) (lf 140200551768223) (lf 16040911047) (lf 3424613)) (node (lf 1368103) (lf 1925325) (lf 2023603) (lf 123155772080156))) (node (node (node (lf 7305658333200028598407) (lf 15033983072) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691421747) (lf 122609976533143) (lf 3350935)) (node (lf 47832447049751) (lf 106115557187765) (lf 123710025195679) (lf 3440961)) (node (lf 18144022470673) (lf 1597507) (lf 2056427) (lf 3309935)) (node (lf 19864535076) (lf 1941709) (lf 16443416757) (lf 123155906297886))) (node (node (node (lf 17043571204103) (lf 125358553464916) (lf 17043571204103) (lf 17043571204103)) (lf 169328817643556) (lf 6376087635) (lf 3408153)) (node (lf 18790744086) (lf 7084401006900703232156) (lf 6510338129) (lf 3539273)) (node (lf 106113677910173) (lf 55531042021381) (lf 69826438291535) (lf 3359103)) (node (lf 7315234853) (lf 16040845519) (lf 8523849851) (lf 1925155)))) (node (node (node (node (lf 1204359) (lf 13087719478) (lf 1204359) (lf 1204359)) (lf 7449468967) (lf 6107603027) (lf 14093884496544365527102)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12886393012) (lf 14295867549) (lf 3522857)) (node (lf 10537361549) (lf 106115691372719) (lf 1603340847750594596) (lf 3490135)) (node (lf 6778298373) (lf 127008023044231) (lf 1007667) (lf 15771762704))) (node (node (node (lf 1105927) (lf 125357211287616) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 14564368533) (lf 8389402689)) (node (node (lf 954848892909928580) (lf 16913358972) (lf 954848892909928580) (lf 954848892909928580)) (lf 68723570860085) (lf 69825498701903) (lf 3522869)) (node (lf 87421577519247) (lf 4362592305) (lf 16711999717) (lf 3359079)) (node (lf 3691307015) (lf 1794243) (lf 1859795) (lf 15771861020))) (node (node (node (lf 15944059559941) (lf 15436636262) (lf 15944059559941) (lf 15944059559941)) (lf 3691405331) (lf 9076770979996205891734) (lf 3514795)) (node (lf 118208171532435) (lf 139100906021045) (lf 140202833862863) (lf 3547567)) (node (lf 4362346527) (lf 811075) (lf 13429720636300764741676) (lf 3252619)) (node (lf 1433773) (lf 5436465223) (lf 16712130743) (lf 15771877406))) (node (node (node (lf 87420906365063) (lf 136353669906516) (lf 87420906365063) (lf 87420906365063)) (lf 1499191) (lf 2056411) (lf 3522841)) (node (lf 32437673631771) (lf 1564735) (lf 1585320401457250336) (lf 3293515)) (node (lf 123708011454623) (lf 125908377182341) (lf 17114718439) (lf 3211649)) (node (lf 12685025453) (lf 1712209) (lf 17114816731) (lf 100067638165556)))) (node (node (node (node (lf 1089541) (lf 125356540198966) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 14430150867) (lf 1148555360443547838)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 16644571316) (lf 1008926177527169180) (lf 3260715)) (node (lf 6936696433977169445004) (lf 140200686117039) (lf 1892455) (lf 3375457)) (node (lf 88255274414894044026257412) (lf 5436399685) (lf 1666398938913718322) (lf 86871887822876))) (node (node (node (lf 4765048839) (lf 136352327729216) (lf 4765048839) (lf 4765048839)) (lf 12953460911) (lf 52232641470535) (lf 3162371)) (node (node (lf 5838659603) (lf 139654620758136) (lf 5838659603) (lf 5838659603)) (lf 68723839311925) (lf 52232909938719) (lf 3506487)) (node (lf 7010483411371519295630) (lf 12953575613) (lf 1925227) (lf 3506535)) (node (lf 56628540137479) (lf 5436448837) (lf 16980582645) (lf 10603487262))) (node (node (node (lf 9887797121271134814221) (lf 16643981379) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12550856883) (lf 136903762043093) (lf 3178765)) (node (lf 118209782210711) (lf 139101174472885) (lf 122610245099679) (lf 3342661)) (node (lf 4362346525) (lf 1859779) (lf 15906676909) (lf 3473785)) (node (lf 1925295) (lf 7449862223) (lf 16577781975) (lf 12080021539))) (node (node (node (lf 113811198713999) (lf 125358687682646) (lf 113811198713999) (lf 113811198713999)) (lf 1396146124410372118) (lf 16980386011) (lf 3490077)) (node (lf 10404369013426501156891) (lf 69823350956087) (lf 15101272273) (lf 3211601)) (node (lf 123708011454609) (lf 5839118407) (lf 17114718383) (lf 86871082516496)) (node (lf 15906218149) (lf 5436448785) (lf 8389500989) (lf 116560312827956)))) (node (node (node (node (lf 10000343173) (lf 136351656640566) (lf 10000343173) (lf 10000343173)) (lf 16040452263) (lf 14430134419) (lf 8523849849)) (node (node (lf 99516339626131) (lf 15435915366) (lf 99516339626131) (lf 99516339626131)) (lf 12685107355) (lf 1135030265628426396) (lf 3440943)) (node (lf 52231030448159) (lf 140200551866527) (lf 1612349146651181094) (lf 3539297)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 2007219) (lf 10469531676))) (node (node (node (lf 13355835527) (lf 14228676692) (lf 13355835527) (lf 13355835527)) (lf 11879686289) (lf 1540278906820018198) (lf 3252619)) (node (lf 3691175943) (lf 68723570810925) (lf 69825364353055) (lf 3162431)) (node (lf 8191210140627843072142) (lf 12953559201) (lf 1007723) (lf 3309933)) (node (lf 100067236438150) (lf 12249124497688531337228) (lf 16980549845) (lf 10603749406))) (node (node (node (lf 112710479126669) (lf 17046683715) (lf 112710479126669) (lf 112710479126669)) (lf 33538661834789) (lf 136354006221012) (lf 3457297)) (node (lf 18790744086) (lf 103915996946589) (lf 140202699579551) (lf 3408201)) (node (lf 4362346513) (lf 6778691653) (lf 139104127590573) (lf 3219847)) (node (lf 3288703013) (lf 14027448463) (lf 3080313) (lf 14362001443))) (node (node (node (lf 1187857) (lf 136353804124246) (lf 1187857) (lf 1187857)) (lf 12819292311) (lf 16980336797) (lf 3309861)) (node (lf 120409073885339) (lf 34638307647519) (lf 1859683) (lf 3391829)) (node (lf 319523) (lf 5839052807) (lf 140203773255855) (lf 9664225296)) (node (lf 8707709976289488437388) (lf 123709085573265) (lf 16980549869) (lf 126455917625396))))) (node (node (node (node (node (lf 1106053) (lf 139650057355316) (lf 1106053) (lf 1106053)) (lf 7449485359) (lf 15101206673) (lf 8523735103)) (node (node (lf 7674566190327676371080) (lf 15033262176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16711606453) (lf 15101173917) (lf 3424553)) (node (lf 1279039888305635340) (lf 106115691405495) (lf 1876069) (lf 3359063)) (node (lf 6778363941) (lf 127008023109831) (lf 1712305) (lf 125353990062096))) (node (node (node (lf 11074183301) (lf 116561118134336) (lf 11074183301) (lf 11074183301)) (lf 4362477615) (lf 186922681647172) (lf 8523620417)) (node (node (lf 117110136348821) (lf 16643981419) (lf 117110136348821) (lf 117110136348821)) (lf 35738222026805) (lf 53332690001999) (lf 3391797)) (node (lf 86441664369572614550765582) (lf 7084410014100092207262) (lf 15503777959) (lf 3457381)) (node (lf 3691372583) (lf 1695939) (lf 2056419) (lf 125354795368476))) (node (node (node (lf 9195012228) (lf 15301640259) (lf 9195012228) (lf 9195012228)) (lf 3959857203) (lf 9076798002144061571270) (lf 3416479)) (node (lf 47832446984199) (lf 106115557187741) (lf 123710025162959) (lf 3473729)) (node (lf 35736342749213) (lf 565315) (lf 1941613) (lf 3342703)) (node (lf 19864616998) (lf 1679501) (lf 17114800375) (lf 125354929586206))) (node (node (node (lf 25840603766799) (lf 126458065109076) (lf 25840603766799) (lf 25840603766799)) (lf 12148170901) (lf 6376087579) (lf 3424537)) (node (lf 2293792) (lf 9298023808194401697948) (lf 53332689952801) (lf 3162443)) (node (lf 123705863954589) (lf 97926681115943859833552900) (lf 69826438291503) (lf 3383707)) (node (lf 7315365933) (lf 14966972559) (lf 17114833147) (lf 16643981347)))) (node (node (node (node (lf 1597575) (lf 116560447045686) (lf 1597575) (lf 1597575)) (lf 4228243471) (lf 5704933395) (lf 140203773386943)) (node (node (lf 5570224147) (lf 139653010145376) (lf 5570224147) (lf 5570224147)) (lf 136352328237236) (lf 16980287645) (lf 3162411)) (node (lf 10805813397) (lf 106115691372703) (lf 1603336999258325028) (lf 3539287)) (node (lf 55528894341157) (lf 963883583311200390) (lf 811091) (lf 136349106503696))) (node (node (node (lf 2617368583) (lf 126456722931776) (lf 2617368583) (lf 2617368583)) (lf 4362477585) (lf 14295802005) (lf 8120967233)) (node (node (lf 1237015) (lf 17046683755) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 53332689936415) (lf 3359031)) (node (lf 105014032031895) (lf 4362575921) (lf 2040039) (lf 3408231)) (node (lf 6912663591) (lf 1925339) (lf 1859763) (lf 136349911810076))) (node (node (node (lf 24740957921293) (lf 1925187) (lf 24740957921293) (lf 24740957921293)) (lf 12282405043) (lf 9076798002144061472918) (lf 3522821)) (node (lf 118209782145171) (lf 139100906021021) (lf 123710025097375) (lf 3178821)) (node (lf 6509830175) (lf 1614019) (lf 13429788191944845393964) (lf 3375481)) (node (lf 1532077) (lf 6376005711) (lf 17114783975) (lf 136350046027806))) (node (node (node (lf 113809185431687) (lf 138552693194836) (lf 113809185431687) (lf 113809185431687)) (lf 34638307581975) (lf 1794203) (lf 3293467)) (node (lf 50029859676187) (lf 35738356244535) (lf 15101321433) (lf 3342667)) (node (lf 106113677893777) (lf 954875284410613892) (lf 16040911055) (lf 3309953)) (node (lf 11879686285) (lf 6510223439) (lf 17114816699) (lf 105565196386356)))) (node (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 12819243183) (lf 14698586323) (lf 1148555359906676926)) (node (node (lf 10403111059) (lf 136354743648356) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 1135030266031145116) (lf 3309867)) (node (lf 1302559) (lf 140200686117023) (lf 61029808365607) (lf 3440993)) (node (lf 99517413499013) (lf 22012280900) (lf 2023669) (lf 98966515908636))) (node (node (node (lf 11208302727) (lf 138551351017536) (lf 11208302727) (lf 11208302727)) (lf 11879702673) (lf 52232641372183) (lf 3187075)) (node (node (lf 2080563207) (lf 139654889193596) (lf 2080563207) (lf 2080563207)) (lf 35738221912093) (lf 69825364451359) (lf 3522871)) (node (lf 8191075032088930599054) (lf 12953575601) (lf 893035) (lf 3539303)) (node (lf 88859811120685952352403462) (lf 7315529805) (lf 16712114389) (lf 98966650126366))) (node (node (node (lf 86321394720901) (lf 16644595832) (lf 86321394720901) (lf 86321394720901)) (lf 12282388627) (lf 136904298930391) (lf 3195149)) (node (lf 118209782145159) (lf 106115557073053) (lf 140202699612319) (lf 3211591)) (node (lf 6509830173) (lf 1613893) (lf 16980484301) (lf 3506553)) (node (lf 1925307) (lf 14027448519) (lf 16577781943) (lf 12214255651))) (node (node (node (lf 96217938911367) (lf 126458199326806) (lf 96217938911367) (lf 96217938911367)) (lf 1396149973036613654) (lf 15101288605) (lf 3359007)) (node (lf 87421711769747) (lf 69823350956063) (lf 15101272225) (lf 3244369)) (node (lf 864779649745649808) (lf 6912860231) (lf 16040714415) (lf 98965710602256)) (node (lf 12684992653) (lf 6510223377) (lf 1711436586065690684) (lf 117659824472116)))) (node (node (node (node (lf 13221568645) (lf 138550679928886) (lf 13221568645) (lf 13221568645)) (lf 16040583343) (lf 14698569875) (lf 8523849825)) (node (node (lf 117108525670547) (lf 15772467302) (lf 117108525670547) (lf 117108525670547)) (lf 12819325107) (lf 1826911) (lf 3178801)) (node (lf 17044242358287) (lf 105015642808479) (lf 1612345298024710182) (lf 3342691)) (node (lf 98967590576260) (lf 1695949) (lf 2056439) (lf 13087506460))) (node (node (node (lf 11208417415) (lf 14362001475) (lf 11208417415) (lf 11208417415)) (lf 12953460881) (lf 1540282755446259734) (lf 3260675)) (node (lf 5838659591) (lf 68723570810909) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 8191210140077751713934) (lf 106115557105825) (lf 1941739) (lf 3342701)) (node (lf 126455515504774) (lf 1712333) (lf 16980549813) (lf 13087522846))) (node (node (node (lf 95118293049477) (lf 17047249022) (lf 95118293049477) (lf 95118293049477)) (lf 1387141674136125476) (lf 136354476007638) (lf 3358995)) (node (lf 18790744086) (lf 139100905971885) (lf 140202699514015) (lf 3424585)) (node (lf 6509830161) (lf 5704818693) (lf 130307497500845) (lf 3391869)) (node (lf 4094042157) (lf 14966972615) (lf 2040055) (lf 15033172003))) (node (node (node (lf 44533509398541) (lf 138552827412566) (lf 44533509398541) (lf 44533509398541)) (lf 12282290327) (lf 15101239501) (lf 3211559)) (node (lf 981871590655615122) (lf 69823216672815) (lf 6913040483) (lf 3424597)) (node (lf 417827) (lf 6912794631) (lf 9372022478413690945710) (lf 13087408144)) (node (lf 1433647) (lf 14027448465) (lf 16980484285) (lf 12080472116))))) (node (node (node (node (node (lf 1204357) (lf 105565330604086) (lf 1204357) (lf 1204357)) (lf 4228243495) (lf 1728595) (lf 8523604031)) (node (node (lf 7674638256168252850316) (lf 15772418144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16711688375) (lf 16980385949) (lf 3457321)) (node (lf 1279055281669775386) (lf 106115691405471) (lf 59930162274341) (lf 3408215)) (node (lf 3557072901) (lf 118211393151111) (lf 130857723101360) (lf 126453501706256))) (node (node (node (lf 13221666949) (lf 117660629778496) (lf 13221666949) (lf 13221666949)) (lf 3288719377) (lf 186922681647172) (lf 8389599329)) (node (node (lf 117110136283269) (lf 16644923512) (lf 117110136283269) (lf 117110136283269)) (lf 68723839311931) (lf 69825498701911) (lf 3473717)) (node (lf 105014166282391) (lf 9371810785588751548590) (lf 9076870067985174806694) (lf 3506533)) (node (lf 3154436103) (lf 1794255) (lf 2056403) (lf 126454307012636))) (node (node (node (lf 9664798854) (lf 15302418532) (lf 9664798854) (lf 9664798854)) (lf 3557187603) (lf 8191327264458147414166) (lf 3449251)) (node (lf 84023517546408279781031942) (lf 139101174472891) (lf 140202833862871) (lf 3506497)) (node (lf 53328528793629) (lf 581699) (lf 68726792429645) (lf 3482023)) (node (lf 19864616996) (lf 15906480269) (lf 16712130791) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 14227955796) (lf 43432789811215) (lf 43432789811215)) (lf 12685058197) (lf 1827035) (lf 3473689)) (node (lf 1269787) (lf 9298023808194401632412) (lf 6510338081) (lf 3195211)) (node (lf 106113677910161) (lf 125908377247941) (lf 13503516619794991923246) (lf 3408255)) (node (lf 90673421238059478307602444) (lf 16040714383) (lf 16980599003) (lf 16912449571)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 6107619411) (lf 1148555360443678942)) (node (node (lf 10109185075051814371347) (lf 126459138850916) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 16644489396) (lf 16980222109) (lf 3195179)) (node (lf 12684894365) (lf 140200686117047) (lf 15369543845) (lf 3211615)) (node (lf 55528357404677) (lf 1035941177349128326) (lf 811059) (lf 138548129792016))) (node (node (node (lf 2617434119) (lf 12885778496) (lf 2617434119) (lf 2617434119)) (lf 11215908654132681342992) (lf 9002984002601856041108) (lf 1729451534465302592)) (node (node (lf 2080563219) (lf 17047576702) (lf 2080563219) (lf 2080563219)) (lf 35738221977645) (lf 69825498701855) (lf 3408183)) (node (lf 122606218076303) (lf 4362575905) (lf 2040037) (lf 3424615)) (node (lf 6912532487) (lf 1053962173398220994) (lf 1728691) (lf 138548935098396))) (node (node (node (lf 42333143965709) (lf 1597547) (lf 42333143965709) (lf 42333143965709)) (lf 12550840499) (lf 9076798001593970114710) (lf 3547567)) (node (lf 100615985488007) (lf 106115557138605) (lf 140202833862815) (lf 3227973)) (node (lf 53330676293663) (lf 1630403) (lf 16980484325) (lf 3408249)) (node (lf 1925293) (lf 7449747535) (lf 17114783959) (lf 138549069316126))) (node (node (node (lf 96217938927759) (lf 139652204838996) (lf 96217938927759) (lf 96217938927759)) (lf 1396149973036711974) (lf 14698569883) (lf 3391773)) (node (lf 50029725442067) (lf 35738356211759) (lf 15101321425) (lf 3391821)) (node (lf 123705863938193) (lf 1026932878448541828) (lf 16040911023) (lf 3342721)) (node (lf 12684992677) (lf 5436465169) (lf 16846119099) (lf 12080144436)))) (node (node (node (node (lf 1170973288927690757) (lf 12214689846) (lf 1170973288927690757) (lf 1170973288927690757)) (lf 12819226791) (lf 14295916691) (lf 1148553160883421374)) (node (node (lf 14161240211) (lf 138553766936676) (lf 14161240211) (lf 14161240211)) (lf 4228358203) (lf 1135030266031079580) (lf 3326251)) (node (lf 34636831121431) (lf 105015911309471) (lf 61029808136231) (lf 3490145)) (node (lf 125906229502117) (lf 22012362822) (lf 2056437) (lf 100066027552796))) (node (node (node (lf 13355786375) (lf 139650862661696) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 1540282755446358086) (lf 3195139)) (node (lf 3691241495) (lf 68723839311901) (lf 69825364418639) (lf 3277117)) (node (lf 8191210140627843104918) (lf 12953575585) (lf 909419) (lf 3178861)) (node (lf 127005875364007) (lf 7315497029) (lf 16712114357) (lf 100066161770526))) (node (node (node (lf 95117487743109) (lf 16912449603) (lf 95117487743109) (lf 95117487743109)) (lf 837769598330101906) (lf 136904298930389) (lf 3326221)) (node (lf 819742003734659206) (lf 139101174472877) (lf 140202699579599) (lf 3227975)) (node (lf 53328528777233) (lf 5704884293) (lf 16980484269) (lf 3539321)) (node (lf 128655344124076) (lf 14966989007) (lf 16577650871) (lf 12885426211))) (node (node (node (lf 113811198828687) (lf 14362173526) (lf 113811198828687) (lf 113811198828687)) (lf 11437260579116744491030) (lf 16980336853) (lf 3440927)) (node (lf 102815008792731) (lf 34638576148511) (lf 15101206689) (lf 3293521)) (node (lf 1008911880453079196) (lf 5302181895) (lf 140203773452495) (lf 100065222246416)) (node (lf 15906349229) (lf 12396644407632502292496) (lf 16980599021) (lf 123157382692916)))) (node (node (node (node (lf 10000375941) (lf 139650191573046) (lf 10000375941) (lf 10000375941)) (lf 16040452239) (lf 1744981) (lf 8523849793)) (node (node (lf 117110136283283) (lf 136354877866086) (lf 117110136283283) (lf 117110136283283)) (lf 12819325083) (lf 53332690034775) (lf 3211569)) (node (lf 52231030431771) (lf 140200551833775) (lf 1612349146650951718) (lf 3375461)) (node (lf 125355869642884) (lf 1679555) (lf 2023651) (lf 116558702215196))) (node (node (node (lf 13355901063) (lf 14362894422) (lf 13355901063) (lf 13355901063)) (lf 864788446912544912) (lf 12617996332616565440534) (lf 3293443)) (node (lf 5838921751) (lf 68723570745373) (lf 123710025195735) (lf 3350935)) (node (lf 1318945) (lf 12953460897) (lf 1958123) (lf 3211631)) (node (lf 3288653861) (lf 1679557) (lf 16443547861) (lf 116558836432926))) (node (node (node (lf 918828892453707908) (lf 117661971955796) (lf 918828892453707908) (lf 918828892453707908)) (lf 169328817643570) (lf 136354476007636) (lf 3277079)) (node (lf 18790744086) (lf 139100905971869) (lf 8265145767599913156766) (lf 3457353)) (node (lf 6510092321) (lf 6778560517) (lf 9298226494919463764140) (lf 3416479)) (node (lf 7315267629) (lf 16040714439) (lf 2040025) (lf 15301640227))) (node (node (node (lf 44533509529617) (lf 139652339056726) (lf 44533509529617) (lf 44533509529617)) (lf 105015642742935) (lf 16980386005) (lf 3227943)) (node (lf 981886983818403986) (lf 69823216672799) (lf 106993846205060452603936802) (lf 3473749)) (node (lf 811043) (lf 56630687948871) (lf 1958125) (lf 116557896908816)) (node (lf 3288719399) (lf 15101206733) (lf 1139548161054703804) (lf 15772057652))))) (node (node (node (node (node (lf 1597573) (lf 12214362166) (lf 1597573) (lf 1597573)) (lf 3154436111) (lf 5839167571) (lf 69827243532351)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711688373) (lf 16980287693) (lf 3506473)) (node (lf 1279055281669775372) (lf 140200686117051) (lf 1603340847750594628) (lf 3473751)) (node (lf 6778429477) (lf 127007486173319) (lf 1007715) (lf 9664552976))) (node (node (node (lf 13221798021) (lf 123158187999296) (lf 13221798021) (lf 13221798021)) (lf 4362477613) (lf 22817710148) (lf 8389599297)) (node (node (lf 810733704834072708) (lf 16912449643) (lf 810733704834072708) (lf 810733704834072708)) (lf 33539064504349) (lf 53332690001951) (lf 3506485)) (node (lf 122606352326807) (lf 1581121) (lf 1892581) (lf 3539301)) (node (lf 6912598055) (lf 1925327) (lf 2056371) (lf 10469859356))) (node (node (node (lf 9664798852) (lf 15435874371) (lf 9664798852) (lf 9664798852)) (lf 3959873587) (lf 9076798002144061571222) (lf 3482023)) (node (lf 100615985488019) (lf 103916399665309) (lf 123710025162911) (lf 3522881)) (node (lf 2214846481) (lf 680003) (lf 68726792429613) (lf 3359091)) (node (lf 10994736881380318609442) (lf 1695823) (lf 16712130775) (lf 10604077086))) (node (node (node (lf 9961593105863934074886) (lf 15772319828) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 9002857884217955877012) (lf 1794259) (lf 3490073)) (node (lf 17044376608787) (lf 9298023808193998979228) (lf 6510223393) (lf 3244363)) (node (lf 123705863954577) (lf 125907840311429) (lf 13503584176538449985582) (lf 3178881)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 16980598971) (lf 17046683683)))) (node (node (node (node (lf 106662426886276) (lf 123157516910646) (lf 106662426886276) (lf 106662426886276)) (lf 91277957943850287122137102) (lf 5839151123) (lf 1148555360443678910)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 16644571318) (lf 1135030266031145164) (lf 3244331)) (node (lf 10537312397) (lf 106115691307167) (lf 9003074083391570215076) (lf 3318163)) (node (lf 55528894275589) (lf 1035945575395639430) (lf 679987) (lf 139647641436176))) (node (node (node (lf 4764917767) (lf 15772155968) (lf 4764917767) (lf 4764917767)) (lf 106114751783057) (lf 1761367) (lf 1729450434685042752)) (node (node (lf 3691175955) (lf 138555109113976) (lf 3691175955) (lf 3691175955)) (lf 35738221977629) (lf 69825364451415) (lf 3473719)) (node (lf 105014031999119) (lf 11806208975238779502624) (lf 16644882660) (lf 3457383)) (node (lf 56628540203047) (lf 1679437) (lf 9224480056518695862450) (lf 139648446742556))) (node (node (node (lf 9887797121270329483268) (lf 1925315) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12148170899) (lf 123709622509781) (lf 3383707)) (node (lf 118208171532423) (lf 106115557138589) (lf 140202699612375) (lf 3293509)) (node (lf 2214830097) (lf 1728707) (lf 15906676941) (lf 3449251)) (node (lf 1532079) (lf 7449731143) (lf 17114783927) (lf 139648580960286))) (node (node (node (lf 113810124972175) (lf 123159664394326) (lf 113810124972175) (lf 113810124972175)) (lf 1396149973036711958) (lf 15101288661) (lf 3440925)) (node (lf 50031738740763) (lf 35738356211743) (lf 15101321377) (lf 3178833)) (node (lf 123708011454621) (lf 1630279) (lf 17114718415) (lf 85771570872336)) (node (lf 11611185293) (lf 6510223437) (lf 2072701) (lf 13087703092)))) (node (node (node (node (lf 9463472261) (lf 15772074038) (lf 9463472261) (lf 9463472261)) (lf 11745419407) (lf 14698602707) (lf 9408965512754617893054)) (node (node (lf 7748434236364146507923) (lf 139653278580836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819341499) (lf 1135026967093543068) (lf 3391789)) (node (lf 52229017165847) (lf 140200551866551) (lf 1612349146651181126) (lf 3514795)) (node (lf 125905692565637) (lf 22012362820) (lf 2007251) (lf 105563585773596))) (node (node (node (lf 11208351879) (lf 14227767363) (lf 11208351879) (lf 11208351879)) (lf 12953460909) (lf 1540282755446358038) (lf 3227907)) (node (lf 5838725143) (lf 33538661785629) (lf 69825364418591) (lf 3326269)) (node (lf 8191210140627843104910) (lf 12953559217) (lf 876643) (lf 3244397)) (node (lf 127005875298439) (lf 7315496973) (lf 16980549861) (lf 105563719991326))) (node (node (node (lf 95118293082253) (lf 16913031292) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 123159866687700) (lf 3293455)) (node (lf 963857191810515078) (lf 139101174472861) (lf 122609976598687) (lf 3375433)) (node (lf 53330676293661) (lf 6778626117) (lf 15906480301) (lf 3187075)) (node (lf 1417261) (lf 16040730831) (lf 2039929) (lf 1597475))) (node (node (node (lf 927837190414786694) (lf 15772336214) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819292339) (lf 14698586269) (lf 3178789)) (node (lf 120407194837147) (lf 69823216705591) (lf 1013431976446263456) (lf 3375445)) (node (lf 303139) (lf 6912925767) (lf 140203773452463) (lf 105562780467216)) (node (lf 15906218125) (lf 15101206735) (lf 16980598973) (lf 125356405981236)))) (node (node (node (node (lf 11074117765) (lf 12885450816) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715618958) (lf 186922681647172) (lf 8523817057)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 9224227824150620029082) (lf 69825498701915) (lf 3244337)) (node (lf 52231030431767) (lf 140200551833759) (lf 15504007367) (lf 3391845)) (node (lf 125356406513796) (lf 1794253) (lf 2023635) (lf 117658213859356))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 119311441649815) (lf 3326211)) (node (lf 47832446984211) (lf 95509714830349899919622172) (lf 140202833862875) (lf 3375425)) (node (lf 2214846493) (lf 869299194305052832) (lf 1925347) (lf 3285391)) (node (lf 162730942447652) (lf 13758931085) (lf 16443547829) (lf 117658348077086))) (node (node (node (lf 1171471) (lf 123159530176596) (lf 1171471) (lf 1171471)) (lf 169328347856932) (lf 1794139) (lf 3375385)) (node (lf 2293782) (lf 139100905906333) (lf 1843297) (lf 3490121)) (node (lf 88521357631633) (lf 55531042086981) (lf 1957999) (lf 3441021)) (node (lf 4094009381) (lf 13893165199) (lf 2056315) (lf 15435874339))) (node (node (node (lf 10035389090458612408334) (lf 125359358771296) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 9076653868811560468630) (lf 15101239453) (lf 3375401)) (node (lf 981886983952621714) (lf 69823216607263) (lf 15504023779) (lf 3490133)) (node (lf 1351717) (lf 56630687883271) (lf 1958065) (lf 117657408552976)) (node (lf 4228259887) (lf 123709085556881) (lf 2089087) (lf 136351522422836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10d245ac3770869 0x1eaa1bec37d0946 0x101c21b48b78916 0xc1c18881d49173) (w 0x22ee3ae871e860f 0x197c32787030875 0x22fe25388bd81c2 0x110a460c24104b9)) (q (w 0x1c0a461c5cd09aa 0x163413848c58ec6 0x192439786b10a36 0x10ec38387090c8e) (w 0x1aaa323c3770356 0x232632f88c78ec6 0x232e12080dd04de 0x9b23adc75d0eb5))) (q (q (w 0x1a3c0e382fb0346 0x233600086370c72 0x1832467c0bd01b9 0x197a468c59f0b4a) (w 0x38421b88d3918a 0x132c26083ac91ab 0x23662c7843691af 0x30446dc24104dd)) (q (w 0x237e203842091bb 0x1d82470c5cd088d 0x26408847618ec6 0x167c22548e381e6) (w 0xabc12e4445888a 0x3f22cfc58f0897 0x2182472c25304a2 0x22ba473c86b0a9a)))) (q (q (q (w 0x1f32474c5b50b76 0x23ae444883302d2 0xc3e182830f03a9 0x19b2476c4fb0a2d) (w 0x1d8c37b466d8eba 0x5a441847038e06 0x1642477c8870f96 0x23822c8c64f0e8e)) (q (w 0x1fc4401841109b2 0x18423a3c7f30f66 0x23ce26c88f18626 0x23d639787450e0d) (w 0x142a47bc8c70d41 0x1d7437c48f98b16 0x1c5638b871491f7 0x23f632186a304bd))) (q (q (w 0x111a47fc74f0df5 0x178c2fe4901898e 0x241646386be9207 0x241e433830710d9) (w 0x81e105820704d9 0x21f2105c24104bd 0x2002484c5c30b8e 0x17f2485c5b50b62)) (q (w 0x19c2486c5990b4e 0x16e443446498c92 0x16e43f846718b62 0x1c3c374490f8b76) (w 0x24460e383990d26 0x19bc32286fb084d 0x190434a41038206 0x1d743a64645838e))))) (q (q (q (q (w 0x163428546958d46 0x79e0f381d48df7 0x3a489c75d0d45 0x1c5c353485390a6) (w 0x97c48bc6ff122b 0x1bf248dc4231233 0x142c21187230e8a 0x247e18b81d4923b)) (q (w 0x1bfa490c58f0849 0x131c22246ff8e2e 0x24963b187289247 0x1a4c0e349278e3a) (w 0x1eee3dd800e8d27 0x16ba494c74f0ebd 0xbc4136492b84c6 0x1a8c3ae8680925b))) (q (q (w 0x24c62f685ae925f 0x1b6a499c58f04b9 0x178c30646db8e9e 0x24de3a48636926b) (w 0x75249cc0010d1e 0x1d3c341493b85b6 0x24ee164893a8d07 0xe6400089370dcd)) (q (w 0x24f62528434926f 0x24fe37c875d0db1 0x20a4a0c24104d9 0xb7c0ea494380b2) (w 0x61c28542cb8596 0x4cc14e8324928b 0x190431f43258272 0x19443ab86e28c7f)))) (q (q (q (w 0x162c28346418732 0x190c37c871f083e 0x1c7e12885ae8ca3 0x1ac44a3c7170e11) (w 0x252e0c381be9293 0x16ba4a6c58b0845 0xd64414494f8bca 0x254e150833e92a3)) (q (w 0x7524aac4070869 0x252413849578bd6 0x22fe05b88be92b3 0x19a236fc7170dbd) (w 0x256e07186698c9a 0x1d7a4aec359083d 0x18dc000475f91fe 0x198407146378c72))) (q (q (w 0x23fe142881c8c73 0x101c21087031279 0x257e2c78420927b 0x3d409a496184be) (w 0x259620b893092c7 0x1d0a4b3c3590fed 0xd6440849698c8a 0x1a26326868892d7)) (q (w 0x1aa2359c64d0d65 0x24e40e3464d8c9a 0x1a3e34781c68d53 0xe6249cc58d04d9) (w 0xb040ea46e78dce 0xb6416381d48583 0x25b615788c0858f 0x1a8e351875d0cc1)))))) (q (q (q (q (q (w 0x1a024b7c8bb0db1 0xbf446549719176 0x188c3f54973816a 0x1b763a286dc92eb) (w 0x24fc21149778cca 0x25ce0a5897292f3 0x25ee32186f9084d 0x1e5a4bec0b504e5)) (q (w 0x3824bfc15d02a6 0x23ec33049819192 0x18cc31880009307 0x18ce14288328c63) (w 0x10824c2c2fd12f9 0x1a12321c6430df2 0x261e33286858e8a 0x233e46788d30871))) (q (q (w 0x20ca4acc9590871 0xc3430749898c46 0x2636055843a9317 0x255a4c7c64d04bd) (w 0x260c06e49578a82 0x3824c9c4211323 0x52c45f49958172 0x198e3a78662917f)) (q (w 0x9ca4cbc251053d 0x178c307499985de 0x2094142880c9337 0x267e05b87b4933b) (w 0x97a4d0c62310d9 0x269607189a38d46 0x9c24d3c1870381 0x212327c64f0d56)))) (q (q (q (w 0x245412e49a980ae 0x19b433049158cce 0x25dc07049ab820a 0x26be11c8084935b) (w 0x26e04d80f3012d 0x1aac4d8c7630cfd 0x26ce04881328d57 0x1da4dac411088d)) (q (w 0x252421c4077842e 0xb34160427584ea 0xb8c0e582e68583 0xb9e47b825c85c7) (w 0x111a47bc4110859 0x1634284494989b2 0x26044be49b784be 0x26ee17889b9816a))) (q (q (w 0x70c4dec98701c5 0xddc25b843a937f 0x270e2c585169383 0x1b404349c58872) (w 0x3a40758910938f 0x272e2bb81d49393 0x1c8249fc93f072d 0x130c22147219252)) (q (w 0x105c25e84429253 0x32c20c8448939b 0x32c42949cf8baa 0x36e05580da93a3) (w 0x175418684c50c21 0x1c0e381842093a7 0x22a416049d59172 0xb4c0ea49d785a2))))) (q (q (q (q (w 0x133430842c38586 0x276e1a9850e93b3 0xe4a4eec75d0e55 0x158c488496f92de) (w 0x162c28d49df8ac2 0x278e23580fc93c3 0x163438b87310a35 0x9d621c82750e12)) (q (w 0x1c26212875f0be5 0x60c2f987210a11 0x1c5c39247218a8e 0x27962a185fc8ebf) (w 0x1eca4f3c52d1021 0x235e3f787fd11ae 0x1be2397c7450e5d 0x259c21146f993ba))) (q (q (w 0xfdc27b49dd880e 0x27ae26384f693d3 0x13da390c2bd0e41 0x1ca24f6c3f70986) (w 0x18c35447299362 0x48c07480e700c2 0x1492073c1410242 0x1d1439149b186de)) (q (w 0x27be036821e8e47 0xa7a4f8c36f0a35 0x113c4da49f381ea 0x27d601d81b8936b) (w 0x17f24fbc21504fa 0x186443549f98a9a 0x79e10981e693f7 0x172c29285a30c1d)))) (q (q (q (w 0x27fe2b4860c93fb 0x272231fc63f0001 0x50408281070096 0x280e0d5889c9403) (w 0x2802502c4c50889 0x19403189c9057a 0x19bc33a81230242 0x186440e40638282)) (q (w 0x16542c9898a80cb 0x19d603681388cdf 0x183a48fc31d123d 0x13ec28c4a078abe) (w 0x238626288e09413 0x1b1a505c9790725 0x13ec28d46c78d92 0x183a507c377141b))) (q (q (w 0x1d7c3334a1192ae 0x1cb63a7872c8ebf 0x1d3e16a82c503a9 0x275227fc4ff0a1d) (w 0xad43ca49d5880e 0x15c44ab4a139036 0x1e9250ac6150c22 0x206a50bc89f056a)) (q (w 0x143a50cc7cd0182 0xc643084a1b8b46 0x185250ec95703aa 0x204a309c6130b36) (w 0x225230ac7c50182 0x7bc0ce4a1f86b2 0xdc03b401f803e 0x15ee29e857a80ef))))))) (q (q (q (q (q (q (w 0x14021c6c34d0719 0xd341c5450186a2 0xdae1a5836a8717 0xe3a1b6c34b06d9) (w 0x14ec2ae438f869a 0x152e299854a8abb 0x6ca2a4c5330a91 0xd0c1b141b382f2)) (q (w 0xe061a2838086c7 0x15922b3c5350acd 0x14dc27e45658a6a 0x6460bb819089fb) (w 0x26624e0c0b71381 0x5244dd4a218182 0x277e29a89de9377 0x2466c1771199))) (q (q (w 0x18d4000463d8c7a 0x631d80008c6b 0x23200ac64b0029 0x1a2c0e3408d8cb6) (w 0x192e34681c68c77 0x7920e3c691038d 0x1a6410741e58d2e 0x196e3718398841f)) (q (w 0xe62345c6e50731 0x1bac1cc468d8dd2 0xee637683b88733 0x19ca27ec71b09f9) (w 0x1d8c04646738ec6 0x7963ae81e4811b 0x19621dcc75d0771 0x1c5c33346598e8a)))) (q (q (q (w 0x5636480148ccf 0x18ea348c7570d71 0x1d5c32d463b8eae 0x194e3ac86528cb7) (w 0x192a31ac7590c69 0x1d64345464b8eb2 0x19f63a4867c8d17 0x1b5234bc7490d99)) (q (w 0x1cfc00046998e92 0x71e39f81c68003 0x19aa32bc70f0cad 0x1c3c367466b8e1e) (w 0x1b2638786f48d73 0x1a3231ec70f0c79 0x1af435b468d8e1e 0x195635e86548d6f))) (q (q (w 0x3a35ec84f001d 0xd3c00743a38746 0xd2e1a5800e869f 0x3a366c7d7001d) (w 0xd0400746cf909a 0xd361a6800e8683 0x3a1a8c351001d 0xea4007439d873a)) (q (w 0x1b56422800e8753 0x3a371c839001d 0x215c00746e59042 0x1bae42d800e8dd3) (w 0x3a376c83d001d 0x212400746f59012 0x1c5e420800e8e1f 0x3a38dc7ef001d))))) (q (q (q (q (w 0x1e6c007473f8ef6 0x3600683ac801f 0xeb2003c0070759 0x5f427e400b8016) (w 0x13f60c389b6875b 0xbbc46e8905065d 0x91412186a88e8b 0x98412e81850e93)) (q (w 0x2c00688528eaf 0x9ba3acc8a5000e 0x2a3aec2ef0182 0x9723b1c4bf0992) (w 0xed4488477b8d2a 0x1424285853303ba 0x1f5e1bb87f88f37 0x24d4308821b0645))) (q (q (w 0xde431b47ef8bc6 0x202621b843b081e 0xd5c02683f10771 0xd6444b43b98a8a) (w 0x189c31088b29043 0x1d1615787449073 0x24da41ec0ab0891 0x109a420c40b0812)) (q (w 0x212607188459306 0x244c47d892104b9 0x69c0d686a8909b 0x213e2f186108d53) (w 0x8d611a822f03a9 0x1e6a42bc0af0c6d 0x28223cdc58d048e 0x9344f9485b8356)))) (q (q (q (w 0x38413581c2920b 0x157c24d860c84d7 0x106406480969243 0x25e04c80f3049e) (w 0x3ce344866904d5 0x606280010cb9 0x18fc12380af04dd 0x60c0d481a30c8a)) (q (w 0x3160e281c30312 0x2bc135c24904dd 0x26de14088188cbb 0x213a511c6850ea1) (w 0x213a512c5cd09b2 0xc4c3da4a278b9a 0xc343e74a29903a 0x1d62514ca290616))) (q (q (w 0x289c1f08a2b899e 0x9ba516c5cd1336 0x231c2108a2f8b1e 0x374330865f11f6) (w 0xc4c5134a31816a 0x2d40704a3389b2 0x28de0d5851a946b 0xf045164a3989f6)) (q (w 0x13443ac4a2d9206 0x343724a3b89ae 0x1e6a51ec0070016 0x5dc0e0479b837a) (w 0x29063448a3f82f2 0x9c2521c359072d 0x2c3754a458352 0xcfa523c8ad000e)))))) (q (q (q (q (q (w 0xa043ca4a498626 0x1f72525c15312fe 0x2e442b47dd8a12 0x293606887b690af) (w 0x1aea527c0b504dd 0x1aee14a8301038e 0x214a528c4770eb1 0x2742529c0c9019e)) (q (w 0xd0c20f49d181a6 0x15544814a55868e 0x15541838a2694af 0x15541834a599206) (w 0x29760b08a4894b7 0x14cc32d87350a95 0x298624587bc94bf 0x1a6a531c1dd14bd))) (q (q (w 0x1bba34dc22d0c76 0x7742a546ef8cb6 0x299e24587ae94cb 0x24d24f7c31b13dd) (w 0xc7c4274a698ad2 0x29b633480e094d7 0x296640e881714b1 0x29be1a283430725)) (q (w 0x146a538c5370a11 0x29243da4a738b1a 0x29d61678281103a 0x29de0ff81fd04e5) (w 0x292253cc1ff04d9 0x29744364a7b82ca 0x20d253ec7bd0f3a 0x146a53fc7b709b2)))) (q (q (q (w 0x199c0714a81805e 0x2a162ec87531507 0x2a1e10181fd1411 0x176428487230ea1) (w 0xd7c4204a8989f6 0x2a2e52a8421084e 0x2a362c786430e99 0x2a3e2ec8a6d0ea9)) (q (w 0xb3c3d64a91816a 0xb45404a9385a2 0x2a563a685d89503 0x2a5e33387530bb1) (w 0xc7c2e684d90c21 0x1edc41a88050bc6 0x29d45254a999066 0x88454c8a85027a))) (q (q (w 0x1f3453087909497 0xc4c53388b294c3 0x2a4c19f8a6114fa 0x29d6245882294c3) (w 0x4f4530883312fe 0x29e41164a6182a6 0x299428481d9037a 0xd7c31b869f0e6e)) (q (w 0x109c2c7858b06c2 0x37c05c80af0842 0x56c5208a6114aa 0x6f633486b30442) (w 0x1a7e45984d90f99 0x187c47d81bd1509 0x17643aa874d1176 0x296a0dec62b0c4a))))) (q (q (q (q (w 0x289c39bc9030a76 0x13ec2834a5b8b76 0x18ac0de8a4a94c3 0x2a120dec61f0c4a) (w 0xb444814a4b8296 0x3437a4a798b76 0xf0426a80070016 0xb444818a5908ca)) (q (w 0x201440e88170b76 0x1d442ec4a599036 0xa043ea4a7d8d0a 0x6f652581bc9537) (w 0x2a7605c80af0c69 0x14cc53286450e75 0x1a7454e827094cb 0x2a7634d822d048e))) (q (q (w 0x296652c82811531 0x8060ff82010245 0x1a7c54fc5690c25 0x216a550c8b3113e) (w 0xc4c55086130abe 0x2a8645987cd0d3e 0x29c2551c31f0f99 0xfac1ca4a718a66)) (q (w 0x2a9e1f98396954b 0x1082554c61f112d 0x2c36a408b8116 0x133c555c007001a) (w 0xc1c4cd884f07c2 0x173448185530aaa 0x225444b85bb05a2 0x2ab644886250c3e)))) (q (q (q (w 0x6f60de862b1052 0x712557c5690c2d 0x199c06e4ab18312 0x2ad605286e89567) (w 0x70a55bc61f1069 0x71255cc6650d0a 0x1d4a55dc0e3130e 0x29f40e24abd8dbe)) (q (w 0x2b0611881d4957f 0x28f2561c0d104fd 0xecc3284a3d905e 0x18944194ac58762) (w 0xb4452d4ac78c56 0x1f3434f88f094b7 0x29f40e148f19166 0x2b2e533886c9593))) (q (q (w 0x2b141f58031126d 0x290c1c984090816 0x23ec36f81c3083e 0x1d543a687530d12) (w 0x8ec3c7403186b2 0x29542998030959b 0xd643a688fb0ca2 0x14cc29b85068063)) (q (w 0x2b4605a8270959f 0x1d42569c56f1269 0x2b562ec87518e5e 0x2b5e2dd82db14ad) (w 0x24ec56cc3c11205 0x119426a8571147a 0x16ec4178a151336 0xa3a56dcad70b9a)))))))) (q (q (q (q (q (q (q (w 0x20d456b8adb123e 0x18ac30f8ac7105e 0x2c00687ba95b7 0x136429d83c1000e) (w 0x296c481846509aa 0x10b252dc2d10b76 0xc45654add8696 0x24945588aa114b6)) (q (w 0x1d543a586891482 0x6f43128a590bb2 0x2a140a5815d02a6 0x424042403195b6) (w 0x2c26b83fb0266 0x212084c0cf00d2 0xf9a0dec06f07f6 0x1bc1fd856b0706))) (q (q (w 0x187c0184a4189ae 0xc431588288063 0x285411b833e94b3 0x152252dc31302c2) (w 0x7e2550c68d0e72 0x1b9a565c0570aaa 0x296256dc3810d32 0x24ea018c031155a)) (q (w 0x89c3494a598ae2 0x216c4394aad8446 0x157c2b4880d15bf 0x21dc4278935123e) (w 0xc4315882495c3 0x172c2af8ade95c7 0x1bb256fcae10c26 0x21dc00680070016)))) (q (q (q (w 0x203456a8ade95c3 0x21dc56b83070502 0x1d5405a8a6c95bf 0x183c2e785d9101a) (w 0x2b8426d856f0f7e 0xc1c1e08adf08ca 0xb442f18ad71206 0x21dc312887b0b76)) (q (w 0x187c43e4a6d90e2 0xc45718a6d15bf 0x8ec52e8ade94db 0x20943df877f059e) (w 0x5740a5815b0f3e 0xc60188a6d02a6 0x20c2536c09f0221 0x184256fc0310c52))) (q (q (w 0x2b8e2f18ad7123e 0x282a572c4110899 0x111c222840506de 0x2b9e434845d06b2) (w 0x247c4cd8a591459 0x23a445788a515ae 0x1d6252cc28f0baa 0x22c2574c48d08f2)) (q (w 0x2b7c52c8aeb8c46 0x2966018883110f2 0x27dc13985251405 0x183430985a305d2) (w 0x15a442d889c9407 0x113439e85671406 0xe541ab836f0d16 0x249436e8a77072e))))) (q (q (q (q (w 0x38432f8665118e 0x228c05a84a10956 0x126c45885cd10a2 0x184c2b4852e9407) (w 0x138450187cb0626 0xa0440c88930822 0x290a501c49b1162 0x2ac27080e112ee)) (q (w 0x137c501886915ce 0x126c45885cd1126 0x280e1838a1492ef 0x6ac0d4835715b5) (w 0x1b740e18397072a 0x12ac07086650d0a 0x70a250c0b50942 0x6ac42d8adb8e52))) (q (q (w 0x2b7e2af8569113a 0xc4c3e584e10941 0x228c4bb8adf0c26 0xa0440c889310a2) (w 0x296445888790936 0x161c2f944a18062 0x7740ec81db0a12 0x1a2a4bbc75b1176)) (q (w 0xbd434e812101de 0xfbc4bb869b045a 0x80427483f307d6 0x197c33186730e26) (w 0x3be05a80e10cc2 0xfcc398871509d1 0x22740b2878b10b6 0xb342af8569067e)))) (q (q (q (w 0x13641898a030c26 0x1f8c11080ef0f96 0xc9c42888a51146 0xa0440c85cd1126) (w 0x8c41838a1081df 0xe0c2924121846e 0x155c2d185e90eb2 0x17344528a030c1a)) (q (w 0x13541e087588403 0x22742c28201099e 0x13a40d081ab07d2 0x198c34287130386) (w 0x173456f81210cca 0xc4c3094201914a 0x38405a87cb09b2 0x224c0778adf0402))) (q (q (w 0x28b2077c2811032 0x23a41688ad7060e 0x22c425080ef115e 0x29640188879114a) (w 0x8061ae839281df 0x6ac28589710381 0x186c077422d89f6 0xd741ab89368943)) (q (w 0x38c33286dd072e 0x228c3f180af0172 0x1e6a34ec89310a2 0x231c139826f14ee) (w 0x384330865f1176 0x21443f186050d3a 0x3bc254849f136e 0x1e6e018889314b2)))))) (q (q (q (q (q (w 0x1d64221848708b9 0x1794297856b0a42 0x17f42c2859b0b4a 0x59419f830f0aaa) (w 0x1e6c1f483f30f16 0x21e445284df0442 0x128445782d111d2 0x12b43e5849b14b2)) (q (w 0xe623cdc03101de 0x1b74062839706ae 0x197c33288c70d0a 0x1f8c302869d01c2) (w 0x12a444988511146 0x26dc3cd84e1093e 0x3160188a5901de 0x1c6224fc1ab0381))) (q (q (w 0x1592254c4e912b6 0x19c30486570e82 0xac0d581a30b12 0x1d84091898504de) (w 0x38432f8673118e 0x2122015c2fd016a 0x1596434806786b2 0x14bc2b58759090e)) (q (w 0x15542fe85850bca 0x1f2c0b2833f061e 0xfac3c5823b0056 0x206425483e907e6) (w 0x23a416880c50502 0x229407784a1115e 0xae52c80311126 0xcfa062c98104e5)))) (q (q (q (w 0x146a077c23b02ca 0x6ac27d885b079e 0x159c0c18968879f 0x216c0e0824705f2) (w 0x24943428ad104e6 0x2d432f8665118e 0xdbc22244a18356 0x261232bc0ab0953)) (q (w 0x1a7605a80e11192 0x29423a0c61b115d 0x14c04247618912 0x42403783fb0746) (w 0x22943b0848908ee 0x2123cdc23b012e 0x4a424788c98776 0x27c029811108d6))) (q (q (w 0x137c2f78ae714a6 0x22ba474c2cf1126 0x174452088e915d2 0x27c249bc79b0476) (w 0x294c37b8445124a 0x1684133809f084e 0x117416788e90b26 0x13ec434835909be)) (q (w 0x2b2c18748e99126 0x5fc47488af067e 0x24dc44e81ab045a 0xd6411d82cf114a) (w 0x1e6e449879b10d2 0x1a40968a6d0085 0x16420080850112 0x8ec167879b1476))))) (q (q (q (q (w 0x20c43e589b70f16 0x5740a5815b0f56 0x21e4015813d02a6 0xef41b6402b8062) (w 0x1404e8031885a 0x1e6e2f385fc825b 0x289c49a821b1439 0x18a443548e995ae)) (q (w 0x1d7e3af80e2926f 0x199434283290385 0x24ec2aa85fc92d3 0xf406a497183aa) (w 0x4b44bbc4470886 0x171c2da841108a2 0x2846314881a93e3 0x2122516c6231039))) (q (q (w 0x29464058a4192d6 0x2966015828313e2 0x1b7421683530725 0x3841a68665014a) (w 0x110c05580cf06de 0x1044228812d088e 0x2842536c5c70b6a 0x171c516881711d2)) (q (w 0x6960d281c294ef 0xac1418a7714b1 0x29de141880494b3 0x284252cc02b14b2) (w 0x10b413185af0bc6 0xef4003836c84c7 0x14ac28082631423 0x205c2e384cf09aa)))) (q (q (q (w 0x28b42da841108a2 0x28442164263900a 0xa0c1318a509423 0x27c2131c02b14b2) (w 0x28b613489f194da 0x6ac52cc52b10c5 0x38432f88c704e6 0x1cca536c2ef016a)) (q (w 0x2b7e1368acb8d66 0xb1c573c3211429 0x23a449b4aed85b2 0x171c53687bd10ce) (w 0x24de0158a2d1342 0xac49b89f11045 0x228249bc26304d2 0x3452349a18a56))) (q (q (w 0x26e43e149f1915a 0x225c51388e905d2 0x22443148623112a 0x14ac4464a2d8b8e) (w 0x19c5168a6d8356 0x11e451e4a2d8056 0x2bc64a8884895df 0x24de1318937145a)) (q (w 0x28b643684d90f79 0x28b24dfc329137d 0x14ec4814af38c46 0x121c1c68a470016) (w 0xf6c34f82650a56 0x112423286290c46 0x1044228842d025a 0x31405580b515e6))))))) (q (q (q (q (q (q (w 0xd4c2e385b5137e 0x3841b7883c84cb 0x1a1c37086670726 0x104422881c301e6) (w 0x171c1778329145a 0xe4c4ad86e081e7 0x1044228844906de 0x31405580b5145a)) (q (w 0x171c132862301e6 0x13643e140f38056 0x99617882ef112e 0x14042f1892b1421) (w 0x226c44f84cf09aa 0x1044228852b1142 0x6ac314862314b2 0xac2e385b501e6))) (q (q (w 0x24941e784a081e7 0x384295865f1056 0x20b43ea8a7f016a 0x135c2438a3c8653) (w 0x6ac34e87b709a2 0x186c419852b1056 0x3cc41488230652 0x3ce49b82630056)) (q (w 0x1ee2194c2ef1371 0x312250c85909b2 0x13643e180b514da 0xac0338265112e) (w 0x135c51e42658c46 0x994578483d89a2 0x3ce131893701e6 0x13ec0d58adb0a35)))) (q (q (q (w 0x9964c380e084c7 0x8dc560492b8386 0x150430688ac926f 0x2b5c18349878a7a) (w 0x26fe08580a89373 0x3ce015828701e5 0xe02516c5770c25 0xdbc22646d38da6)) (q (w 0x20a536c0ab148f 0x14c00d806f07a6 0x20f41b68a3d0886 0x28c21683bd08ee) (w 0x171c2da841108a2 0xa1c4bf87b70eee 0x56c0a5815d027a 0x216c1018a9c8037))) (q (q (w 0x1acc34489250386 0x139c52186e10dae 0x8b40d581890306 0x29dc1ac815b02ba) (w 0x207c3ea852b1056 0x141a41ec15d105a 0x20f44114a7f9176 0x6e00d815d1052)) (q (w 0x6a41ec23b0f11 0x6e01580f3050e 0x7e133801f0221 0x1402079c09d0699) (w 0x2ac13945018a7e 0x279615089e4953b 0x183a560c419069d 0x18a443d4adb8ae2))))) (q (q (q (q (w 0x8cc036808495e3 0x15c4190860e95e7 0x6c578882495eb 0x240c2be860e95e3) (w 0x2bd44b8893b0632 0x20340d583290f7e 0x21cc57885e30506 0x57443b85b50a56)) (q (w 0xac00d88250b86 0x16d4311887c8b6b 0x99a00dc01b104a 0x2d43df442b8856) (w 0x1aae35581c08b6b 0xae01582870035 0x15161ab85450a0d 0x1ce2578ca55106d))) (q (q (w 0x6bc13646b98d72 0xf2428b4af785da 0x1cf42b343cd879a 0x21c00b80848e7b) (w 0x2bee267844295f3 0x14624ccc0b51331 0xf741c64afd8abe 0xe2a580c52115ff)) (q (w 0x2c0e01e83db0882 0x124e24c839f0925 0x214043801700b9 0xf0c087805c802f) (w 0x20c04381eb003a 0x1762d9842c803b 0x672043c5cf1335 0x7ae2fe81f10a9a)))) (q (q (q (w 0x12662c3858b0e11 0x161e2e585690241 0xe4a384cb010c19 0x150c2834b0586b2) (w 0x19040274b0789f6 0x111c1ed838c8c83 0x2c262e384190892 0x222585c0c11171)) (q (w 0x278445a4b0d80ae 0x2c3e208844893c3 0x150c588c3e90b09 0x2c561ac84269627) (w 0x202405880bb0c7d 0x146a58bc6e70732 0x170c4274b1991ea 0x231449289c49637))) (q (q (w 0x84610881ba938b 0x10e258ec0d3161d 0x51c51a4b1f817a 0x2c8e463874a9643) (w 0x974559cab30d4d 0x2c9e0a98848964b 0x372422c84501b9 0x245c12e4b2982ba)) (q (w 0x2cb62b886129657 0x2cbe30f88590622 0x1762598c13f1461 0x2cd64628b338e96) (w 0x2aba59bcb1f1075 0x172c4ff4aaf8b96 0x2ce647d8a9493ff 0x13243094b3b94aa)))))) (q (q (q (q (q (w 0xd0259fc56f167b 0x4e21a0c00d000e 0x27e25a0c4f707b2 0x2af42ec49f98b6e) (w 0x2d0e2ba8524957b 0x2d161a48345146d 0x17643a986df14dd 0x2d1e266861294df)) (q (w 0x2d262b784db0c25 0x178c5a5c2d50bf9 0x2bd25a6c5590b6e 0xc844ec4b4f8bc6) (w 0x13da5a8c5c30bc6 0x19343934b5387f2 0x2d5e46980dc96ab 0x2d6622383db0891))) (q (q (w 0x2d6e2e38451088d 0x24025abcb570871 0x904527490188a6 0xd140a988ce96bb) (w 0x10b2467c0bd068e 0x13545ad4b5f877a 0x2d8e2b7861296c3 0xe4a5b2c55f0a2d)) (q (w 0x10f25b3c7310dbe 0x114c59b443d817a 0x10f259bc347068a 0x2d7221ec347068a) (w 0x11545784b6985fa 0x2bc659b870511f6 0x1ee459bc16709ed 0x1acc3bc89990806)))) (q (q (q (w 0x6ac13187330456 0x1de64218345168a 0x111a5b5c52b108d 0x2daa5b6c443007a) (w 0x2dbe4928b6b968a 0x2db25b8c3930dae 0x2dce2e3841108a2 0x113207fc46b01fd)) (q (w 0xaec12e4b75870a 0x2de630f885896ef 0x2db2474c5cd11d1 0x2dda5bdc59b0b4a) (w 0x11fc22c4b7d8482 0xd06005834096ff 0xd025c0c54d0f35 0x1acc4c243419096))) (q (q (w 0x2e1610985849707 0x2e1e25e84c30681 0x2e261ea83d70c25 0x20dc2128b6f0ded) (w 0x201c1a1834708f6 0x2cda212ca6f10a2 0x1cbc5b54b37899a 0x2e1c41d843d0e0e)) (q (w 0x14b43bc443d8936 0x25123bcc287103e 0x14b44218b45124e 0xd0c21e87790fda) (w 0x109429588470692 0x10964038a6f10a2 0x109221ec41716d9 0x201c537885115e2))))) (q (q (q (q (w 0x1de62f189f8884b 0x27e2423c98301bd 0x2dc2537c5e305ba 0x2bc64038343068a) (w 0x2cee5788b3b10a1 0x20ec21a8a7f0e09 0x266c30985cd0936 0x210c1a083070ade)) (q (w 0x121c23a85430aaa 0xd142f1890313f2 0xd241a183471096 0x2cec41b8b790b72) (w 0x2bc44288425107e 0x187c2508b2e94ff 0x20ec33380dd016a 0x54c12e88cf0d4e))) (q (q (w 0xb5c3f687990482 0x29fc15082d10e9e 0x20fc403884b10aa 0x207c5788851084a) (w 0x2144212883f0c4a 0x17345a744a195e2 0x20fc31584a08f33 0x10965788851084a)) (q (w 0x1612250c38d0885 0x105c22348079712 0x29fe2ea827e919f 0x29aa578c2090acd) (w 0x8ac1974a6b8b9e 0x2cee262860c965f 0x6ca569c4c915a5 0xc7c13f467d8cfa)))) (q (q (q (w 0x23641384b458b9e 0x1c00686e296d7 0x24125b7c8670016 0x255c16389058632) (w 0x2dc611c823303aa 0x111422383891581 0xddc1c94ac18ba2 0x1c7e2e9871e96f3)) (q (w 0x2e1e17b82fb1221 0x29225c5c2dd0f2d 0x23c4d94a4982d2 0xa7614e80fc9367) (w 0x9ba043c91f010d 0x231c05e8b8d91b2 0x4fc06e4b8f918a 0x1d263a4825c9723))) (q (q (w 0x2bee2e6841715f5 0x29125c9c55b0a1d 0x1a4c31e80c38186 0x1ac44a388b8948b) (w 0x1f6a4a3c8dd0182 0xddc45f4b958c52 0x2e6630f87da972f 0x28fa5cdc49b0c25)) (q (w 0x2ac5474a3f94fa 0x2e7e59c8420973b 0x1d8c00680070d99 0x2b8c24084710992) (w 0x1f9c3ed87e50b9e 0x1f84310862b0c4e 0x1b3654d82830fc6 0x2a6e2e684c5109d))))))))) (q (q (q (q (q (q (q (q (w 0x1462599c8c71665 0x9c25d0c6af0e5e 0x1f725d1c5d91646 0x287448185430ab2) (w 0x13345a885c31276 0x266449687b10fce 0x16ec0be87e102f6 0x1a0445d8a3f0fc6)) (q (w 0x5e40e0867f118e 0x1ec636687d302ee 0x1f8c3d882870fa9 0x1a140e047b1947e) (w 0x2f435582708fbb 0x1f4c0bb817b02f2 0x14b400d47e18d9a 0x1ec43ed87e1050e))) (q (q (w 0x1f8c3d88b988037 0x27e40154b518036 0x18ac3ea8b9985a2 0x6c3f187b10fb6) (w 0x1f6e1748a248f63 0x2d443f385e30f61 0x1ec405e8ba28f63 0x1b343e9801b0fc6)) (q (w 0x266a00dc17b02f2 0x2d462b487b18b96 0x2ac3f3836f1409 0x2494138892d0a36) (w 0x5f40bd8179118e 0x5f433f81c082fb 0x5e4229852b0fbe 0x1f5436687d302ee)))) (q (q (q (w 0x157c5cd417d850e 0x1f540be8b948d9b 0x6e00d87e5050e 0x5f630b85a50899) (w 0x6e00d87e10fb1 0x38a3e9cafd0c25 0x28fc3f147d5829e 0x1bfc210401b8036)) (q (w 0x23f434047d98d4e 0x1f864898a948fbf 0x15c43a747e384b6 0x5e43ee86a48fcb) (w 0x5dc0bd825f02ee 0x27aa00dc01b0fa2 0x12a428d41778806 0x5ee1a483ac82f3))) (q (q (w 0x2d6a1d6c5b11205 0x8ec53d44a98822 0x1f762088b608fa3 0x18423f3c5c71201) (w 0x16dc5c049018b86 0x28fe2ea8b1c925b 0x4b23a2c1430e89 0x24584412d8b82)) (q (w 0x2a562e78ae294f7 0x4224b8c5bb12e1 0xc023410982be 0x10540964045808a) (w 0xc00489be808f 0x26fe27d8944825b 0x2572526ca4d1009 0x1dec2ec4ae391f6))))) (q (q (q (q (w 0x2bf6120898e8ef7 0x1f7e0c382410fbd 0x2c260c381ab0382 0x97a0bdc17b0b21) (w 0x24fc20f4b1d831e 0x108448b826096b7 0x28725b0c5fd0542 0x1edc2e18ad7169e)) (q (w 0x126c25284a7106a 0x2f44ea4b4f905e 0x2e5628085ae9703 0x2d3c5cdc0bd0c8d) (w 0x14ac296882b0056 0x12144138283100a 0xfd43648738974b 0x141c1d981830a96))) (q (q (w 0x1c8c0a78a430a16 0x2c5437e88490dba 0x1be637c8a0e8d93 0xf1c24884df0d91) (w 0x1e5c2f7839b074a 0x14ac41584fb174a 0x14b4414882312a2 0x1bf436e8b788d93)) (q (w 0x40a39cc40712ba 0x209c4bf8aa7009e 0x18c432a848101da 0x117c39a873b147a) (w 0x6240c18a5f0a96 0x141c1d983c906f6 0x1c8c52183930a16 0x1b2458a86fd0dba)))) (q (q (q (w 0x2e943cb85ef103e 0x2544295882b09f6 0x6c29688291046 0xac23e8826809f) (w 0x22f405e8a7681db 0x11f4413897f169e 0x13c0768377174a 0x13e295882b0a5a)) (q (w 0x2daa076c4751479 0x2c7a081c8c7118a 0x2f41bb80df11a6 0x103c058843888bf) (w 0x884589465586ee 0x1c8c0e283950a12 0x142a364c6850dba 0x22e252fc25f16aa))) (q (q (w 0x1462469c0dd11a6 0x80c0ff89399272 0x9c286836c94ef 0xddc28b402796be) (w 0x203c42d888086db 0x2c4e27d836c8a1b 0x21fa5a7c0bd01bd 0x22445554aa99552)) (q (w 0x178c2e785ae9557 0x1764591826e96bf 0x1c3425d4b23816a 0xddc21c44bb8d16) (w 0x3ce05280f28e1b 0x2dae2e684170899 0x2e9605f824904e1 0x1d2a0c8c1d90321)))))) (q (q (q (q (q (w 0x2f45d3c5d90206 0x2eae30c88ac9753 0x2eb6312861f1165 0x272a5d7c6191115) (w 0x272e2e585250a7a 0x2c003800d0e7d 0x13142264bb18f12 0xc4c4ec4bb38b9a)) (q (w 0x2ede45d84fc976b 0x2ee601d803f0889 0x9725ddc1670265 0x5240704bbd8486) (w 0x6c0734bbf816e 0x272600d89c881cf 0x2802031c01b00c5 0x6c4ef4a018036))) (q (q (w 0x1d5e00d875693bf 0x18c2354c01b0d51 0x6c31a46318036 0x210600d88408c6b) (w 0x18da31fc01b0c7d 0x6c31e46378036 0x1a4e00d86928c7b 0x1a3a322c01b0c89)) (q (w 0x6c31d468f8036 0x192e00d864a8c77 0x20220e3c01b038d 0x6c54548098036) (w 0x600d80009517 0x2ab2488c01b1221 0x6c34d4aad8036 0x299600d8a648d37)))) (q (q (q (w 0x215a35dc01b0d75 0x6c58b48578036 0x2e1e00d8b86962f 0x29123a4c01b0e91) (w 0x119426e401b8036 0x2f060c38870948b 0x24d25e1c63d0cf1 0x17144504bc58b86)) (q (w 0x2f446945c58b86 0x1c0058716978f 0xe625e4c885001a 0x5ac19f4bcb8c7e) (w 0x9c42c68518979b 0x2f463598bcf924a 0x216a5e9c7550e96 0x61c12f47518ea2))) (q (q (w 0x1f963f2899a97ab 0x3f24b7c96f0a0d 0x111204ac09508da 0x1b9a236cac1071a) (w 0x2f2a560c4a3093a 0x6844d84bd786aa 0x90405e826e97b3 0x2e7e2038b9e97b7)) (q (w 0x1d3432688fb12c1 0x186445449618eaa 0x15042db85fc97bb 0x6842924bdf8a76) (w 0x20f61f9883c97c3 0x14ec2a085b90bf9 0x2f960c381c497c7 0x17f25f3cb3304d9))))) (q (q (q (q (w 0x2fa629d85410b76 0x9d2585cb0b0f91 0x6ac5f342758182 0x2f8c4544be78482) (w 0x2fae2d885fc97c7 0x38a5f6c1ab1281 0x61c4b04bef828e 0xe9c1d08bdf1556)) (q (w 0x6ac4be4bdf8756 0x14ec2a08bea92fb 0xe5c0bf89da97d7 0x1d4c34486df038a) (w 0x14fc29d85d90eaa 0x2fc645283f313b7 0x108a5f9c14701c1 0x23ec0e181ad1082))) (q (q (w 0xfc43aa874d0d12 0x444ed85d907da 0x212c298835306d6 0xe841d583a71762) (w 0x5fc55f401190ce 0x14ec00883ed8a1e 0x8841f640118a7e 0xfb6452853f0a76)) (q (w 0x113c51f89cf0d79 0xdbc1bb881715c2 0x1b7c0e183930356 0x17643aa87530d12) (w 0x22141d583a70742 0xfb41a98bf106d2 0x8ec5d882210022 0x22941d083ab074e)))) (q (q (q (w 0x183c5d540118a5a 0x16dc454853d0a82 0x14b445280110b26 0x19a406f40118666) (w 0x2dcc20884a087db 0x4444843f18b8e 0x21dc58588168023 0x17342e7849b099a)) (q (w 0x14f42a0860f0c26 0x273e2c6836c8d7b 0x22b44edc5c30c1d 0x2afe0d58ba8947f) (w 0x173c24d8877102e 0x229430786130b9a 0x150429e833313b6 0x2c2e0d581c293b7))) (q (q (w 0x219c3fe8bdf0bb1 0x1ff25d4c47d17d2 0x2f725d5c1870502 0xcdc4ed88ad1752) (w 0x2fc630f8bc897bf 0xeac4ed88ad17be 0x216a4edc3a1074e 0x231c4928bed0c06)) (q (w 0x61c0df86038cfe 0x1f7c0df4bdf8356 0x205c3fe81ab030e 0x441108285050e) (w 0x2e42008c9db114a 0x1f7e35381bf8cce 0x74445489d717d1 0x10442ea85ae93af))))))) (q (q (q (q (q (q (w 0x226a4edc53f0a82 0x183a5f4c0110a56 0x11fc3d44bf58b96 0x11645fbc0e1029e) (w 0xe841d383ab1762 0x19a421780bd0476 0x229440b85d90eaa 0x6840e14bf997d2)) (q (w 0x2b842e8852517f7 0x1a2429f822117f2 0x4444d85d90eaa 0xeac5f488a50a7a) (w 0x2fea5fcc3a1074e 0x174422d4bfb8442 0x14fc5fc8bfb0a4a 0x226c2ec87550d12))) (q (q (w 0x2fa4452853d0022 0x113c5a7887697f3 0x2aac1c9835910ce 0xeac1d383a10a4e) (w 0x20f444280111136 0x19a45fc836f072a 0x17643a986df0eaa 0x20f65f488a5102e)) (q (w 0x2f76433847d17b9 0x149c555839306b2 0x22b42ec87530dbe 0xccc008889b17ea) (w 0x2fa445285410a7a 0xdbc1d083a70756 0x1f240d0898497f3 0x14f42e884c70a4a)))) (q (q (q (w 0x22e45ee4bfb8a7e 0x17643a588c50936 0x3825eec0bd115a 0x2f7427b4bfd827a) (w 0x1d5433480bd17fa 0x226c5fa85830bb2 0x150429e83330022 0x2f7640b8be9114a)) (q (w 0x2fec2928bb90371 0x2fe45ee8ae10ba2 0x1d54359853f03a2 0x2fd445688170bb2) (w 0x14f419980111136 0xeac5f488a50a82 0x2fc441e83a1074e 0x4444d8bf5115a))) (q (q (w 0x22942a0853d0666 0xe841d383ab17d2 0x9fc1b7898c907b 0x7124c6c5d30a4a) (w 0x8842938aab1756 0xe9c1d580111136 0x1764511883d0742 0xdaa008cbe9114a)) (q (w 0x17044334025804a 0x150420284070b5e 0x18ac44243a18a7e 0x20f631088ac8757) (w 0x288e008862b105d 0x4441784c51079 0x20f43108986907b 0x22944178a23110a))))) (q (q (q (q (w 0x20f62e980110a56 0x22b425780b11795 0x10d421c83cb06ae 0xe4c014803d168a) (w 0xe2c12583a1072a 0x61c29287fd06de 0x70c0e287c90342 0xe9c29e8ab1177e)) (q (w 0x884425853f0a62 0x1d5434486690ba6 0x1d4c36f874b118a 0x224441e88770bb2) (w 0x14ac452882f0a4e 0xac45f143a18022 0x189c45443a78542 0xc8c2668884907b))) (q (q (w 0x172c5fa860d0c56 0x14f42a08621115a 0x22941d0882f03a6 0xe860e880110a56) (w 0x2c7a511c62b1149 0x1acc05e8a2f945e 0x2eae3a588c50eaa 0x9ca5dcc6211149)) (q (w 0x14225eeca0d0866 0x2cea5f1c1df03c6 0x2cee29e85410b9a 0x2fa612182450d51) (w 0x27825f8c359137d 0x136443b89e186ee 0x74440b83230356 0x226c24d801103a6)))) (q (q (q (w 0x2fe649288c50742 0x7140c382830ff9 0x1afc3608bf90d06 0x22a2341c8910442) (w 0xcbc1508629075a 0x88429d815d0d06 0x18341748011105e 0x15042e1852d0c1e)) (q (w 0x6ac4f046838a7a 0x173c24d8877102e 0x150430786130b9a 0x1a0c51146c18a7a) (w 0x2762341c011105e 0x2fe62e78a23863e 0x133440b82ef0f91 0xba430786130b9e))) (q (q (w 0x191a5fdc53d0a82 0x133440b87c90182 0x183c30985cf0936 0x2cec43b853d0a82) (w 0x2494539826c97ff 0x29ce3aa874b0d66 0x205c600c1ab0bb2 0x20bc5fd83a11136)) (q (w 0x9dc2d74c038022 0x101420388670b7a 0x2cd429f8541086a 0x300c2e7860d0936) (w 0x2ffc1bb853d0a82 0xe8444d8b3b10ee 0x20f259ac683110a 0x20f6008882f08fa)))))) (q (q (q (q (q (w 0x1acc0d58bdd157d 0x2f763a589250eaa 0x1f2424d80b71171 0x205c2e7831f0c1a) (w 0x20f443386bd17ba 0xe8444d853d0a82 0x20bc5fd8b3b10ee 0x17643a588c50022)) (q (w 0x2cd434188851122 0x52405b88bc8d7b 0x2cd63e48377107b 0x170c306849b099a) (w 0x2cec43b86bd114a 0x14f42a08683110a 0xe8444d8011105e 0xd5c2b08b168d07))) (q (q (w 0x142c589840d06ba 0x1c1c45d8925086a 0x71436486810cfe 0x14f414187fd030e) (w 0x22b4110884b0a62 0x14b444884fb0d06 0x1af61d0889b06ee 0xe8444d822104c5)) (q (w 0x13dc0b387c88d93 0x205c35e849b096e 0x1a0c45685dd0d92 0x14b44488583047a) (w 0x74400881cd06ee 0x22b20e8c3a11136 0x4441786830c46 0x7460e88885047b)))) (q (q (q (w 0x22441ac815d1091 0x276c11f825a8b07 0x2fc443385b3074e 0x71434089131176) (w 0x8845ef8187102e 0x1a0c45683a11136 0x74443b852d1122 0x248a1d3c011105e)) (q (w 0x25f413987c90156 0x70c1b7867f118e 0x205c0d582f104c6 0x114c1d387fd0506) (w 0x74443b823d110a 0x20bc110852d1122 0x22b41d0889b0022 0x444178bb90d06))) (q (q (w 0x2782008c683115a 0x1d0a0e8c8c5124a 0xe862b3823d8c8a 0x28221d3c03f0719) (w 0x216a341c94b0e52 0x133430646bd924a 0x1b2629e85410b86 0x237a491c8c50e19)) (q (w 0x1aaa4a5c6a70dfe 0x1aae5f681870356 0xa1c14287fd102e 0x2244295889b05d2) (w 0x61c12d49db8a5a 0x180e30189a693c3 0x1ff440b8a098356 0x219a5eec287050a))))) (q (q (q (q (w 0x2fac170848b0b06 0xac41781d3039a 0x160e01c838c83a7 0x15044ed8bdd147d) (w 0x2244295889b0a7a 0x1b6c1ca49db8a5a 0x74c27483770e26 0x14b4276888502ba)) (q (w 0x16141f4852b1136 0x20bc008853b0a7a 0x21da0e9c49b13b6 0x221459d86c9166a) (w 0x126c0e988a90c52 0x226c2ed88ad130e 0x74e4ed882f0a56 0x11f40a8806710cd))) (q (q (w 0x221445484850f52 0x20bc0e986230c3a 0x74e296889113b6 0x2d4276c3ed0ea9) (w 0xc4c40b87c90bb2 0x22942a08bf5061a 0xe52364c53d03a6 0x173c4c546db957a)) (q (w 0x1f222a0c53d0a82 0x1b04174831312fa 0x1d2c35988c5124a 0x74c45285d90eaa) (w 0x1b2444d8541102e 0x74c30f88a48a83 0x22144178541115a 0x131c22784448d83)))) (q (q (q (w 0x2f405a88770f92 0x1d543348bf70156 0xdbc4488a4310ce 0x17643a986df072a) (w 0x1e241f481d3114a 0x14ec29e85850806 0x18644eb46c98022 0x6844d387fd0e27)) (q (w 0x1b2440b85d30a4a 0x1b7c1ca836f0d82 0x17643aa87530d12 0x22b429f85271122) (w 0x20bc0e988a50a82 0x14ec29e858507d2 0x5fc28746c98022 0x14bc0d585bf0382))) (q (q (w 0x1d54344889b0a7e 0x1d4c36f839706a6 0xfa40e988a50bb2 0x4429d853d0b0a) (w 0x224642b868e8f53 0x29dc11482f7030a 0x2c2c5f681c104e2 0x1ea43fe82410356)) (q (w 0x1d2c3598689124a 0x212c29885d90eaa 0x229444d8541115a 0x1614201878903a6) (w 0x14c6008853b0a7a 0x22942a087131159 0x8c0cd454183a6 0x113c208850f085a)))))))) (q (q (q (q (q (q (q (w 0x14fc29d81cd0b7a 0x66e150825c8047 0x41858245067e 0x38c09e81470f92) (w 0x8c433835b01be 0xddc1a988770a5e 0x1b7c1ca839706f6 0x1d543a986690c9a)) (q (w 0x205c2a087fd0bb2 0x1b0420187890a62 0x16141f486c91136 0x44425853b0a7a) (w 0x8e0e988a5105e 0x9b20e6c24304b5 0xdbc1ca4531848e 0x18ec39a453f87d2))) (q (q (w 0x1b06354851a8a83 0x1b260c182270389 0x26a377c6ef07e9 0x26e20a8253018e) (w 0x94e0c483610a15 0x56444284030f11 0x189c011471382ba 0x2ee23d4c1d3114a)) (q (w 0x1b1c19747c983a6 0x17645d487550542 0x8ac3e488ad17f6 0x74c45284030f12) (w 0x8c38987a91152 0x4429d853d0b0a 0x74c45280230756 0x1a3c0d486368023)))) (q (q (q (w 0x74e46c825e8047 0xeae05880bb0c7d 0x1d5a29dc0770271 0x100c2c2453d8302) (w 0x30446c875c8e27 0x83428c4789894e 0x110429247a9840a 0x1ff61ad84268f93)) (q (w 0x23e240bc18715f9 0x257c225482f86b2 0x219e32688fb1097 0x10e243bc4cd14d5) (w 0xdfe1d5863f06fe 0x221601b82170375 0x58c5a2831f0272 0x1e94242889e9137))) (q (q (w 0x2d143c848a59102 0x226a454c7950f5e 0x23ec46f489b899a 0x133418f8612915b) (w 0xa0440e48f98ad2 0x262e1688b8a930f 0x20143db88771069 0x7f40d949d7904e)) (q (w 0x20ca0d9c1c1038a 0x29bc40e49db8c32 0x1f0251fc8110f2a 0x702537c16102de) (w 0x2af60d58b0b0322 0x70a57ec0111529 0x9820c8c1c10322 0x1eba59ac187055e))))) (q (q (q (q (w 0x71c35a4b3b8c42 0x78c2a541c7857e 0x186440146b584c2 0x296c1698a149717) (w 0x2ea6312880094b7 0x2ee6156818b04c1 0x2f2a5eec2470d25 0x1a3a5e5c35b06e2)) (q (w 0x18ac3f5467d8cfa 0x2fae242879497bf 0x14e629c85370b21 0x276a0d9c67b0365) (w 0x894347467b8c42 0x6040ed826093b7 0x61c35a84fc97ef 0x9040c088cc8d6b))) (q (q (w 0x2fee2ac850e919b 0x1f0a5ffc6191001 0x204443f889710ee 0x30162e7827e9807) (w 0x301e3ca82d71009 0x247a043c011010d 0x3026602891f8022 0x1e8a4edc22913b5)) (q (w 0x732605c87f090a 0x261c40141cd8552 0x1ad639d86b4930f 0x1e9a606c0370375) (w 0x2f2a607c883090a 0x213a5e5c35506f2 0x20a4608c5cf061a 0x9642c84c139022)))) (q (q (q (w 0x60415b826084b3 0x6ac303817a8b23 0x2fd20bdc27104de 0x121444046078ad2) (w 0xed61da8548982b 0x305e2e7830d0c21 0x147260cc3790725 0x2a544554c1b8356)) (q (w 0x1faa54ac011102a 0x307640187e91822 0x70205fc0bf04d5 0x9ae5d2863f0026) (w 0x752183c011060d 0x4418741d58022 0xb2e00882ca861f 0xb02163c011058d))) (q (q (w 0x4416142c18022 0x79e00881e68587 0x24ea3a7c0110e9d 0x4450e493b8022) (w 0x1e0088006943b 0x2a11ac0110469 0x44006400b8022 0x1d8e0088762801b)) (q (w 0x482474c01111d1 0x444b841218022 0x426008810892e3 0x280a508c0111421) (w 0x445764a038022 0x24de008893695db 0x161a4dcc0111371 0x445b845878022)))))) (q (q (q (q (q (w 0x4600887e496e3 0x229a3f2c1d90d35 0xc4c54f4c1f8c4a 0x1c6e003871a9843) (w 0x12ea176c2ed0d25 0x12ee5c3891105ea 0x308e003800d0de9 0x24d2612c00d0dd1)) (q (w 0x1c3a613c5cb0aea 0x30a6003800d0016 0x29bc3d081690f21 0x30ae005871a94df) (w 0x247c50a4c2d801a 0x2bd450e4c2f8b9e 0x30ce1908b2c9863 0x13ec2844c359276))) (q (q (w 0x168412687ee986f 0x1c0058c249873 0xa8c1568692984b 0xab618c81d48547) (w 0x15c449d4c3b8642 0x23b45788a0c987b 0x2bc60ac876e941b 0x2f2261fc55f0c25)) (q (w 0x1e842b7848d08f2 0x310e05b8b909883 0x2a3a622c1690f69 0x752623c0b7027e) (w 0x1372624c31b062a 0x312e427899b07c2 0x313626984db1479 0x1c006800b001d)))) (q (q (q (w 0x172c2bb899a989f 0x134c26d8bc898a3 0x308e0058c2298a7 0x203a62ac30303a9) (w 0xc2462a4c45988a 0x315e30f87f498ab 0x1c5a5ebc35b17ad 0x75262cc0c7019a)) (q (w 0xcfa62dcc4912c6 0x2a544534c5d926e 0x3340638852952b 0x318602d811098bf) (w 0xfdc631c4730eb1 0x2412632c4f70906 0x2c7a482c1d512ae 0x132c3ac4b199632))) (q (q (w 0x31a62b9858498cf 0x1ab2635c4d30eb1 0x84c09c4c6d915a 0x23d647a8b1298df) (w 0x321f6c3ed0e15 0x31ce2398c718906 0x1ecc480c3131201 0x1e4c16b87ea98eb)) (q (w 0x31e636e839498ef 0x31ee0a884850f25 0xeb2573cae71439 0x18744184c7d8aaa) (w 0x318e2418c6298ff 0x320625f84c90eb1 0x1242635c4db18d5 0x129c63a449188ca))))) (q (q (q (q (w 0x31cc6154c758936 0x9ba615c48308e6 0x1c1c359872f139e 0xba42af870d0e16) (w 0x1c1e2e18b1b126a 0x273e23884811859 0x108c48e82590ded 0x320e0ac878a84b3)) (q (w 0x2302642c4b517ad 0x23d445a4c879296 0x108448b844a91eb 0x251a48bc2410897) (w 0x1aea4a3c4a705de 0x322e1388c89840a 0x1d622a0c5410a91 0x18a44574c8d87ee))) (q (q (w 0x324630e88b0991f 0x318a18dc31b04fd 0x2caa632cc650996 0x1e2a595c4210576) (w 0xa844604c93828e 0x256e4ad8700992b 0x1ab264bcc6d17b5 0x232a64ccbdb0c86)) (q (w 0x108a465c14905de 0x12143d54c9b8026 0x11c42408758993b 0x32861c58524993f) (w 0x266a176c2eb05d9 0x328e2e585770642 0x112e242844b0f55 0x126c2528a6b1161)))) (q (q (q (w 0x329e0ae8992994b 0x1f2a0efc1df038d 0x264a652c4a7194a 0x5fc12f4ca982a6) (w 0x2fae0a88bea9957 0xddc381c70312a9 0x32b632f80dc92ab 0x32be26984db1845)) (q (w 0x2bba64cc2e91931 0x12944ea4aef891a 0x126c64c86109963 0x101c2f185c313aa) (w 0x23360c288cc9933 0x246e0c383591235 0x223248cc9190841 0x312a659c52b0a5a))) (q (q (w 0x2d341834cb5860e 0x32e61988010996f 0x178c30783e1109d 0x1fdc4b387389977) (w 0x32fe02787ea997b 0x234a660c15b01c1 0x38a661c0b70296 0x163448e4cc582b6)) (q (w 0x5ec32f491b9236 0x82c0c0864501be 0x31b44a582f705f6 0x101c05e8241192e) (w 0x61c1ac891a82f7 0x5ee0bd8b809237 0x1c0e1bb84070e05 0x2f5a1f6c3ed0e19))))))) (q (q (q (q (q (q (w 0x1c0c663c4b5095e 0xfb405d80b11416 0x246c0bd881306ee 0x5ee212852b080e) (w 0x332605b84b713a9 0x5ea665c34317ad 0x211c4ee417b850a 0xa1c28187e9017a)) (q (w 0xa1c29487f6999b 0x117c3f44ccf999a 0x101c66782870ff2 0x234a0bdc28502f6) (w 0x2dc25b88d3827e 0x61c3ec820a999f 0x101c05e8c99112e 0x193439184fc8fb3))) (q (q (w 0x108427ec7010dfa 0x61c64ccb610a86 0x20744088cd18bc6 0x330e2538cc299a7) (w 0x101c3ec828519a5 0x1aea3ecc17b0b62 0x321c10581a30302 0x31b44a5827104de)) (q (w 0x1aee05e82411986 0x16c456c84651845 0x334e2c88756990f 0x335605d87010c9a) (w 0x1d3c654842103f6 0x32ec64382a1180e 0x20745a68307109e 0xa1435d8407084a)))) (q (q (q (w 0x200a3ecc17b0fb2 0x31d44ea4c87850e 0x5ec64385e3050e 0x1fa263ac0bd0fb2) (w 0x31d466bc287050a 0x1aec64347d98fb2 0x1f642e185c9103a 0x246c44b46bb82f6)) (q (w 0x101c5c0849b109e 0x6ac29488a08fb3 0x31b424d8271109e 0x325c17487d91702) (w 0x1f660bd80bd0482 0x19a46018c431815 0x150c210870109fa 0x98227ec4071206))) (q (q (w 0xa1440881871296 0x16c447f84fd0542 0x11c465d8c2289fb 0x2b64142880f060e) (w 0x2dc469494b8b62 0x213c5da849b0f6a 0xa14198880f180e 0x23fc5a6894b0bc6)) (q (w 0x1aec0bd87d909fa 0x9a466687f68663 0x126c5e344fd850e 0x1ecc3c9884f027e) (w 0x1fd45da8485060e 0x321c5a682870bc6 0xcc435d817b09fa 0x9c2198c33119ae))))) (q (q (q (q (w 0x13f605e824118da 0x171440e81ab190e 0x5ec19885c30b92 0xcc6456866082f7) (w 0x94c1af83ab0d69 0x97c130858d04b2 0x1c0437e864d0e46 0x27540c385ef080e)) (q (w 0x207c2ef88df094a 0x16c40c384071932 0xddc415425982f6 0x20a449e835f8a52) (w 0x21a12cc17b04b2 0xeae16582df0ae2 0x20d4668852d1051 0x5ec2d8840704b2))) (q (q (w 0x1ad6203891a84b3 0x20aa35dc8470841 0x20a420383ed0a52 0x23141af84348e47) (w 0x20a420384210dee 0x282a1afc17b0d6a 0x12d4257843317ae 0x1c8c05d80b106be)) (q (w 0x5ec40f84070d6a 0x10ce20386ba86bf 0x10cc05e80b713ad 0x32fc0bd825906be) (w 0xa1440a417b82f6 0x197c06f4259817a 0xa1440a82410a72 0x96414387fb080e)))) (q (q (q (w 0x97a0bdc17b105a 0x1a8c06f4259919a 0x1c8e39b8b5086bf 0xf0439bc4650eb1) (w 0x32ec2bb874f1206 0x2d34183884f0f62 0x13a23d8c5cb0b6e 0x211e3c587d987e6)) (q (w 0x22b6083804d1401 0x3d433387d50f55 0x33240e287cb0d0e 0x179c128878b053e) (w 0x88419989370476 0x221c66187ca91a7 0x331247fc16f02c2 0x10843c587010cd2))) (q (q (w 0x333c3e588ef02ca 0x23fe20388ff0f56 0x31424a5c0b70f95 0x275e3a782d5060e) (w 0x24b4500c1871125 0xa343ff893711a6 0x2dc3e5830b067e 0x5ec14688ff13aa)) (q (w 0x2d363e8878a91a7 0x221c3218661198a 0x275405b87cb10ee 0x190e2038c110936) (w 0x1bda27ec1ab09f9 0x2f1e210870117a2 0x101c6548cd50841 0x2f5e09e833e97a3)))))) (q (q (q (q (q (w 0x300e05e80b71889 0x334a603c6a304c1 0xa843a7864d03f6 0x2ec21a88d30e16) (w 0x24f44438c650f56 0x149c44e837707da 0x2144203891b1126 0x23fc66487cb1146)) (q (w 0x10bc20e84590ffe 0x2ec0588cc702f6 0x22741bb83ed1416 0x224c42888a30a4e) (w 0x5ec20387ff1236 0x23fe2658b4091a7 0x221a469cb9f11a5 0xfa4271849b09ee))) (q (q (w 0x38452188b9027a 0x2b8c33086d90e0a 0x10bc20e8459080e 0x149c44e44e3817a) (w 0x24f605e86471173 0x120427b84711919 0x12dc252888711de 0x138c449893d0936)) (q (w 0x5ec217841d08b2 0x282e4968936927b 0x5ec469893d136d 0x2f4444348d3973e) (w 0x1d3c43b87ab03f6 0x190c3e582a105ae 0xfb427e80b71032 0x246c44987b1113a)))) (q (q (q (w 0x1ffc42888a3080e 0x1ec41f6889c89fb 0x101c05e84e31126 0x22c427e82811032) (w 0x138e5cf88d302f6 0x138c0bd8b9f1061 0xab2271c62302f7 0xeb45a88ca30aaa)) (q (w 0x190e11989c689fb 0x18423d8c6231005 0x21c48f856f0e6e 0x178c48185550aa6) (w 0x31ac53547378b9e 0x24f62be808691a7 0x6a4e3c1510f41 0x2fb457b8ba505d6))) (q (q (w 0x1c040c081850d66 0x90420384211232 0x155449e42eb8356 0x91412186c09233) (w 0x249412e858d127b 0x237c38086f70c9a 0x2d841508181030a 0xddc2f189191206)) (q (w 0x223c4218cb3112e 0x188c2d884071236 0x32f43fc4ae382f6 0x2b8e2958ae31683) (w 0xb2c27e82eb1119 0x251c3d187c315ea 0x20442f185c3122e 0x101c48d888f112e))))) (q (q (q (q (w 0xbae271817b084a 0x2d02271c52b0ff1 0x2b8c17584fd8a56 0x237c0a8895a85d7) (w 0x321248bc17b1816 0x101c21c84350176 0x1ad448b44399796 0x31ec071491785d6)) (q (w 0x5ec4ee87010cd2 0xbae17589170fea 0x4e248bc6231141 0x14b4175491b9892) (w 0x101c652895485d7 0x224c293889d110e 0xa2c17587ff0d6a 0xa2e175817b064e))) (q (q (w 0x22743ab856306d9 0x143c1a985271832 0x1b742c8826102fe 0x1bdc37e864d124a) (w 0x1eac15784210e02 0x112c24288b10b1a 0x101c4fc89030b46 0x16dc0bd88511146)) (q (w 0x251e35a88930a9a 0x149c44e83770d81 0x1bdc0c08185124a 0x1634122824316c2) (w 0x101c22585f70842 0x16dc0bd88511146 0x251c35a88930a9a 0xa2e175828b0ffe)))) (q (q (q (w 0x29aa175c1591575 0x134c614444b98a6 0x1ad614b82e08bef 0x143a18dc1b50635) (w 0x118c07841ed83da 0x118e5c7865e81e3 0xc6a360c18104b5 0x874650431b8ba6)) (q (w 0x2b6210ec07500e6 0x133c5b549478b62 0x21061a3884092b7 0x2992474c4d911d1) (w 0x11441f841dd83ba 0x2416163890487e3 0x2f2a225c8770895 0x92c61c4877868a))) (q (q (w 0x232e05a88ca93bb 0x29da10ec2170439 0xc4c52d4a65835e 0x1ce61ac873894b7) (w 0x2d3a53bc2830515 0x2bd63808ae38cd2 0x101c450845f1039 0x2d866578c309683)) (q (w 0x5ec2038ca71101 0x157c5e24b6b817a 0x101c5c08bc70936 0x2dae5b581ab017a) (w 0x279a5c0c31912e1 0x264a5e3c8130e72 0x2dac26f88a502a2 0x101c2f780bd08be)))))))))) (q (q (q (w 0x25725b5c17b178e 0x9d237cc4070df2 0x2dac5a0427585de 0x32ca53bc52b14ee) (w 0x23ec462895d116a 0x57407186610cbe 0x203a5a0c407094a 0x2d060bd8b410506)) (q (w 0x1c043348beb01c5 0xa0c296881112ba 0x2d060bd84071682 0x22620e8c1a103a1) (w 0x108c43b888f0a52 0x23144ae80bf163e 0x197c25788fb118e 0x2d3c22f89d50cc2))) (q (w 0x101c5a082f1017a 0x117e1458a7702f6 0x9fa4eac15901c5 0x319a53bc59b0b4e) (w 0x4c18982 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,212945636025492529259076435972),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,9408979023550479843517),(10,1950096024462786565),(11,515044718053547161499015979150),(13,421967749017640905964235237204143015870468),(14,7674566192526900969608),(15,4949472500775113761819442522833044),(17,2150098843603716468584701136879620),(18,116561924366485),(19,73752444949314404756005012),(21,125356473065558),(24,73752887684684622807072900),(34,1179785),(35,1026939476591943827),(39,1139547607808778304),(46,9187451443338951557268),(49,571695147764778931615472001036682401071121),(50,1144014369299832886),(51,6778691616),(59,113260906021007),(67,1148557009173799084),(69,186922681163795),(70,15237379927543069720595),(74,116010960257179),(75,968373436358566035),(77,959367336615452819),(95,1396163717401862163),(97,1396163716932059143),(98,279253416017133590),(109,18791718944),(115,389300641935207681905832873525591345864708),(118,9335011881281052475456),(119,869299194304913553),(120,10404391531424638009371),(121,959376134184804486),(127,102265185853586),(129,15237433991081509568534),(132,539806844418294389203784573063),(144,1148553160883183793),(150,116559038292103),(187,8302007728897048961169),(188,886432171481282684979665190950),(189,139094060081216),(190,631423777755100336306609701014),(200,10921787597706318102532),(205,169337474687026),(210,162730942521351),(217,14463580475356707323910),(222,7637744768021773295756),(223,235847324770326),(227,307041168638452088749129302044),(230,1387177408666705956),(232,1860078462237917271),(233,103374521194786396806873110),(234,12483674284),(238,4575283464424686755886),(239,307041168638452088749129244700),(242,126034501461787381667758092),(243,105015844151461),(245,9335178535356912148612),(246,73753182891143743202107565),(256,180326685523973),(259,1396146124410445839),(261,169328482099236),(263,126941269622481847775969294),(264,126455716831366),(270,74357461319992923332534415),(278,463926291520217124),(282,106115355779217),(286,1652879341253935148),(297,1603336999258464261),(300,422001312835929896857198047927844512874502),(305,463926291654434864),(306,19931594774),(309,8296273140181610834900909486817286),(314,255041945254946270613871050783),(325,1139509669825011797),(334,981889732597473426),(337,14905446628856040955950),(342,1148522920018280607),(352,106115557138606),(353,106115557081245),(355,103915996954781),(357,139100905914525),(369,1135012671898681500),(371,170978085085234),(373,35737349423121),(374,14905446628856175190060),(387,140200686117036),(391,106115691282591),(397,8523220018653901873302),(402,5152281742740121736583994464714894),(404,292764214899245087),(408,18858303573),(416,119860593524803),(421,108311694327940),(422,109411205955716),(423,116008275722372),(424,124804368744580),(431,2531350),(433,11953940565911115702276),(437,116561924366468),(438,1612349146651181143),(446,12618036870511105556559),(447,1012738319093439253098075930628),(448,12027736550504854511622),(453,117661570228358),(454,126457663250566),(455,126458200121478),(460,15053020595190753755202),(462,112709740839044),(464,38085258972469627871150124),(465,113809252466820),(467,126457663250599),(468,120406322233476),(469,1148557005885464733),(470,1148557009912430780),(474,1639370194458026028),(476,15385147562957692182545),(486,1612345298024800335),(487,1612345298226110519),(502,56630687973398),(504,9187514498681872752846),(530,1491011),(533,73752334196780272759226532),(537,5839167510),(540,6936898553258704797160626622840850),(542,9076798003793396162695),(546,999917878962077846),(549,9408979000460064317536),(559,1139547602976170069),(561,1265563178176593975),(566,67103352950438941372235908),(584,1008928926306238620),(585,138553499222172),(588,4612172461618674303036),(591,162734633574436),(592,609136020754362200886062203014),(596,1121518367436087446),(605,144295676237479092629783422816950273032236),(608,9150598493085333971064),(625,136901278089268),(630,3088406),(638,9187505468384282845236),(639,9003074084491283169444),(640,15436906723),(646,108207347366689597001867360),(664,1396149973305188390),(668,227056332455986),(669,549707644132933932576710770832),(670,762603103169254499858438725638),(671,22013419719),(672,32947139744644019507281964),(674,1603350193599430733),(676,1639370194458083372),(677,1639378441399271468),(686,1135037413527748780),(690,1117009263874318368),(691,1648386740299874350),(701,1144045712428351662),(705,126457663250575),(707,140203236270257),(712,169328347815965),(719,1387154319325175837),(730,963857187447693335),(738,136905774579814),(763,77077507507122496574054502),(769,4685936921012873895974),(771,140204511649982),(777,140203706269886),(778,8486322015906839584791),(792,1751936540138848260),(793,1135044007576961088),(794,1769950938648330244),(795,1787965337157812228),(796,3407904),(797,1751958533056086060),(798,1823994134176776196),(799,1842008532686258180),(800,2150158270771006118234128973406212),(801,7674633752569565028488),(802,1842030525603495980),(803,463922444504588310),(804,3514653),(805,1769972931565568044),(806,3547445),(807,1860016886029533206),(808,1878060425020088388),(809,3219725),(810,188023401275411),(811,999917878961037335),(812,3481873),(813,14352044320389790793794),(814,170428463505427),(817,3449113),(819,3514649),(820,3547417),(821,3318043),(822,3416349),(823,1148552611127369911),(824,139104663568468),(825,3383583),(826,67102393539577835217404049),(829,138551351042169),(830,262474118076966323544475885574),(833,4058747622506614882342),(834,3481897),(836,3547433),(837,14499618272979467206722),(838,14942340130748496445506),(839,1783483730447679532),(840,3187007),(841,1819512527466643500),(842,3088693),(843,3252549),(844,3252551),(845,32038895664264827462058000),(846,571987391796215839),(847,9298163434072474353694),(849,2531609),(852,262474420603587145679784525828),(853,463926291117563957),(857,3547447),(858,7084410015749225414812),(859,3350845),(860,2990405),(861,5704925206),(862,1860047126156582967),(864,1387141674136125485),(867,3547457),(868,162734499438637),(870,140200484135007),(871,80273342496875),(873,14462706768234515324934),(874,1026900988382969956),(877,8120827974),(878,3481929),(879,3514697),(881,954843394345042004),(882,864771401797632064),(883,14610298737421724516418),(884,1134987379439861884),(885,1143994578694602878),(886,963850593599782998),(887,262472305868950137102397882384),(890,819735405523927094),(892,463926292795531302),(893,1603336997244919844),(895,3514709),(897,56631157776469),(899,5172640921854877449823637079515158),(900,9408965512753543962758),(902,1540287703248683030),(903,1035908187637710950),(905,1071986468787191953),(906,3514721),(907,1008886589873487968),(909,65894058146388948185825332),(911,75566866777478066511241399),(912,4612235513113841344541),(913,9408979022453518377148),(916,2941225),(918,3449191),(919,3481959),(923,77078356169960767545073784),(924,56631627538517),(926,1765480330611507246),(927,657604719426961424),(928,1135043454063018081),(930,26296534901074886576562205),(931,534844504167757660019835174942),(932,6247244621162532862840330510188548),(935,139101174472878),(936,1697917539571245111),(939,762603103169254499858438782982),(940,1117012568181407864),(941,3416445),(942,11437373174605322534943),(943,2924576),(944,1117009819401953400),(945,1148541615004549255),(956,140204712960188),(957,66524480446514),(964,103374594995273491332653087),(972,1148557007630229663),(973,1139544861982556347),(980,1612345298024652847),(984,1144013267908698164),(989,711649014467035166),(996,609138438938087863865838977175),(1000,1148524020469325969),(1001,108208269694890480801431590),(1002,18790719505),(1003,1035926876180766772),(1004,1585320401456857105),(1005,1148557007630098495),(1006,9408960992110882447510),(1007,169876627103766),(1008,2531449),(1009,544968543817842724),(1010,32038895664264827462000656),(1011,9187491976835109216406),(1015,631425893670432554441829171358),(1022,22817710085),(1027,9408911464059450671280),(1028,119998505593084561080893444),(1035,238051045859381),(1040,1144039658134085701),(1047,1603336998386032676),(1052,139654889152577),(1054,423386198426787871),(1056,32039670540121858879045636),(1058,46733807845398),(1059,106394622359732250861092896),(1060,5704810528),(1061,12545173125541331902493),(1062,1878047778421571637),(1063,1148557009710989502),(1065,1116972980930379896),(1067,1787965339640979460),(1069,1612349146651205687),(1075,15976758415610691887133),(1083,32039855025580842439712786),(1090,15436406927),(1096,262463237744594295481530769412),(1101,631418941572030871144412455062),(1106,1035896090862026780),(1108,440756830163169145189180882972),(1110,47189743978921096183509525336506474513),(1114,1540287703718486098),(1115,1139547059461750812),(1116,136354810757222),(1117,3416421),(1118,423386198426517526),(1119,53332152991775),(1120,169328817659957),(1121,9408812373322977894598),(1122,3383639),(1123,3383607),(1124,7563957791725995540620),(1125,35737819324447),(1126,51510160965148391581760664216128339974),(1127,9076798003793396162710),(1128,140203706269907),(1129,77078356169938776976777336),(1130,423386199231823894),(1131,8302039248048467902494),(1132,1540282755446104086),(1133,1396149973036736534),(1134,11437373172956055117855),(1135,22817726549),(1136,9408852906269715611798),(1137,56826191963905616159858828),(1138,981885336094474395),(1139,1067469668241670228),(1140,1148557007630278815),(1141,9297884160865784561694),(1142,1612349146651205702),(1143,9150310206077084893214),(1144,623997346740324037168890609694),(1145,9408965512753074151583),(1146,4058747622509366665298),(1147,9002984003701568995476),(1148,1148544913673478303),(1149,3416405),(1150,229251731570724),(1151,68010047279112320812572822),(1152,9408965514402811355295),(1153,1148557009576886460),(1154,9408654724793481027741),(1155,7822288786995836600404),(1156,136905774579798),(1157,136905640345652),(1158,139104060145843),(1159,139104663273524),(1160,262470492037476332793191841836),(1161,3416373),(1162,154485410668594),(1163,1144040756035199041),(1164,140204713025719),(1165,67102135271650004401569934),(1166,3726683702387559399460),(1167,140200551833772),(1168,1148555360442638431),(1169,1860043276791988246),(1170,3383655),(1171,2941285),(1172,74357239914028594649227462),(1173,26390829465622),(1174,139103590383803),(1175,2531625),(1176,74357940935341590908985522),(1177,169330361204789),(1178,1148557009711120606),(1179,12953534641),(1180,108210298332287599078989862),(1181,139100905971886),(1182,59485103001838241747720636435406356484),(1183,22884778052),(1184,1396149973036736550),(1185,62871706505693199774892168),(1186,1603336999258325045),(1187,1148557009912176828),(1188,77078097771412606093090966),(1189,1116979577060253719),(1190,186923621195844),(1191,76473634987712128990462130),(1192,1026926273861558336),(1193,869299193499615293),(1194,463922444504834130),(1195,140204578291884),(1196,26297162157928486757777430),(1197,1148538315932745878),(1198,186923755413586),(1199,22817710131),(1200,207263646523428),(1201,67102393593621030745907350),(1202,74357940935341591244529842),(1203,1026919676791791668),(1204,154485746294822),(1205,1026920776303419446),(1206,1387144423049437213),(1207,486444291670458436),(1208,1139548157161939118),(1209,572010482681421855),(1210,864790093025255476),(1211,609133602681357536392912289938),(1212,180875367694404),(1213,27985092676),(1214,1396172513494884383),(1215,105563586043937),(1216,20871118870),(1217,2793753),(1218,1396185707164516383),(1219,1144020416680345652),(1220,1135012667737473121),(1221,1139514621720789020),(1222,56829324605287432133439569433671221335),(1223,238047824592932),(1224,22884384790),(1225,46734747369494),(1226,153935319138311),(1227,9224227824150620070042),(1228,1396151622304055327),(1229,1148557009711120574),(1230,1121513960731312182),(1231,819741999438938135),(1232,139654687866982),(1233,154484940881956),(1234,29140413874208),(1235,162734499340326),(1236,62870636653085369849487502),(1237,1265544482787663898),(1238,22079078422),(1239,7674624745369370738828),(1240,9076870067985174544455),(1241,8191075032088595030158),(1242,9076811516241478590614),(1243,1116998822607650870),(1244,1148557006153965749),(1245,571992890495254559),(1246,2433056),(1247,1603338098971279413),(1248,1540300898461999135),(1249,1612349146651058246),(1250,15237506057473788264470),(1251,1008892084880941089),(1252,2150128559605231334346751075393563),(1253,77077544414117043620905126),(1254,9076811514592278274246),(1255,1139534414608760884),(1256,9150553435095270719608),(1257,9408965501208202059959),(1258,18791014417),(1259,1148557008704118973),(1260,9408965512753745215647),(1261,1783483730447704081),(1262,77078356052838589461323934),(1263,314470321470415540720478142508),(1264,1387164214594281522),(1265,102265051635858),(1266,1139548161053663293),(1267,136901412290614),(1268,1013431976446255264),(1269,8302007728900270194847),(1270,1013428677844263072),(1271,71937838568131166416920721),(1272,1144034165945630846),(1273,75564874335441879278280861),(1274,100067236438167),(1275,12819161239),(1276,139105000005820),(1277,1135023662853726292),(1278,9408911461310067622054),(1279,140204511650014),(1280,1117018059966947365),(1281,1148553159809441964),(1282,9408852906269715513494),(1283,1148555360443285615),(1284,572013784303329333),(1285,1139536612759666865),(1286,110629920931005530200719430),(1287,1612345298226176038),(1288,604183655986736918782690312340),(1289,9297978754048064987190),(1290,1148553159809417388),(1291,9298194926832661831741),(1292,9297978755151536250903),(1293,9261364533069014925476),(1294,9408947485157673500831),(1295,1135032458745126981),(1296,11437373174605322436639),(1297,9408965512753745158303),(1298,1148557007630352543),(1299,1148557008100319422),(1300,869299739899117598),(1301,77078171589914098054824056),(1302,1148544913472209071),(1303,103374594950228149008785430),(1304,382840056878202911),(1305,1148557007630377119),(1306,153935319138335),(1307,1612345298024710199),(1308,1612345298226036791),(1309,9150589481488032718968),(1310,981897982156210240),(1311,76471273520688934074892316),(1312,1026920776303296544),(1313,180326685646928),(1314,1008928926440472734),(1315,9076798001593969721415),(1316,9408852893623519674527),(1317,8120967199),(1318,7932964725840985636894),(1319,1396149973036711967),(1320,1026937275487272992),(1321,9150553421901131186296),(1322,22817710147),(1323,1148557009576493229),(1324,136903425572948),(1325,9408947485158948462749),(1326,9408708775685859303581),(1327,3726683693039764258852),(1328,1603340847884836932),(1329,37480722203628425615786033),(1330,13209264929289064030255),(1331,1144053407868239900),(1332,1148557009711063262),(1333,1148557008100057247),(1334,9076798001593969074199),(1335,869283245211238428),(1336,195720251220004),(1337,13909308940825689251878),(1338,1139516269377781824),(1339,1130507972356915350),(1340,1148557009039663285),(1341,9187514495383337353363),(1342,2433145),(1343,7932955736241568268438),(1344,1612345298024325127),(1345,3514400),(1346,991264),(1347,1612345298225864751),(1348,544994935452770340),(1349,102762605831897403118108676),(1350,25300738099),(1351,8120434710),(1352,66524144730143),(1353,869298644079050780),(1354,8191169589537149902902),(1355,2302073),(1356,64986846921532349673291806),(1357,1148557008301646014),(1358,1396198901773951014),(1359,140203236507838),(1360,269902968788186869195566759980),(1361,9408974489713611079710),(1362,180326417162310),(1363,180326417072145),(1364,1144039664711049316),(1365,1026940575633997924),(1366,1819512527936503857),(1367,1148555359436914878),(1368,162734499299333),(1369,20736901142),(1370,76170185763930494244798588),(1371,1144019866589339712),(1372,18857984038),(1373,3221520416),(1374,89471284013947346198364164),(1375,544992186069606455),(1376,119687567288493311217205314),(1377,74356870862035935812698271),(1378,1878056575655616589),(1379,138551350992993),(1380,8120565798),(1381,2941239),(1382,1144020420103487504),(1383,195720251220036),(1384,1396146124410372127),(1385,1148557009711014095),(1386,2941049),(1387,140204712566957),(1388,1148557009576632508),(1389,1148555360443285679),(1390,604180029024783576821882994820),(1391,1616826354777866278),(1392,981902380337037398),(1393,29058850871),(1394,9076798001594171441302),(1395,1148553159809269919),(1396,1139547058992291960),(1397,1144050652847808577),(1398,77078097798419908259995805),(1399,1139523968308584512),(1400,702640711069343772),(1401,7674633752569565028492),(1402,22884835383),(1403,11437445232199360462895),(1404,7674638256168252850309),(1405,1148538315999994054),(1406,1148557008100057269),(1407,131407076188294),(1408,16040648838),(1409,14966907031),(1410,180326685646918),(1411,1603411766384828484),(1412,56631627276341),(1413,162734633574448),(1414,62870636653085369849487496),(1415,9076770979996407218326),(1416,130857722839121),(1417,1612349146651205719),(1418,22817841237),(1419,6936846556150277352341345514569732),(1420,31133455808773400576843814),(1421,1148557009912316094),(1422,1387164214124494853),(1423,1540278906820018231),(1424,153935319130129),(1425,544969643463688223),(1426,270245118056071190),(1427,53332018757661),(1428,153938137980950),(1429,4612068869479248314397),(1430,140202632265903),(1431,11806208975238779371537),(1432,382840056878194717),(1433,2547833),(1434,1387164214929825821),(1435,9408852906269245431953),(1436,2793593),(1437,1144000075379777564),(1438,1148548761964372158),(1439,140202833731774),(1441,77078097838972647616594086),(1442,9408663734191356371094),(1443,1148548761964232863),(1444,140201625632927),(1445,9335178535360133603501),(1446,77078171454791262671929360),(1447,18791194679),(1448,140204712976574),(1449,8302034751047723122833),(1450,2924853),(1451,391858252255854614),(1452,9076770979996205965462),(1453,46734747762756),(1454,1396149973036736543),(1455,77078356151936474907336882),(1456,631424986975986773178157621302),(1457,140202632405182),(1458,1612420065151172678),(1459,24092655684),(1460,1396185707164639263),(1462,9076798002144061571207),(1463,981901280825409620),(1464,9408654726441876037777),(1465,1121518367436087431),(1466,74357129229057803783684231),(1467,1387177408264028189),(1468,180326819881028),(1469,1130525566757953671),(1470,1387177408398270493),(1471,1117016417210384541),(1472,77078356178938829271842975),(1473,1950128461331087391),(1474,1071986467646464175),(1475,2576128490155799620174094440783916),(1476,140201759989950),(1477,1144013269788205108),(1478,103374594981762692249214998),(1479,1860038328989499447),(1480,153933708501014),(1481,73752924623204367514050724),(1482,75566940623003356736667826),(1483,56631359103007),(1484,9335178507318895321174),(1485,56631157776439),(1486,10134429728),(1487,8120885333),(1488,1400679964164767782),(1489,544965794837348374),(1490,1396163716931960851),(1491,4464535452035131424790),(1492,1135006070264832052),(1493,1697904892972613687),(1494,139654889152609),(1495,1144037459044016224),(1496,981897982155816976),(1497,9408852905719624155286),(1498,9408965512753745240223),(1499,1878170376652759093),(1500,1387164214929825837),(1501,68010268423848631332905102),(1502,169328817692725),(1503,153937466892319),(1504,1026938368556441637),(1505,1319590975911280644),(1506,1148557009912447198),(1508,1008926177124515936),(1510,7121298999746992775313),(1511,124833028351988749761298454),(1513,13909340484164552802326),(1514,169331569106994),(1515,869299194305052705),(1516,9076870067985173766183),(1517,1396163717401862197),(1518,14905446623357811671084),(1519,864790092622602292),(1520,9076870067985174806567),(1521,1603336999258267693),(1522,162734499340336),(1523,544992183921860661),(1524,262474420603564631530274086916),(1526,1396172513494884405),(1527,18790735889),(1528,1603338098971418677),(1529,153933708443665),(1530,1148555359906750654),(1531,169328347848749),(1532,1148555359033942175),(1533,76473561133181838197891236),(1534,18791800854),(1535,1135006070667681844),(1536,544992184458788919),(1537,7121262956101197553687),(1538,9408695262138332397718),(1539,154485410668580),(1540,9408663734191759081622),(1541,1139536056761974812),(1542,126455515504783),(1543,139095402348572),(1545,77078356079876674463203382),(1546,1139537160098857056),(1547,1148555358832697527),(1549,1612349146650951735),(1550,76472749255711228795732020),(1551,138546586148961),(1552,1148544913472233631),(1553,981897982156128310),(1554,1135026966690889852),(1555,1148557008704356559),(1556,1035947774888738918),(1557,1013423177936904244),(1558,981897982156111924),(1559,140202632208556),(1561,140202632143007),(1562,9408979010356071800991),(1563,1603340847884836900),(1565,140200551743647),(1566,1148557009240957109),(1567,140202632265839),(1568,9408979019704268750876),(1569,153937466613789),(1570,7121262956101197283358),(1571,66526292205597),(1572,105015642783903),(1573,631425893670441575936614187166),(1574,9408843892471847182400),(1575,981897982155915292),(1578,106115691372716),(1579,1008905281101307956),(1580,8264965591174996852832),(1581,549700692219197856098387468438),(1582,869299194305134752),(1583,9150409306713055330424),(1584,56825896815999337094086789),(1585,1117016416471720056),(1588,1062963875161702575),(1589,9408956492908697215096),(1591,67101913924231918769062030),(1592,1013429776751501459),(1593,123708883837075),(1595,9334903780586948034588),(1596,28521922630),(1598,1148557009912037549),(1599,1116998269227999352),(1600,9408956494009484279928),(1601,1116971880478679073),(1604,311992928795602618697113722910),(1605,421971072472991200474520751223060037877782),(1607,1135043453593067585),(1608,1144050653183541313),(1609,1116971880478416927),(1610,169337474703413),(1613,1531270608053379077),(1614,1139547060267057180),(1615,1139547060267761784),(1617,1148557008703971487),(1621,169335864074290),(1622,27649114134),(1623,9408843892471176093750),(1624,572010484829167638),(1625,16710942820),(1626,5172640920948257390072743622705310),(1627,1148557008569901247),(1628,1148557009710751933),(1629,1148557009710866622),(1631,1139547607807819828),(1632,153938137628689),(1634,18791276561),(1637,32039855016569794759639046),(1641,762603103169254499858438660102),(1643,136902150111284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755667,get4 s2755667 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755667 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x221a165c2cb14ad 0x295e22f817b15d6 0x3272575c623110d 0x19a45a0c0e302a2) (w 0x5ec203895d0e02 0x22e25b5c45f14ae 0xe4a5e3c407116a 0x22e41bb86550872)) (q (w 0x231436e8bc7095e 0x228c5a0865f0cca 0x295c458817b10a2 0x10e622f8b6b1126) (w 0x19d6624867518b5 0x21a52bcacb0a35 0x2b5c2dd8737187a 0x328c5c08b509683))) (q (q (w 0x255444e4b6b8bc6 0xa2c21c840716d6 0x2574449495588be 0x1c1444e88fb0a4e) (w 0x1f2c06084370c8e 0x2d0440c840712aa 0x1c1622f828b0872 0x224c3e58c3513f1)) (q (w 0xddc0d586f904ea 0x1c1424d89ff113a 0x20642f1817b080e 0x117c14584391682) (w 0x9d60a880dc82f7 0x4d2145c64f0cbd 0x61412f443981ee 0x2c642c6895888bf)))) (q (q (q (w 0x28743dd464f817a 0x15c4003800d0016 0x1be62e189350ade 0x2202382c49b094e) (w 0x31bc19249558a56 0xace159832e864b 0x12fc3b1800d0e35 0x2e7c0bd471b8992)) (q (w 0x2c6600687ba82f7 0x2c006800706a1 0x2e060c3898e96d7 0x1e825e3c4850f39) (w 0x2f4623e8bcb8916 0x23524d2c1871349 0x1d225f5c40f0162 0x1d265dc8261031e))) (q (q (w 0x25fa5dbc913176d 0xa144054bb98916 0x30661868cba9823 0x197c48988c503a5) (w 0x1b43a741d38cc2 0x30d603781389863 0x12045b74c398996 0x121c3ac4c3d88e2)) (q (w 0x752629c47518a3 0x31e43324c5b8426 0x11d42438c4e98cb 0x2f1a636c48b18cf) (w 0xa8c3a44bc788fa 0xa9c15b86928547 0x2c741ae86fa8e93 0x122c42f46fb831e))))) (q (q (q (q (w 0x2f413a8b290f42 0x103c12c4c6f82f6 0x109425282f7086e 0x90413881a904d2) (w 0x172c65d8c5284b3 0x2f6c17482591162 0x197c48988c7118a 0x21a445180bd0cc2)) (q (w 0x275c391425982f6 0x275e1ae8a5e8e47 0xd94005800d0695 0x18d40d94c7586d2) (w 0x9040c0801a8367 0x267a00dc269084a 0x136c5e2499f817a 0x31ee2438c2c98f3))) (q (q (w 0x68c4a04c8588ea 0x1a40414c8785f6 0x24be49782608107 0x22da646c24113c1) (w 0xcec6344c97855e 0x306219dc74f0bf6 0xa841304c198b9e 0x32860d581029933)) (q (w 0x6ac651c28b01b9 0x3222652c0bd0482 0x23045ed8271056e 0x198432f8913118e) (w 0x329e05e824101ba 0x32a6356891317a9 0x1a141354cbd8482 0x18d458e8a5f0d4a)))) (q (q (q (w 0x13ec65e80c3174a 0x30e0d58241030e 0xbd432282b704b9 0x197c4898b8f05f2) (w 0x9ae1208c430cc2 0x173c39b830d0021 0x9ae253826a8023 0x9ac180829504b9)) (q (w 0x231c5ed8271040a 0x374330865f1226 0x4440c80bd0482 0x1d9c3b6869102a6) (w 0xc9c245862d0f56 0x228c2ff85b90bde 0x325c173875c8023 0xfec3c542058482))) (q (q (w 0xcbc0f4822b0b0a 0x231c2aa86bf1206 0xc8418c8bed03aa 0x314c2b7861305d2) (w 0x31ac64b85b902ae 0x20c444e82050f96 0x81645b84870022 0x312a135c3d50b09)) (q (w 0xb9e2e7829588ea 0x24d2180c48711a6 0x7a4629856f04d6 0x1cdc2e7891f0aaa) (w 0x206418086918b72 0x81626f842f040a 0x244c2938a0104b5 0x325c12088dd0d5a)))))) (q (q (q (q (q (w 0x31ac3e58b5105d2 0xc0624385e313fe 0x2d4418086911031 0x460088831040a) (w 0x2302102c153151d 0x2a3a180c0dd0d46 0x2f410246918296 0x9040d58ba2840b)) (q (w 0x2f410287a50e6f 0x11d455547678916 0x22de24385e313f2 0x3b62438b4901d9) (w 0x17643aa864d1181 0x1e52500c2a111a7 0x267c46c4ba3988e 0x1d3c2b8819b010e))) (q (q (w 0x23143aa864d05aa 0x173c5d1419b8e96 0x11d42aa83071896 0x10bc2ec819b1206) (w 0x137c253848b0b72 0x28a417387b48337 0x17fc26f842f0336 0x17ec58884e88337)) (q (w 0x17ec40384dc85cf 0x2a22403c61308ea 0x1d9c0cd4b11830e 0xd3c0538adc8337) (w 0x11d40058007001a 0x2d2424584870b72 0x66e12b819b0626 0x9ae2fd81e904d5)))) (q (q (q (w 0x15bc48f8add926a 0x2e8e2e78a3d1896 0x312c48f85551206 0x137c2dc842f08ea) (w 0x66c40285cf090e 0xc7c0764ba58ece 0x1d9c0cd8805174a 0x122c62187968337)) (q (w 0xba446e86b10cce 0x121c62687b716a2 0x16e42f189ff0e46 0x11d45d147678336) (w 0x201448f85551206 0x27fc3918c4d0ece 0x44315819b16a2 0x16e421785e3090e))) (q (q (w 0x54c592401189be 0x4e20cdc241017a 0x15cc03a858507aa 0xa323b3cc530bf6) (w 0x2e961348ba384ae 0x244c46288d904b9 0x2e4464bc6610cbe 0x74410f4cc3816e)) (q (w 0xcec17383d90e22 0x24dc3a78c530ae6 0x23144e041d1858a 0x1eac05b8b910cbe) (w 0x227445887cb0916 0x1d9c13d821e8677 0x314c0e880750ae6 0xb1449b874f0616))))) (q (q (q (q (w 0xf6664b80dc83a3 0x38c330891319a5 0x54c0e8471182a6 0x1f620e8c2d70f56) (w 0x33143b3c6690e32 0x122c3d581531383 0xc2c0e880ef0f16 0x22745d288190676)) (q (w 0x74600888b1094a 0x22c42528cc30f95 0xcee16b87ab0542 0x1a9c3c586671989) (w 0x61c0da826113de 0x149c0cd88931032 0x1eac49b833b0ada 0xa8416b82c50e9e))) (q (q (w 0x310c0c381d28337 0x1eac29380b71126 0x22c425287cb0916 0x2f412c80dc83a7) (w 0x3bc4e0878a84b3 0x54c12c88190616 0x66c0e9848b0f56 0x4445884a503a2)) (q (w 0x299c62387ce8337 0x74e0608ca083a3 0x121c173857313e1 0x187c0e8425988ea) (w 0xb9e2c5843483a3 0x161219dc0bb19a5 0x5542b9878f07f6 0x121c2fd825913e2)))) (q (q (q (w 0xb5c3d7874f08ea 0x1c5430f82c5126e 0xcec54741558ea6 0x13942ec87550c9a) (w 0x1ebc0fd85d902aa 0x22ac15082d70e9e 0x1e3a0aac61f10b2 0x329c6628a2901de)) (q (w 0x54c08988ab064e 0x1ebc2ec87550cd2 0x187c0e881550916 0x20c20aac0110336) (w 0x2ada0cdc8b10c46 0x5540cdc19b0c56 0x6fc35840118022 0x32920aac0c117b6))) (q (q (w 0x15c440341bf82a6 0xb143a78307126e 0x10bc22d41d185aa 0x2a3a008c01109be) (w 0xcee0608259828a 0x9620e9c1d31959 0x2afc3e287a50c2a 0x9a42dc87230916)) (q (w 0x17642af875084b3 0x1f143e189b90c26 0x96424d84a70f66 0x7444fc85b90e46) (w 0x9662f1842f09be 0x1e540a2899f151d 0x96465a85cf0f6a 0x74448184750aaa))))))) (q (q (q (q (q (q (w 0x122c26f85b9085e 0x149c44b41d18022 0x122c19d87ae84b3 0x440e887cf130e) (w 0x23145c641d18c3e 0x17643aa874b0d66 0x122c19d879688b7 0x247c14a433b8f6e)) (q (w 0xcec40285cf09cb 0x7443f5819b15ae 0x18ac00884df085e 0x7542698c3283a3) (w 0xb4416a82c5185a 0x283a16ac3131692 0x6ac2ec874b124a 0xcec14086f48677))) (q (q (w 0x30a4616800d000e 0xb5445b84750016 0x16e424387231692 0x2f4c2ec42d58626) (w 0x185605e8cc08bf7 0x1eba215c42b0a1d 0x261c16a848b040a 0x74430f801105aa)) (q (w 0xb5618c8b48840b 0x30cc23a8971147a 0x66c2f18487189a 0x18ac0e882050fd6) (w 0x74c44e41d18022 0x206406085b90e46 0x23143c441d39682 0x197c6374205918e)))) (q (q (q (w 0x20643e584df040a 0x74c41887ff1682 0x1eac3e58145094e 0x74400887ff0916) (w 0x1d460d5869c83a7 0x129c17e8b8f1959 0x2dc24587ab028a 0x66c45887cb136e)) (q (w 0x440e887ff03a6 0x314c16a81d483a7 0x121c56b8c6b1866 0x74c00881d10ffe) (w 0x19a438c84e885ab 0x1e2605e83e901c2 0x3bc07087670f15 0x54c2c28555061e))) (q (q (w 0x179c2c085fc8ecf 0x15ac3c48767126e 0x206405e8b9b113a 0x314c25281530502) (w 0xb540cd88b105a2 0x1ffc24587ab03a6 0x462dc801103a2 0x11d418384dd1429)) (q (w 0x170c65c83ad0aaa 0x32e463e830683a3 0x74465d81d38b86 0x442e184df085e) (w 0xb561288b5e83a3 0x1eec05b84a707b1 0x34003800b02ae 0xeac23a8c67147a))))) (q (q (q (q (w 0x55e15084870512 0x247c37c81550de9 0x34003800b05d2 0x11d46338c4b09ba) (w 0x55c1d685550916 0x121c2e184df085e 0x15540f4858482ab 0xb841d5828882af)) (q (w 0x170c65d829702ae 0x5542b78bc507aa 0x247c0e882888b03 0x15540aa85c31976) (w 0x440e88581075a 0x15bc1358bc482ab 0x121c1708475185a 0x155424583ad052e))) (q (q (w 0x55414a8289123e 0x170c26f842f03a2 0x72c19141558022 0x30c65741d18392) (w 0x30b465c88b7050a 0x1db426983411852 0x18b458d8b490ed2 0x17bc19383130e46)) (q (w 0x170c2ff85d70b72 0x24941b640c3890e 0x157c27d89e10d42 0x9ac2968aaa84d7) (w 0xd4415785af047e 0x2c6338c29069e 0x266c076800d000e 0x178c2dc8b511692)))) (q (q (q (w 0x11d424584870b86 0x9ae2b78bc481db 0x95214ac56f18f1 0x16bc0768319063e) (w 0x2c1a885c3069e 0x342f185b9000e 0x30b42438475052a 0x121c0618475052a)) (q (w 0x1c9a061c1550022 0x61c61b80ed9702 0x231446c41558482 0xa143ca42558cbe) (w 0xc66142881085c3 0x1e8a1a0cb970f69 0x6ac0df87af0c06 0x54c5598bd4837f))) (q (q (w 0x6fc295888d0f4a 0x6fe2458241017a 0x27822c0cc6501c5 0x7f434d46038c9a) (w 0x2fdc0e087d90486 0x244c342871917aa 0x2aec33086650cd2 0x205425281c181c6)) (q (w 0xa140c38153103a 0x6fc1708319064e 0x138a0dfc52d0916 0x200c2528cd71736) (w 0x6fe0618011037e 0x9040aa89e513c1 0x225c311882885c3 0x18b648b882a89c7)))))) (q (q (q (q (q (w 0xabc38882231575 0xddc45e80bb030e 0x1ca44d346f982ba 0x1be45334729941e) (w 0x298a3b3c8591156 0x7144df8c3706ae 0x1b8436c86891176 0x1384251849d072a)) (q (w 0x20d442c83770ece 0x1bea251c1870bde 0x198431e89131176 0x1c445f580e30e92) (w 0x207c416879712fe 0x122c39481a7035a 0x128e2518623094a 0x30c251852d09c5))) (q (q (w 0x38a251c1bf0022 0x1d261578711980e 0x61c41a815d14ce 0x2ee40c381c08ecf) (w 0x1d9c31184a5105a 0x128c316852909c6 0x70606181bf0022 0x6fc0e087b10fd5)) (q (w 0x40c65640c38186 0x7064d68394837f 0x90415789151651 0x9c42c58a568947) (w 0x163c38344e392b2 0x6ac32384e30936 0x1f12294c0bd06ee 0x2c6c5a88cbb0bee)))) (q (q (q (w 0x104c5ca462d8b86 0x9bc382823f0a56 0x81431682e9171e 0x178c070865f118e) (w 0x25fc56b84870b86 0xa1c05e804f0916 0x81629685290b72 0x178c1418b610681)) (q (w 0x204a1a0cad70b86 0x8141a082830a56 0x13840e04205890e 0x2f41bb86470683) (w 0x3844b480c489c3 0x193c2c784e28a53 0x1ebc0a984e089c7 0x138600889a10916))) (q (q (w 0x138440e82830185 0x4406182050022 0x1386565885a840b 0x188c027c287009d) (w 0x460618011040a 0x30e15087e104c1 0x19a407787d50f01 0x17643e087550616)) (q (w 0x1e84061828d188e 0x221c43f81870916 0x30e23e80110fea 0x1b6a102cb5504c1) (w 0x15cc2c283e906ee 0x220423a84871792 0x153429383370e9e 0x38c1858bd68c5b))))) (q (q (q (q (w 0x19a41468c470f82 0x18b450585d90eaa 0x18b6443848b0f42 0x31a2323c3e10b09) (w 0xb16162874f126e 0x44061847d0c59 0x173c22584e48187 0x1d743e044e5890e)) (q (w 0x173c56e80868c5b 0x9043f1464f8ade 0x11d45e4864f101e 0x188444584870542) (w 0x443fa8187104e 0x231c26d862c8db7 0x96c44086a113fe 0x203c157824102aa))) (q (q (w 0x11d427287a11792 0x240c2a185550916 0x10bc43f81870db6 0x121c2f187f50b72) (w 0x4441386211116 0x1f04110874484b7 0x15bc5c48b490b0a 0x18b6599894089cb)) (q (w 0x203c0d584e505d2 0x1e845e488810c9e 0x27e424584750a4e 0x178c243825b0a9a) (w 0x221c41386211116 0x30e06180110fea 0x30a12dc4bf13fd 0x126c55f40c388fa)))) (q (q (q (w 0x203c2b784e58c26 0x11d414088811792 0x121c2dc89b90e46 0x1c16060845a8db7) (w 0xa3a383c1ab141d 0x11d45e4856f010e 0x221c2438ad70db6 0x14343008abe810f)) (q (w 0x116a286c80f1102 0x180625b80c105fa 0x1f043c0830f01dd 0x38436dc13f029e) (w 0x1e84140880f017a 0x1d5433482d10916 0x4431088270bb2 0x1d9e0a780e08e8b))) (q (q (w 0x15ac2c283fb0f02 0xa04407850d017a 0x24943a282370aaa 0x17643aa874b0cd2) (w 0x1e8423a84871792 0x1884413887f0916 0x221c06180871116 0xddc0e040878022)) (q (w 0x2f429383e91102 0xa042b9880f0b0a 0x10ac0ca86db03aa 0x169c2f284871792) (w 0x27e4505892d0b46 0x122c3d085b905a2 0x136c619450d8a9a 0x16141fd87808db7)))))))) (q (q (q (q (q (q (q (w 0x1afc19782210456 0x50c1778a21118e 0x203c0d586db0f82 0x15c4293864f1102) (w 0x11d4150893b1792 0x188444584871206 0x21c2a6850d104e 0x442dc88870f42)) (q (w 0x142a043c0c30916 0x21a061c18906ba 0xc4c5a4408788fa 0xc0605e83008a17) (w 0x143623a84871791 0xdb235fc0b707b1 0x157c1b6c8b50b16 0x2f427147458936))) (q (q (w 0x30fa271c1ab06ee 0x1d2c5d589c505d2 0x23c0534769817a 0x2e3c32f8bbe8edb) (w 0x1f664d18b4e8f13 0x13c3fa8241030e 0xa14407404f90fe 0x440438827009e)) (q (w 0x1f8e0d58954809f 0x4405e80870a52 0x4424587a102a2 0x5440c38748900f) (w 0x22dc14187f4916f 0x21c0278807101e 0x4424587a110fe 0x4623e80870a5a)))) (q (q (q (w 0xb8465c85cf1015 0x1d542a1864d0bfa 0x178c0c385d91512 0xa0419d880a809f) (w 0x1c8c431804f0fe2 0x19ba027c01102f6 0x1c1c589880b0abe 0x202c46e87bc810f)) (q (w 0x2d4433782e90626 0x249404388630ad2 0x17643aa874b0d66 0x440bd804f121e) (w 0x1da424d843a809f 0x17643a588c5017a 0x13c436408786ee 0x44315861f1046))) (q (q (w 0x138c43142e182f6 0x14ac608801102f6 0x218442f82e110d2 0x1cca19dc17b0022) (w 0x23d4589858f0c06 0x129c5228bc50abe 0x5ec42f842f0f7a 0x29ac24d86f88c07)) (q (w 0xeac327879d0c06 0x24643f885fd0542 0x218c271880b0506 0x21a43388865106e) (w 0x21b42f1886105c2 0x217c19d88230c46 0x21a4295801102f6 0x44430885f05c2))))) (q (q (q (q (w 0xa043f842e182f6 0xfdc26584f68677 0x1ef40b48459187a 0x13c43682e10c02) (w 0x5ec430842f10d2 0x311c5e3404f8022 0xeae0bd801110d2 0x5a41858c99067d)) (q (w 0x71411083ab0f7a 0x1d543268689030e 0x5ec00888690bb2 0x2184027880b0676) (w 0x13e008817b05c2 0x133417487050f79 0x218c4ff8b510936 0x2494008817b0e0e))) (q (q (w 0xcee2f185d90e96 0x173c1d5cad31879 0x1884436833b1016 0xb84430804f1046) (w 0x13e008817b10d2 0x161219dc4c9184d 0x163c38646018aaa 0x193e12b82888c07)) (q (w 0x5ec02784e314b1 0x13c60886718022 0x20f237cc17b0022 0x22dc5e34705896e) (w 0x218417086f91046 0x1fc2170c17b0022 0x202c17086f98506 0x13c0bd80110ce2)))) (q (q (q (w 0xb862e183aa809f 0x173c2b884e51015 0x27e44318cb90e9e 0x21b42f18cb70e46) (w 0x16dc315861f1046 0xeae0bd8011009e 0x21a4272c52d009d 0x5ec008885f0756)) (q (w 0x2ac47f8c3c8757 0x19a40b4830b01be 0x176462387550f7a 0x1164008817b0756) (w 0x149c43184e31016 0x13c21784850f3a 0x5ec00888690756 0x84c4b886b48ce3))) (q (q (w 0x184c2c28157052e 0x30f41fb84c90ade 0x239c2f18903090a 0x19c4411862110da) (w 0x5ec00885ef10d2 0xeac02785b70a06 0x1b6c156401189ca 0xba4366404f9692)) (q (w 0x84e26d85f682af 0x5a156c1530f49 0x7520f9c08503e6 0xd1c21a42338466) (w 0x262c63b4345868a 0xeae0378136868f 0x98221ac55f1625 0x69c2b345f7830e)))))) (q (q (q (q (q (w 0x18fc28b851b0e86 0x2262218c40f0862 0xa8a338c8ab16a2 0x2262151c63d15ee) (w 0x1cf235ac5351626 0x2c4c507868b0412 0x544071468b8d6a 0x1b36066827e8d6b)) (q (w 0x5236dc303132d 0x6dc36640158312 0x6641b4850e8d9b 0x131431288828e0f) (w 0x19c42b488a70c26 0x22ac40a8875061a 0x18ac41646719132 0x189c53488a68e47))) (q (q (w 0x20b43918883098a 0x205443a85d50ce2 0x1842338c8991156 0x163c48e472384f2) (w 0x1da60c3835914be 0x226429586711145 0x1c8e2d287228ce3 0xeb2403cad50a2d)) (q (w 0x1b3a16fc55905be 0x133c0058007001a 0xb7c48f8b1b1976 0x23ec42587a7091a) (w 0x223c07186611226 0x5742ea85370ed2 0x3b216fc629114e 0x61c5af8a71047e)))) (q (q (q (w 0xa0c3fd888f0a02 0x3b431488a681db 0x21942d984110a5a 0xa143fd882d05be) (w 0x307c45140ed8506 0x21d4455851101da 0x223a16fc671102a 0x32e43fd89f91622)) (q (w 0x178c315882d0502 0x14cc07688a305be 0x22ac40a88750baa 0x37a076c6710a22) (w 0xdbc5d982df8156 0x1d2c33489250a2e 0x228c2d285d90eaa 0x14dc29a828513a6))) (q (q (w 0x189c54a8290875b 0x223a367c82d0bae 0x12a4432852d0ed2 0x110a29bc4c50a6e) (w 0x1c8c309883d95fe 0x1fec29b80d304f2 0x1b3c451828308a6 0x22ac26288150baa)) (q (w 0x205445583ad0a22 0x10442278442875b 0x3b41d688828a6f 0x303a076c67110ea) (w 0x20b4296888f116e 0x137c14182850ff6 0x19c6142882c875b 0xeb61d688830c46))))) (q (q (q (q (w 0xeb4453861d0ce1 0x4e461880ee875b 0x1f1c3c384c70616 0x12143d3813f029e) (w 0x38c06f813d0156 0x220c2ec87550cd2 0x188430f88a7105a 0xeb61d688a30c32)) (q (w 0x2b3a367c0d11871 0x165c221472386b2 0x46408f80dc8b2f 0x21d41d680ec8233) (w 0x24cc21040ed902a 0x23b44938a70823f 0x8a1d6c535030e 0xf2c17340238346))) (q (q (w 0x135c1c642e7879a 0x217229ac4470892 0x29b41ca47878022 0x1d4c33486df01c2) (w 0x53c54248e78eaa 0x5640a4877091db 0x23d609f8a848ee3 0x9fa487c7b30f26)) (q (w 0x5ec3f9403f807e 0x12fc60b49158fe2 0x269c0fe81c4922f 0xc2c61c41fd830e) (w 0x4fc055877d0f7a 0x2a1406f813d029e 0x1d543348bc7187a 0xa1443449198bb2)))) (q (q (q (w 0x140248cc47d1232 0xd64530451f8a3e 0x249e1ee8584923b 0xcde19b879b0469) (w 0x5ec1428a8510f1 0x25842ec479b9232 0xa844af877a9267 0x16dc19b8955867e)) (q (w 0x1d3447d89611782 0x53c3bf813d0bb2 0xc2c142887902f6 0x12143cf813f0f7e) (w 0x24640bd82810fe6 0x153443843378f36 0xa043f9874d176e 0x24640bd83370a86))) (q (q (w 0xa1443c43378bb2 0xcde48c817b066e 0x332c48882250349 0x102412e82a706aa) (w 0x1644210858f0816 0x199448988fb0d0a 0x53c07188490cc2 0x121464f87ab078e)) (q (w 0x3b414087ff10a2 0x1e2c134891902f6 0x1dac31741a5850a 0x23ec21084090d1a) (w 0x38c424866106aa 0x18be18586ce844b 0xf1c112813f0f96 0x5c42428c9f0f56))))))) (q (q (q (q (q (q (w 0xc9c2f784df034a 0x9a448c817b01da 0x69619b828510a2 0x4fc3c1862f0f85) (w 0x1e8c542813d029e 0x18be59c8426844b 0x259c367c1871265 0x896112876b8c5e)) (q (w 0x8923cdcb391629 0x69419b89190502 0xa043b54225890a 0x11c424082251556) (w 0x1dca112c1a51232 0xc2c068814f1872 0x1e4c4878a8502d2 0x12140d28337139e))) (q (q (w 0x8d43b7476b8502 0x4128813f028e 0x70c0d0802d04fe 0x19a41348a8501be) (w 0xcfc11085d90eaa 0x163c205877b0542 0x23ec0c28a550842 0x29f42ec874d12c2)) (q (w 0x13b627685d88edf 0x2a140d2490f8156 0x156427f87c492b3 0x9a40008c551502) (w 0x332a000c30b0b6e 0x4fc0598c4f078e 0x162c20489590002 0x109c210808b06a6)))) (q (q (q (w 0x24940bf818514aa 0x1d343a5896111f6 0x243c3b785d909da 0x175413480ed08e2) (w 0x121424081a5066e 0x1dac48c817b044a 0x22e09e8a848003 0x2dba000c1a50002)) (q (w 0x24d20d2cae102f6 0x2c1c642258b9a 0x2ccc139433787a6 0x1dae1fe8c2c89ff) (w 0x165a3b7c4c316a5 0x131c06a45978b26 0xc06a49198892 0x1d06008874092b3))) (q (q (w 0x123e2f485e3091d 0x14224afc43f071d 0xae4360418d831a 0x16842d684428a13) (w 0xd341a784428d83 0x262e31086ea92d3 0x202a4cbc62b0dc9 0x21aa4d0c80d02f6)) (q (w 0x30c5f449a38c3a 0x1a8438e86c913c2 0x10ea4d6c4fb0cfe 0x248646289c51242) (w 0xf442c789d70861 0x24944e2843b0e1a 0x1ca40d689ad118a 0x219441b82b1030e))))) (q (q (q (q (w 0x21ac1bb84fb0bfe 0x208a170c86105c2 0xb8617083d1850a 0x151438684610d15) (w 0xf2c45d88c5124a 0x3840e086610cbe 0xddc27d8511117a 0xb8617086f88797)) (q (w 0xa0c0d087290fe1 0x1ef418f89d914ee 0x172417080ab016e 0x183a170ca5910c2) (w 0x26b453b8925086a 0x21ac1e582b10156 0xa14411815d0022 0x1ca43de81a1063e))) (q (q (w 0xddc14187f1117e 0x17fc170885f14b2 0x21842e48865106e 0x208c00889a285c3) (w 0xb86170886d050a 0x10c620684af1169 0x10d63f88967072d 0x11863b4858b12b9)) (q (w 0x1be626a84cf1859 0x8924d1c0110fe5 0xf940be49ad898a 0x5f609c85cd07be) (w 0x11324e0c40b0841 0x16942b789d7871a 0x27662e686110c26 0x214a4f2c3d30719)))) (q (q (q (w 0x13144da4a0f8c3e 0x295e0b489ea9443 0x111c22180d513ca 0x1634263817894c3) (w 0xc3430941798156 0x17341c68a6107ba 0xc2c13f4a61898a 0x19d2531c5d501a2)) (q (w 0x114c221467581a2 0x16ec5af4a678b8e 0x131c3dd4a698496 0x29c6228805c94d7) (w 0x257254ac4c514cd 0x260e2038b4f1306 0x22ba559c4bd16d9 0x1cb41074ab78022))) (q (q (w 0x20bc20f472d8a32 0x22ca20fc8fb1176 0x2b3e008882f8c52 0x228256ac2650389) (w 0x9c2164add89c6 0x242427185c4804f 0x1d260a887489213 0x20be3d7848b105d)) (q (w 0x1c423ecc2410fb1 0x233a57bc15d0562 0x6c46514aff89a2 0x2c4623f888a8363) (w 0x1f7a538c41114e1 0xcda3efc20b016a 0x2ca627b846f08f6 0x110a3f0c7e10415)))))) (q (q (q (q (q (w 0xf842224b3987c2 0x9944d34b4187ba 0x122423b800684cb 0x17441c1892896a7) (w 0x2d562eb852e9253 0x1ebc5afc1531509 0x20e441a4b618916 0x23c04981109713)) (q (w 0x2e5615d8260971b 0x1d52588cb110f5d 0x9ba571c5d915c6 0xec41b14b9b9916) (w 0x233e25e88ce86c7 0x183413c85211409 0x184a290c4c50c22 0x2a545808bb984f2))) (q (q (w 0x2f4e2d28b7b11c2 0x131422985c90a42 0x13142298bd28a43 0x2fae4b3884897a7) (w 0x524254852d0fe2 0x288c30887b304f2 0x172414287eb17a6 0xe9424a4a23898a)) (q (w 0xeec61644958736 0x30b25e9c46507aa 0x18744014bf788de 0x303e30e87ea980f) (w 0x2a7260fc0111001 0xdbc33f8445118e 0x16bc28f8448953b 0xa2213bc27704f2)))) (q (q (q (w 0x170c485827703a6 0x104422888010bc6 0x133c63d42778a5a 0x170c13b8b1b1976) (w 0x307c3f942779002 0x288c144427784ee 0x200413b89150a3f 0x1be41358c2c9447)) (q (w 0x1e4a135c48d08f2 0x1fc41358967164e 0x14b44008277122a 0x20040e98a230fea) (w 0x37435e865e84d7 0x251c2e18cb88d7b 0x24541358b1b0df2 0x2faa37cc80104ee))) (q (q (w 0x1fac0a689478a5a 0x1fd451287b30df2 0x200448a826b1536 0x1ec40a6c2770fe2) (w 0x9de0a9894684d7 0xc05346f98f26 0x2d6453d838d1422 0x104422885c70892)) (q (w 0x3440ba801c8f63 0x1fa466b876d0032 0x6ac1ef877314e2 0x146c1c683f306a6) (w 0xf44f283950726 0x1fdc27d84df06de 0x1b7432f89250ff2 0x1ec405580e10cca))))) (q (q (q (q (w 0x242c295852d08ea 0x1be43f8879302a6 0x5d64008c1f0fe6 0xc06a828512e9) (w 0x251e0a68803000a 0x32124bac76d0061 0x110c4ba894709ae 0x14b423a87b102ea)) (q (w 0x1fc422884110a56 0x171c48588010df2 0x146a0bacc1f0fe6 0x1b6237cc4fb16ce) (w 0x2e0c3d947b192f6 0x1554283830f0e4e 0x2ce461645078a86 0x17f423c85850b4a))) (q (q (w 0x5ac11d833f0a0e 0x10d455383e90ee6 0x259c37c836f0f62 0x123466b87f10356) (w 0x9ac3f583470916 0x14b43fb84fb0bba 0x5d4080852b0ff2 0x200460f87f30b8e)) (q (w 0x5360a688031216 0x1daa0b5c9ed139d 0x4f4424417587ee 0x259c48a845302d6) (w 0x1fd42818801083a 0x11f43f8426b829a 0x20040a687f504d6 0x9ae09f869c829b)))) (q (q (q (w 0x5360a6852d0fed 0x301a1a3c9ed1855 0x10d60a687eb0a3e 0x1ecc283c13f1469) (w 0x171c467817514ae 0x1ecc0bb87728a3f 0x38409e813f029e 0xd1a28fc51f0156)) (q (w 0xbf4518434782de 0x1fc409f88030bbb 0x13dc23d87b3098a 0x1e4c0ba8c2d14ae) (w 0x13da393c9ed068e 0x12f420b8a670a7e 0x13143e9453f8e4e 0xbf413888030b1a))) (q (q (w 0x14ac3fc897d0356 0xcd40b487b3016a 0x197c49288c70a7e 0x1e4c28f86650dba) (w 0xd1e21a8cd7068e 0x16945bd8b011529 0x147e2628453086b 0x1eca1a3c453068d)) (q (w 0x14fe174831312fa 0x335a393c40314ad 0xd1c3f987f909c6 0x175406889b48ed7) (w 0x1ec623d8bf68ee7 0x1eca3e9c31115b5 0xb0c19f4915816e 0x259e1238022928f))))))))) (q (q (q (q (q (q (q (q (w 0x335c29584e30ff1 0x296a508c7ff0fe6 0x281c42d4a2389b2 0x14fe46389250a7e) (w 0x2a9c1bd80130c79 0x76434d851b0d26 0x127c0e1858d0492 0x249434286dd04e2)) (q (w 0x199417a82f9118e 0x6ac07080c50cbe 0xc9c3fd87ed016a 0x1ecc0a5852b0ff2) (w 0x28441a387f51446 0x1ffc66b87ff0b86 0x2e40d4828a940f 0x1d1a145c58f132a))) (q (q (w 0x8f23a3c0ab016a 0x177c12385670e42 0x249429f8271079e 0x13ec35e820d118e) (w 0x3843fb80c50cbe 0x1fec20e87470a5a 0x54c0a6842f0bfe 0xd1c3fa8a070f26)) (q (w 0x14ac3fc81ab0b86 0x1fc211ec7ff19ae 0x281c3c9823d04ee 0x8f63ff83470fea) (w 0x644205828b1785 0x199447d86850842 0x38c1ac835b0cc2 0x8f422887f1164e)))) (q (q (q (w 0x54c29587f90356 0x1fb41a387f519ae 0x284450387930ffe 0x1ffc30d814c847b) (w 0x1daa11ec23d1006 0x1ffc11e87f50a56 0x9de57a88de847b 0x8f2145c6250fe9)) (q (w 0xf3427443cf973e 0x1fd452587b28a7f 0xf3c3f984c509b2 0x8f22b3c803047a) (w 0x7b429745df8c4a 0x155c045833f077a 0x168c2f4856f185a 0x30bc60b86130b2a))) (q (q (w 0x175c401830d0ace 0x8f42eb828d047a 0x8dc2b38a0283db 0x1fcc40185cd03da) (w 0xc3414641ed879e 0x7b42b485670c26 0x7b611e85d71006 0xf3e118874f1415)) (q (w 0x200a2b3c0f50221 0x10f41c646bd8c3e 0xcdc222472195f6 0x3442ea844c866f) (w 0x200c11288008ed7 0x5aa4cac61f0c4a 0x26520b5c4f109ea 0x26565e989a307ae))))) (q (q (q (q (w 0x268c4ca816b0fe9 0xba451887b282d7 0x1fac2e6884f1466 0x187c3158803183a) (w 0x1fd43c981531346 0x32144e784790fe2 0xeec5e9816b185a 0x2656237817482d7)) (q (w 0x2e2a503c5cf1405 0x2f4c0ba846913fe 0x2004145816b1002 0xdcc6654a0b82d6) (w 0x2acc4f2437b86f6 0x5d42e68afb08ce 0x18643fa880309e2 0x282c0b588010c4a))) (q (q (w 0x230e46888c288cf 0x5ac40089950515 0x119c3f98b9f0fe2 0x53411e8c0e82d7) (w 0x119e0b587ff0517 0x1fa418f8bbf0f65 0x23143808669163e 0x265620384210dee)) (q (w 0x1fc44ca852b0fad 0x2f4c234846f0c22 0x200c2e1823d0fd6 0x5ac3ff87f508ce) (w 0x1ecc18f87e888d3 0x5d24cac0b7017a 0x230a0bac7f508d2 0x27921ebc3d707a6)))) (q (q (q (w 0x30b421e8afb0a56 0x170c0ba87f307ae 0x1fd427884671006 0x5ac3ff83bb17a6) (w 0x1144208844282eb 0x18a40ba443d8b8e 0x8f43f587ff029a 0x12f41f8416b82d6)) (q (w 0x32dc65d4175874a 0x1b40f944678b9a 0x2f320f9c22f02ca 0x135411244698476) (w 0x12f635e82258ade 0x2ea233ac15f0ce9 0x5ac27b46bd9346 0x1af621786bc82d7))) (q (q (w 0x1c4a505c5cd1405 0x11f45ff47138476 0x289611582629423 0x321251ac4c502d5) (w 0x175c14544bd897a 0x12a4047834c8517 0x1ffa52dc43d16e6 0x288a53dc28b18ae)) (q (w 0x89461e4a238b9a 0x21b442f801110ba 0x189c310862b10d6 0x841df836a9537) (w 0xb9e1e482e68043 0x7a614b81e918b5 0x3d413f80770261 0x1ae41b1407784a2)))))) (q (q (q (q (q (w 0x4c0f08505076a 0x786288868a8027 0x2b605680b30c6d 0x21b21dac41b1261) (w 0x186437543bf8c32 0x187430d88268837 0x1a2e30d88868a0b 0x99a35cc417129d)) (q (w 0x24c62df819505b6 0x2e4a366c5d30d99 0x1e424a7c5bf032a 0x6545fd4aa78292) (w 0x5ec43c4adb8b7e 0xe1c5a14af590d2 0x221a1c3c1b70ba6 0x5c43b74afb8c52))) (q (q (w 0x28862e68a208edf 0x2c6e237847b0eb1 0x30f258fc0f5026d 0x11f42864b3988fa) (w 0x257e01e895e8a1b 0x1dca567c623159d 0x59c61c4773898e 0x1c1e2df87069687)) (q (w 0x2aca48bc5e9122d 0x13541eb4ab3882e 0x2b0e2ea8ac287af 0x230a0bec4db02f9) (w 0xd6420f48c389aa 0x20261a28808883f 0x10aa175c22b05d5 0x2f40df442b8b7e)))) (q (q (q (w 0x6c605c81b0837f 0xe3a0a0c1411159 0x3e436d438f94c2 0x96a07cc5ed0586) (w 0xfdc1f3425b8bd2 0xff41fb8aaa87cf 0x21c40bd88608bdb 0x2406589d68db7)) (q (w 0x2e7c41248ad8baa 0x27e24ebc8311046 0x16dc2a68a619436 0x17342628b6c8b6f) (w 0x2e0e1dd89ea96cf 0x1eb25c5c01110e5 0xd8c1c94b938022 0xfdc6124ba9872a))) (q (q (w 0xa225e1c3bb08de 0xa26193825704d2 0x2f360c3852d1129 0x2e4433089130416) (w 0x13da5e9c7ad016a 0x5bc6128beb87ae 0x131422984730906 0xa244198bd317ef)) (q (w 0x4940e882e497a7 0x169c2f584f704ce 0x1834309802707ae 0x11bc58080f3184a) (w 0x12a45b9847f08f6 0x114c2e38411087a 0x242c0a68287098a 0x21242968a1e804f))))) (q (q (q (q (w 0x9a401382e590d6 0x99a607c13d17f7 0xa5c0a6819d025a 0x7441918bd30006) (w 0xcd43e6881b01aa 0x14b410d812504f2 0x169420c88d10c22 0x10f42228a950d82)) (q (w 0x131422985c70b2e 0x2c045b982e4825b 0x4f426285c70c1a 0x2f4c607419d825a) (w 0x184c40d81250f9a 0x23841c68b010a42 0x4b40ce85a516f6 0x4b626284530736))) (q (q (w 0x99c44f85ad1251 0x2b54062817f0356 0xbbc0a6890b0456 0x4f440d80b50512) (w 0x114c61283d709ee 0x21020cec7cd098a 0x1a1421081c3035a 0x19940c2835511f6)) (q (w 0x275417588490cc2 0xf1c4538521113e 0x13141eb84f7027a 0x114c14188010456) (w 0x42c086878d033a 0xf5c27b816d02c6 0x2fdc4358c251066 0x1314229847f08e6)))) (q (q (q (w 0x12a446784968217 0x184a086c4530b8e 0x171c13c86110a3e 0x23ac27b419d898a) (w 0x9c1eb8bd30512 0x114c26f8497184a 0x42c086819d1036 0x2f4c1a34027898a)) (q (w 0x17fc2e3828711e2 0x5441448bfa83a3 0x9c2f481d11066 0x1eb4086819d1036) (w 0x13da013c4c50216 0x9c096810b8776 0x1f32013c453098a 0x11fc3d6410d8fce))) (q (q (w 0x6761778788825b 0x138c0e8c52b113d 0xa2623d8c248437 0x43605580b50219) (w 0x11ec4f681751849 0x21ea0bac4550a56 0x5d60ba82978436 0xa5a172c5a317c1)) (q (w 0x10f214bc8b3004e 0x1cbc28d836f09de 0x6ac27d82730d5e 0x14ac296889f112a) (w 0x86c43d8411021a 0x43614b817505e2 0x4f422280ab0189 0xdbc3e689eb098e))))))) (q (q (q (q (q (q (w 0xe5c37c89bb07d2 0x227c44a8a1f0356 0xbc4229852b0a5a 0x86c43d80271166) (w 0x43636f810d10d6 0x9cc13681790f99 0x14ac44f81ab12fa 0xbc408686b10e62)) (q (w 0x21ec22980271166 0x2e0c19b40278436 0x1f3447584c714ae 0x137c05580b5119e) (w 0x2f3424f410d9066 0x43413886af0d0a 0x114c14388010482 0x20cc271887b0b8e))) (q (q (w 0x9e0d58511004e 0x742086cca904e1 0xa0c0a64027804e 0x5e620383ec82eb) (w 0x746203897916f1 0x1c0c25784b51995 0x7440bc80bb0162 0x86e319881a83a3)) (q (w 0x263a14bc33101c5 0x11843b487010b1a 0x206c0ba82eb830e 0x4b20bac895004e) (w 0x22541418801116e 0x206c0ba886b0c66 0x2a3a013c52d004e 0x6ac341412d827a)))) (q (q (q (w 0xbbe5cf88ae82eb 0x14b444f87391129 0x134c30843318a56 0xcc417743378bd2) (w 0xcc61e1808485df 0x1084204840b1995 0xbf452743d7884e 0x11860a8884887db)) (q (w 0x12143cf451f86b2 0x21ec14388250a3e 0x116422b82eb0fe6 0x1bfc213451f883a) (w 0x1262290c3590e4a 0xd642a283b3065a 0x18d402880148767 0xecc1fa86f10ca6))) (q (q (w 0xf24141880d015e 0x290c1c98151005e 0x38c06f89d50d92 0x1bf433486890dba) (w 0x1fcc22c83590e02 0x137c28f852105d6 0x2c5441d841d08ae 0x541438824802b)) (q (w 0x107417587f308b2 0x21cc2958878802b 0x13dc2658ae080a3 0x1efc201848308e6) (w 0x5440a4877f0f3e 0x5407189d5027a 0xbac3f9802b10de 0x21e200ac6690a06))))) (q (q (q (q (w 0xece1ac82870c5e 0xd6400a8701084d 0x541d98824802b 0x157200ac2eb0fe6) (w 0x20020fbc1f7078a 0xece11e85df097a 0xf1623d871b02d5 0x28ba22bc3711549)) (q (w 0x22f224cc8c7118a 0x12f624d84cd122a 0x8ca28fc35316f1 0x14b427e42338472) (w 0x200c38288d689fb 0x301a290c3c508f6 0x534290813d097a 0x1f5c2eb823d0fd6))) (q (q (w 0x13f43f884550a56 0xf2c4ca8b62897b 0xa2c3d887ed1006 0x115425e816b027a) (w 0x14b43fb84fd0fe2 0x5ae0a6852b0ff2 0x5ae0b583470fe5 0x5ac3fa86290299)) (q (w 0x5362eb823d0fd6 0x185a0b5c057135d 0x255c38f423d94ee 0x17fc0f6428b83aa) (w 0x268c11289ce868f 0x18ac40088030fea 0x1ffc25ec6270c42 0x840fc44fd829a)))) (q (q (q (w 0x157c0d0823c8a43 0x8f62e785170a36 0x10ea2aec0590109 0x13ac5b14597816e) (w 0xd1c3f883c50f62 0x200430c8803061a 0x1fac0a687ff0002 0xd1c3f843c589fa)) (q (w 0x184c2b787b1068f 0x200c18683c509de 0x1fac00088010c32 0xf160a687ff09fa) (w 0x20044d183b3068d 0x1fd430f86251006 0x1ffc27e87eb078a 0x29b428d4347829a))) (q (q (w 0x163c202858b04e2 0x53435e87fe8767 0x2d434843c58fea 0x200451987b309fb) (w 0x29ec40187e90c4a 0x1fd41a3814d0ffe 0x1fd45ef83c50fe6 0x1faa1e2c14d0ffe)) (q (w 0x12f60a687ff097a 0x4b22efc36f1765 0x10bc2278a350e8e 0x1fa40a687ff078a) (w 0x4b620e8803068e 0x142c3c98c470f65 0xf1425e87b108fe 0x4b43f9814d0ffe)))))) (q (q (q (q (q (w 0x7b43f8412d9006 0x37a096c4bd025a 0x12f61eb81ed8172 0x1d543a6866911f6) (w 0x273c1e3862f8bb2 0xd1c3f483c50ff6 0x2ffc0a687ff0fe2 0x28440a687ff025a)) (q (w 0xf140a687ff025a 0x5360a38a8e825b 0x21f21a3c3df0b05 0x21ec57086190a16) (w 0x27a21e2c47d08f6 0x12040d245838992 0x21cc23e833b08e2 0x164c0f485fc8677))) (q (q (w 0x2b4c2a186130b0a 0x2474264856f07ee 0x11c4240885d15c2 0x17643a688bb08fa) (w 0x16122c9c5e310e2 0x15bc1fb861303d2 0x11c42408ae10992 0x18ce2f1854d13f2)) (q (w 0xcee31985930675 0x184c18687df1019 0x1e7c3df84c90ade 0x11bc23f83c515c2) (w 0x2f04499885d08f6 0xcec43d8627104a 0x1e7c28387be8b27 0x19a4237847f078a)))) (q (q (q (w 0xa0440685d90eaa 0x189c4128593025a 0x21721e2c33b10f6 0x21c41e28593802a) (w 0xc4c4be87be878b 0x13343df463385d2 0x15c45418613027e 0xa3416782c10f3e)) (q (w 0x2c2c1108633067e 0x1acc344852710e6 0x175c2ec87550ea6 0x51c3df463384d2) (w 0x1dfc2f58bb5150a 0x2554329c23b126e 0x4b42ec874d11f6 0x2034140830d0b9e))) (q (q (w 0x153c28746338c66 0x13242d18c7515c2 0x14642af86130c1e 0x5fc0c0818517d2) (w 0x21d43bd82610b1a 0x194c4a985bd1076 0x1d543a5864d124a 0x245c09688730bb2)) (q (w 0x194e14085cf0a4e 0x2c2a341c5d71745 0xb0409646918442 0x1a44341833f0583) (w 0x176440687550d12 0x21cc319885d0ca6 0x194e2b886338a4e 0x153c2c282310c65))))) (q (q (q (q (w 0x12fc2648ae107fa 0x25f2319c6530c26 0x149c43986539666 0xc3418987bf101a) (w 0x20941e2863305d2 0xcee19d887b0c4e 0xc4c3df82e91645 0x20344dc812d0482)) (q (w 0x32544fc43c5861a 0x1d54326881710e2 0x178c5cc812d0bb2 0x1d5434481c48c67) (w 0xcfc2ec8bc10442 0xa0465c812d13f2 0x178c319880d0b9e 0x1894412887b078a))) (q (q (w 0xcee19d886f0c56 0xf160008a011019 0x149c1748be710e5 0x440683cf067e) (w 0x2e043aa43c5878a 0x9041e288710bb2 0x21c21e2c001101a 0x18ce23e85938b26)) (q (w 0xfdc2c283e109ed 0x11642f28481034a 0x18cc2a683cf13f2 0xf1409682d108fa) (w 0x1864412886f10f6 0xcec43e86210c3e 0x79219dc08b0bae 0x2f8c0c182290096)))) (q (q (q (w 0x4b2025c8bb0a8e 0x132457041e585a2 0x27455a4229897e 0xf1605e8a8e85a3) (w 0x7e21f0c1ab0bf5 0x186c44b45fb82fe 0x1af630e88288d23 0x259a378c4d51455)) (q (w 0xbbc43546ff8492 0xa1c096470390f6 0x14e408c8c888e0b 0xae46588271086e) (w 0x90446080bd17b6 0x193433486b3080e 0x237c37b88c50e02 0x4360d5810c8233))) (q (q (w 0x10de245861b113d 0x1f5229cc4d91201 0x23f238dcb770d46 0x3744c986610b1e) (w 0x436120810c8e3f 0x1acc32688cd0415 0x1d5417b80af0172 0x6ac2ec862d0e6e)) (q (w 0xc1c4ab829e8e4b 0xf8c098472f83aa 0xa040964131826a 0xf8e2628c2e8503) (w 0x1a398c3c10b09 0x2e7c1df47478906 0x2e7c3ce43bf8676 0xefc38147698f3e)))))))) (q (q (q (q (q (q (q (w 0x21cc5cf8862877f 0x1764546877a8f13 0x1ec64b8812c8f27 0x21c23d9c01110dd) (w 0x187440247d78022 0xed61da800c8fbf 0x10e23f3c61b1065 0x9c444443989a6)) (q (w 0x15d41c188c28fd3 0x21c4175885c8fd7 0x20a417588228fdb 0x1fce17587a28fe3) (w 0x4b23fac2eb1129 0x52c070402b8056 0x3fc08847f78f9a 0x8e403789a88ff3))) (q (q (w 0x1ffe30e87e88ff7 0x1d1a141c2830259 0xb8442e474788e6 0x200617587c285c3) (w 0x225a401c2eb0259 0xa1c401481785d6 0x11e42468b6e850f 0xbbc31481189007)) (q (w 0x274133411982f6 0x1bfc139483b849e 0x21d6134842504de 0x209a461c5751679) (w 0x2ac5ac48cd8c3a 0x1f5e3eb889491af 0x4da47ec48b0f3d 0x241209bc06d0642)))) (q (q (q (w 0xc8609b811100ae 0xd3a2dac0bd0b69 0xad43cf4901800e 0x26444ae490b904a) (w 0x24762b58b38922b 0x2402499c0b50fed 0xed61da89018016 0x1a8e07186a31639)) (q (w 0x254e358866701bd 0x9c24aac35f17a9 0x8c42b896792a6 0x90413484250d1e) (w 0x2d44a98b6890af 0x90405a895492e3 0x102c0c0885692f3 0x264c38f82f505f2))) (q (q (w 0x1c7e05a814b1462 0x3c24c7c47f0f2d 0x2024207808d023a 0x19ac3ec81850036) (w 0x2f6c462868f0d26 0x2f446382710346 0xd7c5bb401b8482 0x2ddc284801a811b)) (q (w 0x10d4309401b8482 0x131422985c30c22 0x187423e87e881e3 0x544578411d89be) (w 0x10d62e389cc881f 0x4b2335c23315f1 0x2ca421e47d9859e 0x297a404c4530a56))))) (q (q (q (q (w 0x14ba4c8c361031e 0xe0c4c9c5850aa2 0x24dc52e499587a6 0x273626d8c349347) (w 0x10b62ca85a50859 0xa3619f82cf0519 0x27920a6c0b50299 0x15c4d48081006a)) (q (w 0x28c0964081868e 0x2d454b87668147 0x15c45c2860e859f 0x280626c8ae6939f) (w 0x1c861d284cf0e41 0x286a127c24f0259 0xc7c19b4a118b2a 0xb6616c812c9437))) (q (q (w 0x4b20c9c1930259 0x99c09642cd859a 0x238e471812c84cf 0x4b2053c257014d) (w 0x264096409f813e 0x27604e812c8133 0x4b2052c0a50259 0x170409645bb8b76)) (q (w 0x16fe2df812c8b83 0x4b2125c24b0259 0xb24096424d849a 0x6560ca812c8593) (w 0xa420ccc1990259 0x95c0cf429184ae 0xb8e12b82e2833f 0x4b216ec2dd0259)))) (q (q (q (w 0xb1c09642db85b6 0x24ee49d812c858f 0x4b24dbc9b70259 0x2bf40964097812e) (w 0x28be56b812c9457 0x4b2474c8e90259 0x2bb40964047808e 0x293e549812c946b)) (q (w 0x4b200fc01f0259 0x2dc409649b99372 0x3ce079812c94bf 0x4b251fca3f0259) (w 0x241409649dd93ba 0x10ae215812c920b 0x1db2383c7070259 0x95c4ba476d84ae))) (q (q (w 0x25d6534812c84af 0x4b24a7c94f0259 0x2b6c09649319262 0x20ee41d812c94d3) (w 0x4b2168c2d10259 0xc840964a6d94f2 0xc8619d8878825b 0x99a52cca5910d1)) (q (w 0xa7404281ef049e 0x1bc5dd8333061e 0x60413040859686 0x9840fd853c83df) (w 0x9c46438890853b 0x162c28c453d8482 0x29e60bf85b69123 0x21c2448c8910841)))))) (q (q (q (q (q (w 0x14ac439852d1612 0x26763828327133a 0x6044a082f70a79 0x1a1424f853d830a) (w 0x1a8635086a5118e 0x250600580071631 0x29ee0d58adf10b5 0x21ce52c817b10e5)) (q (w 0x2a0e2f5824d0b5d 0x20c20f9c1f30581 0x17345724a8d977e 0x4b409b82c69527) (w 0x2a56463897c825b 0x1d62552c4c31635 0x323a232c4650776 0x19440d4ab58022))) (q (q (w 0x2b5630e889e80cb 0x5540ff829303b9 0x5d40ea8cbd17da 0x157c2b88a6d10c2) (w 0x266c2a989f910c6 0x21ac2f18b511972 0x1a546464155875e 0x2dbc312815482eb)) (q (w 0x131426784d510be 0x21b42e68a0b120e 0x17a4267860c82ab 0x43438241ff8b9a) (w 0x1a562958863016a 0x1a5634a852d10c1 0xef42d3802504cd 0x16fc0f289f90b6e)))) (q (q (q (w 0x21ec3b9881a920f 0x29b643588890f9a 0x5ca177c17b05dd 0x161427b82330e8e) (w 0xe0c51e855707fa 0x72c2d18525087e 0xf8c4ff861313ee 0x344262856904b6)) (q (w 0x10fe06580d30dca 0x28f24fbc5270055 0x2faa56bc47b08de 0x6ac5394adb898a) (w 0xba461f8c1a94e7 0x29ce3a58a73124a 0x22c23b4c7690f55 0x23ec08f4adf8e82))) (q (q (w 0x1adc39d411f9226 0x209215fc54b057e 0x1b1c597454b933a 0x1b1e4ce88788d6f) (w 0x826104820d0c59 0x836412833b0d8d 0x2222316c67b1711 0x203233dcbad175e)) (q (w 0xcea2dac99f0b6a 0x104c48046c78022 0x51c3e04413882a 0xfe01e803e882b) (w 0x22e239dc2811061 0x4443c49018356 0x54c15d8300933b 0x8bc0368330933f))))) (q (q (q (q (w 0x7ce0b282c103e6 0x720d3c1a719a5 0x99a00cc06f0032 0x654133401d8326) (w 0x297c02981bc845f 0x10d4559838c8663 0xe6221ac5c708a6 0x10d2259c4b30972)) (q (w 0x280221ac52b074a 0xb2e2e687990596 0xe5e1cb83c91609 0x2a0c4b284810769) (w 0x27742b487ef0a02 0x26b451588e90b76 0xed626285cd15a6 0x1e662eb80011745))) (q (q (w 0x16ec2ac819514c1 0x19dc3928abc935b 0x2bc29386310f8a 0x1ed43e387c303da) (w 0xc3a392c0df0002 0x12f24d6c1e5135a 0x25ac4478aab078e 0x3bc2408471135a)) (q (w 0x7941ac800106a6 0xf3c4d6833e9457 0x794515878314c3 0x1c943cc835906a6) (w 0x53c3aa86690d12 0xd6c54285d9027a 0x1c9647a834306b2 0xcea3ccc1e514c1)))) (q (q (q (w 0x144ac417b82f6 0x195e32b851c800b 0x111420280ab0d75 0x130c52b83d314ce) (w 0x14f410546bb88a6 0x9a42968ba292b3 0x1f0c4b8881694c3 0x218444986bb044a)) (q (w 0x1aee23e8a610db6 0x1aec23e82eb10d1 0xbac0868a588db7 0x25c605a86bb08fa) (w 0x114c05582e911fd 0x5a43c3810d0d56 0xbac4b88a590f7a 0x1aee23e86bb0db6))) (q (q (w 0x1aee35d85d71749 0xbac55546db993e 0x11f424086bb16de 0x1b6e36d84710a5a) (w 0x223a3c3c47116dd 0x16dc36a47238e46 0x34005835306b2 0x5fc2388427000e)) (q (w 0x1aec460820b0542 0x1d3447d87550c9a 0x12043c386db0bb2 0x21a235dc47d0d76) (w 0x1b6e35d870509da 0x241c3cc819906d5 0x2474300830e86d7 0x127c1108863067e))))))) (q (q (q (w 0x17643aa8689038a 0x5a42408b6f07ee 0x2d43de847103ca 0x1aec38288690db6) (w 0x161448e852e8c03 0x1e1e18783330aaa 0x88414980230385 0x60c3c3833f18ba)) (q (w 0xdac43086010312 0x2194134842507ee 0x1a242388b6f015e 0x79424085d90eaa) (w 0x1b6c05a87bd02d2 0x8e35d870510d2 0x26cc099830501f9 0x8a099cb43010a))) (q (q (w 0x19c449402388fa 0xc1609f85dc8307 0x131462789f11282 0x121423880230986) (w 0x35423645dd8902 0x11b60058007001a 0x111c2cd89f90a5d 0x17d449384428c03)) (q (w 0x99c19e81eb0b36 0x93c20c85bb03ca 0x23c0f28600849f 0x1c1420c8929049e) (w 0x11b44f683f70d76 0x9a423884810bba 0x49f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103321989303),(2,100066162565253),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,702641815212294172),(8,2072663),(9,490938544308133925),(10,117654522871893),(11,515044718053547161499015979150),(12,62871780292670594393186437),(13,1022631564349997881333666734133),(14,73751411773999945809436724),(15,4949472500775003000288557504036916),(16,14228693133),(17,1139534413735559223),(18,116561924366485),(19,138555177050236),(21,125350835830836),(24,73752887684684622807072900),(31,9076694405056833142919),(34,1179785),(35,1026939476591665204),(37,126035128835760960305340433),(39,140201625485471),(40,117655798071382),(46,9187451443338951557268),(49,571695147764778931615472001036682401071121),(50,1144052856032010294),(51,6778691616),(59,40877939517238254298639882952757133456),(64,69520577224711166858862737),(65,62870046294216368882516103),(66,1495884033154494328116168558572288748428205356529638055988),(67,1148484432345882679),(69,1319033),(70,562979093835128854),(74,116010960257179),(75,968361341596360756),(76,86321663205428),(77,959367336615452819),(78,117107988783156),(79,86321663090740),(81,117108525670452),(82,117107988668468),(83,702643465285042229),(86,1787965338030366724),(95,1396163717401862163),(97,195719848542213),(98,279253416017133590),(109,18791718944),(115,389300641935207681905832873525591345864708),(118,7181353014),(119,869299194304913553),(120,1148554809278390462),(121,959376132037197876),(124,8080543201829485658269),(127,102265185853586),(129,15237433991081509568534),(132,539806844418294389203784573063),(133,1013431976446238880),(134,463926290647785494),(140,436896998315450421),(142,1121520016568606785),(143,229253879136309),(144,1148553160883183793),(150,5172564142671518223299024740556852),(152,7637807818416556556438),(153,1495884033154494328116168558572288748428205356529436704820),(155,77077212143019243320066193),(160,5760466794301891623963565037428753),(166,66524144721937),(170,532378297082370994418030903351),(171,140195182403647),(181,7674624745370176069774),(186,1697912588882862133),(187,8302007728897048961169),(188,56630687997974),(189,139102583201877),(190,77076954032733892203765910),(193,1117018059967209504),(198,13134568224772871004165),(200,10921787597706318102532),(201,95118829854772),(202,125905692565556),(204,125905155432500),(205,139654621298785),(206,423386198091161631),(207,125355399610421),(210,9335034403677772824780),(211,6247244632345318086733580237774854),(216,463901001544630279),(217,732891333300558727686192676868),(222,7637744768021773295756),(223,423386197419933728),(224,43985162993686),(227,307041168638452088749129302044),(230,1387177408666705956),(232,572015433705250901),(233,1148557009912078527),(234,12483674284),(238,4575283464424686755886),(239,307041168638452088749129244700),(240,7261414630130764430353781572075586),(242,139101174472756),(243,105015844151461),(244,12819341489),(245,9335178535356912148612),(246,18790932487),(247,169328817643565),(249,62871263914440920189247540),(251,138554371768461),(254,162734499340335),(255,140203706245335),(256,180326685523973),(258,196266852524068),(259,1396146124410445839),(260,544996581498593327),(261,169328482099236),(262,14362001472),(263,126941269622481847775969294),(264,126455716831366),(265,9408875428115404546150),(269,1135044003617046582),(270,74357461319992923332534415),(274,140204712845519),(276,9408852910117939150934),(278,463926291520217124),(279,73752924452052736723288116),(281,12483698833),(282,106115355779217),(286,7261734054629727131314445433454662),(293,12282388532),(294,12550823988),(295,5132006768031478266805629089775671),(297,1603336999258464261),(298,1265563178176503830),(299,4949472509238775234855552806846517),(300,139653479907428),(301,140203236532443),(305,463926291654434864),(306,454892701972955158),(307,9002857882567748780084),(309,571987391796207645),(314,153935990202390),(315,5839167543),(320,12953509940),(321,16711606324),(323,136902150496341),(324,9298172442926835679356),(325,631423173033954123608812273836),(326,74960522115103457289699485),(328,16644571189),(330,1148557009912193183),(331,5839167520),(334,93093744948170093207396358),(337,28320028682343657189770627135904773739536898375684),(342,1035913683048079393),(345,96716463925149484414402589),(351,307042075775552169938994429980),(352,106115557081140),(353,106115557081245),(354,9335115465172194959549),(355,103915527053364),(356,139100906020916),(357,9408979022452444356765),(358,106115557072948),(359,544965793562206225),(360,9298118361792853803060),(362,77078356151936474907369655),(364,103915459944500),(365,139100905906228),(366,139100905775156),(367,2293911),(368,9187505487084369928276),(369,1135012671898484789),(370,9261373541367915528231),(371,13209409044479287631951),(373,6778691637),(374,14905446628856175190060),(375,8322211925),(384,391846156621488160),(386,572003885611474973),(387,140200686117036),(391,106115691282591),(396,1121521664493649974),(397,8523220018653901873302),(400,16644751446),(402,5152281742740121750094793346826382),(404,292764214899245087),(408,631411987850383259507547480116),(411,1148553159608090783),(413,14362288214),(416,436901395355140118),(418,188022797295683),(419,15436669071),(421,108311694327940),(422,109411205955716),(423,116008275722372),(424,124804368744580),(431,2531350),(433,11953940565911451246596),(437,626466878703913684309653053492),(438,13209409048328652177495),(445,32040334654437557770166290),(446,12618036870511105556559),(447,1012738319093439253098075930628),(448,12027736550504854511622),(451,9408879933364500881543),(453,117661570228358),(454,126457663250566),(455,5172583969359294525661072386572422),(459,1477236208819626052),(460,15053020595190753755202),(462,112709740839044),(464,38085258972469627871150124),(465,113809252466820),(467,126457663250599),(468,120406322233476),(469,67103020796430335752749201),(470,481941791756042293),(473,7261870235288784176542525006733350),(474,77078356079878331449212980),(476,15385147562957692182545),(479,1144052858180239481),(482,66526292402208),(485,311998672632262977016006180886),(486,1612345298024800335),(487,139103590424753),(488,1121512867729408064),(491,1531282153127133190),(492,3468379732013882802198),(496,544996034964021270),(497,1148541614467506348),(499,8781663611061588770958),(502,1396185707164614687),(504,9187514498681872752846),(519,85771571175457),(521,117112150016204),(522,1008893184392306705),(525,9371603588666186768505),(527,229254953082916),(530,1491011),(533,584376917884760118676025540660),(534,1130522268021588116),(536,1540300898462031959),(537,5839167510),(538,136904298946775),(539,8486461626947210100833),(540,77077101530108795473338518),(542,1121518367436087494),(543,5172623585254272451159288867643456),(546,999917878962077846),(549,9408979000460064317536),(555,180326417227855),(557,4464535452035601326102),(559,169328347856901),(560,46733808115741),(561,1265563178176593975),(562,1117015317161820280),(563,9408979014206107541697),(564,869299194304897169),(566,549711271869839666371032957086),(583,1148555908722884812),(584,1008928926306238620),(585,138553499222172),(586,138553499181212),(588,15237402456538739040278),(591,162734633574436),(592,609136020754362200886062203014),(593,3578961114515558866966),(596,1121518367436087446),(601,123315119551120690450546719),(605,144295676237479092629783422816950273032236),(606,12545047036297980002359),(608,9150598493085333971064),(624,1400679964164792375),(625,6912925751),(626,16980582487),(630,991254),(638,66526963490847),(639,544969643463589910),(640,15436906723),(642,123158188253309),(643,153935319130141),(644,1387177408264028205),(645,140201625657503),(646,139102516789344),(655,180333128245335),(656,71334445664062866655125668),(660,292764214899245078),(664,1396149973305188390),(666,609136020532996765649718132870),(667,9076811516241478590662),(668,9408965514402341593247),(669,549707644132933932576710770832),(670,767561211662715546355712180261),(671,886471457400929049475419856928),(672,32947139744644019507281964),(674,1603350193599430733),(676,1639370194458083372),(677,136903559659584),(686,62871706577752443885592718),(690,1117009263874318368),(691,56826413324834500674486412),(701,1144045712428351662),(704,5369282592),(705,1148541614534811808),(707,140203236270257),(712,169328347815965),(713,125358688600150),(715,1540282755446259743),(719,1387154319325175837),(730,117659959279639),(731,1139536612960993444),(733,16980549684),(735,16443547700),(736,16443416628),(738,136905774579814),(750,76472860129879391955304503),(751,9408852905719623761991),(758,1026944424730042468),(763,169331569164341),(765,8707709976289488240677),(769,1540287703248429078),(771,140204511649982),(777,140203706269886),(778,1261061227816607761),(790,139654889734265),(791,544993834732994615),(792,1751936540138848260),(793,1139536065151549526),(794,1769950938648330244),(795,1787965337157812228),(796,3407904),(797,1751958533056086060),(798,1823994134176776196),(799,1842008532686258180),(800,2150158270771006118234128973406212),(801,7674633752569565028488),(802,1842030525603495980),(803,1062972121566273712),(804,3514653),(805,1769972931565568044),(806,3547445),(807,12886392885),(808,1878060425020088388),(809,544992183921860639),(810,188023401275411),(811,886432171481282662989432143895),(812,3481873),(813,14352044320389790793794),(814,170428463505427),(817,3449113),(819,3514649),(820,3547417),(821,7674683292164526555269),(822,3416349),(823,1148552611127369911),(824,136901479456832),(825,3383583),(826,67103315912816914783772817),(829,139654889996409),(830,262474118076966323544475885574),(833,12214804533),(834,3481897),(836,3547433),(837,1117015861414043768),(838,14942340130748496445506),(839,1783483730447679532),(840,1144039658067099745),(841,1819512527466643500),(842,9187433417936868925471),(843,3252549),(844,3252551),(845,32038895664264827462058000),(846,571987391796215839),(847,9298163434072474353694),(848,765085331584311425039574933542),(849,454892702778261509),(852,262474420603587145679784525828),(853,463926291117563957),(857,3547447),(858,18791014429),(859,15975173135897138036753),(860,76473634987712128990503090),(861,1139534413735321653),(862,1026926276680589412),(863,3468379732013882802207),(864,999917878962077875),(867,16980295801),(868,162734499438637),(870,8523251546600273862791),(871,66527232172085),(873,14462706768234515324934),(874,1026900988382969956),(878,3481929),(879,3514697),(881,954843394345042004),(882,864771401797632064),(883,14610298737421724516418),(884,1134987379439861884),(885,1143994578694602878),(886,963850593599782998),(887,262472305868950137102397882384),(888,9408956492909435781240),(890,819735405523927094),(892,463926291654541350),(893,1603450798913003525),(895,32038969437731422795522052),(897,138552828133500),(898,16711688244),(899,8707894651364685422644),(900,9408965512753543962758),(902,1540287703248683030),(903,1035908187637710950),(904,32988905898016),(905,1071986468787331217),(906,3514721),(907,1008886589873487968),(909,562979093835128849),(911,32040113270974181236006916),(912,9408947489558740271319),(913,195728371441749),(914,6896645730910644715120186192601117),(915,8302007728899263553681),(916,463926292795269158),(918,272377942098479825194458595342),(919,77076142290419659933319322),(920,130855844028592),(923,544992183452082198),(924,56631627538517),(925,1116993320955412532),(926,1765480330611507246),(927,657604719426961424),(928,1116962534630105175),(930,13209409119255205306455),(931,123708883837061),(932,35737684967453),(935,139101174472878),(936,572013781216133151),(939,762603103169254499858438782982),(940,1117012568181407864),(941,3416445),(942,11437373174605322534943),(943,2924576),(944,1117009819401953400),(945,1148541615004549255),(947,153933574225937),(948,1117010369560412188),(949,8191322758108935544991),(950,702644564997996597),(951,8302007728900203356305),(952,86871082803233),(953,1013428127954034847),(956,140204712960188),(957,66524480446514),(964,1035945576267456614),(969,66526158225461),(973,8121000021),(980,1612345298024652847),(984,1139548157161881652),(985,139103255052384),(989,711649014467035166),(996,609138438938087863865838977175),(1000,1148524020469325969),(1001,1148555360443310255),(1002,18790719505),(1003,125358687879268),(1004,106115556941876),(1005,1148557007630098495),(1006,9408960992110882447510),(1007,864791192537112630),(1008,66524144902180),(1009,1121519458960465959),(1010,32038895664264827462000656),(1011,1135012667737251904),(1012,138555176222816),(1013,1148544913069760719),(1014,1026938377012428853),(1015,631425893670432554441829171358),(1016,1026937276158443573),(1017,1026906482652127260),(1018,1135032458745126965),(1019,10331311675253187158038),(1020,465521675725584822268471689356),(1021,62871780351217939976003729),(1022,22817710085),(1023,1135044003818635329),(1024,1026907582163755038),(1025,1139527267782991956),(1027,544996034964373574),(1028,9187491980683735900320),(1035,1144039658134085685),(1040,1144039658134085701),(1047,9371905325440824778780),(1052,139654889152577),(1053,9002970478055991173172),(1054,609138741132631261128913731718),(1056,32039670540121858879045636),(1058,46733807845398),(1059,106394622359732250861092896),(1060,5704810528),(1061,12545173125541331902493),(1062,1878047778421571637),(1063,1148557009710989502),(1065,1116972980930379896),(1067,262460819782265594581669265412),(1069,1612349146651205687),(1075,15976758415610691887133),(1081,9335088446873300566118),(1082,93695662009130803884376068),(1083,32039855025580842439712786),(1090,15436406927),(1096,13209400041129397362726),(1101,631418941572030871144412455062),(1106,1035896090862026780),(1108,440756830163169145189180882972),(1110,69521425950599287018021011),(1114,1540287703718486098),(1115,55529699713053),(1116,136354810757222),(1117,3416421),(1118,423386198426517526),(1119,53332152991775),(1120,169328817659957),(1121,1148544913673674942),(1122,3383639),(1123,3383607),(1124,7563957791725995540620),(1125,35737819324447),(1126,1008911878171107424),(1127,9076811514592278274198),(1128,140203706269907),(1129,66524480462901),(1130,423386199231823894),(1131,9076770979996205965335),(1132,1540282755446104086),(1133,1396149973036736534),(1134,11437373172956055117855),(1135,22817726549),(1136,9408852906269715611798),(1137,56825417196149820548546612),(1138,981885336094474395),(1139,113950335296680393685205024),(1140,1148557007630098484),(1141,9297884160865784561694),(1142,8120410129),(1143,9150310206077084893214),(1144,623997346740324037168890609694),(1145,9408965512753074151583),(1146,8120426525),(1147,9002984003701568995476),(1148,1148544913673478303),(1149,3416405),(1150,1139528367763800092),(1151,68010047279112320812572822),(1152,1117018609722777639),(1153,1148557009576886460),(1154,9408623198495705374772),(1155,9335083942172886859828),(1156,136905774579767),(1157,7896071240446439505981),(1158,139104060145843),(1159,1237113),(1160,262470492037476332793191841836),(1161,3416373),(1162,454910297111789590),(1163,1148541614736023735),(1164,40878324964733532166222064296324644998),(1165,67102135271650004401569934),(1167,140200551833772),(1168,1022615550695204518670360952854),(1169,1860043276791988246),(1170,3383655),(1171,1062963875161890992),(1172,8523409190731657134287),(1173,26390829465622),(1174,139103590383803),(1175,163281503690788),(1176,9335083923479846879284),(1177,84634105243674109198917663),(1178,1148557009711120606),(1179,12953534641),(1180,108210298332287599078989862),(1181,139100905914420),(1182,59485103001838241747720636435406356484),(1183,22884778052),(1184,981897982155931678),(1185,62871706505693199774892168),(1186,1603336999258325045),(1187,7121298993149788815517),(1188,77078097771412606093090966),(1189,1116979577060253719),(1190,186923621195844),(1191,8449626711987856973876),(1192,1026926273861558336),(1193,2547734),(1194,55528894382102),(1195,140204578291884),(1196,767615916330996509454211915814),(1197,1148538315932745878),(1198,186923755413586),(1199,126458401448087),(1200,207263646523428),(1201,67102393593621030745907350),(1202,74357940935341591244529842),(1203,30239925518358),(1204,74357129233564148096352388),(1205,1026920776303419446),(1206,1387144423049437213),(1207,486444291670458436),(1209,572010482681421855),(1210,9408979012556504358964),(1211,609133602681357536392912289938),(1212,55529028624415),(1213,27985092676),(1214,1396172513494884383),(1215,105563586043937),(1216,20871118870),(1217,55531176370231),(1218,1396185707164516383),(1219,1144020416680345652),(1220,1135012667737473121),(1221,9371603588666186735681),(1222,56829324605287432133439569433671221335),(1223,1013427027032145948),(1224,3726683702385613094917),(1225,9150657043729049059501),(1226,74962182434673827272589485),(1227,7084207323526202335329),(1228,1396151622304055327),(1229,1148557009711120574),(1230,139104865665144),(1231,4612122915423690072093),(1232,1139528367697477686),(1233,9408708775686530392221),(1234,55528894382112),(1235,162734499340326),(1236,62870636653085369849487502),(1237,1265544482787663898),(1238,76473007582222696930598964),(1239,7674624745369370738828),(1240,9076870067985174544455),(1242,9076811516241478590614),(1243,1116998818513469492),(1244,1148557006153965620),(1245,571992890495254559),(1246,2433056),(1247,1603338098971279413),(1248,22817710099),(1249,1612349146651058246),(1250,15237506057473788264470),(1251,1008892084880941089),(1252,2150128559605231334346751075393563),(1253,77077544414117043620905126),(1254,77076658808251026444042385),(1255,9408965512754483560623),(1256,9150553435095270719608),(1257,9408965501208202059959),(1258,18791014417),(1259,1117010369560707136),(1260,77077507502623843809411206),(1261,1783483730447704081),(1262,77078356052838589326934068),(1263,314470321470415540720478142508),(1264,1387164214594281522),(1265,102265051635858),(1266,126457864577158),(1267,136901412290614),(1268,1013431976446255264),(1269,8302007728900270194847),(1270,1013428677844263072),(1271,71937838568131166416920721),(1273,75564874335441879278280861),(1274,100067236438167),(1275,127000103272500),(1276,139105000005820),(1277,1135023662853726292),(1278,9408911461310067622054),(1279,140204511650014),(1280,1148553159339507871),(1281,1148553159809441964),(1282,9408852906269715513494),(1283,1148539963723669676),(1284,572013784303329333),(1285,1148539965200146604),(1286,110629920931005530200719430),(1287,9150242659781672165473),(1288,1130533264211607716),(1289,9297978754048064987190),(1290,1148553159809417388),(1291,9298194926832661831741),(1292,9297978755151536250903),(1293,1148553159608033439),(1294,9408947485157673500831),(1295,1135032458745126981),(1296,1148541614467752086),(1297,1148536115432775837),(1298,3800484181233801551889),(1299,1148557008100319422),(1300,869299739899117598),(1301,56497869522013616143045611795245473844),(1302,1148544913472209071),(1303,140204712501300),(1304,382840056878202911),(1305,1148557007630377119),(1306,77078097798419906783584308),(1307,1612345298024710199),(1308,1612345298226036791),(1309,9150589481488032718968),(1310,981897982156210240),(1311,76471273272976657831329820),(1312,1026920776303296544),(1313,180326685646928),(1314,1008928926440472734),(1315,9076798001593969721415),(1316,9408852893623519674527),(1317,8120967199),(1318,7932964725840985636894),(1319,869298640253255708),(1320,1026937275487272992),(1321,9150553421901131186296),(1322,22817710147),(1323,8302007728900270465183),(1324,116556286443604),(1325,9187478466036428349572),(1326,9408708775685859303581),(1327,9408636702147627589684),(1329,7932969247040450379935),(1330,13209264929289064030255),(1331,9187491980683735875782),(1332,9335083949869669654580),(1333,68010305569533958764396574),(1334,76166901860644766840438814),(1335,869283245211238428),(1336,1121514519011033236),(1337,13909993571534684864567),(1338,1139516269377781824),(1339,1130507972356915350),(1340,1139536612960993317),(1341,4058747622507218919474),(1342,2433145),(1343,7932955736241568268438),(1344,1612345298024325127),(1345,77078097897519442973646900),(1346,991264),(1347,1612345298225864751),(1348,544994935452770340),(1349,102762605831897403118108676),(1350,10331293679546106830879),(1351,8120434710),(1352,66524144730143),(1353,9408839394920943370390),(1354,1860043275114045471),(1355,2302073),(1356,64986846921532349673291806),(1357,116556353404993),(1358,735403486688466248008510922790),(1359,140203236507838),(1360,269902968788186869195566759980),(1361,9408974489713611079710),(1362,9150598493086072610936),(1363,711654507393851420),(1364,1144039664711049316),(1366,1819512527936503857),(1367,1148555359436914878),(1368,162734499299333),(1370,1116958684795822145),(1371,136347764326487),(1372,18857984038),(1373,3221520416),(1375,544992186069606455),(1376,119687567288493311217205314),(1377,7932955736241568268447),(1378,1878056575655616589),(1379,138551350992993),(1380,8120565798),(1381,2941239),(1382,1144020420103487504),(1383,139644487000129),(1384,1396146124410372127),(1386,1135033558458220609),(1387,1013427027972718656),(1388,1148557009576632508),(1389,9408852906269715587232),(1390,1144040757645729847),(1391,1144050652847808599),(1393,8120885303),(1396,1139547058992291960),(1397,1117015861414002753),(1399,1139523968308584512),(1401,7674633752569565028492),(1402,1139547059529613432),(1403,563003284097769508),(1404,7674638256168252850309),(1405,1117015861279785025),(1407,9076784491345179041942),(1408,16040648838),(1409,14966907031),(1410,180326685646918),(1411,1603411766384828484),(1412,56631627276341),(1413,162734633574448),(1414,62870636653085369849487496),(1415,9076770979996407218326),(1416,1144031411796967452),(1417,1612349146651205719),(1418,22817841237),(1419,6936846556150277352341345514569732),(1421,1117016416941883512),(1423,67102393593621030745907342),(1424,153935319130129),(1426,270245118056071190),(1427,53332018757661),(1429,4612068869479248314397),(1430,140202632265903),(1432,382840056878194717),(1433,2547833),(1434,1387164214929825821),(1435,9408852906269245431953),(1436,139103322095700),(1437,1144000075379777564),(1439,140202833731774),(1440,1076479072627450006),(1441,8301967182756440096913),(1442,9408663734191356371094),(1443,1148548761964232863),(1444,140201625632927),(1445,9335178535360133603501),(1446,77078171454791262671929360),(1447,18791194679),(1448,140204712976574),(1449,117111814070405),(1450,15436906617),(1451,391858252255854614),(1452,9076770979996205965462),(1453,46734747762756),(1454,1396149973036736543),(1455,8120967197),(1456,9372085517256622022753),(1457,140202632405182),(1458,1612420065151172678),(1459,9408852906269715611783),(1460,1396185707164639263),(1461,124809201172684),(1462,9076798002144061571207),(1465,1121518367436087431),(1466,74357129229057803783684231),(1467,1387177408264028189),(1468,180326819881028),(1469,1130525566757953671),(1470,1387177408398270493),(1471,1117016417210384541),(1473,8302007728900068868255),(1475,2576128490155799620174094440783916),(1477,139103657705574),(1478,6936696433976968110220),(1479,1860038328989499447),(1480,153933708501014),(1481,85770229178396),(1482,1387177408263913501),(1483,56631359103007),(1485,51510140682738183577860895747749429270),(1486,10134429728),(1487,8120885333),(1488,1400679964164767782),(1489,16644489269),(1491,4464535452035131424790),(1492,12102523333613953007620),(1493,1697904892972613687),(1496,981897982155816976),(1497,9408852905719624155286),(1499,229255422976053),(1500,1148548761762848919),(1502,169328817692725),(1503,153937466892319),(1505,1135030815451390076),(1506,1148557009912447198),(1507,139103321096220),(1508,1008926177124515936),(1509,1139533865322020892),(1511,124833028351988749761298454),(1512,139102515888156),(1514,169331569106994),(1515,869299194305052705),(1516,9076870067985173766183),(1517,1396163717401862197),(1518,14905446623357811671084),(1521,1603336999258267693),(1522,162734499340336),(1524,262474420603564631530274086916),(1527,18790735889),(1528,1603338098971418677),(1529,153933708443665),(1530,1148555359906750654),(1532,1148555359033942175),(1534,18791800854),(1536,544992184458788919),(1537,7121262956101197553687),(1538,9408695262138332397718),(1540,9408663734191759081622),(1541,1139536056761974812),(1542,126455515504783),(1544,1121512868400496694),(1545,77078356079876674463203382),(1546,1139537160098857056),(1547,1148555358832697527),(1548,1148557007093506231),(1552,1148544913472233631),(1553,981897982156128310),(1554,1135026966690889852),(1556,1035947774888738918),(1559,140202632208556),(1565,140200551743647),(1568,9408979019704268750876),(1569,153937466613789),(1570,7121262956101197283358),(1571,66526292205597),(1572,105015642783903),(1575,981897982155915292),(1576,9335169513865684303992),(1577,1139547059462455416),(1578,106115691372716),(1580,8264965591174996852832),(1582,869299194305134752),(1583,9150409306713055330424),(1584,56825896815999337094086789),(1585,1117016416471720056),(1590,139102516789276),(1592,1013429776751501459),(1593,123708883837075),(1594,1031444175731146949),(1599,1116998269227999352),(1600,9408956494009484279928),(1601,1116971880478679073),(1606,1387164214594297909),(1608,1144050653183541313),(1609,1116971880478416927),(1613,1531270608053379077),(1614,1139547060267057180),(1615,1139547060267761784),(1621,169335864074290),(1625,16710942820),(1628,1148557009710751933),(1629,1148557009710866622),(1631,1139547607807819828),(1633,3468379732013882794013),(1634,18791276561),(1637,32039855016569794759639046),(1641,762603103169254499858438660102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755667 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1436081eb04cd 0x93c05483a316f6 0x107435d85bb03ca 0x177423684850046) (w 0x7ae13484710902 0xcf42c2854d0a5d 0x142228b410706 0x11b41fb89ed03d6)) (q (w 0x1aec38282690bba 0x2ec20f5c48108e2 0x100c64f8c4f11da 0x7ac0b48a5713da) (w 0x121423886bb0e0a 0xc1445841eb8902 0x3272127c7ab0f96 0xc163828183029e))) (q (q (w 0x143c0cc8a53049d 0x168c2d285f5089a 0x93e4fc859b0b76 0xe0c44e8a79093d) (w 0x109c2338353049e 0x23ec34284eb193e 0x53c07186610cca 0x7ac0f284850f56)) (q (w 0x8c382878b060a 0x1c40ea424f8d76 0x29a200bc39b002e 0x8d400b81950a42) (w 0x7942fe85a30bce 0x2cc43e540178b76 0x3ea038c2e9061e 0xe9404880a90032)))) (q (q (q (w 0x1f2c52980848033 0x5fc0cc8abb027e 0x93414f801904ce 0x1c419f8221046a) (w 0x1eac00b85f50ab2 0xe9426183f9090a 0x5c4011841d03ca 0x1aec2dd8705049e)) (q (w 0x5e35d8705193e 0x37c03780ab0265 0x1c0409f86690f96 0x13c464f84270f56) (w 0x60c242847109d6 0x5c400b889306b2 0x1c142dd81e5049e 0x5e0f580230d76))) (q (q (w 0x23ec45d87230979 0x17643aa874d0cd2 0x661e38023002e 0xf1c00b862f0045) (w 0x1e9c392842680e3 0x1d3447d80711156 0x6423380170bb2 0x109a00cc023090a)) (q (w 0x19a447d8bb11456 0x1d543a6814f1282 0x313c2ec8a8511ea 0x121424084710032) (w 0x5e01180170d76 0x5c0bd870515e9 0x5e35d8023083a 0x164c29584e310e5))))) (q (q (q (q (w 0x66363847d15ea 0x8e03783fb15f1 0x191a038c2f511b9 0x2e7c406408587aa) (w 0x14b431940919016 0x1fb445b88fc8153 0x21bc29688710056 0x26f424f40a98152)) (q (w 0x2a6054854a8267 0x79456c417b8642 0x2b2c51b41838b76 0x297c58689048333) (w 0x189438b42358c86 0x61c4978be4849b 0xa7e2a88584849f 0xc1624384750015))) (q (q (w 0x155c19ec3bb0b09 0x11344fa8524870b 0x2344188830d0b46 0x13541c18a9f13fe) (w 0x1e021cdc5cb0ad2 0xe962c28401029a 0xc4c2ab880f0f82 0x172c54f8a03061a)) (q (w 0x2f2429588870b0e 0x119e2b481ff0736 0x4f409f828d0f41 0x221c40780b5151e) (w 0x1f24602428d8a56 0x169c1c2828b036a 0xa342ca85a30b4a 0x2f242c385cb0c1e)))) (q (q (q (w 0x1f042b481ff0736 0x203a146c46709b2 0xc1c1868557074a 0x119c26c87c1051a) (w 0x15a40ff839b1792 0xa362c3852b110e 0xdbc4ff82e504e5 0x1d545d5849b0d66)) (q (w 0x172c2b485d908b6 0x304174852b110e 0xa3443783130f82 0x40a172c30d101e) (w 0x269c14040c18182 0x1a24060880f0207 0x6842ec87550e96 0x142c1ed87c113fa))) (q (q (w 0x15a41728a9f0936 0x149c146886f10fe 0x269a1cdc52b110e 0x27f43aa81a10d12) (w 0x1b34140838b0bb2 0x221c2e5860f0b4e 0x2b8c407438b8a56 0x2a7c1cd84dd0716)) (q (w 0x172c172860f0bd2 0x21bc293887f0ad2 0xb962958887051a 0x71c12f858d17c5) (w 0x13445e441c783be 0x154c5e441df89ae 0x213c48184cf1976 0x1d3c2cc85a11116)))))) (q (q (q (q (q (w 0x8dc0fc438b904e 0xe962aa8b4a8737 0x140420982d503a9 0x16e45a885530ae2) (w 0x72403481ba85ab 0xc7c26c86750272 0x27bc2bc8b5280d3 0x119e26d8b528827)) (q (w 0x2a1ffc3ff0ab9 0x11b659f84031286 0xb6402b8b8d0ff1 0x1b460644bd8396) (w 0x133418f813909a3 0x9a420787911152 0x5242ff813d0496 0xffc4a044db82a2))) (q (q (w 0x86430984bf0992 0x6ec108831d042e 0x2502108c24b1136 0x52425f84c90906) (w 0xc764688bb28433 0x1efc0b583e507be 0x25043de83f9173e 0x864239848308fe)) (q (w 0x3014141891f0f96 0x226c3b8813d0422 0x8460a4824b09b6 0x2c1fc806b135d) (w 0x247c02b84730906 0x1efc4ad846c80d7 0x1f2c23f87bd173e 0xa0c01f8033006e)))) (q (q (q (w 0x1dc4108806b04fe 0x173c09e824b1136 0x217a019c4db0292 0x2f244378b9f0912) (w 0xa0c4e68069110e 0x1f0418f8b450872 0x92c01987a10f02 0x5240ae8159027a)) (q (w 0x297c209403382a2 0x2414163801c80d3 0x2e7c42f85c100d2 0x92c13d8283110e) (w 0x3444378c59013e 0x1a63d087810f82 0x1cfc20180430469 0x120c19b800680d7))) (q (q (w 0x334063806b167e 0xcc03485cf063e 0x5640ae814902a2 0xa0c3e5406b827a) (w 0x1efc23f87bd173e 0x247c59f8746819b 0x34c3dd809f097a 0x1ac3b880cd0196)) (q (w 0x5240a8803300d2 0x1ae09e815902ba 0x33626685cf1439 0x11bc62780fd0755) (w 0x72c141876908f6 0x73c4f181368423 0x4dc10880cc826f 0x344063831f099a))))) (q (q (q (q (w 0x1a4035840f0f22 0x5740a481510066 0x23e4019c13d02b2 0x1834241876280d3) (w 0xec01e85250b46 0xcc2e7856901ae 0x132430b403d80d2 0x7c2ca8c730aea)) (q (w 0x12fc2648c70803f 0x7c16385770c26 0xf4047809304f2 0x149c2e7813d0496) (w 0x544553401f8066 0x7e034801f007b 0x3fc2ba85eb0c2d 0x1ae02981110e8e))) (q (q (w 0x247c0358a2d058d 0x1eec3b8809f097a 0x32c069803d0292 0x4f4034801f098a) (w 0x1f0200fc0330b9e 0x344034c15d0292 0x19ac2008bc880d7 0x4b42f581290662)) (q (w 0x217c23b8467155e 0x21bc62c809f173e 0x5640ae8781110e 0xc7c035852b027a) (w 0x1ae019801f00d2 0x1ac047c15d138d 0x23e4047401f803e 0x2502035c033007a)))) (q (q (q (w 0x120c11c8bb3132a 0x14ac26283e311a2 0x1ef2063c25b0ad2 0x31c3df8b9f08fe) (w 0x14ac0a487710f96 0x1ac019801f11f2 0x2abc26c8014818f 0x99c42f8595173e)) (q (w 0x1c5c04f81930912 0x273402b8bc911c6 0x5743c0888710fe 0x10e448282c702b2) (w 0x1a418f86cd0636 0x4f4125806b018e 0xcc00f85270a56 0x7c31087ce803f))) (q (q (w 0x5743c040338292 0x31e310888a80d7 0x20a066c1490f95 0x5443d5408380b2) (w 0x7c0a88b3a81af 0x121407fc28301ae 0x8e40de8c628223 0x19aa094cc4900ae)) (q (w 0x2d0c0378c5f163e 0x100c2418c630982 0x4f441c878b0252 0x56407f8283003e) (w 0x7c06340ff8222 0x57414180ff110e 0x7c01980cc803f 0xce542801f8506))))))) (q (q (q (q (q (q (w 0x1e52063cb3316b9 0x122c40140ff88fe 0x1b941da898a8223 0x400b86f48253) (w 0x64e00886ec826f 0x1c1411f89a50da9 0xd442e185af0a5a 0x1c5c0a985e3069e)) (q (w 0x1bd20e7c6e9026e 0x1de448182d51522 0x17343dd8cb91336 0x214c00886ed1466) (w 0x3c1838153039e 0xe8c2f1848b074a 0x1ba409b87170b72 0x4dc30f8716839f))) (q (q (w 0x73e0e786eb0dd2 0x64a108c48b0dd1 0x73c3ac834b14e2 0x1ba41ce83a30752) (w 0x64c05387048327 0xe8c0e787590422 0x214a0c9c39d0752 0x4437441cf8c56)) (q (w 0x17424580a68423 0x73c228852d0056 0x1b9423e8717069e 0x1bb4374834b0326) (w 0x13644b4405d8422 0xbac36a41938b9a 0x173465c8779039f 0x18ac30f86e50dd6)))) (q (q (q (w 0xe7437483a9034a 0x84602e86e30746 0x2a3c0a88485001d 0xd3c1a68bb30156) (w 0xe8c1ce83a9034a 0x1c5c09b86e500ba 0x1b944c586e90422 0x1ba41088717026e)) (q (w 0x8661ac88448423 0xbac371423582ba 0x1d6429686d500ba 0xe8c1ce83a90422) (w 0x114c48c8a668423 0x171c141802b0e2e 0xea40d2834f069a 0xbbc1d1839d0dd2))) (q (q (w 0x9ee108805d0dc6 0x1d02163c0110151 0x170441d42d58c3e 0x8a626282288663) (w 0x286a1d2c3d508c9 0x131c0ef43ab8b9e 0x1ae0ac806a83bf 0x1c821dac52b07e1)) (q (w 0x106445643d58b9a 0xfc62e68a0087bf 0x2a821fcc5330a81 0x1f640f943ff8a66) (w 0x78e0f182be83e7 0x1c2203bc31500ed 0x57c09642bf8bb6 0xc5613d8a0e825b))))) (q (q (q (q (w 0x2a0c3d887d3132d 0xc5437585cd0bc6 0xd3c10885bb06a2 0x1741d183a9034a) (w 0x9ec42986e9073a 0x1c5c00b8128862b 0xea40d28211062a 0x174374839d0746)) (q (w 0x262a094c27b10a6 0x4a418ac6f512ea 0x1ba4108834f06a2 0x1b9213dc27b10a6) (w 0x1bd413d840f8502 0xdaa094c2110252 0x25a414080d5024e 0x27e422e859b0892))) (q (q (w 0xd3c1a681e5026e 0x1741d183a9034a 0x844374852d073a 0x143c0bf849e80bb) (w 0x1c3c2ec87550d12 0x153429688530a4e 0x1ba42dd83510696 0x1b9418a81290422)) (q (w 0x4a4296885300ba 0x1ba41a7821106a2 0x106a093c62500bb 0xe7402e89690452) (w 0x49c5e44129885e 0x186437585cd0252 0xe8c1d4839d00ba 0x6964878852826f)))) (q (q (q (w 0x69422e8bb30835 0x4dc02e834f069a 0x17209bc52d10a6 0x1baa0d2c8530c4e) (w 0x113c09486190b9a 0x214c02e81270e2e 0x1a6a094c1370a5a 0x5344cc8ad1048e)) (q (w 0x4de2ec87550d66 0x1c5a108c61900b9 0x4a43764229824e 0x4a609486d484f7) (w 0x2c2437a431585d6 0x61c57b86e5050a 0x11fc38b852d0daa 0x14ac538870f014e))) (q (q (w 0xc54371834b00ba 0xd340938852869b 0x6961a681a4824f 0x8461a6821110a5) (w 0x27fc23f876d0859 0x84437584c511c2 0x1b8c22784110696 0x8460938717062a)) (q (w 0x1734262838f0a6d 0x84420d844f0822 0x49c38b81a50dca 0x214c02e83150dc6) (w 0x330c3dd4127869a 0x1bb430c86eb099a 0x17415d849b024e 0x1c3c27186f4834b)))))) (q (q (q (q (q (w 0x214a108c52b050a 0x11fc0078211034a 0x1bd20d2c1270dda 0x18643758c1711a6) (w 0x10b410882bb10a6 0x69423f80a7001e 0x49c376834b00ba 0x14b445b86d4814f)) (q (w 0x174007862710a6 0x29e23f80a70dca 0xba41858bdb0de9 0x2f920d2c1270dda) (w 0xa8419f83158442 0x69432686890bee 0x150c50841a58d66 0x69460b85f30daa))) (q (q (w 0x1eec37a858902fe 0x310c5be8b77172a 0x1d34334864d0eb6 0x1b9437585d90eaa) (w 0x3c15d86270c32 0x214c279847f09d6 0x1741a580a708aa 0x8a4053c1270dda)) (q (w 0x6941088852834b 0x18a409386ed0dca 0x29e053871700ba 0x1b8c0938b9f0dd9) (w 0x14b40e74127814e 0x29c371812710a6 0x14ac271870e814f 0x6960538282824f)))) (q (q (q (w 0x49e42981270dea 0x69442941cf84f6 0x202409280d4834b 0x1bac26288e101e2) (w 0x114c02e84110c3a 0xac38b87050dca 0x49c37681cf034a 0x1eea078c0a710a6)) (q (w 0x5640a4873f02ee 0x1c143728453027a 0x1bb40e7802b0e2e 0x5660538853024e) (w 0x2ac05a8a6b0889 0xd6437c836f08a6 0xac38b80f10dc6 0x1b5405381270dda))) (q (q (w 0x69437a81ab039e 0x14a4429852b0e1e 0x6ac38286e502b2 0x14ac38781a50dea) (w 0x2762078c0a710a6 0x3c2093c313153e 0x189c2074159950a 0x5de07880a700ba)) (q (w 0x1e6c09441a58dea 0x1c9c39f412981e2 0x4fc0a786e50f76 0x113c23f800f02a2) (w 0x3e0ac81290dc6 0x4a602e80f1049a 0x4a43768b9f01e1 0x10341bf874282b3))))) (q (q (q (q (w 0xddc49281e1141a 0x16120e7c8c50caa 0x2242b481e183ee 0x175c2f780430a5e) (w 0x5c420186190dd6 0x189438b86270dca 0x2a0c49b80f100ba 0x56437185c1069e)) (q (w 0x29c1a886190dd6 0x3c402e86270dca 0x29241668a148087 0x2fcc3dd8313099a) (w 0x2a0c49b80430e7e 0x1b8c2e08351069e 0x1d5433480a702b2 0x1bb40d280bd0bb2))) (q (q (w 0x1c5c31386e50252 0x17430c86eb0c4a 0x55c139404381e2 0x1c3c0d5885b157e) (w 0x186437580430b96 0x1d2c49287550d66 0x1b54078805d0bb2 0x4a437681a5017a)) (q (w 0x138c293870e8087 0x1bb402181770dea 0x7840de40438252 0x149c3c6856b0476) (w 0x11ec2378767184a 0x2f0c09e847f0f5a 0x227c3e688331112 0x12dc54b805d93f6)))) (q (q (q (w 0x2f43f488af05de 0xbbc02e408990f6 0xbf417882d510f6 0x138c2ec874b171e) (w 0x17643d8a970bae 0x1f344758bf91071 0x4a601388af09be 0x2d1418f817d0a75)) (q (w 0x149c44a415781a2 0xdc17581bb02b3 0xa045318139042e 0x9c457862d0616) (w 0x1694068812902ae 0x16b426f842f14da 0x4a63e6881b098e 0x14920abc5c104cd))) (q (q (w 0x27fc2b485a30372 0x4ac16c8c6082ef 0x4ae04f81251876 0x22620bec9c10c79) (w 0x165a0d2c8a30a56 0x3c20dcc87906ee 0x10d4006800b000e 0x114c2eb810b13da)) (q (w 0x13344a588bc81e3 0xb40d9410b8936 0x1bec06f824517d2 0x1934334818717aa) (w 0x1a244d3874d1176 0xbc06f41b38eaa 0x1f0405a810c83ef 0x144c28a823c8423)))))))) (q (q (q (q (q (q (q (w 0x8a62448bc8842f 0x8f629583d50fba 0x296a114c4d50451 0x2ee400240a18142) (w 0x9362d985030062 0x93413dc52d10fd 0x10f420883b507ba 0xda4086887e849b)) (q (w 0x3240688193101e 0x2db405088f7049a 0xf5444085c30452 0x2ac20885b30a56) (w 0x4ac5a440a1847a 0x8f42818031000a 0x12245e485b30146 0x14ac1ea84110142))) (q (q (w 0x203c443826904f6 0xc644380a10506 0x2860a189c90209 0x20a086c36911ed) (w 0xd458740838802 0x171c29584110a6a 0x4ae1548bbc806b 0x89c55682ed0a61)) (q (w 0x64e1af82608287 0x222c413828d1101 0x157c05a83e08453 0x135460c8935101e) (w 0x1f042e681831792 0x1dea11ec7b31466 0x2e4417a82f9038e 0x1acc05a824111b6)))) (q (q (q (w 0x22ec3aa864d0cd2 0x25920e3c5d90e9a 0x26e43d8823d0716 0x21fc28081c70b76) (w 0x1f043e98cb913f2 0x178c51985cd0452 0xc9c44185ff05ca 0x2a420e3c7b30bde)) (q (w 0x122c3d08229827e 0x8f44ae885e847b 0x9bc2c7852710fe 0x1d3444086b311f6) (w 0x2d42ec86530eaa 0x23b43c0423d85fa 0x7942aa830f01de 0x1132126c48b0f42))) (q (q (w 0x239c05583e9124e 0x31743c0813d0ece 0x122c3d0841101de 0x14342cd87550cd2) (w 0x7942fe85e7126e 0xf4c493427b8b76 0x10a400e8716851b 0x113422180cf0192)) (q (w 0x24dc13d830f051a 0x166c2d385e70a1a 0x16ec2ec824d0bfa 0x1f043d9841103ca) (w 0x121c0ef401d847a 0x8f43e087b3003a 0x2a1409e8c5c803b 0x179c58a887f135a))))) (q (q (q (q (w 0x16ec2a983bd0bfa 0x24dc146424d83ca 0x17942f384431792 0x9ee2fe859b0b4a) (w 0x153443f83590ca1 0x9340ef827b0a86 0x11742ec874d11f6 0x8f43e0801d10be)) (q (w 0x1ecc2eb85bb03ca 0x8f65ea887e803b 0x5fc21383530b6e 0x904460820b0542) (w 0x1d543a688fb0c9a 0x8a105c01d0bb2 0x3243c0871702ca 0xa3422687d5019e))) (q (q (w 0x166c2f381df126e 0x10442fe84870a1a 0x8e24587a10b72 0xa84011854d0479) (w 0x1f04105885f1182 0x1acc334864d16d2 0x742ec82410eaa 0x763d981c71116)) (q (w 0x334c06f802d0385 0x7ec2c882430d36 0x3bc150874f04ba 0x1a2432687d50f02) (w 0x1e842ec87550cd2 0x220c41f830b0916 0x191c2264023864e 0x8c47a87c0805b)))) (q (q (q (w 0x21fa011c80f1796 0x5fc1a983590b6e 0x1d3447d8961084e 0x74011885f0bb2) (w 0x32415087928193 0xa0400e802310be 0x32e200ec01d101e 0x80c0e140238b9a)) (q (w 0x146c28c81f70eae 0x163413f81a10302 0x20fc12e8261047e 0xc3417288811106) (w 0xb7c15085cd0193 0x19a4344864d124a 0xa042ec87550e96 0x1e8411487c082cb))) (q (q (w 0x203c16687d907e2 0x1d5432688c102ca 0xa840b2880f0bb2 0x4845fe833e82cb) (w 0xf84139855f05d2 0x17643aa86690d66 0x169452341c78356 0x1364189861114e6)) (q (w 0x71c05580b50f82 0x173417288810bb2 0x1e041f88414838f 0x4f419f823b046e) (w 0x3220fbc30d150a 0x249432686890576 0x17643aa86690e96 0x71c0fb880e83f7)))))) (q (q (q (q (q (w 0x1dc4d1416582ca 0x2dc3e08a6f0a16 0x7ec3d08469151e 0x71e2e78281061a) (w 0x53c3e089f30f41 0x1e044ab8251028e 0x8ec1188937046e 0x7de186813d067e)) (q (w 0x71e0fb8b9d038d 0x22040e38087101d 0x21c44041c785ca 0x2ac38641f785ca) (w 0x1e845bb80c90b1e 0x173c0e382a105a6 0x1d5432686890cd2 0x17643a58925118a))) (q (q (w 0x10ea0fdc2e51102 0x2ac064420386ee 0x7ec503849b0406 0x19a42e781c70542) (w 0x23143aa864d0d12 0x22042ec874b124a 0x203c140886f05ca 0x19ec0b2886f03ee)) (q (w 0x203a00ec01d1112 0x52454780b50066 0x22243d988e90f82 0x24ec1dd89ce8193) (w 0x16ec2f1855315b2 0x326064882682cb 0x3104425847510bd 0x1d543a6864d11f6)))) (q (q (q (w 0x71e3d981ff0bb2 0x17643aa88670e99 0x71c5e4848710be 0x1e820fbc7b3044a) (w 0x71c5e481f7091a 0x1ecc11288270192 0x189c310888b1112 0x7fa00ec01d104e)) (q (w 0x59449d8a3d0ae2 0x32601182250b9a 0x11d40e3c7931045 0x1de406480230542) (w 0x28f424381c683ef 0x8c11282a103ee 0x201a0e3c7790192 0x25fc5ce895b06de))) (q (q (w 0x13ec57781ff0abe 0x178c26789ff1056 0x7de0e38829044a 0x5940fdc6cf1045) (w 0x20a40fb8a3d090e 0x7de0e382250b9a 0x17643ca81e302e9 0x6ec3d28c091512)) (q (w 0x1cbc5a882930126 0x61c1cd830703aa 0x1f4c3d18043033e 0x60c24683af0bc6) (w 0x5d62a983c3121a 0x1f0c0a28a911021 0x6ec60481750d9e 0x1cbc049830716a2))))) (q (q (q (q (w 0xf0c0c1819f0736 0x178c3e98553121a 0x55440541758086 0x24c0dd8c0902ea) (w 0xe6c183872f16a2 0x60c48683c3033e 0x10c0e384870aa6 0x17342f187d30046)) (q (w 0x26e2049c1f71466 0x133c5138c170d06 0x10c0fb8093001a 0x20a2049c2250bc6) (w 0x2d520aac48703f6 0x18ac008833b038e 0x5540b24175803a 0x161c19e41558b9a))) (q (q (w 0x1c0aac55302aa 0x24c0ba856903fe 0xcec0e382250c3e 0x7431586250022) (w 0x7fc0aa800a8127 0xe6a0aac2250ad2 0x3ec1e1872f033e 0x154c0b2848d121a)) (q (w 0x1f4c51981c7073e 0x8e01185cd0bc6 0x31e40580c70f79 0x63c54584ab0a7d) (w 0x258447d89250e2a 0x17643a6874b0ea6 0x28c207dc14509f6 0x1f0c60987a3028a)))) (q (q (q (w 0x305c51980c70f36 0x289c4dc82e90bc6 0x2c267847508f2 0xc00482250046) (w 0x4419d81c70126 0x1fba011c01d0c56 0x1ae45138c2f0536 0x17e41f8800b0922)) (q (w 0x8942e685550aa6 0x6bc3d4872c818f 0x1a3c1038209150e 0x24944e082a70c6e) (w 0x62c35988fb023e 0x26443aa874d0e96 0x13ec12085d90fc2 0x51407d8a98828b))) (q (q (w 0x207c0148aef0f2e 0x20a40aa882b105a 0xc1207dc225038e 0x2bbc0634145844a) (w 0x3ec2dd80c91206 0x140401181451046 0x8940e3809302aa 0x18ac30f80110676)) (q (w 0x11a2011c01d0c4a 0x331440d878d061a 0x288c3e6814b1522 0x1d54334841d0e06) (w 0xf0419e40938bb2 0x8c42b887d3091e 0x31c1618092818f 0x107438185cd0926))))))) (q (q (q (q (q (q (w 0x743128023158e 0x30625380c08127 0x2a4c07e80390275 0x288c19b80cf0bd6) (w 0x1f34478869f0626 0x116a01cc5cd0012 0xba4186881b1432 0x28640d08ba6818f)) (q (w 0xf6c1c389fd1036 0x2a7c2d185e909ba 0x83425380c717ea 0x992063c1130ad2) (w 0x206c015814b016a 0x10bc44a81a1036e 0x13541c28b6a8193 0x27f42d1830713fe))) (q (q (w 0xe240ff80c90a4a 0x161c2e58569018e 0x2b8c40d40c78a4e 0x8345fa85a70d9a) (w 0x31c3e680390626 0x38a063c86b0ad2 0x1b7c1bb839509ce 0x17643aa87530cd2)) (q (w 0x187c01c820d0193 0x18944358ac70c56 0x24c063889f1496 0x2b1c312862b0c3e) (w 0x40a01cc01d0046 0x206a049c98d0342 0x169c24d8093169e 0x15a45fa8a9f0b46)))) (q (q (q (w 0x28643fb4093912a 0x2314049830d0626 0x1d543a586690d12 0x227a049c5270bb2) (w 0x18ac10680930192 0x743128023158e 0x1f3434f81268127 0x1cdc09b80ab018f)) (q (w 0x127c0ec81ab114e 0x24943448b0b14ca 0x3263aa86b30e96 0x55a07dc1131265) (w 0x23c41f885a7059a 0x32416880fb0f9a 0x19a4344849f02fe 0x17642e6889f0eaa))) (q (q (w 0x1f340a580e28193 0x44c06880c681f7 0x17643aa866901f6 0x255a063c0c91036) (w 0x161c53b81b5070a 0x3262b4830d17ea 0x52c07dc1a104c9 0x2ac22089fd13ee)) (q (w 0x135434f8c250192 0xc342938a9f112a 0x3262b481ff085e 0x13f43e6869f1841) (w 0x21ac06380c91036 0x2b1c312861f0126 0xe601c801d0046 0x52c3d68a230f99))))) (q (q (q (q (w 0x10743818a8516be 0x8c56386250072 0xd4c2db4023803a 0x2c5421382a1112e) (w 0x5fc3a688fb023e 0x21b201cc7e10bb2 0x187c011867b16c2 0xa340164093803a)) (q (w 0x16ec0f285fc805b 0x127c1408a3e818f 0x140c483817f16be 0x1d54344841d0056) (w 0x28a2064c8a10bb2 0x52c16b84690072 0x20d45af8a850f5e 0x19a4662878f0c56))) (q (q (w 0x32430f85d90eaa 0x187c008862b106a 0x2aa4175802a8073 0x74011867b0022) (w 0x149c01c40c98126 0x8c33d801d0192 0x6ac49c401d8126 0x1d2c49287550d66)) (q (w 0x2c006800e8047 0x3e2408471000e 0xcec00e8039844a 0x54454240938022) (w 0x188400e84850f5e 0x1e6c44b40938126 0x40e2c58a808193 0x208c00b80011015)))) (q (q (q (w 0x108408183d6824f 0x19a447d892501be 0x17643aa874d0e96 0x5163cd88288207) (w 0x49c41681031055 0xcec00783c70126 0x204a0aac01d0022 0x5c00080ed0206)) (q (w 0xcec00783c702aa 0x7404981270022 0x43cd881082ab 0x5542938145002e) (w 0x11f400e8093024e 0xcb45424093803a 0xecc21041458f26 0x1d5435985cd0356))) (q (q (w 0x1d2c492874d11f6 0xcc40d41558bb2 0x7431684c502aa 0x227c0a280930c4e) (w 0xce04986271536 0x17342628b670941 0xf341b98394828b 0x20b421081030b16)) (q (w 0x1d2c492874d11f6 0x20ac2ec87530dbe 0x275a019c0331046 0x175c01987030c4e) (w 0x4f45ce40338126 0x10440a28adb1442 0x18b400e8033089e 0x1ad45c941558126)))))) (q (q (q (q (q (w 0x17643aa866908fe 0x55419d8033003a 0x21c40241758c4e 0xc7c62387b68307) (w 0x2b5c23f8b3f0f2e 0x20ac0c18033003a 0x18b40ba81550676 0xb9c0e740338126)) (q (w 0x1b7c2a28201072a 0x1d4c45d88c5124a 0x13ec1bb874d0e96 0x120c23087ac82ab) (w 0x189c4358527143e 0x5d60498033003a 0x85413e812f0645 0xe0c29283e7089a))) (q (q (w 0x168c2f58175184a 0x13144ff88d10c26 0x15a400e825b0e06 0x24c31680330b96) (w 0x96c144412f8c4e 0x18b40198627025e 0x1faa0bac093003a 0x23e41474183889e)) (q (w 0x19a45df87cd0317 0x60c19d85d90eaa 0xcc313812f02ea 0x24c00e85d70c5a) (w 0x6844d88b04825f 0x29f437e81c30dba 0xf042c28221084e 0xff429389511052)))) (q (q (q (w 0x208c2e5825b147a 0x13144ff85a30ad2 0xcc00e812f13ae 0x5d6049862d0bae) (w 0x85401b843f02ed 0xe0c29283e7089a 0x234430985a302ea 0x744eb84c513fe)) (q (w 0xcc2e585d70ad2 0xde09780930c5a 0x5d6097801d15ae 0x1e5c621818b0f6d) (w 0x17643aa866908fe 0x740ba81830676 0x24c019862d0bae 0x177a019c037025e))) (q (q (w 0xde1f08a730156 0x37a097c7f510d5 0xd9c5084175816a 0x206a0c5c55b032e) (w 0xda0c7c89f09c6 0x157c2e686110b4a 0x176400e84c50c26 0x18442f48c291846)) (q (w 0x742e684c5167e 0xfdc2b78992806f 0x11cc47a8794835f 0x6bc2ff8a291846) (w 0xcc01b8307046e 0xc720dbc5d7003a 0x9cc1b7855f0156 0x13140d58a730046))))) (q (q (q (q (w 0x1f120ddc7550d66 0x1d5433481bb02ea 0x6dc17483130bb2 0xde00e8033006e) (w 0x4f409f8a29067d 0x282c5428237059a 0x120c34185ff0f2a 0x7401984c5006e)) (q (w 0xb045eb8a8482eb 0x2cb430885eb126e 0x7401985cd098a 0x1f1447a87a4836f) (w 0x6dc17483130376 0xdc24181750bb2 0xde0198683003a 0xcec3c480870121))) (q (q (w 0x5bc4a34087806e 0x6e038801a8123 0x21c237847b1845 0x11bc6144071803a) (w 0x11ec00e8b3f09c6 0x740438b3f00e2 0x13fa0bac0370676 0x120c61441b78356)) (q (w 0x1f14621846f0f4a 0x1c405e8a97036e 0xc1c1898237035e 0xdc19d817505d2) (w 0xcc00e85d7010e 0x2c0038042806f 0x361fb8007801a 0x5dc292803b1765)))) (q (q (q (w 0x168c2b488d10b96 0x1612038c4c513fe 0x1c043c3fd0aae 0x5de038838302eb) (w 0x1c49b83fd0e61 0x96c30388c30bd6 0xcc00e80370ad2 0x11641c18070836f)) (q (w 0xfdc264833509ee 0xc1c11b81750622 0x96c01985d7036e 0x1c601b8569003a) (w 0x230c0bac47b000d 0x10a427b41b784b6 0x7c42d38157066a 0x1324166858513fe))) (q (q (w 0x21c003868307ee 0x1c40db8307046e 0x7401b825b0ad2 0xfc5d940378066) (w 0x14bc0c580a701a6 0xf7c2d285a707c6 0x1c2e784c513a6 0xfe48b830d167e)) (q (w 0x126c0d08a77182d 0x27141b6851d0156 0x21842a785850abe 0x1d2c0aa88c5124a) (w 0x2e7c2ec8377106e 0xfc19d87030f12 0xff42ff80930bae 0x245c1868b3f000e))))))))) (q (q (q (q (q (q (q (q (w 0x1c600e8033006e 0x30bc46289250e89 0x1e242ec874b0242 0x1c411b83e30676) (w 0x7401980370b9e 0x2cfc003828108f6 0xcc01b8917061a 0x23144c64071803a)) (q (w 0x1764145874b036a 0x169c19d8587010e 0x126c26285a30b4a 0x15a454f86070cde) (w 0x245c59f800700e2 0xcc00e8037061a 0x1c604983be806f 0x55604989fb10d9))) (q (q (w 0x1a0ddc46f000d 0x5a45c1846f13da 0x24c03241c7889e 0x1e3420181f280cb) (w 0x1f3419f8a4f11da 0x2c2c4c2822111d6 0x137c459889f0356 0x1a243598327003a)) (q (w 0x19404985d90eaa 0x73e01b80330d06 0x162c0f1c373146d 0x22ac45084210206) (w 0x23ec0aa81cf0c32 0x17643a589250e9a 0x18f2081c03700ca 0x163c12386931936)))) (q (q (q (w 0x9cc017856303b2 0x30040118b0b04da 0x229c44f81ab093e 0x1d3447d86891166) (w 0x17643aa86b30cba 0x76412383a0805f 0x2c2c136837314ca 0x6ac24f8c010046)) (q (w 0xbc30c88ab1142 0x554212810305d2 0x24943aa86890d66 0x19404985d90e96) (w 0x9ac3e64023806e 0xcec23f81c70f5a 0x22cc44f818f0356 0x8c0328093003a))) (q (q (w 0x1f3a017c0370066 0x71c53281d9026e 0x249419d8ac9093e 0x138c0d586b30d12) (w 0x22ac45087550e96 0x7401786190bb2 0x8c01b80650066 0x244150829c8047)) (q (w 0x1eb411d802f88d2 0x2cc0a3813f0f1a 0x4a42688a628207 0x4e41a3876b0b5a) (w 0x4f408187cd098e 0x24c2768a850156 0x1c421780ed0066 0x193400e802304d2))))) (q (q (q (q (w 0x1d3447d8a550eaa 0x40e01b81550bb2 0x1e3c566802f0f5d 0xbe0598147027e) (w 0xd1c3b584050841 0xbc3e784c70272 0x2a1430c80ab027a 0x3b4019810301be)) (q (w 0x8c1348071085e 0x1d543268669003a 0x17643a688fb14aa 0x15ea017c03702aa) (w 0x100c38989a907ca 0x4fc3c687ad00e3 0x15445428335028e 0x227c3e68bf1112a))) (q (q (w 0x1d3445d8093003a 0x315418481550bb2 0xbc18189370616 0x40e01b80330046) (w 0x4fc3c780710f5d 0x4f45148551028e 0xbac5428619112e 0xc0c62a89370206)) (q (w 0x740aa802f0612 0x8c13480370066 0x27b42378174805f 0x6141b14071889e) (w 0x1a5c03e81c517ca 0xb9c37386ef01c6 0x10c45bc83950762 0x22c038833b06ee)))) (q (q (q (w 0x1a2446289250dbe 0x1d543a587530cd2 0x2154453889f0bb2 0x24c00e84df1166) (w 0x40e017841d006e 0x163c206845f162d 0x4c2f94129916a 0xaec5bb8b950b12)) (q (w 0x2de41ca847f0f5e 0x74038833b06ee 0x1864450802f083a 0x1d6c3aa864d0206) (w 0x17643a986df0e9a 0x8c140808b006e 0x132c00340138066 0x120c003402388de))) (q (q (w 0x4c293812e805f 0x2b8c19d41038126 0xcec05b80de826f 0x1c42ec87550cd2) (w 0x73e00e81030116 0x1d40398747014d 0x2442b681b5043e 0x562039c30b0136)) (q (w 0x1cc3d685910366 0x1d5432688a710aa 0xc540ac40739036 0x1a240e787cd00e6) (w 0x17640388755026e 0x24c00e81030116 0x962039c0130066 0x4c01b815505d6)))))) (q (q (q (q (q (w 0x7423f80730c32 0x16440d9825880eb 0x1d5432680750f5e 0x186445588590bb2) (w 0x1a0c134803700e6 0x62442040738026 0x108c20f8397158a 0x229c50f8a4303da)) (q (w 0x17203ac8fb112a 0xcec05e83c50112 0x4c288832709be 0x24c4598033003a) (w 0x1d40aa405d806e 0x1b7c3aa86690e9a 0x17403885d90ea6 0x74049828100ca))) (q (q (w 0x149c01b803300e6 0x1cc140405d8026 0xb3c03240758066 0x23ac3d6878d00ea) (w 0x137c02e816f02e2 0xdc01983270126 0x149c064405d803a 0x1864009807102aa)) (q (w 0x4e01b801d00ba 0x1940098b4f0675 0xa042ec87550cd2 0x4e01b803300e6) (w 0x1f3c3c7814d130d 0x1864009816902e2 0x7401b807300ba 0x2dec41e40138066)))) (q (q (q (w 0x173430886130b4a 0xce17181f8803b 0xde59f8337000d 0x17618984d90039) (w 0x89423c848d000d 0x1ce267800680cb 0x8940b281ff000d 0x22620586a880eb)) (q (w 0x22e2df82d9045d 0x24e26980f70259 0x289c112816500e5 0x2a8c40d40738b9a) (w 0x154402b839a8137 0x3261208508814f 0x2cfc30885e9000d 0x24ea07bc4c50b9a))) (q (q (w 0x17343bc80750ae2 0x15a412d81768207 0x184c1868a0b0392 0x1a096c4c50ad2) (w 0x8e42398483035e 0x157c1748b46826f 0x4a622b8128829b 0x2dd201fc03f0501)) (q (w 0x11d40034155819e 0xe9c01d844c82b3 0x4ec00480fc8077 0x261a3895f071a) (w 0x432002c00504ad 0x288c00440fd8b7a 0x173450181cb0ed6 0x2a7c00e8c170bd2))))) (q (q (q (q (w 0x43618686130ade 0x246a09dc487000d 0xfec037816b09ae 0x26fa0b5c15f01a2) (w 0x29da0b8c187040a 0x18444ec85a50076 0x14ac18f80d11692 0xa4201dc4d90b8e)) (q (w 0x1aac4054177864e 0x1a820c4ca5910c2 0xae40f741b38356 0x7be3af89be839f) (w 0x7de00b80011031 0x7e64ef82ff041d 0x4093828713cd 0x10241bd4001802e))) (q (q (w 0x136408641278816 0x1a086c61b1162 0x1a0fdc48908ee 0x89462941ff8912) (w 0x22bc1128ae88403 0x23ca101c6290336 0xc2c5d142058b9a 0x2bfc003420781de)) (q (w 0x4ca0b5c5d502d6 0x1dac40c81ab0a7a 0x149c51d828d113a 0x15341e7848718a6) (w 0x197c46388511146 0x804458841101c6 0x68453188188413 0x26944d3823f0482)))) (q (q (q (w 0x199434282091126 0x3ac320420981c6 0x1c440828107030a 0x198448985910cda) (w 0x1541cd420b81c6 0x15cc4e881d5032e 0x16144968c53005a 0x8ec2ea84110a9a)) (q (w 0x7f40ee8be480ab 0xa9c02a8893176e 0xfcc3c5820b0542 0x20641f483ef07d6) (w 0x1f2c256897309d2 0x228c10088b10412 0x1994342866110a2 0x54c07186690e32))) (q (q (w 0x32ac2db40558bde 0x224c1a982a10b1e 0xbac593811f0842 0x23ec489805510d2) (w 0x1560a980e30cc2 0xffc28d83750c61 0x15240758be90e6a 0x149c1db87cb113a)) (q (w 0x17cc4498411021a 0x61c0c288691032 0x41c2c4858d048a 0x2e5408f88c1020a) (w 0x15445782bb16ee 0x244c3ad89250b22 0x38c330865f0cda 0x20c40a988511146))))))) (q (q (q (q (q (q (w 0x1560bb87ab110e 0x2b408d89db00fd 0x1fe074804901b2 0x7fa056c48b00a9) (w 0x305c30985e90ade 0x3a602a8ba3061a 0x15407484890de1 0x3a6443861b1162)) (q (w 0x22ba086c4d516c5 0x2b641880ad01d2 0x169414680850885 0xf3c4fc8ae90b36) (w 0x211a042c2d70a9a 0x149c00e84690936 0x1c7c1508819061a 0x19a41ad811f0e32))) (q (q (w 0x52c07188490cc2 0x186c4588a230f96 0xbac4498085115e 0x20c4056886908ba) (w 0x2b644380551146 0x221c05683270405 0x1dbc58d405580aa 0x2fbc3c540ad889e)) (q (w 0x1dac2918ac281d3 0x16b44428a7e8237 0x39a0cbc3470ed6 0xfe41ff82ff0972) (w 0x17cc0758049009a 0x41408381cf0256 0x19b4489875b0ce6 0xaec06c86610cbe)))) (q (q (q (w 0x2a944da40498bc2 0x228c28180490156 0x17540fb88af10a2 0x4f40e387cb1746) (w 0x5bc3d580ad0f16 0x12602a883100e2 0x414083807b00fd 0x1a9c32c86670c92)) (q (w 0x61c1278b950d4a 0x149c01f404d8576 0x224c024803f9162 0x5bc3c587ab009a) (w 0x1c405687cb027a 0x22bc42888a3038e 0x2e8c02a883103ee 0x25408d81968093))) (q (q (w 0x4e414c846b11ca 0x131c1858207026a 0x4f409f878b0f96 0x37c07187d50156) (w 0x40415d811f0cc2 0x15441881f7115e 0x13602488691746 0x34409c8527032d)) (q (w 0x224c5d184c70616 0x5bc024886905d6 0x154418804d0f56 0x15441468c6280f7) (w 0xcfc13c8c55089a 0x7e203fc16f0baa 0x244444e8061035a 0x1d641e385271082))))) (q (q (q (q (w 0x88449b823101f2 0x2144451848300fe 0x318a030c409080a 0x108415080610986) (w 0x23ec08f81cf0256 0x198c1ad83551226 0x51c07488490cc2 0x2e8c0fb88af00f2)) (q (w 0x12443482eb1126 0x154418804d0f56 0x29a030c07b0f96 0x11a412f8c5502fe) (w 0x47c21082a10b1e 0x1d5a03cc91311f6 0x193430481cf0ac6 0x149c1eb889d0e02))) (q (q (w 0x178442888a3078e 0x31542af829e80ff 0x1fc15084690c12 0x2cc08b811518c6) (w 0x19843b280df01c6 0x1e2c201823b00f2 0x7dc45785e100c2 0x224c5d180551062)) (q (w 0x1eac024886905d6 0xfc03d87cb009a 0x12443482eb1126 0x5dc41880551746) (w 0x3440cb8138807f 0x13649f84268093 0x23ec49289c30841 0x38c1c886610cbe)))) (q (q (q (w 0x49c1ca40559092 0x199447d86dd0842 0x2562030c04d0cc2 0x1e632686b30356) (w 0x1ee05a898115a1 0xf5a02ac05500c1 0x14ac02e40618172 0x1fe261817480bb)) (q (w 0x6ac38087331121 0x7ac327409580f2 0x47c31c40a784d2 0x38a059c2af02a2) (w 0x2bc42b405580aa 0x158c064812b08be 0x6ac04a81b312ce 0x25443040b98482))) (q (q (w 0x2561348425111e 0x2692073c6950f79 0x22844468437055a 0x3a6120852d0a56) (w 0x121c00388d712cd 0x9042e3889508ea 0x2c2401f84510822 0x2c2434840eb8356)) (q (w 0xfc29680e901d6 0x2234175886281d3 0x18207cc52b01d7 0x2544b387010ac2) (w 0x223c44b886100f2 0x6ac13484250482 0xbac504886c80c3 0x3a407c806100f3)))))) (q (q (q (q (q (w 0x992030c03f0a5a 0xadc12280ab0d52 0x26945ac835d054e 0x54c00381ef0e22) (w 0x122c23a8795090e 0x104421780ed0b8e 0x61c2958813084a 0xfc22882851022)) (q (w 0x25430d821a812b 0xfc2968285103a 0x1a144d3409580c2 0xd740ed866517d2) (w 0x1c4455d80e3134a 0x3042074c18703de 0x254080c31905d6 0x18601f852d00c2))) (q (q (w 0x25643f8a091115 0x5bc27780050951 0x114420881c700e2 0x25440740058b66) (w 0x14ac14280051102 0x225c05c8860820f 0x10940008027111e 0x3e4134809500f2)) (q (w 0x21fc175885e8003 0x41c000810080f3 0xbac40840018a5a 0xfc0308000812b) (w 0x207c4bf80e88003 0x29d43f34061905a 0x20ac41a882900c2 0xfc20e80010a56)))) (q (q (q (w 0xd4041816a80c3 0x1edc52687770a6a 0x4f40a5815b12fe 0x114420885c70a56) (w 0x14b4030403584d2 0x14b43f84061807e 0xfc00080610107 0x12a433380da80c3)) (q (w 0x2e65ca84ef0d4e 0x1fa423f813d0f2e 0x1fc40c3807108fa 0x184413852d1052) (w 0x4ea000c03f0002 0x25e43e24061844a 0x1ea06dc88d1026 0x6ac58487c30296))) (q (q (w 0x52c074407b8482 0x3b440887b5020f 0x14ac21780db00f6 0x14b402e8285084a) (w 0x1ee01f800108a2 0x113206dc35b1091 0x72c2d285e90012 0x142c02e85390626)) (q (w 0x14ac51183f109b2 0x200407340098b8e 0x259c05580b50012 0x202a004c2410356) (w 0x41c3de4095812a 0x402073c83710c2 0x1ec29680f90012 0x21fa004c03f0002))))) (q (q (q (q (w 0x1440788810422 0x14ac228805d050a 0xcd400e40058a5a 0x14ac22984c501e2) (w 0x174002807880bb 0x401f80090a5a 0x43413c87dc800b 0x209c01a80e88013)) (q (w 0x11443278009028a 0x14b441487f10822 0x1440f882b105a 0x601f852b0002) (w 0x22dc41740058c46 0xfc2968005112e 0x205c43640358002 0x14b401a800500bb))) (q (q (w 0x22dc3d24005807e 0x21fa01ac88d182a 0x22dc5e8407b88fa 0x14b401f87ff00f6) (w 0x1ee0028001007e 0x1fa423f80b90f5d 0x1c423e8187027a 0x14b403d888b112e)) (q (w 0x302a03dc005007e 0x1ef205cc8610166 0x1df432481670142 0x8ac35383c713da) (w 0x2ce41ab8223044e 0xabc0b8824f166a 0x2e41758837178e 0x114c05380ed01d6)))) (q (q (q (w 0x14b4295842f00f2 0x1403d805d0ffe 0x16000803f0a5a 0x225444f885501d1) (w 0x20fc074407b8c52 0x1a403d887f1102 0xec00480ed028a 0xf54327806104d2)) (q (w 0x10bc20884510a5a 0x227a004c3270a56 0xb2c3d240618c52 0x2d432687c512da) (w 0xd6458a88450e02 0x574446881310c6 0x1e7405a84a280f7 0x28640587bd0222))) (q (q (w 0x2bc359864d0545 0x2c5435182350e02 0x232c3e187c70362 0x282053c15d0482) (w 0x28611281890fb6 0xb2c05cc0b30fe5 0x3ac053809481d7 0x14ac212807b0142)) (q (w 0x4002852d0012 0x218a03dc03f0b62 0x19407680b901ce 0x10bc03d82690076) (w 0x1429680090a56 0x4ba01dc03f0002 0x24296803b0c52 0xee01f8001000a)))))))) (q (q (q (q (w 0x67c24183c30065 0x15bc2bf80030016 0x169446882bf0afa 0xf8c13c88e1140a) (w 0x131400e80390c9e 0x14b403c8453086a 0xc9c29580090076 0x601f80050002)) (q (w 0x4001cab710f1 0x57415783d8800b 0x197c2c789228013 0xc9c5468b250017) (w 0x443c80b70562 0x445e88788067 0x22c42858c508073 0x11d40a98039094a))) (q (q (w 0x7dc24588870f56 0xe6418800110f2 0x21e4046800b01bd 0x11fc3d5400b8002) (w 0x22c416a88870016 0x22741bb8039115e 0x1eaa01cc00110f2 0xd0445e403b8ec2)) (q (w 0x443c837702a6 0x1962858b1a807f 0x194443803f0075 0x20c444e80390a16) (w 0xee56f88788073 0x95406f403f8002 0x2a7c449849b12aa 0x2e8c185803f0a4e)))) (q (q (q (w 0xe4000883110f2 0x1962938892807f 0x22bc5ca807b830e 0x244c00088790022) (w 0x11fc3d580df0cc2 0xe601c803f110e 0x21e401c843310d1 0xb1462940398002)) (q (w 0xfcc2a6878b01de 0x3a42c0889307d2 0x214424587ab02a6 0x2f440c830b1146) (w 0x21e41bb88310072 0x4a201fc89d0002 0x244c46286dd1582 0x198432f86650c6e))) (q (w 0x1604071818507de 0xddc15d81530e22 0x29e28581fa8143 0x214405087ab0076) (w 0x227400088791146 0x2c405d803f115e 0x441888790072 0x77))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14429388853),(1,136353804157048),(2,136347764326453),(3,14631420108),(4,29319919505389520148471830),(5,74958013042614019909984278),(6,123709689569484),(7,139103322169550),(8,2072663),(9,121),(10,117654522871893),(11,139103321989175),(12,1139536065151549495),(13,8377402782224397094634919026925599),(14,9408875427566454497470),(15,100609676443681),(16,14228693133),(17,1013432526000717983),(18,116561924366485),(19,138555177050236),(21,125350835830836),(22,609137833884810180351634047126),(23,123709689544861),(24,631417127851404190303273287776),(25,614056042845094057701271666719),(26,76473044619775998270382133),(27,9408947486808954355871),(28,9150301198875682578454),(29,614087780579205571245739868213),(30,86871888109601),(33,9798992004),(34,1179785),(35,1026939476591665204),(36,69521425950588290358050975),(37,126035128835760960305340433),(38,5704908868),(39,140201625485471),(40,117655798071382),(42,495454240039936032),(46,1144039663905783861),(48,1135033556780458049),(49,571695147764778931615472001036682401071121),(50,136354944974948),(51,6778691616),(52,123155906043937),(53,123154966519841),(56,123709488275616),(57,1148557007630352436),(58,9408979023553499947060),(59,4989982850318530796942535959953552),(60,1026943874570649653),(61,1117019709234389029),(63,1013432526336352469),(64,69520577224711166858862737),(65,1121512868333223989),(66,626472621728800207596728590456),(67,1071980420131061933),(68,2150190459327905976871607800750084),(69,8449410521610939695156),(70,562979093835128854),(71,123155771826209),(72,8301904132362797957277),(73,77077101390495557019115572),(74,1026937275487273013),(75,968361341596360756),(76,86321663205428),(77,9408974489709651083294),(78,117107988783156),(79,86321663090740),(81,117108525670452),(82,117107988668468),(83,1148535015921148061),(84,139104932773974),(86,74961702819331208956223608),(89,46733606690845),(95,1396163717401862163),(96,15237447501880391680031),(97,195719848542213),(98,279253416017133590),(99,1139548160517480500),(100,1387177408398270509),(102,1116979577060073505),(107,1116978477548445729),(109,5704515589),(116,3911173669917810925600),(118,7181353014),(119,869299194304913553),(120,1121520017173307552),(121,959376132037197876),(123,1148541614467678398),(125,752156666665107478),(126,8449581681490282053765),(127,1013427026360975388),(129,1148557008570081332),(132,539806844418294389203784573063),(133,631424381738399249070123696160),(136,139102046625876),(140,436896998315450421),(142,1121520016568606785),(143,229253879136309),(144,1148553160883183793),(150,9408879932815282020528),(152,7637807818416556556438),(153,56628540112928),(155,77078171621444790789578897),(160,5760466794301891623963565037428753),(161,122112945239820544887889958),(162,77077507516135194125549774),(166,1148541610708820031),(170,74357129229057803783757959),(171,7859159749997756579892),(172,139102516789452),(178,1148557009710850100),(188,56630687997974),(189,16980295766),(190,14943393970311716192260),(193,9408879932815282184399),(197,1130529414310109317),(198,13134568224772871004165),(199,1135033562149388375),(200,10921787597706318102532),(201,32988905898006),(202,125905692565556),(204,1400676115538296887),(205,139654621298785),(206,423386198091161631),(210,8053940326),(211,6247244632345318086733580237774854),(215,77078171621444793071435949),(219,1148544913673724094),(220,103372308125947652242915359),(221,123709354000588),(222,7637744768021773295756),(223,423386197419933728),(224,43985162993686),(227,1013428127954116767),(230,1387177408666705956),(232,572015433705250901),(233,1148557009912078527),(234,12483674284),(239,1004420928095117408),(240,9298230995219213844621),(241,1612345298024783927),(242,139101174472756),(243,105015844151461),(244,12819341489),(246,18790932487),(249,7674714833305776300084),(251,1139547060267655288),(253,14295875741),(254,162734499340335),(258,1148555358362935455),(262,14362001472),(265,9408875428115404546150),(267,7261734054629727131314445970366503),(268,55531041718294),(270,74357461319992923332534415),(274,140204712845519),(278,463926291520217124),(281,12483698833),(293,12282388532),(297,1603336999258464261),(301,140203236532443),(305,463926291654434864),(307,9002857882567748780084),(314,153935990202390),(315,5839167543),(320,12953509940),(321,16711606324),(325,631423173033954123608812273836),(326,129756265242800),(330,1148557009912193183),(331,5839167520),(345,96716463925149484414402589),(352,106115557081140),(353,106115557081245),(355,16980582614),(356,139100906020916),(358,106115557072948),(362,136347965464663),(365,139100905906228),(366,139100905775156),(367,2293911),(368,9187505487084369928276),(373,6778691637),(375,8322211925),(384,391846156621488160),(387,140200686117036),(391,106115691282591),(397,8523220018653901873302),(400,16644751446),(402,5152281742740121750094793346826382),(404,292764214899245087),(408,959370085729984564),(411,1148553159608090783),(418,188022797295683),(446,12618036870511105556559),(447,1012738319093439253098075930628),(448,12027736550504854511622),(451,9408879933364500881543),(460,15053020595190753755202),(461,8707732500884695056524),(466,136354408833144),(469,140202430881951),(470,481941791756042293),(474,1121518367436087502),(476,15385147562957692182545),(485,311998672632262977016006180886),(487,139103590424753),(488,1121512867729408064),(491,1531282153127133190),(492,3468379732013882802198),(497,1148541614467506348),(502,1396185707164614687),(504,140202162356383),(530,1491011),(533,584376917884760118676025540660),(538,136904298946775),(542,1121518367436087494),(546,999917878962077846),(549,9408979000460064317536),(560,46733808115741),(561,1265563178176593975),(564,869299194304897169),(586,138553499181212),(588,15237402456538739040278),(591,162734633574436),(601,123315119551120690450546719),(605,144295676237479092629783422816950273032236),(624,1400679964164792375),(625,6912925751),(626,16980582487),(640,15436906723),(642,123158188253309),(643,153935319130141),(644,1387177408264028205),(645,140201625657503),(655,180333128245335),(667,9076811516241478590662),(677,136903559659584),(690,1117009263874318368),(691,56826413324834500674486412),(704,5369282592),(705,1148541614534811808),(707,140203236270257),(713,125358688600150),(719,1387154319325175837),(730,117659959279639),(733,16980549684),(735,16443547700),(736,16443416628),(738,136905774579814),(758,1026944424730042468),(765,8707709976289488240677),(769,1540287703248429078),(771,140204511649982),(777,140203706269886),(778,1261061227816607761),(794,1769950938648330244),(797,1751958533056086060),(798,1823994134176776196),(799,1842008532686258180),(802,1842030525603495980),(805,1769972931565568044),(806,3547445),(807,12886392885),(810,188023401275411),(811,886432171481282662989432143895),(813,14352044320389790793794),(817,3449113),(819,3514649),(820,3547417),(821,7674683292164526555269),(822,3416349),(824,136901479456832),(825,3383583),(830,262474118076966323544475885574),(834,3481897),(836,3547433),(837,1117015861414043768),(838,14942340130748496445506),(844,3252551),(845,32038895664264827462058000),(846,571987391796215839),(857,3547447),(859,15975173135897138036753),(860,76473634987712128990503090),(861,1139534413735321653),(862,1026926276680589412),(863,3468379732013882802207),(868,162734499438637),(873,14462706768234515324934),(878,3481929),(892,463926291654541350),(895,32038969437731422795522052),(898,16711688244),(899,8707894651364685422644),(904,32988905898016),(909,562979093835128849),(913,195728371441749),(916,463926292795269158),(924,56631627538517),(925,1116993320955412532),(926,1765480330611507246),(932,35737684967453),(936,572013781216133151),(940,1117012568181407864),(942,11437373174605322534943),(947,153933574225937),(953,1013428127954034847),(984,1139548157161881652),(1000,1148524020469325969),(1002,18790719505),(1003,125358687879268),(1004,106115556941876),(1007,864791192537112630),(1009,1121519458960465959),(1010,32038895664264827462000656),(1011,1135012667737251904),(1012,138555176222816),(1017,1026906482652127260),(1021,62871780351217939976003729),(1022,22817710085),(1023,1135044003818635329),(1040,1144039658134085701),(1060,5704810528),(1062,1878047778421571637),(1069,1612349146651205687),(1082,93695662009130803884376068),(1083,32039855025580842439712786),(1106,1035896090862026780),(1114,1540287703718486098),(1115,55529699713053),(1116,136354810757222),(1117,3416421),(1118,423386198426517526),(1119,53332152991775),(1122,3383639),(1123,3383607),(1124,7563957791725995540620),(1126,1008911878171107424),(1127,9076811514592278274198),(1128,140203706269907),(1130,423386199231823894),(1132,1540282755446104086),(1135,22817726549),(1140,1148557007630098484),(1143,9150310206077084893214),(1148,1148544913673478303),(1149,3416405),(1151,68010047279112320812572822),(1152,1117018609722777639),(1155,9335083942172886859828),(1156,136905774579767),(1157,7896071240446439505981),(1158,139104060145843),(1161,3416373),(1162,454910297111789590),(1167,140200551833772),(1168,1022615550695204518670360952854),(1170,3383655),(1172,8523409190731657134287),(1173,26390829465622),(1174,139103590383803),(1176,9335083923479846879284),(1179,12953534641),(1182,59485103001838241747720636435406356484),(1186,1603336999258325045),(1188,77078097771412606093090966),(1190,186923621195844),(1191,8449626711987856973876),(1193,2547734),(1197,1148538315932745878),(1198,186923755413586),(1201,67102393593621030745907350),(1203,30239925518358),(1205,1026920776303419446),(1207,486444291670458436),(1211,609133602681357536392912289938),(1213,27985092676),(1214,1396172513494884383),(1216,20871118870),(1217,55531176370231),(1218,1396185707164516383),(1220,1135012667737473121),(1222,56829324605287432133439569433671221335),(1223,1013427027032145948),(1228,1396151622304055327),(1230,139104865665144),(1231,4612122915423690072093),(1232,1139528367697477686),(1235,162734499340326),(1237,1265544482787663898),(1242,9076811516241478590614),(1243,1116998818513469492),(1245,571992890495254559),(1252,2150128559605231334346751075393563),(1253,77077544414117043620905126),(1256,9150553435095270719608),(1258,18791014417),(1259,1117010369560707136),(1262,77078356052838589326934068),(1264,1387164214594281522),(1266,126457864577158),(1268,1013431976446255264),(1269,8302007728900270194847),(1270,1013428677844263072),(1276,139105000005820),(1278,9408911461310067622054),(1279,140204511650014),(1285,1148539965200146604),(1288,1130533264211607716),(1289,9297978754048064987190),(1291,9298194926832661831741),(1296,1148541614467752086),(1297,1148536115432775837),(1298,3800484181233801551889),(1300,869299739899117598),(1303,140204712501300),(1306,77078097798419906783584308),(1307,1612345298024710199),(1308,1612345298226036791),(1312,1026920776303296544),(1314,1008928926440472734),(1316,9408852893623519674527),(1320,1026937275487272992),(1321,9150553421901131186296),(1324,116556286443604),(1326,9408708775685859303581),(1327,9408636702147627589684),(1330,13209264929289064030255),(1331,9187491980683735875782),(1336,1121514519011033236),(1339,1130507972356915350),(1341,4058747622507218919474),(1354,1860043275114045471),(1358,735403486688466248008510922790),(1359,140203236507838),(1368,162734499299333),(1370,1116958684795822145),(1371,136347764326487),(1372,18857984038),(1377,7932955736241568268447),(1383,139644487000129),(1384,1396146124410372127),(1386,1135033558458220609),(1387,1013427027972718656),(1390,1144040757645729847),(1397,1117015861414002753),(1401,7674633752569565028492),(1402,1139547059529613432),(1405,1117015861279785025),(1408,16040648838),(1409,14966907031),(1411,1603411766384828484),(1416,1144031411796967452),(1417,1612349146651205719),(1418,22817841237),(1421,1117016416941883512),(1424,153935319130129),(1426,270245118056071190),(1427,53332018757661),(1429,4612068869479248314397),(1435,9408852906269245431953),(1439,140202833731774),(1441,8301967182756440096913),(1443,1148548761964232863),(1444,140201625632927),(1446,77078171454791262671929360),(1447,18791194679),(1451,391858252255854614),(1452,9076770979996205965462),(1453,46734747762756),(1458,1612420065151172678),(1459,9408852906269715611783),(1465,1121518367436087431),(1468,180326819881028),(1471,1117016417210384541),(1475,2576128490155799620174094440783916),(1477,139103657705574),(1479,1860038328989499447),(1483,56631359103007),(1485,51510140682738183577860895747749429270),(1487,8120885333),(1488,1400679964164767782),(1489,16644489269),(1492,12102523333613953007620),(1503,153937466892319),(1506,1148557009912447198),(1511,124833028351988749761298454),(1516,9076870067985173766183),(1518,14905446623357811671084),(1524,262474420603564631530274086916),(1529,153933708443665),(1532,1148555359033942175),(1537,7121262956101197553687),(1538,9408695262138332397718),(1540,9408663734191759081622),(1552,1148544913472233631),(1559,140202632208556),(1569,153937466613789),(1570,7121262956101197283358),(1572,105015642783903),(1585,1117016416471720056),(1590,139102516789276),(1594,1031444175731146949),(1599,1116998269227999352),(1600,9408956494009484279928),(1601,1116971880478679073),(1606,1387164214594297909),(1608,1144050653183541313),(1609,1116971880478416927),(1625,16710942820),(1629,1148557009710866622),(1631,1139547607807819828),(1637,32039855016569794759639046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755667 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xaec0a9807b0e21 0x443c8011115e 0x87c2d5821c807f 0xb0c2b681b50636) (w 0x5842e9830b067e 0x3d409880768143 0x584185823b126e 0x174c01f87ab0142)) (q (w 0x2f440c80ab0076 0x20c400088790072 0x604492893c8077 0x1c4432f858d030a) (w 0xaec0a787d50e36 0x53c4d587d4807f 0x2d0c098878b01ca 0x11fc3d582bb1636))) (q (q (w 0x221c47781f7115e 0xc2c05581130076 0x21e401c80bd1032 0x2de201dc8310002) (w 0x22d41be849d1996 0x1bdc37e88c50dba 0x2c405d88a311be 0x1de0008879080e)) (q (w 0x1cac32681a70a35 0x2cac08f87010b1a 0xbbc20382bb11be 0x28463187aa8143) (w 0x1dc44388ef11fe 0x228c428889d06ee 0xc2c05d80ab0226 0x21e401c80bd1032)))) (q (q (q (w 0xec22c88691062 0xbac03240398002 0xe601d88690072 0x61c0a982bb0e21) (w 0x52c05b80dc8077 0x443c80390f96 0x22740dc870b0cd2 0x21e401c87cb094e)) (q (w 0x231c00d40778002 0x27f407d88928037 0x22c42938569061a 0x244c00d881905aa) (w 0x22fc330865f06de 0x1dc00888af01c2 0x52c05b88311146 0x443c80390f96))) (q (q (w 0x5e423f886880ef 0x22bc44e800b0f56 0xe43e580b703ee 0x221c418800110f2) (w 0x1ec0c9400b80ee 0xe43e580b70576 0x7dc457800110f2 0x2c4188077110e)) (q (w 0xde4284867c80f7 0x10ec46c89a703fa 0x244c4628685039a 0x61c330865f0cca) (w 0x149c44980df0143 0x2dc45188b1096e 0x443c80390f96 0x1dc44381f7115e))))) (q (q (q (q (w 0x14445d182691062 0x2c0c4e540b18016 0x17ac16981b51812 0xcfc04885a30b4e) (w 0x15a4186860f153e 0x2e8c00585d30162 0x20c403d87ab02de 0x19203dc077110e)) (q (w 0x2fcc25b80658142 0x8ec2c3878b1162 0x9a4005851100f6 0x1f2c05b88a31746) (w 0x22bc00088790072 0x20c403b888703ee 0x4fc15d83d88017 0x18a40014039816e))) (q (q (w 0xe000800b110e 0x443c83011031 0x1de00580050562 0x1ee005861d0009) (w 0x173c18f8483006d 0x2314301825c8123 0x37c330865f1226 0x100c5bf8b368143)) (q (w 0x2e628f8a108163 0x2fe436e8551113a 0x20643328c2f11f2 0xc04071889302fe) (w 0x1eac06b88b70e92 0x14158800110f2 0x1ec458849b0016 0x320c03b40bb8006)))) (q (q (q (w 0x2ec03bc0910162 0x2c000807b1162 0x22e444940b18006 0x1f2c3888033030e) (w 0x2c15880b1019a 0x23e46484033800a 0x23142cf88b5113a 0x2064330865f1226)) (q (w 0xe418080e30f96 0x443c87ab01ae 0x2c00282b10006 0x1dc45840398066) (w 0xc005800100f6 0x19444e40038072 0x2efc0ce88bd06ee 0xc3e580cd016e))) (q (q (w 0x400588791146 0x22c2001c033000a 0x1624d84a51842 0x2e49b833312c5) (w 0xce418861d156d 0xe629580bd1025 0x1c42032c99f113d 0x2a443d4077830a)) (q (w 0x138c14289a080f7 0xbbc435852b1716 0xa1440940b180f6 0x152a05dc52b1056) (w 0x18a406ec0030002 0x396000800300f6 0x61c23f87490f3d 0x21bc06e852d10e2)))))) (q (q (q (q (q (w 0x4001885d01ca 0x1074296859281bb 0x376000800301ba 0x3960018001058d) (w 0x562073c2950221 0x3ae2438bc50ade 0x63a07ac0e50ffd 0xc2958001058e)) (q (w 0x204a07cc61b01ba 0x14ac440882b0d76 0x11f44d040fb8006 0x407d84e3101e) (w 0x11fc3d240fb81ba 0x9dc04688630203 0x220440980390482 0x3e4046c0fb031e))) (q (q (w 0x41e001852b01ba 0xfa422a8c4509ed 0x704405849b096e 0x203c1bb8179117a) (w 0x27a4003410d89c6 0x115423d846f0046 0x8c14b880a8047 0x40868c030b6a)) (q (w 0xc06e84e3101e 0x1ed409f80fe821b 0x202a07fc13d0046 0x203c08680ff03a2) (w 0x41c2718805102a 0x3e607c800301ba 0x3e4083c3270c9d 0x32ec1098a4481f3)))) (q (q (q (w 0x14ac0e9848701d6 0x2e6c6468cb2821b 0x244c46380c90036 0xe444c86610cbe) (w 0x204c12080f901ba 0x232200dc0030a56 0xb0c003806d00b2 0x29742858313066e)) (q (w 0x4f40a5823b0f8a 0x6c30a80e10f0a 0x4340c780650f4a 0x204c01c811910c6) (w 0x441588a10b8a 0x37407c80030a56 0x121c058401b89be 0x1e5201cc52b031e))) (q (q (w 0xe4408803b03f6 0x28a42e18337000e 0x20745cb87b50a16 0xc06e80f909c6) (w 0xe6001852d0002 0xe401dc52d0129 0xc00d84e3100a 0x374046801b81ba)) (q (w 0x16d201cc0030a56 0x20441e58c030046 0x203c212852d01fe 0xe427188050076) (w 0x400d80fb031e 0x3e406e80030a56 0xe6314818e8037 0x2ea00dc1070035))))) (q (q (q (q (w 0xee001801b04d2 0xd456a40598c46 0x14ac01d80590a5a 0xa1400140358006) (w 0x3943f380598036 0x20b440f80e880cb 0x23609f898e80db 0x1b409e80230f6e)) (q (w 0x164413852d1052 0xd601a800300ca 0x19643f80230f85 0x1b631180f50005) (w 0x25144214035806a 0x2de436c852d1176 0xc06e83430692 0xf4433881d0812b))) (q (q (w 0x37400d80030076 0xdfa01ac06d006a 0x1b2c368865b081a 0x231436e86551752) (w 0x197c33283ef07d6 0x3a403b80e30b02 0x1e5a036c37702a6 0x20d43db883301ce)) (q (w 0xa1441440b1850a 0xc07480c98a5a 0x54c05840e58036 0xc00d803501ca) (w 0x2c606e803b172e 0xc7c072cb4903f5 0x16441a87b70f2e 0x39e5cb80350036)))) (q (q (q (w 0x6c1e8806d01ba 0x3d606e803b0006 0xaec06e80e70075 0x6c1e880b101ea) (w 0x6c00186710006 0x6c142881e8077 0x2d2456b40b18006 0xd441a801b063e)) (q (w 0x3d609f879681cf 0x1edc05b808d0795 0x209c23e87e901ce 0xec05d80c900b2) (w 0x9a406e83d10162 0xee01a80030036 0x6c00182850105 0x18201dc03b083a))) (q (q (w 0x2d241d58007090e 0x228401d801b063e 0x166001852b006a 0x243d2848b00c1) (w 0x1643e280b7094e 0xc295803b01ba 0x26001852b10c6 0xea02cc2af00d9)) (q (w 0x223a030c0dd159e 0x2401d80590a5a 0x31b202cc00301ba 0x1b63c887ad052a) (w 0x122c3e6809b01c9 0xc00d826900da 0x243148b9700b2 0x16603080dd0076))))))) (q (q (q (q (q (q (w 0x164030c52d05c1 0x16600d80030002 0x19343648be913c1 0xeb4074406d8d12) (w 0xddc01d815d00b2 0x85a02cc0dd0012 0x145c28d80ab0936 0x231449280e1068a)) (q (w 0xc7c37086d70cd2 0xd2442c87b916f2 0xddc5cb80590686 0x6c06e815d0012) (w 0x402004c03b006a 0x2204296888d116e 0xec001852b10c6 0x14b444b40598012))) (q (q (w 0x23629687c28107 0x126c01e88bd016e 0x122c24380eb0896 0x1e8c01f87828137) (w 0x1f0c032809102ce 0x1fa4296888f10fe 0xddc01a80830136 0x37400d803b00b2)) (q (w 0x28201fc0030012 0x1fa4158803f016e 0x1641bb803b0136 0xd4004808301ba) (w 0x403080030036 0x183a01fc0030036 0x1b453b873316ca 0x13ec1e580770156)))) (q (q (q (w 0x1ca40d08377075a 0x7ec3d040618562 0x1fa4030813d0046 0xeac5a48007090e) (w 0xb8458885c9063e 0x22dc00d80010a06 0xec0048059007e 0x18600180dd006a)) (q (w 0x1963e0847f0f21 0xf2c24d80eb0fd1 0x19405b8149117a 0x22dc1708b1100c2) (w 0xc000803f0a06 0x2401d80350036 0x25406e805906ee 0x21dc5ab400180b2))) (q (q (w 0x19842588245109a 0x5245df86bf164a 0x1e9404887c5016e 0x14ac44c88a11102) (w 0x101c01a801b0006 0xbbc05986290562 0x2601d800101ba 0xd4001852d00b9)) (q (w 0x2443f94035883a 0x6c001852d00f2 0x3741778629083a 0x2dc01a808d0076) (w 0xbac059800902f2 0xec06e80030002 0x11ec2c181ba8003 0x261898b468007))))) (q (q (q (q (w 0x21ea000c0130001 0xff4006401b82f6 0xd60088888801b 0x56201dc4c70091) (w 0x3124561403f890e 0x4c29688ae8093 0x176081819a80b3 0x221a030c0a501f9)) (q (w 0x17402c406588fa 0x16400980650002 0x294c3e540658a5a 0x6ac1d2869d089a) (w 0xa042b988190b0a 0x1c1c215819503aa 0x166c2d1828d02a6 0x243444e803f0f56))) (q (q (w 0x22c4245892d018e 0x15340818527079e 0x7dc44381e50822 0x19402c80130002) (w 0x16600080650e0a 0x19600988af133a 0x1ec2958283031d 0x1b6000805900ca)) (q (w 0x1de00082c91259 0x1b40328059058d 0x55a032c61d00b3 0x9ca036c23f02fe) (w 0x2f7203cc49917b2 0x1ee139826f0346 0x162030c00100c1 0x23644380838c52)))) (q (q (q (w 0x113c4da88cf00fd 0x4c23f808c80ff 0x1eac23f868a811b 0x9c4036849e8123) (w 0x197c33288c70d0a 0x52c07080010356 0x22c451187cb016a 0x11fc44380a30122)) (q (w 0x22e400087ab0fb2 0x1eac02c808d1062 0x168c4a7406d8026 0xfc419b800718ea) (w 0x1734189850b040a 0xdcc39e408d8002 0x76451b85190c96 0x1a14138849f0b1a))) (q (q (w 0xbe417a88c7124a 0x314495865f0cca 0x2343e580b50a0e 0x18a4418861b1162) (w 0x1b40a988a300b2 0x21e445c80130356 0x4f434e406d8026 0x6ac0e380710f96)) (q (w 0xa3a046c61d1062 0x127c0bf83310672 0xba413986af0d0a 0x6ac1348003167e) (w 0x2ac52980d50002 0x22c45108b67028a 0x9a402c8511011a 0x221c22780610822)))))) (q (q (q (q (q (w 0xe009887900da 0xc44e89291635 0x10440368887089e 0x22e2001c01310f2) (w 0x4c001806d89c6 0x12dc23185068007 0x12ec03d408d85fa 0x1ee13484250d1a)) (q (w 0x18406580d30085 0x2bec2ea844f00fe 0x4c001881910f2 0x4c40c873b00b2) (w 0x2e202cc0010006 0x197c33289210dba 0x1861bb80b7177e 0xc7c5088365006d))) (q (q (w 0x154403087cb17f2 0x173c0858c2f032a 0x1641bb80651162 0x206400f8527113a) (w 0x4c04188870006 0x414040598002 0x206402c873a80c3 0x14b400080130006)) (q (w 0x438288268007 0x1964638bce80b3 0x21e203fc0010505 0x18a417788af00ba) (w 0x4c0018869064e 0x1f443e5405d8002 0x20e0ad814b0f16 0xc57a845d0109)))) (q (q (q (w 0x126c54f801c810b 0x11a43c583f309d2 0x31433482e90e32 0x288c3e580b501c2) (w 0x20e00087d90106 0x1174041806d10f1 0x22bc30d88b11202 0x137c02e8831010a)) (q (w 0x17600988190006 0xbbc457810310f1 0x66c000800310d2 0x2272036c3270c52) (w 0x241c293817f0266 0x1f2a041c0010006 0x259c56880ab1292 0x1734210858f080a))) (q (q (w 0x197c43c88fb118e 0x38c48082770cc2 0x20c457861b1162 0x54c036883108ba) (w 0x21a426f805d0f56 0x14b400988190006 0x1b6000870480bb 0xb32041c01310d1)) (q (w 0x413340858002 0x256000809c8123 0x16ea04dc0010149 0x42e0409d8002) (w 0x28e00085be8143 0x652052c0010495 0x416e40b18002 0x2e600082da8167))))) (q (q (q (q (w 0x26da05dc0010581 0x404b40c78002 0x3260008a2e812f 0x1ec2065c00111d1) (w 0x402340d38002 0x3560008a34808f 0x297a015c0010055 0x465f40dd8002)) (q (w 0x39e00080f281cb 0x2772074c0010321 0x449840eb8002 0x266000809881e7) (w 0x27a07cc0010fb1 0x40f9409f8002 0x7e000801e81f7 0x1ca07ec00102c9))) (q (q (w 0x408140738002 0x1d600080748203 0x24a045c0010115 0x4c44340018002) (w 0x40e00988b08127 0x1a63e080690651 0x174009852d110d 0x27e04f8042820f)) (q (w 0x436193852d051d 0x3ba088c4e310b9 0x261207dc40301f6 0x44e0d580b512a6) (w 0x15441cd810f0115 0x2c19f830f0162 0x9cc13680ab047e 0x1d62045c4c701f2)))) (q (q (q (w 0x16742d4847302aa 0x8402d850f0086 0xcfc18785510736 0x127c0e1817f0442) (w 0x14b40d580030146 0x131c241809701f2 0xcfc16f800a80b7 0x231c333808b05d2)) (q (w 0x3e402d867f0d0e 0x1f9202dc4c70356 0x127c0e1814f14ca 0x19a4344892501c6) (w 0x91c21087010dee 0x6ac451826d0b1e 0x5f433c80e88117 0x199c21381ed06b6))) (q (q (w 0x1abc35888fb0d0a 0x36c074410f8d5a 0x18ec34d8677029e 0x6ac24f81c303b2) (w 0x162c0f183d681b7 0x2494333842103da 0x1a0433f868711f6 0x22c17b82fb01b6)) (q (w 0x23bc02d87ab021e 0x140c0d581130f96 0x20c4451805d084a 0xc0098869021a) (w 0x22e202dc1070a5a 0x16e009805b0a5a 0xba42af8ba112f9 0x284427c86110c1a)))))))) (q (q (q (q (q (q (q (w 0x292401087cb0a1e 0x1544042839b113a 0x282c0588527046e 0x22c42e68901098a) (w 0x14b4009883100b6 0x43408380030146 0x16e27188248043 0x1b402ec4e310f1)) (q (w 0x434010801300b6 0x20ac29589d680b7 0x21403688b8810b 0x84009800300b6) (w 0x4c40c4021821a 0x2012010c0210a5a 0x1fa4457405b80da 0x2be05780de810b))) (q (q (w 0x21a2032c65700c9 0x2272058c82300da 0x19206dc82b00da 0x1fc4344065924a) (w 0x8400180e98026 0x43655c89d4820f 0x22c2087c01315d5 0x40600988af0202)) (q (w 0x312401d410f821e 0x16941fb802c8077 0x842ea89f9001e 0xd544e4402d8a9a) (w 0x3c2138105078e 0x3b411182270656 0x1eac4288269085e 0x38c33088fb0cda)))) (q (q (q (w 0x8400f8107090a 0x960128a10801f 0x5fc24089f90122 0x3c19781c50542) (w 0x29400180a305e6 0x1b1433286850a9a 0x8400f80e30cce 0x2e40b3803a801f)) (q (w 0x884115802d0f16 0xb601080d10a4e 0x3cc06984810049 0x6840bf80490392) (w 0x1f2c01681c3038a 0x38c3328685001e 0x4c457854d00ee 0x8400f80a50006))) (q (q (w 0x1874007c101021e 0x4c57d800e804b 0x16142af8054805b 0x884115878b0806) (w 0x9a421780ed003e 0xb408383e30aa2 0x4c44e80251162 0x22201dc0210a4e)) (q (w 0xcbc15284210ffa 0x23ec34286c50386 0x38c33086650cce 0x10bc076801f0076) (w 0x2274428800f04d2 0xb41f181d70a4e 0x4c01288b10042 0x2744602400f820e))))) (q (q (q (q (w 0x18440e1818b0342 0x1994174868501ee 0xf8c01d80e3001e 0x7c052802d098a) (w 0x9445880210baa 0x1fc010400f8026 0x2e7c458400f801e 0xe0018082804b)) (q (w 0x8403f800f0641 0x7c14b8002801f 0x8403f800f0042 0x4c03088308007) (w 0x8403f80030042 0x25404d80428007 0x8604c809e801f 0xb61b0894d04a5))) (q (q (w 0xee15e82ab0c89 0xc009802b110d 0x15624a83b48093 0x9ca03bc0030055) (w 0x110c055836f0332 0x19aa044c1ab088e 0x8402180530ace 0x122c3ff404382be)) (q (w 0x2332029c04900ee 0x1ac424409580ee 0x33c192810880d7 0x57c1fd806f0086) (w 0x1a404b81df00d6 0x11e4246800706b2 0x6ac04a88890166 0x22042ff807f101e)))) (q (q (q (w 0x14c42f80490a56 0xc03b882710fe 0x11445ac803e8087 0x21fa029c5c70822) (w 0x217a035c00300ce 0x314055806b00a6 0xbc40d5861d1112 0x23c024852b1102)) (q (w 0x10e03b88270086 0x1dc021807f101d 0x10e024806d0092 0xc021802b10dd) (w 0x10a029c2d50087 0x186c029898909ca 0x1ac036805280d7 0x1ae00187d680a7))) (q (q (w 0x141402980350085 0x1b40298092806b 0x8ac0864035806a 0x27ac0b380438f06) (w 0x6ac2f689bb0f86 0x4c449847108a6 0xd400b882910e2 0x4c44940538006)) (q (w 0x14c446852b00df 0x1fc44940538006 0x225402988110026 0x10bc03540538006) (w 0x1b435e405380a6 0xc02980131126 0x1ae54e826280a7 0xc208804712ed)))))) (q (q (q (q (q (w 0x29644c0897c811f 0x24e05a814905e2 0x1eac29587511149 0xaca04ac03509be) (w 0xb43918875044e 0x23ec45d88c70d8a 0x9d4330865f0cce 0x2d423e8093012a)) (q (w 0x21417884850292 0xb6001803509be 0xf423e80670f79 0x70a049c4df010a) (w 0x59c3be822b00d6 0x296422980f10356 0x19a035c4c710d2 0x4f4033409581ae))) (q (q (w 0x11f4035809501e2 0x12140168093098e 0x4c042805305e2 0x20c2016c03509be) (w 0x5c016809381ca 0xd426f8013010a 0x14c04a8868802f 0xb403f8a50805b)) (q (w 0x214242803d08fa 0x256001803509be 0x3c4405813d1481 0x121423e802d00fe) (w 0x137c0428095098e 0x7da016c003006a 0x5c016809300da 0xd426f8013010a)))) (q (q (q (w 0x5c0548878802f 0x4c01a84df010a 0x1bfa016c61d002f 0xec0a040938d92) (w 0x261425c84b30346 0x19b41dc88c700c6 0x364330865f0cc6 0xbf405a8269084a)) (q (w 0x1c43d5878b027a 0xd4451847f015a 0x257201dc7cb00a6 0x23ec46383ed0b1e) (w 0x384031c6610cbe 0x18c06f4095816a 0x1f2c01d8869016a 0x14c00b802d1062))) (q (q (w 0x6ac369403b8026 0x109455881c30c6a 0x1fec3c5406384d2 0xcfc187806300fa) (w 0x7b41c980ab0016 0x1a2436e80df015e 0x13438086fd0cd2 0xf1c07c8359084e)) (q (w 0x19c0b48c6307ee 0x2e26381c710d2 0x1bcc24b83af07e9 0xe042268699082e) (w 0x2ac1b783c90ba2 0x37c0f6839301b6 0x19a436e82e90116 0x1c0437e80fb0d66))))) (q (q (q (q (w 0x53c58a804d0f16 0xd64033800b0f56 0xec26381c710d2 0xd426f802d1062) (w 0x5c2f7801300a6 0xee30e80b08017 0x254026c61d0f6d 0x1b400980530076)) (q (w 0x4f44f6802e8077 0x114c00b847f0076 0xbe01a800b086a 0x187432f8a9501b5) (w 0x13405a82fd01b2 0x14ac03680170026 0x3d43db403b8016 0x1b4017803b007a))) (q (q (w 0x2c1c2c2402f8016 0x98c39582211176 0xd4c30e80db1472 0xf7407389e514e2) (w 0x14dc5b983b506de 0xee01a85c70a56 0xec30e80670161 0xbc26380f1027a)) (q (w 0x4c02980350016 0x18463f400b802e 0x4c0058819002e 0x1b403f87de805f) (w 0x2e0058017005e 0x4c43c802d0a95 0xc9c147400b8016 0x11fc04687aa802f)))) (q (q (q (w 0x1f2c40c800b006a 0x1bdc4ae402d8026 0xb44348407171e 0x14c3e584b705fa) (w 0xb600988190016 0x20645c7865f169d 0x632017c0130016 0x1ec31f858d0a8e)) (q (w 0x231c1cc80bf04de 0x68c0d488bb0772 0x1d9c06286610cbe 0x78201dc0bd029e) (w 0x8ec58d81bd0ad6 0x12bc01d878b0806 0x14c26f802f096a 0x7dc45788511146))) (q (q (w 0x17444e847f0f56 0x5c418802d02d2 0x2c2178819006a 0x2e1a017c0030026) (w 0x10341b883b90096 0x235445e86610b16 0x2c05e814f0ece 0x784579403b80a6)) (q (w 0x8ec07780bb0ada 0xf600181690806 0xf43c586050075 0x1eac44e802f05d2) (w 0x228c217847f00ba 0x22bc005881910a2 0x5c418802d03ee 0x14a00bc0350026))))))) (q (q (q (q (q (q (w 0x5c43488191306 0xca00bc00b0026 0x2c009801700c2 0xb601a811d002f) (w 0x9c00180191341 0x10bc01a802d0c3a 0x20aa016c0170016 0xbe29584e300da)) (q (w 0x5c005803380b6 0x2e00b807f005a 0x1ae200bc00300dd 0x3f4305800701d6) (w 0x27403a8073044a 0x13c01f402d8b9a 0x32c01640358192 0xee0058102805b))) (q (q (w 0xf6009807f1161 0x4600180110055 0x40a01fcacf0055 0x20740158add0a56) (w 0x12e00580031116 0x20d201fc003007d 0x222c025803f00c2 0x136402a403f8016)) (q (w 0xc55a802a8097 0xe62958038809b 0x13e001802b009a 0x203c44387e300d1) (w 0xa3a02ac04f00a7 0x122c193802b0072 0x114401840398006 0x14ac44084e310de)))) (q (q (q (w 0x4c01c880f110e 0x440294031807e 0x21ba008c01300aa 0x14ac025888109c6) (w 0xd4027880f110e 0xfc00980310022 0xc603f88868023 0x4c018807f0099)) (q (w 0xba44fe40118022 0x197c0608b8f0342 0x22fc2b480e106de 0x1f2c44e814b094e) (w 0x10bc2da881900ba 0x1ed45cb88128063 0xbe018852b005e 0x54c45e8bd9037d))) (q (q (w 0x1430387ab0b46 0xc4c05385cb0ad2 0x17441880bd113a 0x1603b842f1032) (w 0xd640284e31055 0x1dc01780330009 0x16444340058026 0x4401f8013000a)) (q (w 0x18403f8830800b 0x44002802f8026 0xc271802a800b 0xce0098a590023) (w 0xb8401cc42f0055 0x20c42f80331016 0x1e2002c003000a 0x27fc30985a305d2))))) (q (q (q (q (w 0x25da019c5690b96 0xfe208845509de 0x10f43c7836f1449 0x1c401f84c702ce) (w 0x228456e804710fa 0x22c4295890908aa 0x2c44b881d0026 0x14436803d0006)) (q (w 0x49407b403d8016 0x1734038808f08f6 0xfe510844f098a 0x6ac023c1490651) (w 0x1360a6832e8097 0x1a1449286c310b6 0x1dfc11581c30cfe 0x8c485813d02ce))) (q (q (w 0x6ac02587bf08fe 0x203402888710036 0xc01f832710f2 0xce46380328037) (w 0x3840ce865f0936 0x2f444e80cd0f96 0x30c049404b89c6 0x231c342875d0b1a)) (q (w 0x198432f86651176 0x22340a48329177e 0x694025852b0f8a 0x1e2025c00309c6) (w 0x168c32f82e9118e 0x15a44ff80e1168e 0x2f444e80d70b96 0x11ec01b404f899a)))) (q (q (q (w 0x8ac362832f05d2 0x59c07087850cce 0x170c0118a17027a 0x12c23f804f0a56) (w 0xc05e84e30032 0x1b140268b128033 0x275432f8667124a 0x284c0b387750456)) (q (w 0xf2c2da847f0046 0x11f401380ff1026 0x6440888190a56 0x1094009803f0036) (w 0x138200cc0030016 0x1ef446889990abe 0x74174806b0112 0x13ec0d58453098a))) (q (q (w 0x202c088852b0b86 0x20c0098a5910c2 0xc002803d0032 0x6e11080868033) (w 0x2c6c11c8183035d 0xf8c3b9807102e6 0x14ba011c07f08fe 0xa2a01bc00300fe)) (q (w 0x6840da892b0036 0x126c2d185a5131a 0x2cfc3098607000e 0x6e12d8569014a) (w 0x7d41c3800f0121 0x21c2c2800703e2 0x1eac15a832f0442 0x2944ff85a308fe)))))) (q (q (q (q (q (w 0x21403f80a1003e 0x342b484df08fa 0x104007404b84b6 0x11404881a104f2) (w 0x8cc0f381e91256 0x21c1b7805f0442 0x126c640810b0246 0xba418b891f0096)) (q (w 0x19cc46286c50036 0x2dc5df865f0cce 0xdc2b488f90f96 0x1fc009802310f2) (w 0x1401e83270142 0x3a400c801f014a 0x1b4458400f8032 0x2c00788350026))) (q (q (w 0x206402e889c8033 0x197a00dc03500da 0x155c6218c810066 0x1f2c2c287ab060e) (w 0x3405e847f036e 0x206441880090242 0x14ac2e5856904b6 0xfc10680130036)) (q (w 0x2400980b08013 0xbc00780050032 0x444504005801e 0x26005888b103a) (w 0x1592006c41d0009 0x20c4449828f003e 0x3e00680030026 0x2452008c0030071)))) (q (q (q (w 0x111409e84050156 0x1422980f114ce 0x131c02387ce8033 0x6ac37c836f0032) (w 0x222c410807f103a 0x14ac45088970022 0x20d400180050016 0x8b2008c00b001e)) (q (w 0x6f400385570bf6 0x1e0af80dd00ae 0x44ad80cf0041 0x57c06e8081000e) (w 0x1a02000c3f101aa 0x1e0411581c312f6 0x118403487a10002 0x220440783590356))) (q (q (w 0x171c295802b10fe 0x60018005085e 0x220440781ab00d1 0x426c80030056) (w 0x3c03f842f0a56 0xba404440018022 0x209a003c61311a2 0x600180010072)) (q (w 0xca43e18b370085 0x4f44088cb30356 0x50c0e1401b8006 0x111458080290c7a) (w 0x1c8c12982730156 0x19fc38e82490d66 0x216c0328a7b0e66 0x13ec0d580070abe))))) (q (q (q (q (w 0xc002801d05d2 0x1f143348b20803f 0x5b40b186e10f0a 0x11841b787a50726) (w 0x14ac00f83590032 0x13d400d84250b8e 0x114c03f84c501e2 0x1adc3ba401f800a)) (q (w 0x25bc0b686e10be2 0x11841b787950726 0x204c4b584fb0032 0x13d4174801b003e) (w 0x3c400e8027027a 0x114c2958501005a 0x44000807f098a 0x660018005001e))) (q (q (w 0x157c03286f71629 0x171c41484fb000e 0x1fc40281ab098a 0x14ac00c882b0022) (w 0x14007800108a6 0x5443840018006 0x600180050002 0x3c29584e31119)) (q (w 0x44c180030002 0x1fc4084007800a 0x1ce40018007001e 0x204a000c0050002) (w 0x14ac003800100fe 0x1e0368001801e 0x24015852b0049 0x1400582691116)))) (q (q (q (w 0x2d3401840038006 0x1eac5ad80f907e6 0x1241ac8b27080e 0x4c1348017110e) (w 0x1b400280010006 0x4dc64940038002 0x8dc05a812d0432 0x4c5118a0b0f96)) (q (w 0xc01d84c5002e 0x3ea004c001000a 0x4fc3c587cb0626 0x243d58565029e) (w 0x5c01d80130006 0xc82001c00d0002 0x1400b80031306 0x4c0634003800e))) (w 0x380030002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h10 h12 h20 h28 h36 h44 h58 h59 h64 h81 h92 h110 h116 h120
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u76 := (R u12 Z565 12)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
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
  have good : Claims4 f s2755667 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4048,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1132 21),(R u120 Z2053 120),(R u64 Z3219 64)⟩,⟨⟨Z400,Z4134,Z400,Z400⟩,(R u92 Z1421 92),(R u110 Z2369 110),Z3509⟩,⟨Z671,Z1577,(R Z2537 u81 81),Z3715⟩,⟨(R u20 Z894 20),Z1791,(R u120 (R u116 Z2898 116) 120),Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4066,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R (R (R (R Z2140 u10 10) u44 44) u46 46) u58 58),(R u64 Z3271 64)⟩,⟨⟨Z503,Z4153,Z503,Z503⟩,Z1500,Z2386,Z3563⟩,⟨Z747,Z1599,(R u116 Z2626 116),Z3778⟩,⟨Z936,(R u101 Z1892 101),(R u121 Z2938 121),Z3952⟩⟩,⟨⟨⟨Z139,Z4086,Z139,Z139⟩,(R u57 Z1239 57),Z2214,Z3328⟩,⟨Z531,Z1527,Z2412,Z3616⟩,⟨Z779,Z1659,(R u101 (R u85 Z2746 85) 101),Z3824⟩,⟨(R (R (R u20 (R Z1013 u4 4) 20) u28 28) u52 52),(R u110 (R u101 Z1939 101) 110),(R u121 Z2982 121),Z3972⟩⟩,⟨⟨⟨Z305,Z4116,Z305,Z305⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u37 Z2287 37),Z3433⟩,⟨(R (R (R u12 (R Z590 u4 4) 12) u28 28) u44 44),Z1547,(R u64 Z2443 64),Z3660⟩,⟨Z806,Z1732,Z2823,Z3880⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R u57 Z3106 57),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4052,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1142 21),(R u57 Z2070 57),(R Z3237 u59 59)⟩,⟨⟨Z405,Z4139,Z405,Z405⟩,(R u92 (R (R Z1441 u76 76) u84 84) 92),(R u110 Z2373 110),Z3515⟩,⟨(R u110 Z706 110),Z1584,(R (R Z2563 u52 52) u58 58),Z3722⟩,⟨(R u20 Z899 20),Z1811,(R u57 Z2925 57),Z3913⟩⟩,⟨⟨⟨Z88,Z4071,Z88,Z88⟩,(R u20 Z1194 20),(R u110 Z2156 110),(R u64 Z3280 64)⟩,⟨⟨(R Z507 u76 76),Z4159,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1507,Z2390,Z3570⟩,⟨Z761,(R u64 Z1615 64),(R u116 Z2675 116),Z3784⟩,⟨(R u20 Z944 20),(R u101 Z1898 101),(R u121 Z2942 121),Z3956⟩⟩,⟨⟨⟨Z258,Z4090,Z258,Z258⟩,(R u57 Z1251 57),Z2220,Z3337⟩,⟨Z551,Z1533,Z2416,Z3620⟩,⟨(R u12 Z783 12),(R u37 (R u1 Z1678 1) 37),(R Z2776 u56 56),Z3854⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z3029 121),Z3976⟩⟩,⟨⟨⟨Z331,Z4121,Z331,Z331⟩,Z1341,(R u110 (R u101 Z2310 101) 110),Z3439⟩,⟨Z621,Z1553,(R (R Z2457 u44 44) u46 46),Z3668⟩,⟨Z813,Z1758,(R u120 Z2837 120),Z3888⟩,⟨(R u85 Z1104 85),Z2011,(R u121 Z3143 121),Z4034⟩⟩⟩,⟨⟨⟨⟨Z35,Z4057,Z35,Z35⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R Z3260 u128 128)⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 (R (R Z1446 u76 76) u84 84) 92),(R u110 Z2377 110),Z3522⟩,⟨Z718,Z1588,Z2594,Z3758⟩,⟨Z908,(R u36 Z1819 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3940⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4076,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1217 120),Z2181,Z3317⟩,⟨⟨(R u12 Z516 12),Z4166,(R u12 Z516 12),(R u12 Z516 12)⟩,Z1513,Z2395,Z3578⟩,⟨Z771,(R u92 Z1633 92),Z2700,Z3791⟩,⟨Z956,(R u37 Z1906 37),(R u121 Z2973 121),Z3961⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4097,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u121 Z1274 121),Z2252,Z3372⟩,⟨Z557,Z1539,Z2421,Z3641⟩,⟨(R u12 Z789 12),(R u101 (R u65 Z1704 65) 101),(R u120 Z2792 120),Z3862⟩,⟨(R u85 Z1068 85),(R u37 Z1972 37),(R u121 Z3039 121),Z3983⟩⟩,⟨⟨⟨Z336,Z4125,Z336,Z336⟩,(R (R Z1365 u28 28) u59 59),(R u110 Z2358 110),Z3456⟩,⟨(R Z642 u5 5),Z1560,(R u110 Z2472 110),Z3690⟩,⟨Z823,(R u36 Z1770 36),(R u120 Z2841 120),Z3897⟩,⟨(R u85 Z1109 85),(R u36 Z2024 36),(R u64 Z3173 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4062,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1168 85),(R u121 Z2106 121),(R u64 Z3265 64)⟩,⟨⟨Z491,Z4148,Z491,Z491⟩,(R u85 Z1481 85),(R u110 Z2381 110),Z3539⟩,⟨Z734,Z1595,(R (R Z2616 u52 52) u59 59),Z3764⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),(R u121 Z2934 121),Z3947⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4082,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u120 Z1224 120),(R (R Z2194 u44 44) u59 59),Z3322⟩,⟨(R u12 Z520 12),Z1518,Z2402,Z3606⟩,⟨Z775,(R u92 Z1644 92),(R u37 (R u21 Z2720 21) 37),Z3816⟩,⟨(R (R Z983 u81 81) u84 84),(R Z1931 u46 46),(R u121 Z2978 121),Z3967⟩⟩,⟨⟨⟨Z288,Z4101,Z288,Z288⟩,Z1293,(R (R Z2273 u76 76) u100 100),Z3395⟩,⟨(R (R u12 (R (R Z586 u4 4) u10 10) 12) u28 28),Z1543,Z2427,Z3653⟩,⟨(R u12 Z794 12),(R u36 Z1726 36),Z2797,Z3868⟩,⟨(R u21 Z1077 21),(R u101 Z1988 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3997⟩⟩,⟨⟨⟨Z353,Z4130,Z353,Z353⟩,(R u92 Z1373 92),(R u110 Z2365 110),Z3495⟩,⟨Z654,Z1570,Z2488,Z3708⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1774 36),Z2852,Z3904⟩,⟨Z1128,Z2046,(R u110 Z3201 110),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4049,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1133 21),(R u120 Z2057 120),(R u64 Z3220 64)⟩,⟨⟨Z401,Z4135,Z401,Z401⟩,(R u92 Z1424 92),(R u110 Z2370 110),Z3510⟩,⟨(R (R Z693 u10 10) u46 46),Z1580,Z2541,Z3716⟩,⟨(R u20 Z896 20),Z1808,(R u120 (R u116 Z2904 116) 120),Z3910⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4068,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1187 20),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u64 Z3274 64)⟩,⟨⟨Z504,Z4156,Z504,Z504⟩,Z1501,Z2387,Z3564⟩,⟨Z749,Z1600,(R u116 Z2630 116),Z3780⟩,⟨(R u20 Z941 20),(R u101 Z1894 101),(R u121 Z2939 121),Z3953⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4087,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u57 Z1242 57),Z2217,Z3331⟩,⟨Z532,Z1529,Z2413,Z3617⟩,⟨Z780,(R u37 (R u1 Z1666 1) 37),Z2753,Z3825⟩,⟨(R (R (R u20 (R Z1014 u4 4) 20) u28 28) u52 52),(R u110 (R u101 Z1940 101) 110),(R u121 Z3026 121),Z3973⟩⟩,⟨⟨⟨Z308,Z4117,Z308,Z308⟩,(R u92 Z1317 92),(R u37 Z2291 37),Z3434⟩,⟨(R (R (R u12 (R (R Z591 u4 4) u10 10) 12) u28 28) u44 44),Z1549,Z2444,Z3661⟩,⟨Z807,Z1737,Z2824,Z3881⟩,⟨(R u21 Z1085 21),(R u101 Z1999 101),(R u121 Z3132 121),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4054,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1143 21),(R u57 Z2074 57),Z3257⟩,⟨⟨(R u1 Z421 1),Z4140,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u92 (R Z1442 u84 84) 92),(R u110 Z2374 110),Z3517⟩,⟨(R u110 Z710 110),Z1585,(R (R Z2565 u52 52) u58 58),Z3724⟩,⟨Z901,(R Z1813 u100 100),(R u57 Z2926 57),Z3915⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4072,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u20 Z1199 20),(R u110 Z2161 110),(R u64 Z3283 64)⟩,⟨⟨Z512,Z4160,Z512,Z512⟩,Z1510,Z2391,Z3572⟩,⟨Z762,(R u64 Z1621 64),(R u120 (R u116 Z2678 116) 120),Z3786⟩,⟨(R u20 Z945 20),(R u101 Z1901 101),(R u121 Z2943 121),Z3958⟩⟩,⟨⟨⟨Z261,Z4092,Z261,Z261⟩,(R u121 Z1265 121),Z2221,Z3338⟩,⟨Z554,Z1536,Z2417,Z3632⟩,⟨(R u12 Z784 12),(R u101 (R u65 Z1692 65) 101),(R Z2777 u56 56),Z3858⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R u121 Z3036 121),Z3978⟩⟩,⟨⟨⟨Z333,Z4122,Z333,Z333⟩,Z1358,(R u110 (R u101 Z2311 101) 110),Z3447⟩,⟨Z622,Z1554,(R u110 Z2462 110),Z3670⟩,⟨Z817,(R Z1760 u100 100),(R u120 Z2838 120),Z3891⟩,⟨(R u85 Z1105 85),(R u36 Z2016 36),(R u121 Z3144 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R Z3261 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4145,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,(R u110 Z2378 110),Z3524⟩,⟨Z724,Z1589,Z2607,Z3760⟩,⟨Z926,(R (R (R u36 (R Z1842 u4 4) 36) u44 44) u52 52),(R u121 Z2930 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4077,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1218 120),Z2188,Z3318⟩,⟨⟨(R u12 Z517 12),Z4167,(R u12 Z517 12),(R u12 Z517 12)⟩,Z1514,Z2398,Z3579⟩,⟨Z772,(R u92 Z1637 92),(R u37 (R u21 Z2710 21) 37),Z3792⟩,⟨Z962,(R u37 Z1908 37),(R u121 Z2975 121),Z3964⟩⟩,⟨⟨⟨Z284,Z4098,Z284,Z284⟩,(R u121 Z1277 121),Z2255,Z3373⟩,⟨Z558,Z1540,Z2424,Z3644⟩,⟨(R u12 Z790 12),Z1712,(R u120 Z2793 120),Z3863⟩,⟨(R u85 Z1073 85),(R u101 Z1985 101),(R u121 Z3040 121),Z3985⟩⟩,⟨⟨⟨Z343,Z4126,Z343,Z343⟩,(R (R Z1366 u28 28) u59 59),(R u110 Z2359 110),Z3460⟩,⟨Z645,Z1563,(R u110 Z2474 110),Z3691⟩,⟨(R Z824 u76 76),(R u36 Z1771 36),(R u120 Z2842 120),Z3901⟩,⟨(R u85 Z1110 85),(R u36 Z2029 36),(R (R Z3183 u46 46) u58 58),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4063,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1170 85),(R u121 Z2109 121),(R u64 Z3267 64)⟩,⟨⟨Z492,Z4149,Z492,Z492⟩,(R u85 Z1484 85),Z2382,Z3545⟩,⟨Z735,Z1596,(R (R Z2618 u52 52) u59 59),Z3774⟩,⟨(R (R Z930 u81 81) u84 84),(R u101 Z1889 101),(R u121 Z2935 121),Z3948⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1228 120),(R (R Z2195 u44 44) u59 59),Z3323⟩,⟨(R u12 Z521 12),Z1519,Z2406,Z3610⟩,⟨Z776,Z1646,(R u101 (R u85 Z2736 85) 101),Z3817⟩,⟨(R (R Z985 u81 81) u84 84),(R u110 (R u101 Z1933 101) 110),(R u121 Z2979 121),Z3968⟩⟩,⟨⟨⟨Z290,Z4102,Z290,Z290⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2274 u76 76) u100 100),Z3401⟩,⟨(R (R u12 (R (R Z587 u4 4) u10 10) 12) u44 44),Z1544,Z2428,Z3654⟩,⟨(R u12 Z795 12),(R u36 Z1727 36),Z2798,Z3874⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R u116 (R u92 Z3087 92) 116),Z3999⟩⟩,⟨⟨⟨Z369,Z4131,Z369,Z369⟩,(R u92 Z1375 92),(R u110 Z2366 110),Z3500⟩,⟨(R Z666 u69 69),Z1571,(R u57 Z2490 57),Z3710⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1775 36),Z2858,Z3905⟩,⟨Z1129,(R u120 Z2047 120),(R u110 Z3204 110),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1140 21),Z2064,(R u64 Z3221 64)⟩,⟨⟨Z403,Z4136,Z403,Z403⟩,(R u92 Z1427 92),(R u110 Z2371 110),Z3512⟩,⟨(R (R Z694 u10 10) u46 46),Z1582,Z2560,Z3718⟩,⟨(R u20 Z897 20),Z1809,(R (R u120 Z2909 120) u128 128),Z3911⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4069,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u20 Z1188 20),(R (R (R Z2142 u10 10) u46 46) u58 58),(R u64 Z3276 64)⟩,⟨⟨Z505,Z4157,Z505,Z505⟩,Z1504,Z2388,Z3568⟩,⟨Z756,Z1601,Z2646,Z3782⟩,⟨(R u20 Z942 20),(R u101 Z1895 101),(R u121 Z2940 121),Z3954⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4088,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,(R u57 Z1245 57),Z2218,Z3333⟩,⟨Z538,Z1530,Z2414,Z3618⟩,⟨Z781,(R u37 (R u1 Z1672 1) 37),Z2770,Z3830⟩,⟨(R (R (R u20 (R Z1015 u4 4) 20) u28 28) u52 52),(R u101 Z1941 101),(R u121 Z3027 121),Z3974⟩⟩,⟨⟨⟨Z309,Z4118,Z309,Z309⟩,(R u92 Z1326 92),(R u110 (R u101 Z2304 101) 110),Z3436⟩,⟨Z618,Z1550,(R u64 Z2445 64),Z3663⟩,⟨Z811,Z1755,(R Z2829 u56 56),Z3882⟩,⟨Z1102,(R u101 Z2000 101),(R u121 Z3137 121),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1144 21),(R u57 Z2076 57),(R Z3258 u128 128)⟩,⟨⟨(R Z429 u10 10),Z4141,(R Z429 u10 10),(R Z429 u10 10)⟩,(R u92 (R (R Z1444 u76 76) u84 84) 92),(R u110 Z2375 110),Z3519⟩,⟨(R u110 Z713 110),Z1586,(R u116 Z2583 116),Z3752⟩,⟨Z902,(R Z1814 u100 100),(R u57 Z2927 57),Z3916⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4073,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1206 u56 56),Z2167,(R u64 (R Z3286 u56 56) 64)⟩,⟨⟨(R u12 Z513 12),Z4161,(R u12 Z513 12),(R u12 Z513 12)⟩,Z1511,Z2392,Z3574⟩,⟨Z765,(R u64 Z1622 64),(R u120 (R u116 Z2684 116) 120),Z3787⟩,⟨(R u20 Z946 20),(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z3959⟩⟩,⟨⟨⟨Z262,Z4093,Z262,Z262⟩,(R u121 Z1268 121),Z2222,Z3339⟩,⟨Z555,Z1537,Z2418,Z3635⟩,⟨Z787,(R u101 (R u65 Z1698 65) 101),(R u120 Z2790 120),Z3859⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),(R u121 Z3037 121),Z3979⟩⟩,⟨⟨⟨Z334,Z4123,Z334,Z334⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3452⟩,⟨Z625,Z1558,(R u110 Z2463 110),Z3672⟩,⟨Z818,(R Z1761 u100 100),(R u120 Z2839 120),Z3892⟩,⟨(R u85 Z1107 85),(R u36 Z2018 36),(R u121 Z3150 121),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z4059,(R (R Z61 u4 4) u10 10),(R (R Z61 u4 4) u10 10)⟩,(R u85 Z1166 85),(R u121 Z2100 121),(R Z3262 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4146,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1449 21),(R u110 Z2379 110),Z3525⟩,⟨Z730,Z1591,Z2613,Z3762⟩,⟨Z927,(R (R (R u36 (R Z1843 u4 4) 36) u44 44) u52 52),(R u121 Z2931 121),Z3945⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4078,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨(R u12 Z518 12),Z1516,Z2399,Z3602⟩,⟨Z773,(R u92 Z1638 92),(R u37 (R u21 Z2716 21) 37),Z3810⟩,⟨Z980,(R u37 Z1911 37),(R u121 Z2976 121),Z3965⟩⟩,⟨⟨⟨Z285,Z4099,Z285,Z285⟩,(R Z1282 u81 81),Z2261,Z3380⟩,⟨(R Z559 u76 76),Z1541,Z2425,Z3645⟩,⟨Z792,(R u36 Z1723 36),(R u120 Z2794 120),Z3864⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1986 101),(R u121 Z3041 121),Z3987⟩⟩,⟨⟨⟨Z346,Z4127,Z346,Z346⟩,(R Z1367 u59 59),(R u110 Z2361 110),Z3463⟩,⟨Z647,Z1565,(R u110 Z2476 110),Z3694⟩,⟨(R Z826 u76 76),(R u36 Z1772 36),Z2849,Z3902⟩,⟨(R u85 Z1111 85),(R Z2035 u56 56),(R u110 Z3192 110),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1171 85),Z2117,(R u64 Z3268 64)⟩,⟨⟨Z495,Z4151,Z495,Z495⟩,(R u85 Z1487 85),Z2383,Z3546⟩,⟨Z740,Z1597,(R (R Z2619 u52 52) u59 59),Z3775⟩,⟨(R (R Z932 u81 81) u84 84),(R u101 Z1890 101),(R u121 Z2936 121),Z3950⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1229 u84 84),(R Z2196 u59 59),Z3325⟩,⟨(R u12 Z522 12),Z1520,Z2409,Z3613⟩,⟨Z777,(R u92 Z1649 92),(R u101 (R u85 Z2742 85) 101),Z3820⟩,⟨(R u20 Z990 20),(R u110 (R u101 Z1936 101) 110),(R u121 Z2980 121),Z3970⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4114,(R Z298 u69 69),(R Z298 u69 69)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R Z2275 u76 76) u100 100),Z3427⟩,⟨(R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44),Z1545,Z2430,Z3656⟩,⟨(R u12 Z796 12),(R u36 Z1728 36),Z2804,Z3875⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R u116 (R u92 Z3098 92) 116),Z4001⟩⟩,⟨⟨⟨Z373,Z4132,Z373,Z373⟩,Z1384,(R u110 Z2367 110),Z3501⟩,⟨(R Z669 u69 69),Z1572,Z2511,Z3712⟩,⟨(R u21 (R u1 Z849 1) 21),Z1782,(R u120 (R u116 Z2886 116) 120),Z3907⟩,⟨(R u21 Z1130 21),(R u120 Z2051 120),(R Z3206 u128 128),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4051,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1141 21),(R u57 Z2067 57),Z3227⟩,⟨⟨Z404,Z4138,Z404,Z404⟩,(R u92 Z1433 92),(R u110 Z2372 110),Z3514⟩,⟨(R (R Z697 u10 10) u46 46),Z1583,(R (R Z2562 u52 52) u58 58),Z3721⟩,⟨(R u20 Z898 20),Z1810,(R u57 Z2923 57),Z3912⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4070,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u20 Z1193 20),(R (R (R (R Z2143 u10 10) u44 44) u46 46) u58 58),(R u64 Z3277 64)⟩,⟨⟨(R Z506 u76 76),Z4158,(R Z506 u76 76),(R Z506 u76 76)⟩,Z1506,Z2389,Z3569⟩,⟨Z757,Z1606,(R u120 (R u116 Z2674 116) 120),Z3783⟩,⟨(R u20 Z943 20),(R u101 Z1896 101),(R u121 Z2941 121),Z3955⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4089,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,(R u57 Z1248 57),Z2219,Z3335⟩,⟨Z550,Z1532,Z2415,Z3619⟩,⟨(R u12 Z782 12),(R u37 (R u1 Z1677 1) 37),Z2771,Z3833⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,(R u121 Z3028 121),Z3975⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4119,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1339,(R u110 (R u101 Z2307 101) 110),Z3437⟩,⟨Z619,Z1552,(R u64 Z2455 64),Z3665⟩,⟨Z812,Z1757,(R Z2830 u56 56),Z3887⟩,⟨(R u85 Z1103 85),Z2009,(R u121 Z3138 121),Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4056,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1154,(R u57 Z2080 57),(R Z3259 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u110 Z2376 110),Z3521⟩,⟨(R u110 Z715 110),Z1587,Z2592,Z3756⟩,⟨Z903,(R Z1815 u100 100),(R u57 Z2928 57),Z3917⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4074,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1216,Z2170,(R u64 (R Z3290 u56 56) 64)⟩,⟨⟨(R u12 Z515 12),Z4165,(R u12 Z515 12),(R u12 Z515 12)⟩,Z1512,Z2394,Z3577⟩,⟨Z767,(R Z1627 u28 28),(R u116 (R (R Z2697 u84 84) u100 100) 116),Z3789⟩,⟨Z954,Z1905,(R u121 Z2945 121),Z3960⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4094,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u121 Z1271 121),Z2250,Z3341⟩,⟨Z556,Z1538,Z2420,Z3639⟩,⟨(R u12 Z788 12),(R u101 (R u65 Z1703 65) 101),(R u120 Z2791 120),Z3861⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),(R u121 Z3038 121),Z3980⟩⟩,⟨⟨⟨Z335,Z4124,Z335,Z335⟩,(R (R Z1364 u28 28) u59 59),(R u110 Z2356 110),Z3454⟩,⟨Z634,Z1559,(R u110 Z2465 110),Z3689⟩,⟨Z819,Z1765,(R u120 Z2840 120),Z3896⟩,⟨(R u85 Z1108 85),(R u36 Z2022 36),Z3158,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4060,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1167 85),(R u121 Z2102 121),Z3263⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,(R u85 Z1475 85),(R u110 Z2380 110),Z3528⟩,⟨Z731,Z1592,(R (R Z2615 u52 52) u59 59),Z3763⟩,⟨Z928,(R (R (R u36 (R Z1844 u4 4) 36) u44 44) u52 52),(R u121 Z2933 121),Z3946⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4081,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u120 Z1223 120),(R (R Z2193 u44 44) u59 59),Z3321⟩,⟨(R u12 Z519 12),Z1517,Z2401,Z3604⟩,⟨Z774,(R u92 Z1643 92),(R u37 (R u21 Z2719 21) 37),Z3813⟩,⟨Z982,(R u37 Z1915 37),(R u121 Z2977 121),Z3966⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,Z1288,(R (R Z2271 u76 76) u100 100),Z3388⟩,⟨(R Z560 u76 76),Z1542,Z2426,Z3652⟩,⟨Z793,(R u36 Z1724 36),(R u120 Z2795 120),Z3866⟩,⟨Z1076,(R u101 Z1987 101),Z3052,Z3990⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1368 92),(R u110 Z2362 110),Z3488⟩,⟨Z648,Z1566,(R Z2486 u128 128),Z3707⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1773 36),Z2850,Z3903⟩,⟨(R u85 Z1112 85),(R u120 Z2045 120),(R u110 Z3194 110),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4065,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1180,(R (R (R Z2138 u44 44) u46 46) u58 58),(R u64 Z3270 64)⟩,⟨⟨Z502,Z4152,Z502,Z502⟩,Z1496,Z2385,Z3547⟩,⟨Z743,Z1598,(R u116 Z2623 116),Z3776⟩,⟨(R (R Z933 u81 81) u84 84),(R u101 Z1891 101),(R u121 Z2937 121),Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,Z2205,Z3327⟩,⟨Z528,Z1524,Z2411,Z3614⟩,⟨(R u12 Z778 12),(R Z1656 u128 128),(R u101 (R u85 Z2745 85) 101),Z3823⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1938 101),(R u121 Z2981 121),Z3971⟩⟩,⟨⟨⟨Z300,Z4115,Z300,Z300⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2276,Z3432⟩,⟨(R (R (R u12 (R (R Z589 u4 4) u10 10) 12) u28 28) u44 44),Z1546,Z2435,Z3658⟩,⟨Z805,Z1729,Z2806,Z3876⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),Z3105,Z4003⟩⟩,⟨⟨⟨(R Z378 u4 4),Z4133,(R Z378 u4 4),(R Z378 u4 4)⟩,Z1393,(R u110 Z2368 110),Z3508⟩,⟨(R Z670 u69 69),Z1573,(R u121 Z2516 121),Z3713⟩,⟨Z883,Z1785,(R u120 (R u116 Z2892 116) 120),Z3908⟩,⟨(R u21 Z1131 21),Z2052,Z3211,Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
