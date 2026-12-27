import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2712254 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707709976289488437388) (lf 6376087635) (lf 3506485)) (node (lf 10403111059) (lf 136901614280857) (lf 1585320401457348640) (lf 3309923)) (node (lf 1946378259) (lf 8523341871) (lf 16980484269) (lf 138548666662936)) (node (lf 55528894308389) (lf 5436465223) (lf 2089087) (lf 126458870415456))) (node (node (lf 13221568645) (lf 16040583343) (lf 51132995575837) (lf 3440961)) (node (lf 46732801122309) (lf 12819325083) (lf 59930430971973) (lf 3285391)) (node (lf 103914654638235) (lf 869299194305052832) (lf 16040927409) (lf 1376296)) (node (lf 2751782919) (lf 1513254010252525584) (lf 3293443) (lf 2751782919))) (node (node (lf 13355901063) (lf 106114751766697) (lf 139103322218653) (lf 3244363)) (node (lf 47830433718291) (lf 68723570745373) (lf 128108608413863) (lf 3219847)) (node (lf 10551960982613844475918) (lf 1468220762757849094) (lf 2040037) (lf 139650057355316)) (node (lf 10920940892388331929636) (lf 1531274456545771540) (lf 3473689) (lf 10920940892388331929636))) (node (node (lf 42333143965709) (lf 1387141674136125476) (lf 69825364418639) (lf 3473751)) (node (lf 1253401) (lf 1564735) (lf 16712016103) (lf 1179664)) (node (lf 53328528744465) (lf 5436448837) (lf 8523849851) (lf 2064508)) (node (lf 1532079) (lf 122060220711062) (lf 3457321) (lf 1532079)))) (node (node (node (lf 1106053) (lf 7449485359) (lf 122060556427418) (lf 3424567)) (node (lf 46730922074131) (lf 136901614182553) (lf 8302034753247350751392) (lf 3539301)) (node (lf 102814874558611) (lf 139650796044462) (lf 69826438291535) (lf 105563585773596)) (node (lf 10773348923201055662084) (lf 7449731143) (lf 1720444884026638398) (lf 126459138850916))) (node (node (lf 1543577607) (lf 26941189333009) (lf 105181121531399715726917660) (lf 3178821)) (node (lf 99516071190675) (lf 68723839311931) (lf 13134568226422340206660) (lf 3359091)) (node (lf 8117414157133615890572) (lf 55531042086981) (lf 1071986469257216176) (lf 125355600674856)) (node (lf 10847144907794660253702) (lf 15101206673) (lf 3449251) (lf 10847144907794660253702))) (node (node (lf 22541666164743) (lf 106114751733905) (lf 1826911) (lf 3178833)) (node (lf 47830433718279) (lf 106115557187741) (lf 1071984270166769830) (lf 3416479)) (node (lf 4362346525) (lf 127008023044231) (lf 2072789) (lf 123158187999296)) (node (lf 101716705222823) (lf 990910679573102740) (lf 3522845) (lf 101716705222823))) (node (node (lf 3154255887) (lf 1387141674136010772) (lf 123710025195735) (lf 3178845)) (node (lf 1261025489527668744) (lf 4362592303) (lf 15638241449) (lf 138548129792016)) (node (lf 123705863938201) (lf 7315497029) (lf 8523833403) (lf 125358553464916)) (node (lf 4094042157) (lf 123709622509721) (lf 3244331) (lf 4094042157)))) (node (node (node (lf 1409359877) (lf 4228243471) (lf 68725718605909) (lf 3359035)) (node (lf 29139004497941) (lf 1531963) (lf 1013430876934635680) (lf 3457383)) (node (lf 1286173) (lf 1441187619047702576) (lf 17114718439) (lf 123155772080156)) (node (lf 99517145063557) (lf 14966989007) (lf 17114710206) (lf 138553901154406))) (node (node (lf 2617434119) (lf 35737416605713) (lf 123709890977949) (lf 3293509)) (node (lf 117108525703317) (lf 35738221977645) (lf 1062977070777794724) (lf 3375481)) (node (lf 4228128791) (lf 1459221259950268420) (lf 1007715) (lf 105565196386356)) (node (lf 1384489) (lf 5704933395) (lf 3178761) (lf 1384489))) (node (node (lf 9740061023700435124228) (lf 434227) (lf 53332690001999) (lf 3375445)) (node (lf 188423) (lf 106115557138589) (lf 66527500755045) (lf 3383707)) (node (lf 6509830169) (lf 745549) (lf 1745077) (lf 138551351017536)) (node (lf 8560081976655523119240) (lf 1540278906820018198) (lf 3195173) (lf 8560081976655523119240))) (node (node (lf 82209907429036952849072140) (lf 170427658059798) (lf 140202833862863) (lf 3375457)) (node (lf 119307817394313) (lf 69823350956079) (lf 68726792429645) (lf 98966247473176)) (node (lf 106113677861009) (lf 14832771277) (lf 68727731888189) (lf 139652204838996)) (node (lf 7315365933) (lf 136903762026649) (lf 3457327) (lf 7315365933)))) (node (node (node (lf 4630683653) (lf 12819243183) (lf 53332555767837) (lf 3277117)) (node (lf 46732801155093) (lf 8254906427) (lf 59930430972003) (lf 3178861)) (node (lf 33537050976269) (lf 106115691421857) (lf 17114718383) (lf 138548935098396)) (node (lf 1026915284316102788) (lf 16040714383) (lf 3187075) (lf 1026915284316102788))) (node (node (lf 11208302727) (lf 106114751783081) (lf 139103322218709) (lf 3293511)) (node (lf 117108525670533) (lf 68723839311901) (lf 13208364209916567371846) (lf 3473785)) (node (lf 6375858199) (lf 125358017388676) (lf 811059) (lf 125356405981236)) (node (lf 57727649128487) (lf 1744981) (lf 3178773) (lf 57727649128487))) (node (node (lf 92919001391241) (lf 417811) (lf 6510338127) (lf 3539285)) (node (lf 118207768879251) (lf 139101174472861) (lf 13282196222757368004648) (lf 83572547584016)) (node (lf 35736342732825) (lf 1794253) (lf 3080313) (lf 1835104)) (node (lf 385069) (lf 122060287959238) (lf 3211559) (lf 385069))) (node (node (lf 3422724115) (lf 106115288703129) (lf 1144037465621479630) (lf 3514795)) (node (lf 7969822186296669536392) (lf 8523341883) (lf 16980484325) (lf 117657945423896)) (node (lf 1351717) (lf 13758931085) (lf 1711436586065559612) (lf 136353804124246)) (node (lf 11611185293) (lf 1794139) (lf 3375413) (lf 11611185293))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 104576584825608357357961242) (lf 3522869)) (node (lf 84672462880915) (lf 106115288604825) (lf 1585320401457250336) (lf 3342691)) (node (lf 3959660571) (lf 140200686117051) (lf 15906480301) (lf 139648178307096)) (node (lf 55528088969221) (lf 6376005711) (lf 1720444884832075870) (lf 136354475212896))) (node (node (lf 11074117765) (lf 16040452239) (lf 68725718556701) (lf 3506497)) (node (lf 83417800140907063963435012) (lf 104466222637210) (lf 59930430971941) (lf 3309935)) (node (lf 6936696433977169445004) (lf 869299194036617376) (lf 15906709713) (lf 116559507521576)) (node (lf 6912548903) (lf 15101206735) (lf 3326211) (lf 6912548903))) (node (node (lf 13356032135) (lf 11879686313) (lf 121510330736797) (lf 3260747)) (node (lf 204823) (lf 95507501207548606221221916) (lf 131407143297191) (lf 3342715)) (node (lf 1318945) (lf 1468229558850871302) (lf 2040021) (lf 1572928)) (node (lf 10920940888539839889416) (lf 1531270608053633044) (lf 3490073) (lf 10920940888539839889416))) (node (node (lf 112710479126669) (lf 1387141674136125460) (lf 6376054863) (lf 3490135)) (node (lf 1261025489527685140) (lf 4362592315) (lf 15638257833) (lf 123154966773776)) (node (lf 53330676293657) (lf 6241787981) (lf 8389615707) (lf 2080894)) (node (lf 12483674284) (lf 123709622509781) (lf 3522857) (lf 12483674284)))) (node (node (node (lf 1204359) (lf 4228243495) (lf 1810525) (lf 3473719)) (node (lf 29139004465171) (lf 864792845361676440) (lf 1013431976714764448) (lf 3359079)) (node (lf 120409073885339) (lf 1581121) (lf 69826438291503) (lf 1277980)) (node (lf 10773348927599370608644) (lf 7449862223) (lf 14093884496544365527102) (lf 136354743648356))) (node (node (lf 2617319431) (lf 35737416622097) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 117108257235091) (lf 33539064504349) (lf 13134568226422340206628) (lf 3391859)) (node (lf 2214813719) (lf 46734412128261) (lf 130857723101360) (lf 126455112319016)) (node (lf 127005338443943) (lf 1008921229322190992) (lf 3514795) (lf 127005338443943))) (node (node (lf 22541666164741) (lf 12953460905) (lf 53332690034775) (lf 3211601)) (node (lf 5838675991) (lf 139101174472891) (lf 127558852591782) (lf 3441021)) (node (lf 6509830173) (lf 117661570228358) (lf 2072757) (lf 125357211287616)) (node (lf 128104447385737) (lf 1761367) (lf 3359007) (lf 128104447385737))) (node (node (lf 5301739535) (lf 846777897163456660) (lf 140202833862875) (lf 3277149)) (node (lf 101715631349911) (lf 532543) (lf 16712016041) (lf 139647641436176)) (node (lf 106113677893777) (lf 5167947789) (lf 8255135803) (lf 126458065109076)) (node (lf 7315267629) (lf 136903762043033) (lf 3260715) (lf 7315267629)))) (node (node (node (lf 2483101701) (lf 7449600047) (lf 68725718605853) (lf 3391803)) (node (lf 46731190542357) (lf 4228358203) (lf 6913040483) (lf 3539303)) (node (lf 51129237069845) (lf 1441187619047702560) (lf 16040911055) (lf 125354795368476)) (node (lf 125906229469349) (lf 14966972615) (lf 17114579134) (lf 139653412798566))) (node (node (lf 4764917767) (lf 35737416572945) (lf 121510733455517) (lf 3342661)) (node (lf 99516071190661) (lf 35738221977629) (lf 1892455) (lf 3408249)) (node (lf 6375612439) (lf 125908377247941) (lf 1007699) (lf 1474612)) (node (lf 26940786663461) (lf 6107619411) (lf 3326217) (lf 26940786663461))) (node (node (lf 84122371432583) (lf 3959857203) (lf 69825498701911) (lf 3391829)) (node (lf 5838659591) (lf 139101174472885) (lf 57731273498665) (lf 3408255)) (node (lf 4362346513) (lf 745551) (lf 2039929) (lf 139650862661696)) (node (lf 8560118005452542083208) (lf 1540282755446259734) (lf 3227941) (lf 8560118005452542083208))) (node (node (lf 114909770817673) (lf 170428463366166) (lf 140202699612375) (lf 3408225)) (node (lf 6789122479188201341064) (lf 8523358271) (lf 68726792429613) (lf 105563317338136)) (node (lf 123705863905425) (lf 15906513101) (lf 68726792364093) (lf 123159664394326)) (node (lf 11879686309) (lf 136904298930329) (lf 3178801) (lf 11879686309)))) (node (node (node (lf 4630814725) (lf 16040468655) (lf 68725987057741) (lf 3350935)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 57731139264549) (lf 3309933)) (node (lf 85837127663781805736280084) (lf 7121298999747529801888) (lf 140203773452495) (lf 139648446742556)) (node (lf 1026919682631049348) (lf 1712209) (lf 3195139) (lf 1026919682631049348))) (node (node (lf 13355786375) (lf 11879702697) (lf 123709890928797) (lf 3342663)) (node (lf 7822122132367603810436) (lf 33538661785629) (lf 13208364209916567371814) (lf 3506553)) (node (lf 6375858191) (lf 1630279) (lf 679987) (lf 126455917625396)) (node (lf 26940786647049) (lf 51132995624981) (lf 3227925) (lf 26940786647049))) (node (node (lf 684626317392527492) (lf 1482805) (lf 8523620447) (lf 3359063)) (node (lf 118207768879239) (lf 139100905906333) (lf 15638257893) (lf 85771570872336)) (node (lf 35736342732817) (lf 1794255) (lf 25233924200) (lf 1867876)) (node (lf 163831125229612) (lf 999917878962077846) (lf 3309863) (lf 163831125229612))) (node (node (lf 5570207763) (lf 136902151184565) (lf 1843297) (lf 3539297)) (node (lf 7969822190145161576584) (lf 516143) (lf 15906676941) (lf 123155503644696)) (node (lf 29140078370853) (lf 15906611405) (lf 14020088513050138345532) (lf 138552827412566)) (node (lf 15906218149) (lf 6376104027) (lf 3391797) (lf 15906218149))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 14967087323) (lf 3359031)) (node (lf 1220629) (lf 136902151184553) (lf 1585320401323032608) (lf 3375461)) (node (lf 6107144219) (lf 140200686117039) (lf 1135037413527748780) (lf 92369446043676)) (node (lf 55528894341157) (lf 7449747535) (lf 1720444884832075838) (lf 138553498501216))) (node (node (lf 13221601413) (lf 1450033) (lf 68725718491165) (lf 3522881)) (node (lf 83418980732527781374738436) (lf 1548349) (lf 57731139018789) (lf 3342703)) (node (lf 8117414157133615939732) (lf 869298094524989600) (lf 130857723298000) (lf 117659019165736)) (node (lf 6912598055) (lf 15101206733) (lf 3350935) (lf 6912598055))) (node (node (lf 1122313) (lf 106114751766673) (lf 139103053652125) (lf 3293515)) (node (lf 5838675991) (lf 95509714830349899919622172) (lf 130857454854342) (lf 3375485)) (node (lf 2214830105) (lf 127008023109831) (lf 2039989) (lf 116561118134336)) (node (lf 10920940892388331929608) (lf 12544200348022960848916) (lf 3522841) (lf 10920940892388331929608))) (node (node (lf 918828891648401540) (lf 1387137825643986964) (lf 8523604055) (lf 3539287)) (node (lf 1261021641035644936) (lf 4362592315) (lf 136904835915945) (lf 125353990062096)) (node (lf 88521223381137) (lf 7315529805) (lf 8389615675) (lf 117661971955796)) (node (lf 1417261) (lf 119311441764505) (lf 3162411) (lf 1417261)))) (node (node (node (lf 9798992004) (lf 3154436111) (lf 53332555817045) (lf 3506487)) (node (lf 46731190509587) (lf 1116998273120764072) (lf 1013431976714698912) (lf 3408231)) (node (lf 102265051635858) (lf 35738221944865) (lf 1648378493358686254) (lf 116558702215196)) (node (lf 99517413531813) (lf 6375989263) (lf 140203773386943) (lf 138553766936676))) (node (node (lf 4764803079) (lf 35737416605737) (lf 123709890978005) (lf 3227973)) (node (lf 86321931657349) (lf 68723570860085) (lf 13134550210374361710628) (lf 3539315)) (node (lf 4228128795) (lf 55531042021381) (lf 130857454665904) (lf 138549740404776)) (node (lf 95668787273862) (lf 5839167571) (lf 3547567) (lf 95668787273862))) (node (node (lf 22541666230281) (lf 11879653521) (lf 69825498701915) (lf 3293521)) (node (lf 188435) (lf 139100906021021) (lf 130857387475110) (lf 3539325)) (node (lf 2214797329) (lf 126457663250566) (lf 1876181) (lf 126456722931776)) (node (lf 6789194545579406164104) (lf 1540282755446358086) (lf 3522847) (lf 6789194545579406164104))) (node (node (lf 113261375774854) (lf 170428463464486) (lf 123710025162959) (lf 3342685)) (node (lf 119307817394325) (lf 8523358271) (lf 1117020816129425576) (lf 85772107743256)) (node (lf 123705863938193) (lf 7315628109) (lf 13946306041455445753914) (lf 136353669906516)) (node (lf 4094009381) (lf 136904298930389) (lf 3309867) (lf 4094009381)))) (node (node (node (lf 4630585349) (lf 91277957943850287122137102) (lf 53332555767885) (lf 3522875)) (node (lf 29138736029701) (lf 4094124083) (lf 194620404039779) (lf 3211625)) (node (lf 51131384569883) (lf 1441187619047604256) (lf 16040911023) (lf 126454307012636)) (node (lf 99517413499013) (lf 16040714439) (lf 140203706269886) (lf 139654620758136))) (node (node (lf 4765048839) (lf 11215841098488869093392) (lf 139103053766813) (lf 3211591)) (node (lf 117108257235077) (lf 68723839311925) (lf 61029808365639) (lf 3424633)) (node (lf 6375858209) (lf 117111747289221) (lf 1007667) (lf 116560312827956)) (node (lf 22542605918217) (lf 5839151123) (lf 3522833) (lf 22542605918217))) (node (node (lf 92919001325703) (lf 3557187603) (lf 6510338135) (lf 3424597)) (node (lf 712727) (lf 106115557073053) (lf 66527500754985) (lf 3441023)) (node (lf 6509830161) (lf 181425459019852) (lf 25233924200) (lf 1736788)) (node (lf 8560118009301034123400) (lf 122610110881991) (lf 3309861) (lf 8560118009301034123400))) (node (node (lf 7674638256168252850312) (lf 1396149972701069334) (lf 140202699579599) (lf 3440993)) (node (lf 7969714099905612644488) (lf 516155) (lf 1639370194458083372) (lf 1245208)) (node (lf 123708011454617) (lf 14832738501) (lf 1711436586065690716) (lf 125358687682646)) (node (lf 12685025453) (lf 1117012018962530456) (lf 3211569) (lf 12685025453)))) (node (node (node (lf 10000343173) (lf 12819226791) (lf 68725987057693) (lf 3375425)) (node (lf 46731190509573) (lf 12819341499) (lf 59930162520133) (lf 3342701)) (node (lf 85837127663781805736280076) (lf 869299194305118384) (lf 16040960209) (lf 98967321215016)) (node (lf 1368103) (lf 53331750412305) (lf 3227907) (lf 1368103))) (node (node (lf 11208351879) (lf 106114751783057) (lf 139103322218701) (lf 3162443)) (node (lf 1237015) (lf 68723570810925) (lf 13208337187768711561254) (lf 3539321)) (node (lf 10551960982613844508694) (lf 56630687948871) (lf 1666398938913718322) (lf 136351522422836)) (node (lf 57727112224777) (lf 51132995510293) (lf 3375385) (lf 57727112224777))) (node (node (lf 756683911430455428) (lf 33538661834773) (lf 6376087639) (lf 3408215)) (node (lf 83573018345606) (lf 7084401006900703232156) (lf 136904835916005) (lf 92368640737296)) (node (lf 53330676293661) (lf 14631420108) (lf 25233924200) (lf 1884262)) (node (lf 1433773) (lf 122060287959190) (lf 3375401) (lf 1433773))) (node (node (lf 3422740499) (lf 101716973658265) (lf 53332690051105) (lf 3162467)) (node (lf 7969822190145161560200) (lf 8523341871) (lf 15906676909) (lf 125354526933016)) (node (lf 55528357437477) (lf 14832738445) (lf 1711436585126035516) (lf 139652339056726)) (node (lf 15906349229) (lf 6241869907) (lf 3424565) (lf 15906349229))))) (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 14967070875) (lf 3408183)) (node (lf 29138736029715) (lf 136902151184537) (lf 1013431976714764496) (lf 3391845)) (node (lf 10404369013426366930962) (lf 105565935583406) (lf 1957999) (lf 98966515908636)) (node (lf 55528894275589) (lf 6375989319) (lf 1720444884831944766) (lf 139653010145376))) (node (node (lf 1105927) (lf 35737416622121) (lf 105180088500219139439820828) (lf 3547567)) (node (lf 86321931657363) (lf 35738222026805) (lf 59930162274341) (lf 3482023)) (node (lf 8117414157133615939724) (lf 1613893) (lf 130857723297968) (lf 123156577386536)) (node (lf 6912532487) (lf 123709085556881) (lf 3416479) (lf 6912532487))) (node (node (lf 13745036271623) (lf 12953460909) (lf 9298154428528259072156) (lf 3342667)) (node (lf 1677910023) (lf 106115557187765) (lf 130857454854310) (lf 3391869)) (node (lf 2214830097) (lf 118211393151111) (lf 2072805) (lf 117660629778496)) (node (lf 10920940892388331913224) (lf 1531274456545656852) (lf 3326235) (lf 10920940892388331913224))) (node (node (lf 1140973575) (lf 11363464594523139899412) (lf 8523604047) (lf 3391835)) (node (lf 1261025489527685128) (lf 69823350956091) (lf 16712016101) (lf 136349106503696)) (node (lf 106113677893785) (lf 6241755205) (lf 8523833435) (lf 123159530176596)) (node (lf 3288703013) (lf 136904298930391) (lf 3195179) (lf 3288703013)))) (node (node (node (lf 1089541) (lf 7449468967) (lf 68725987057755) (lf 3522871)) (node (lf 46732801122323) (lf 1116994424494424216) (lf 1013431976446263456) (lf 3424615)) (node (lf 119859250954395) (lf 11806208975238779502624) (lf 1648386740299874350) (lf 117658213859356)) (node (lf 125905692598437) (lf 14027448519) (lf 17114710238) (lf 139653278580836))) (node (node (lf 1543626759) (lf 26941055115281) (lf 139103322218715) (lf 3260741)) (node (lf 99516339658901) (lf 68723570860061) (lf 13134568226422339960868) (lf 3252619)) (node (lf 6375612443) (lf 1459212463857246212) (lf 129757943038128) (lf 139649252048936)) (node (lf 126455515504774) (lf 6107603027) (lf 3383707) (lf 126455515504774))) (node (node (lf 9739988966106397196292) (lf 12953460881) (lf 6510338139) (lf 3342673)) (node (lf 5838659603) (lf 106115557138605) (lf 1908841) (lf 3359103)) (node (lf 4362346521) (lf 647245) (lf 1876149) (lf 136352327729216)) (node (lf 8560118009301034123428) (lf 1540282755446358038) (lf 3178789) (lf 8560118009301034123428))) (node (node (lf 26940249612297) (lf 170428463464470) (lf 140202833862871) (lf 3318163)) (node (lf 119307280490633) (lf 4362592303) (lf 1941613) (lf 92369177608216)) (node (lf 123708011454621) (lf 14027432133) (lf 2072701) (lf 138552693194836)) (node (lf 7315234853) (lf 123709622493337) (lf 3326251) (lf 7315234853)))) (node (node (node (lf 2483200005) (lf 11879702695) (lf 68725987057749) (lf 3178813)) (node (lf 46730922074117) (lf 4228341787) (lf 1876069) (lf 3228009)) (node (lf 33537319477269) (lf 1441187618913386528) (lf 17114718415) (lf 136349911810076)) (node (lf 125906229502117) (lf 16040845519) (lf 3162371) (lf 139654889193596))) (node (node (lf 10134560903) (lf 11215908654132681342992) (lf 123709890928845) (lf 3227975)) (node (lf 117110136316053) (lf 68723839311917) (lf 56631493189671) (lf 3449251)) (node (lf 6375858203) (lf 116561924366468) (lf 811091) (lf 123157382692916)) (node (lf 26940786663433) (lf 6107586579) (lf 3490067) (lf 26940786663433))) (node (node (lf 92919001325701) (lf 483379) (lf 69825498701903) (lf 3490133)) (node (lf 5838659591) (lf 139101174472877) (lf 66527500738601) (lf 3539327)) (node (lf 6510092321) (lf 1695949) (lf 25233924200) (lf 1753174)) (node (lf 8560118009301034107016) (lf 122609976533143) (lf 3326245) (lf 8560118009301034107016))) (node (node (lf 1543675923) (lf 106115288703145) (lf 1008928926708973774) (lf 3490145)) (node (lf 7969822190145161576596) (lf 8523341883) (lf 1639378441399271468) (lf 116558433779736)) (node (lf 123708011454609) (lf 15906480325) (lf 1711436586065690684) (lf 126458199326806)) (node (lf 15906250925) (lf 1117015867454554264) (lf 3244337) (lf 15906250925)))) (node (node (node (lf 11074084997) (lf 11745419407) (lf 68725718556749) (lf 3408193)) (node (lf 46732801187861) (lf 12685107355) (lf 55531981545509) (lf 3211631)) (node (lf 85837127663781805736230924) (lf 869299194305118368) (lf 16040927441) (lf 105564391079976)) (node (lf 3154452519) (lf 53331750395921) (lf 3252619) (lf 3154452519))) (node (node (lf 11208417415) (lf 12953460911) (lf 123709890863261) (lf 3195211)) (node (lf 1677910035) (lf 68723570810909) (lf 13208364209916567142438) (lf 3187075)) (node (lf 10551960982613844508686) (lf 56630687883271) (lf 2072825) (lf 138550545711156)) (node (lf 10920688686960707141640) (lf 1531274456545771588) (lf 3408153) (lf 10920688686960707141640))) (node (node (lf 24740957921293) (lf 33538661720085) (lf 8523604059) (lf 3424599)) (node (lf 117657878806662) (lf 9298010295745849426076) (lf 128108608659625) (lf 105562780467216)) (node (lf 35736342700049) (lf 1679437) (lf 136904768684216) (lf 2031736)) (node (lf 1532077) (lf 118761685827734) (lf 3408169) (lf 1532077))) (node (node (lf 82814444134824463330082835) (lf 136901614280873) (lf 1585320401457348688) (lf 3195235)) (node (lf 1269787) (lf 1040447) (lf 16980484301) (lf 126454038577176)) (node (lf 29139809902597) (lf 15906480269) (lf 139104060407996) (lf 125359358771296)) (node (lf 15906218125) (lf 8255152219) (lf 3473717) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e660a482eb0625 0x1e6e19e84510799 0xbfc3cec5610b0d 0x1e861d683ce8f3f) (w 0x1e8e2ba8533077d 0x1e96181830503c5 0x1a1a3d3c5330b0d 0x11541e947a98d92)) (q (w 0x94404c82628f57 0x1ebe23a83d88f5b 0x18123d8c6d10cb5 0x1ed62de87b38da2) (w 0x26412880e304de 0x1ee622d879e8f6f 0x19cc3ddc6c90d8d 0xbf40cf826c8f7b))) (q (q (w 0x173c2f4818903b6 0x165c2ce85990b3e 0x32c07147bf800e 0x1f0e3d885bc8f83) (w 0x1f162c3853504dd 0x16a42d586d50c1a 0xf3a3e3c65f0cc6 0x94413747c98a76)) (q (w 0xf023e6c0d50f97 0x1b4436747cf875a 0x11943e383ce8fa3 0x98a3e9c3ad01aa) (w 0x3143d547d58122 0x1f5e10e81ae8f57 0x1f6613e82790e3d 0x1d5225cc4930971)))) (q (q (q (w 0xfcc3ac43f187e2 0x1f7637a87db8ebe 0x1f7e36786d10d61 0x1b4432847e18ab2) (w 0x1b2430f47e38cb6 0x1f9e360863e8fcb 0x1b3c3f4c6d10ce1 0x16bc354853c8fd7)) (q (w 0x1fb635b85fc8d53 0x1fbe3ac83e90ead 0x198634886a70cc1 0x194a3f8c7b30bf1) (w 0x1fa432d47f38d92 0x1fa633c86768cb7 0xc3c3fac7e50bf5 0x1fde35b8654861f))) (q (q (w 0x1f6437782770de5 0x1fee17685868ff3 0x18723fec6d10c39 0xa2438247ff8f66) (w 0x9040f148018e2e 0x1c2414187049007 0x844106826c900b 0x8461258324841b)) (q (w 0x992403c60504d9 0x2dc399480984a2 0x1cfa405c755016f 0x1c7239fc5450a7e) (w 0x20363ec87310506 0x19dc2ac85ab0d75 0x17b433786448cef 0x1cf2407c1db06aa))))) (q (q (q (q (w 0x1cca39ec54b0a7e 0x204e3af88118a8a 0x149a40ac24b0639 0x17ba40bc4f90a32) (w 0x1aca2f7c1db0b4a 0x156440cc5fb0d92 0x12b240ec8091037 0xb8418a481f8a72)) (q (w 0x208e0f981e29043 0x15fa412c6c90bf5 0x20a6222882789fe 0x20ae32b86790c01) (w 0xfac3ab482d84ca 0x101c23c482f8ebe 0x1ff63fe86ce9063 0x1cc2419c6790cad))) (q (q (w 0x75a41ac73702ea 0x59c3a448378496 0x1adc35a483982d2 0x155c310c6211077) (w 0x20fe3f986b2907b 0x161a420c6d10d15 0x10f424345678ace 0x211629d83c29087)) (q (w 0x15522f6c5ed03b5 0x1e9c1e74847907e 0x9bc2d386068f4f 0x212640482510bf6) (w 0x212e0b382d90649 0x9c43ffc7ff0625 0x1fb63f686ca909b 0x15e2427c6b70d95)))) (q (q (q (w 0x1ecc36248518fda 0x1584176857904da 0x2156176826c90a7 0x215e17687ff04d9) (w 0xc4c3f2c7e50d8d 0x216e05680fc90b3 0x1202428c85104c1 0x1f9c34f485d82ae)) (q (w 0x197a3f3c50d06aa 0x217e36a865f8d6e 0x1adc3044861879a 0x161c13686098daa) (w 0x2196357859c90c7 0x1e72433c0070bd2 0x2194320486985e6 0x70a432c355000e))) (q (q (w 0x1ef42bc486b8036 0x21be128826090db 0x12aa438c6af0c81 0x94413648738a62) (w 0xb3416d81e290eb 0xb6e0c084ac859b 0x168a43bc7eb0b0d 0x14dc25445a38b4a)) (q (w 0x169c3298687077e 0x16bc36787b88b4b 0x1b3e2ba86c50d0f 0x198a43cc0430359) (w 0x21ee30686638cf2 0x21d243ec1810381 0x27c1e0487f85da 0x13bc29348818832)))))) (q (q (q (q (q (w 0xd72367c5610d9e 0x15842bc488389fe 0x116c17f8862910b 0x1ef424248878ac2) (w 0x1eb415a87428f7b 0x9b430285af0bf2 0xf542af828504a2 0x6b417084c1033a)) (q (w 0x18164088043043a 0x1814444c3930695 0x1bd426185910086 0x216642c85788c0b) (w 0x98c445c7f50625 0x130c302858e911b 0x21b643684808c0b 0x7de29681f70a49))) (q (q (w 0x163a447c5430ec9 0x21321eac55f07aa 0x1d140618251056a 0x9fc14285430e6a) (w 0x1644170821d035a 0x6740a8888f07aa 0x7dc282427f8086 0x22242c7484d8a4a)) (q (w 0x223e1e580431113 0x72610b81c90359 0x181413f84c3111d 0x9fe37a84c30982) (w 0x9c2302c7e50aed 0xe3c29647e590f6 0x17162d685c4911f 0x221e0ce8251110d)))) (q (q (q (w 0x1dc42a185450e6a 0x1c1a448c27f0a86 0x1fdc36548938126 0x15e429983c08fef) (w 0x16a42d586cb0cae 0x1eb42d5c5fd0c02 0x1a2fec753056a 0x201a2cec59f0b3a)) (q (w 0x1cc0eb459f8b5e 0xeac0fe81fb064a 0x149c1c783730a0a 0x92c2b7847b0a5a) (w 0x150426084c3050a 0x204404c88870bfa 0x19541e04073882e 0x98c365853b0b52))) (q (q (w 0xf020fec5ab0af2 0x1b3a1d5c2650a76 0x14122d4c1ad042e 0x16be293852d06e6) (w 0x39a2fec45b0901 0x16a43b14655809a 0x9fc448841700e6 0x1bd426184c10086)) (q (w 0x26415a81fc80e7 0x16a61b4857484ff 0x183a2f1c5ad0bc5 0x6ac0f1460f8b5a) (w 0x1b3e04c88088caf 0x1d6a2d6c5ad0c05 0x219c0ed4603865a 0x16ae2d58262900f))))) (q (q (q (q (w 0xad404c88678a6a 0x17a40ed427f84fe 0x221e29c826c8bd3 0x22461e085330ae9) (w 0xd5244ac5310951 0xb1c0f146418c82 0x22662998578912f 0x169c32986c7077e)) (q (w 0x226e29f87608ca7 0x149244ec1df060d 0x24c385489f86e2 0x228e3f888549143) (w 0x1eda452c09904c9 0x226a453c0c305fe 0x264449407380e6 0x22a606182729127))) (q (q (w 0x39a455c5350b0d 0x1fcc2df48ad8f6a 0x16642cb8006915f 0x166617f88a88b2f) (w 0x17042f0c6a70bc1 0x22c620c84808b83 0x38a3f2c7e507a1 0x39a459c3c1115e)) (q (w 0xbac13948b5818e 0x22e61d688b2916f 0x216245dc25104e1 0x39a42cc56105da) (w 0x1b1c2ba48bd8186 0x25407445a78b4e 0x1ffe3ff88748d8f 0x22fe05e844907b9)))) (q (q (q (w 0x98c460c5350af1 0x231636885dc9187 0x1f923e9c2ff0fa5 0x94419d819d01aa) (w 0x1dec1d6873f0ef6 0x1cfe29f85430ede 0x6b4463c1dd0b5d 0x157c14481c91193)) (q (w 0x1304021873f07d6 0x14fc2a080730986 0xafc04f85aa8e7f 0x232e17588748b57) (w 0xf42445c88b04c1 0x14cc1e6487b90f6 0x225e1678896919b 0xd2c1ab838f1099))) (q (q (w 0xa242af854107d6 0x130c2608043035a 0x1ce39f856f00e6 0x85c2b785410b5d) (w 0x1304261807303ba 0x150446440738e7e 0x157c14481c90a7e 0x222210bc78707e6)) (q (w 0xa240d643d587aa 0x85c2c8821d07aa 0x8742c842178086 0x98a39fc043035a) (w 0x130c44448c98fe2 0x1ed407148898086 0x30c0a7809904e6 0x11bc39b87490ece))))))) (q (q (q (q (q (q (w 0xb842a1819d0b1e 0x11bc2c747b58b22 0x22243da86fb119f 0x130c39f8545050a) (w 0x130402183d500e6 0x181c46543d58986 0x1d8a2fdc5fb0d92 0x130c039821707aa)) (q (w 0xc9c1e442178982 0x13062f181c087ab 0x7f2261c4230b55 0x12aa2d5c2bf0846) (w 0x149a39fc2650a72 0x22a23dac52d06e6 0x87c0364889915a 0xc7c11e8896843f))) (q (q (w 0x108c3e748ad8646 0xc9412287a491a3 0x8fc19148d3863e 0x235e21183c091ab) (w 0x4160818105101d 0xf6226ec4dd0995 0x11a41ec48d988da 0xc940f9826a91b7)) (q (w 0x1e843f183c091bb 0x237e02686e08fc7 0xb2616482d503c5 0x18aa470c2470649) (w 0xc92315c64b0d82 0x142c407464b82de 0x14dc25e48e38a12 0x239e270855e91cb)))) (q (q (q (w 0x1e7a01cc03901f5 0xb3c47048e988ca 0x1a46353869091c3 0x123a475c3a3091d) (w 0x122a476c3a308da 0x1a2a477c4690862 0x1a4403468b918a 0x504081810100ce)) (q (w 0x239a033c147027a 0x213c35a406987e6 0x1ad62aa81418af2 0x23941e8484f8ac2) (w 0x23963d886b0918b 0x1552478c55507a6 0x23941e747df8fbe 0x23d61d688f38aaa))) (q (q (w 0x1e7242fc85f0f41 0xf8c1ee47df8fbe 0x7400f826a91ef 0x155441f83c0803f) (w 0x23e626a875c907f 0x23a2411c2191045 0x217e06a846510be 0x163a46ac7a511a9)) (q (w 0x86c2c848fb8a22 0xdce1b9849091fb 0x4122d1c5a3000d 0x51c08d811f00be) (w 0xc8c110852a820b 0x136c265411b847e 0x24061d1852c91ff 0x1892481c4930975))))) (q (q (q (q (w 0x124c25e46258c4e 0x2c00480ba920b 0x1a3e35b868e8177 0x1ade16b82cb03c5) (w 0xb7a483c09f11ad 0x1f8a0f0c1dd03c2 0x189c2e647e3875a 0x24262b085848b9b)) (q (w 0x242e2ac86210629 0x14d413782e10b25 0xd54438862c921b 0x7e40cc48718662) (w 0xf410f41f98046 0x87e06a88b6807b 0x1a2d5c09f0b55 0x166c00345a18b42))) (q (q (w 0x1fe2db807e800f 0x76a2cdc5e503b5 0x17ac0ed45b78bce 0x8562f8821483b7) (w 0xa6a2f2c6110535 0x185414d45e78c26 0x17ae31e83548537 0xd522f8c63f06a9)) (q (w 0x19141aa46118c86 0xd5632383548c27 0x1252201c6670805 0x19fc24a46158d06) (w 0x18fe34084948c7b 0x14f224ac67d0929 0x1ab429e46438d56 0x15b6361856c8a7b)))) (q (q (q (w 0x17922e5c6d10b95 0x1b242f345e58da2 0x100e36484028bcf 0x852321c6c90c85) (w 0x19e42e142158d4e 0x1fe33c807e8b87 0x16d22e4c6270b91 0x189c14d45b58c4e)) (q (w 0x166e35f859a8537 0x12522f5c6bf0bd5 0x1b042e844958d7e 0x1e36080068ba3) (w 0x17c22dbc6c10b6d 0x1b0431e45f18d82 0x16ee35785ba8c4f 0x18b22e9c6af0ba5))) (q (q (w 0x1abc31b462d8d5e 0x18f635786968c6f 0x76a317c6a10c5d 0x1a8430841db8d42) (w 0x18c633786308c23 0x193231cc66f0c71 0x19bc2d046458cde 0x184e33786128b43)) (q (w 0x171a2ebc61b0bad 0x186c2d945c78c36 0x186e0c0873e8b67 0x12ba323c83d062d) (w 0x207c130464d8302 0xad438c46678302 0x135c3ad466f8566 0x95412988068cf3)))))) (q (q (q (q (q (w 0x9a4131817f0cfb 0x20943d486668cff 0x1a0606a826e8ccf 0x183c137468385d6) (w 0x23a4350c6d70d2f 0x1a9e06a825105fe 0x66e0e981f30335 0x98a0e9c2ff0f99)) (q (w 0x9440f9c5571032 0x1ab631083128d57 0x155a357c2f30ab2 0x1afe17986ad8d5a) (w 0x1b0605580b50019 0x12b40f58369101d 0x144429346c38956 0x88418346c989c6))) (q (q (w 0x184a183c58f0b26 0x1e62368c46308ba 0xe8c243473f907a 0x1f32474c471103f) (w 0x232617582511192 0x1e64310c6210ab1 0x30c13747998572 0x24461828322921f)) (q (w 0x15d2489c629065d 0x1ea43dd84ab0a62 0xec41d78864922b 0x22be45783c6922f) (w 0x20943f9884504c5 0x7f643381fc9233 0x8f6122823d03c5 0x159a122c0bf0b39)))) (q (q (q (w 0x68c481444d889a 0x219e22784808acf 0x168a48dc369078d 0x39c04b8089018e) (w 0x224071491d81d2 0x1242d1491f817e 0x247648f891d0096 0x2fc490c25904dd)) (q (w 0x248e2f086b8817f 0x103443349258aba 0xf0429d826e924f 0x16fc2de87f30f66) (w 0x1862494c0c301c6 0x68c25e41db83b6 0xbfc22d85888c33 0x24b60d082709257))) (q (q (w 0x22d2497c2f90b0d 0x31c12248b58092 0x183c3e887c4818f 0x1212122c67b0ce2) (w 0x185c161467b882e 0x185e17083208587 0x1f161bc80250671 0x1612498c5650af1)) (q (w 0x1622499c2070412 0x164a49ac2070412 0x13445e49378f4a 0x39c01881c29273) (w 0x24ee2f185c50092 0x24f62f5869909ed 0x17ca49fc54b0ec1 0x192211bc2370b36))))) (q (q (q (q (w 0x13da2f9c3a10bd6 0x168c319464983d6 0x9c24a0c019065e 0x171430780e7036e) (w 0x250e29c84bc836f 0x2516103820504e5 0x15f24a3c20704d9 0xca42d2494983d2)) (q (w 0xaa4498494b89e2 0xe0c22785f29263 0x157435d87e9090a 0xd8444a8574929b) (w 0x544242894d09e2 0x1ea43dd86bb0fd2 0xe8244ac55d0d66 0x24e444a462b8c56))) (q (q (w 0x24fc35e85c502a2 0x54424048958aba 0x157435d87e9112a 0x253601984bc912b) (w 0x253e10482051205 0x2546025809701d1 0xf041e38329122d 0x2536018894c92a7)) (q (w 0x39c4aac5c50d79 0x17da4abc0c30ab6 0xd8419749598b3a 0x14b6288852c92b7) (w 0x12ba4aec4930951 0x1a724afc36706da 0xef44a049618bde 0x258e1b684a89283)))) (q (q (q (w 0x16524aac9550ab9 0x6ec4ab49658a22 0x9644a084ac8377 0x17140db80e30a72) (w 0x1ea4061895f1276 0x6ec2ad86bd0d66 0x25320dbc89502a2 0xe142c141bb8926)) (q (w 0x15da44ac4570906 0xc4a49dc4f303d2 0xb9418942e785ce 0x21cc49d42e58552) (w 0x6dc3ad487389e6 0x24ee00b81c2836f 0x71a4a4c1eb1291 0xc524abc1830096))) (q (q (w 0x2554071495f85de 0x157449181c692ab 0x3a42e081c69247 0x17062a8875481d3) (w 0x17062e08417127d 0x16924b3c13901c5 0x18aa2d2c36106ca 0x17ca315c95b06c2)) (q (w 0x30c138495b809a 0x12bc29c81b512d3 0x18ac4ad83650952 0x1ea435e860f009a) (w 0x171422788bd0d66 0xe0c35e85e312ae 0x1aec3f484850902 0x6de2e081b70aba)))))))) (q (q (q (q (q (q (q (w 0xe82254c5170b1d 0xe0c48e864f1272 0x1fa424284810b4a 0x1af435986bb0b8a) (w 0x5440db85c10aba 0xd841b287a2836f 0x1706352850c8b4b 0x6de33c81b70eb5)) (q (w 0x17b2173c2a905cd 0x1ac2315c227045a 0x1a1e2ae864f8d0e 0x187445ec7d10b0d) (w 0xfde1fb83dc923b 0xc4a0dbc1b70ebd 0x247418949398c4a 0x255e1d783be923b))) (q (q (w 0x1ff618a87fd0b11 0x91c4adc7a50b21 0x1a8e351850c92d7 0x134c2b383890979) (w 0xf6a4b6c1a30926 0x6da4b7c0bd0676 0x25442ce41b78a8a 0x21b245ac8b5123e)) (q (w 0x1a4a4b8c45b0ac2 0x181418946938c1e 0x167e2cf85dc8c0b 0x12024b9c5070b11) (w 0x10742404975882e 0x91c11f81e292ef 0x25ee0b5832492f3 0x25f630e87b304dd)))) (q (q (q (w 0x1fae24087eb0b05 0x21324bfc5610b05 0x18c094484d8a2e 0x257e115895e80c7) (w 0x12124c0c6770901 0x253c18a49838cee 0xbac137498585d2 0x18c434d49878186)) (q (w 0x644c4c4f50662 0x1e8a4c5c3c103e2 0x1eec3f984f10652 0x26360d781d08f47) (w 0x263e17481a504d9 0x168406381a704e1 0xf624c8c5ed0bd2 0x1acc2ac499388e6))) (q (q (w 0x22da4cbc7f3132b 0x25c1e348b78186 0x14cc35a4999865a 0x19d441d85548d6b) (w 0x131a4cdc4810ceb 0x85e2c084c5042e 0x1aea4cec2b50aed 0xeb441f499f8fd2)) (q (w 0x1e9416788dc9343 0x268e359855491bb 0xd724d2c51112d5 0x13ec29749a7874a) (w 0x120432d83ce9353 0x26ae20e899a8cb7 0xd324d6c5010afd 0x26be1ef83dd0726))))) (q (q (q (q (w 0x23844d8c7a5063d 0x19d633a88b09367 0x3f24dac0d50f41 0x196a4dbc0f7006e) (w 0xcc2436c86d0a66 0x15f24dcc5970c52 0x3543f147bd8f7a 0x26f6056800c9377)) (q (w 0x1ce2628073098d 0x14aa4dfc6b10aa9 0x270e27789c18736 0xc924e2c8770901) (w 0x12f20b5c16b047a 0x8fc18e423d8cc2 0x112c1d9865a847f 0x252418b4661881e))) (q (q (w 0x1f842c249c7856e 0x10041e049c98ac2 0x32c1e8440187f6 0x239647285589397) (w 0x8424e6c997077d 0xa84411421184ee 0x1ac24e7c325063e 0x274e2ac89d18f66)) (q (w 0x275e12889d584de 0x38a4ecc25104c5 0x5d424548af915e 0x37604080dc93b7) (w 0x1a0a4eec5c501c5 0x24407149df84a2 0x278e415826293c3 0x196a4f2c5190b29)))) (q (q (q (w 0x279e06a84550296 0x27824f4c7b1137d 0xea424649eb8186 0x27be238859493db) (w 0x98a4f8c4d70aad 0x1aec2ac49f3813e 0x27de16c857e93eb 0x9aa4fcc24b1095)) (q (w 0x9dc13549cf939e 0x27a44e549fb8326 0x27f640d826293d3 0x19924ffc99711ad) (w 0x183c34146978d2e 0x280e2d686889403 0x28161ee839307bd 0xbac06182450901))) (q (q (w 0x944487424582c6 0x282630787cc940f 0x164a4bec97d0625 0x8cc18a4a0b8542) (w 0x1ffe15a87fe941b 0x283e1f982870abd 0x281a508c2510c85 0x5bc2464a1385fe)) (q (w 0xf6402083dc942b 0xd1e1a383da8083 0x285e17581570629 0x124250cc03f07bd) (w 0x144410b4a1b874a 0x193e3278558842f 0x98a4eac53513a9 0xdcc2bf4a1d857e)))))) (q (q (q (q (q (w 0x12261d2848886e7 0x1e7250ec2511439 0x170c4fa47e18fc2 0xb444fd49f581ce) (w 0x28860a78312943f 0x280435e4a2385d6 0x1af406189dc9403 0x2a404149dd8ab6)) (q (w 0x11bc2434a2581b2 0x73c10e8322944f 0x188418b4a298476 0x28ae10c852a8c43) (w 0xd1e23680db068d 0xc42516c4690811 0x11ac2044a2f85da 0x28ce0ba848e9463))) (q (q (w 0x9ba51ac4eb0abd 0x9443ea4a3785da 0x28ee0bc84b09473 0x49251ec34d07b1) (w 0xc4a51fc167015e 0x13f42584a4182ae 0x291615986be9487 0x12a2523c35908f1)) (q (w 0xad41894a4988e2 0x293604c87c09497 0x21361ab83a31099 0x218a527c7c904e1) (w 0x158442b885308fa 0x8e4401486385da 0x6ac11d81d49007 0xbdc17e880e94a3)))) (q (q (q (w 0x105c2b087ea94a7 0x23c05085a28fd7 0x194e20b865294ab 0x2782516c42f1459) (w 0x19f413149e1828a 0x295e15e85788cfb 0x174c06b892d0311 0x29662f685e90b42)) (q (w 0xaf413081ef0af9 0xf4252dc7bb104a 0x183c3d88271006a 0x297606b86bd0d62) (w 0x1e8252fc4550f41 0x1f3406a860d0cc6 0x143634f850c94c3 0x23d2531c33b07a5))) (q (q (w 0xbcc1894a6588aa 0x29a622483ce94cf 0x29ae1d4817300e9 0x26fa536c46f0b25) (w 0x274413849bf8f66 0x274c1384a6f8ab6 0x29ce288859094e3 0x161253ac5b3009d)) (q (w 0x5d41914a778c12 0x1584229858294f3 0x1f3e20b87ce94f7 0x225a53ec4f50aed) (w 0x23564d988e111aa 0x238626383950695 0xf524d9c3f30abd 0x20944d143d5810a))))) (q (q (q (q (w 0x29fe40d82609347 0x1242540c5190d6d 0xd8c21543918722 0x85e27082168857) (w 0x2a0e2b086cd0af1 0x3f2431c2b510c5 0x21d2542c28300ae 0xe942974a87937e)) (q (w 0x10f41b94a8989fe 0x5cc1d4848e86e7 0x2a3616c88289517 0x4a41e4854d0f89) (w 0x2a3e288834c8f8b 0x6ea482c4d11209 0x138c52841bb89a2 0x28fe1688a3e94a3))) (q (q (w 0x26ba3d1c41f0f45 0x54c4af400b8016 0x2a461d189a692bf 0x159a439c1e710e5) (w 0x107c4a5456789a6 0x169620f85a49297 0x2a4e26a84d70f11 0xb6a54ac1811039)) (q (w 0x23e439042db8926 0x237e46f86f4952f 0xa4c03b894d100d 0x7041328261040e) (w 0x178c2d6887504e2 0x2a660d182510c1e 0x2a640e081e904c1 0x68c12885e30b5a)))) (q (q (q (w 0x84c2cf81c09533 0x159c0d184d3129e 0x253403b85a08b3f 0x99425682710032) (w 0x177441287a90f66 0x60424982510bbe 0x9924a7c1a309a6 0x9442d68a990022)) (q (w 0x158c1d8853c9533 0xda432485a1065e 0x12b425586c3002a 0x7040168a990d12) (w 0x18c434c894f0386 0x12f44b685ed0b36 0x167c24981a309a6 0x14f22cfc18104a2))) (q (q (w 0x14f21dbc56b076e 0x18b42b2832f122e 0xcbe1b48641127a 0x14f42cb83af1225) (w 0x167c197856b076e 0x12b4255836903d6 0x7044b68a990d12 0x134c25e81c3005a)) (q (w 0x992197c4930346 0x110438443b7830e 0x1ecc3d88a4e8ad7 0x99450184ac8c93) (w 0x244e1fa848a8d87 0x1f0e07187c30f41 0x14ec2bc87f711ad 0x256411a47f78a6a))))))) (q (q (q (q (q (q (w 0xa4c14a826c927b 0x221e44384ba929f 0x3924acc209040e 0x10f41ae4a038196) (w 0xfa45454a4f885e 0x3041e74a8b88de 0x2a7606c800c9537 0xe4c4184a9f81b6)) (q (w 0x12121c9c3df07ba 0x9ba418c555133e 0x30c4cfc55b13a2 0x33c12c82709543) (w 0x107c2d483be9547 0x28a552c7bb0fe6 0x62a553c5970b72 0x2a407b4aa983ce))) (q (q (w 0x5d407e4aab81b2 0x92c0e64aad87de 0x116c22a877c955f 0x119417f87a69563) (w 0xbfc3ef4ab381aa 0x52c0aa86da956b 0x218e1288862956f 0x2a9a1c8c3910915)) (q (w 0x2ae606580cf01ae 0x123255dc46f07c1 0x186a55ec3a5087e 0x1af435985ad0f52) (w 0x156230dc0990ab6 0x10c1ed41418282 0xec1ed4abf807e 0x11741e74037806e)))) (q (q (q (w 0x18ec1a143db818a 0xb404b8ac18b46 0x2b0e48f80e701c6 0x1c04b832b0785) (w 0xd41a186350be2 0x2b0c09a8273017e 0x17143f987b11396 0x1acc358845d0c1e)) (q (w 0xeb42ad88f50d7a 0xd8c240432b818a 0xbcc51043638906 0x22ac0ab888c9443) (w 0x6a2561c2f308b6 0x168a2edc5a10bb6 0x22c09e813f005e 0x4fa089c09b0226))) (q (q (w 0x2954083813d005e 0x19a4089842b011e 0xe141aa85eb0b8e 0x172c240848306c6) (w 0xbe31187e90c3a 0x203a083c40508f1 0xc4a089c5f30462 0x161c2b48ac3005e)) (q (w 0x16240ab879d089a 0xd52017c45b05e6 0x24e436b413d94aa 0xbe0ab82f3005e) (w 0x144202c5970b61 0x6242d085d48857 0x171e06587c288f3 0xcc321825d154d))))) (q (q (q (q (w 0x6408b849d00ee 0x15e42ba83cd0f42 0x1eec32f83c1077e 0x29ec36986d50fe6) (w 0x114c1d685610fd6 0x172e0ae897684bb 0xd72311c2c90c95 0x29dc43a4397872e)) (q (w 0x192e0d2850b05fa 0x9443e1c18104c9 0x24e654085908fd7 0x25de0ba83e90921) (w 0x109e2f58669084d 0x984131801708f1 0x29de1c78a8e88f3 0x230a540c077154d))) (q (q (w 0x1eec4128423013e 0x27ce15989f29187 0x9ba547c41710b9 0xeaa561c2510196) (w 0x1af435985ad0fe6 0x282435e43ab8ab6 0x2144044a098aaa 0x2b1e26d84c6958b)) (q (w 0x2b2632086370685 0x1af2565c0d511e9 0x21d2260c9f10982 0x68c4544acd8346) (w 0x1e7422f88e29153 0x68c0e248e38b0a 0x2b4604c80e4959f 0x98417b81f10b3d)))) (q (q (q (w 0x1ecc4128251159a 0x1ea425585dd1082 0x134c24981810bbe 0x177e05a8aac8bbb) (w 0x6040d185dd0381 0x2b562b0857495a7 0x272a2e0c5ef0b81 0xf3a56bc2710a76)) (q (w 0xfc01c4ad9819e 0x7b40f884aa8073 0xa9c15885ee807f 0x1fd63fa831095b7) (w 0x9fa569c4d315a5 0x10451e4add882e 0x68c4a1885495bf 0x1ac442086bd0c1e))) (q (q (w 0xd042d1863a9287 0x1016202804e8c77 0x231619f80d71189 0x2b862b184110ae9) (w 0x240a50cc0431431 0x15da345c87d0d16 0xad401749038ac2 0x2b9605880f695c7)) (q (w 0x1f1c350c7c90d41 0x2b9e3f882608f93 0x2b9a574c18104c1 0x21c4c84ae78302) (w 0x982576c09515d7 0xcb42564aef84a6 0x6842ce41838306 0xfec2ba4af18bd2)))))) (q (q (q (q (q (w 0x3242d14af38ac6 0xac56b40c18182 0x168a56bc0cb005a 0x16dc2ec4af5806a) (w 0xeb45524af78352 0x2bee01083c895f3 0x2b3257ec40b0915 0x183c4ef4aff85fe)) (q (w 0x156a581c6bd1603 0x79c1304a019402 0x1f443d88ab2960b 0x12ea559c55d0d62) (w 0xe144074b078a62 0x2c2e0d08aa69613 0x21d2532c0d514c9 0x12ea586c3110366))) (q (q (w 0x1ab2587c20b0426 0x27042414b1182ae 0x124c54c81c29383 0x59c5724a998302) (w 0x2c4e050859c95cb 0x2c5602480c901c9 0xb458bc0350389 0xcfc1e84b198686)) (q (w 0xefa58dc0c10b46 0x12ea4b1c32912c6 0x1aa225dc5390a1e 0xe244bf43ff87fe) (w 0x10a21c4c461079a 0x10a2308c6110cd6 0xf3406084010cda 0xd9c35887b107a2)))) (q (q (q (w 0x1fcc1d683c10786 0xd4c2144b1d8d66 0xf440248b1686a7 0x23d258bc0c10b46) (w 0x158c0a048f5818a 0xd52590c411163f 0x13cc2bb4b2387b6 0x68c5518864964b)) (q (w 0xd9c1968ad71592 0xf041e18a030802 0x1fcc35e85c50c1e 0xeb44e583870d66) (w 0x1ac43d880cb0f42 0x10fc1ae4b278ab6 0x17aa595c4311653 0x2c743348b2d870e))) (q (q (w 0xf0c1b384010852 0x1acc3f983ad0782 0x168c02480e4963b 0xd40e140c18182) (w 0x32402483d1165f 0x2c6c4b18b228093 0x1ea43f98b238926 0xeb44e583870d66)) (q (w 0x1ac43d880cb0f42 0x2c9c04480970ab6 0xeb44e583870656 0x1ac43d880cb0f42) (w 0x5340284b278ab6 0xcb456b83550b66 0x1f04501840106ce 0x272c1c383c10786))))) (q (q (q (q (w 0x14606587a1075a 0xeb44e583871645 0x16ce3d880cb0f42 0x2c8e0b784411225) (w 0xeb44e583870655 0x1ea404b80890b66 0x171435987f300a2 0x32c3d086bd0c1e)) (q (w 0x2c9c2ad86b10f62 0x19a633484288b67 0x203c34c856514f9 0x19a453ec4110bd6) (w 0x12c43845eb8bd6 0x3141e880e5070e 0xf041e1840106ce 0x1af42e285b3075a))) (q (q (w 0x1ac43d886b30fe6 0x122334c8f50ab6 0x175c58b85a31552 0x175e17685848093) (w 0x68c5678aa90385 0x2c5e2d08ac10baa 0x1c4c3bf8b230f19 0x9c417d84ba964f)) (q (w 0x183c19581a31152 0x178c02486a51082 0x1ac43d8825b0d7a 0x712024c3ad0ab6) (w 0x12225dc1c31552 0x2241e8838708ca 0x156c35887b1012e 0x23d433480c5075a)))) (q (q (q (w 0x544dc40498b66 0xe1c00a88708b67 0x1004334c3d101ca 0xf041e183670f42) (w 0x2aa606286a5875a 0x9a2024c0490e41 0x2cc630d81810ae6 0x7a40edc1db0589)) (q (w 0x1ec40658668858b 0xf041e183670802 0x1a7427b4669875a 0x9a412a803f0182) (w 0x186c0c0849d114a 0xd9c3d485ad0e66 0x19a41d683c10786 0x1af42e286b30fe6))) (q (q (w 0x1cca060c55b0d62 0xf0433480c11662 0x1af42d685c5075a 0x156c35886b30fe6) (w 0x1cca060c8f50092 0x12406084f78132 0x254409980e48183 0x23d406080970096)) (q (w 0x3062ad86bd0b8a 0x1af42e2860f00a1 0x1c7404c86b10f62 0x1242ad86b30fe6) (w 0x1af42e28aa90182 0x1c7404c86b10f62 0x156c35987f30182 0xadc59240498092))))))))) (q (q (q (q (q (q (q (q (w 0x13264b984c88c37 0x104440782a90bd5 0x68c43589b88bd7 0x4449d45b38b66) (w 0x4400b81c68cd3 0x8a611485e8838f 0x21ae0bd82b104d1 0x1012452c569125d)) (q (w 0x5ec3df407180e2 0x161a3dfc18104a2 0x131247ac5690526 0xcc2497c4db0a22) (w 0xd9c214866b0c5e 0x18be309863e8853 0x21c4314833d0929 0x10a42b886a90662))) (q (q (w 0x1044320449586ce 0x8bc114466b883e 0x8be2b587488453 0x8a410284050385) (w 0x2bba2b5c59d0bd2 0xabc2bd493b855a 0xd3c1a942af8aca 0x1c603881c486a7)) (q (w 0x4ae098812b0bc9 0xf041e183671371 0x2840bf880892a3 0x2bbe10385e892e7) (w 0xa6613682990d51 0x253c13682970239 0x1014037822904ae 0xdac5608b170346)))) (q (q (q (w 0x16741de89b9069e 0xa5e29a857480df 0x9e4135434f84da 0xf440168b2e929f) (w 0x33c03f40d381a6 0x1aec08a895100ff 0x9441318a5d12e6 0x1acc3f983ad0782)) (q (w 0x2c5e2ad86bd0b5a 0x2c5c214845110e1 0xf041e1840106ce 0x16b44b986b30fe6) (w 0x10a61d6855b0d7a 0xf4413881a31581 0x9441d680d508c6 0x2c963d88b17811e))) (q (q (w 0x2b2c21486b10c1e 0x297435e85ad12e6 0x10a61d6855b04a2 0x10a40c08b251011) (w 0xeb4128897314ba 0x16b430786b11596 0x13d2214c55b0d7a 0x2cbe2be8b2586d2)) (q (w 0x29f2563c511158d 0x191a53ec41f044e 0x29f4598c311026a 0xf4406789b894fb) (w 0x98c20b841f092a 0x1ec41e083c30802 0x25cc35987f3120e 0x297435886bd0b5a))))) (q (q (q (q (w 0x12561d6855b04a2 0x19aa25fc1a3097d 0x12524dcc59d08c6 0x1ec43078acb162e) (w 0x1af42d689730852 0x156c1288a5d0d62 0x81c43a4495875a 0x16842f6819f10fa)) (q (w 0x98404782ad057a 0x297424a81811012 0x16b4214825112e6 0x156c35e860f0bc6) (w 0x244c37d4429875a 0x406080807e892b 0x12ec19886310ba9 0xe1c1e880290062))) (q (q (w 0x600088710002 0x175622e846310ca 0x87c1e881a31591 0x18c61d680d508c6) (w 0x4062ea82590201 0x183c10f81a10c61 0x100435887b10d7a 0xeb41e083c306ce)) (q (w 0x18c62ad86b30fe6 0x18d400185b30685 0x430885f10202 0x178c06a846307a2) (w 0x1aec35887b10d7a 0xf041e183670802 0x156c35987f3075a 0x40606789208007)))) (q (q (q (w 0x1ce43a08ac70e75 0x21f600c8ac08be3 0x9e40ba88dd063d 0x25ce2a587329243) (w 0x6740d18ac70f21 0x2cce4b98760962f 0x68425dc02d0975 0x68425d83d0966b)) (q (w 0x12ee2e8800701ae 0x1d0259bc4291665 0x79c11b4b398a96 0x95c2e989450452) (w 0x29740698b351632 0xeb425d863510fa 0x1ec435e85e30c1e 0x1aa2114c0190d62))) (q (q (w 0x95c14c44bb84ae 0x2a8c33480a28533 0xc8c10d889690fb 0x86e13c81751242) (w 0x9e40ba82d1063d 0x243438187870e36 0x243431386a8921b 0x4041a182e10c6a)) (q (w 0x8a4002808d00f2 0x119435e860f0892 0xf44565874308c6 0x156c35887b101aa) (w 0x3042148a65075a 0x6742f8490d8362 0xf44114890d1546 0xeb406a846508c6)))))) (q (q (q (q (q (w 0x1af430784291596 0x8a62ad86b10f62 0x2b2225dc5650975 0x19ac2dd887d0342) (w 0x2ccc1e88423083e 0x30421480d508c6 0x1ec435e85e30c1e 0x8a41df83fb0d62)) (q (w 0xeb42ad86b30fe6 0x1c42114c1b11596 0x16522f8c16702ea 0x1c210dc8dd0436) (w 0xdac09a813b00de 0x175413983d106c2 0x172456583ad01aa 0x178c3348aa70b6a))) (q (q (w 0x23140d884290182 0x2a8c35887b11082 0x156c35e860f0346 0x19a45538423077e) (w 0xeb40d18aa3118a 0x8a40d880c10852 0x1fcc35e85e30c1e 0x1ac442087b10d66)) (q (w 0x1be2148b330ab6 0x96403f81370201 0x42d98ac8826f 0x178c2148acb075a) (w 0x156c35887b10d7a 0x35423183d1026e 0x1ec435e860f0d76 0x2b2c20083c30d62)))) (q (q (q (w 0x1acc3f983c1083e 0x603783ad0ab6 0x2b2c00084550005 0x2cc2000c06f0852) (w 0x18fa001ca7d045a 0x62c35481c1096e 0xaa415b85710c56 0x19ac30985d30006)) (q (w 0x2a0403c83d1070e 0x30421483ad154e 0x1eec35e85e30c4a 0x156c35887b10d66) (w 0x6c456583fb0002 0x118c2f54003883e 0x1be0e38227045a 0x2c2a03cc7990001))) (q (q (w 0x64175821f0202 0x30421483ad077e 0x1acc3f986bd0c1e 0x1e40d880010ab6) (w 0xc0d0821e826f 0x42ad86bd0c1e 0x107c037813700f2 0x178c5658079026e)) (q (w 0x156c35987bb0d7a 0x17b2001ca650002 0xc318406f85d2 0x659b80011596) (w 0xb0a001cb170f19 0x117456440798b36 0x183c0028aa30346 0x27c4359894b0d7a))))) (q (q (q (q (w 0x4de56583870002 0x9cc0be8aef0389 0x684069802d04ae 0x28c55385bb14ba) (w 0xcb455c83d1026e 0x10a41d683c1077e 0x178c30781b10182 0x1ec435987f30d7a)) (q (w 0x4de00089f10d62 0x2b2209dc2f5101d 0xf440c5c1a3070e 0xeb400280cf1546) (w 0x1acc4a586bd0c1e 0x44f886b10f62 0x26e2067cacb07f6 0x178c56583ad01a6))) (q (q (w 0x27c435887b10d7a 0x41968137019e 0x33c4dc8aca838b 0x8a6000832d026e) (w 0x9cc1c382fb0275 0x8a406b81a107a2 0x183c1d681c502fa 0x1ec4359894b0d7a)) (q (w 0xfec00089f10d62 0x1a020e2cacb026e 0x252c35e860f0276 0x118c00089f10d66) (w 0x14e45538669033e 0x12bc25680d309e6 0x1af42f180c10852 0xfec35887b10f52)))) (q (q (q (w 0x4dc06781b11596 0x1fcc1d681c50786 0x8a600089f10d66 0x28c1e88b2d0b71) (w 0xf0c11480171572 0x4dc1fd80cf038a 0x3042148acb075a 0x1acc4a587f30362)) (q (w 0x44f886b10f62 0x17a40cf84c08147 0x13cc25d80cf8ad6 0x1af42f186b1093a) (w 0x33a09bc59d13e2 0x16744f886bd0bc6 0x14c4160857a819f 0x4dc15784ab019e))) (q (q (w 0x1ea435e85e301a6 0x1ac43d886b30f76 0x2bcc32040cf93e2 0x2b2c4a587bb094e) (w 0x23404e80cf0b3a 0x1acc3f983bf11ae 0x304051842313e2 0x34e00083ad0362)) (q (w 0xd3a09bc4230af9 0x45c08c8071040e 0x34c1c1838d026e 0x2b2c2ce85e9033e) (w 0x1af42da85e30c1e 0x1ac424f84bb02fa 0x23404e80cf094e 0xefc0d880c111ae))))))) (q (q (q (q (q (q (w 0x28c21183ad0fe6 0x44f886b30f76 0x1c414b8a5c80e3 0x23404e80cf094e) (w 0x28c21188d7077e 0x1fcc0d880c1075a 0x44f886b30f76 0x62148733127e)) (q (w 0x12600080490ddd 0x2241948b1b06a9 0xeb44cc83c1077e 0x22628c889680e3) (w 0x274046833f0b39 0x1ec41e0864107a2 0x1acc35887f31296 0x28e06a855b075a))) (q (q (w 0x1bb405188fb0dfd 0x1bec38088d502de 0x28e00087f90de6 0x306168816f0421) (w 0x1fcc3d880710655 0x1c62ad86b30d62 0x118c22a84490146 0x1c438140a388ba)) (q (w 0x28e231845d0146 0x145c067c43106b9 0x1bec24a8abd01a7 0x1c0c04c883e822f) (w 0x4f41e041198e82 0x297435987f31296 0x1bc409ec2510aaa 0x117403883ad0e02)))) (q (q (q (w 0x1c9a051c0a308c6 0x94452e41c58436 0xc7210dca550423 0x5d43ac40898112) (w 0x8a600087d911aa 0xc94116c2cf0f49 0x225c4d842af8646 0xabe15782390482)) (q (w 0xeb4396813d0e39 0x211c483413d8002 0x11541d688350be2 0xc9416a87a48587) (w 0x1c44195c24b0646 0xeb439b883f013e 0xd8604f870a869f 0x92c311836b8e66))) (q (q (w 0xd3c1258323060a 0x11541d682c3107e 0x1174114813d0ec2 0xa0c051845508c6) (w 0x11540518229027a 0x1d0c3b1845d08c6 0x1dfc50f87108147 0x4f604286fb0126)) (q (w 0x1c4a114c54f0df9 0x30411480930a9e 0x11540518049027a 0x1e92060c3ad107e) (w 0x13a42ca852709fa 0x1bec0b781170496 0x1bf4378809f0dda 0x11242a983cb0772))))) (q (q (q (q (w 0xeb408c84550092 0x1e9208bc0a30182 0x46618f83250482 0x20fc06084f7022d) (w 0x439040c1875a 0x5d42a7877e822f 0x4f622a828311aa 0x8a641a809f0be1)) (q (w 0x73c3648055035d 0x63c27e81cf83ae 0xa0c39c84e90f4a 0x73a161c3050496) (w 0x1c4c0c784fd09d2 0x92c14182c90f4a 0xc8c161809f060a 0x92c22a8229064a))) (q (q (w 0x30408b813d0506 0x63c521413d8146 0xf2c55841cf89d2 0x64c51488968587) (w 0xd3c5048740869f 0x5d4191832505c2 0x92c27482c30f0e 0x28c09e878f0506)) (q (w 0xeb441f80c1022e 0x117403840a38e86 0x1cdc591889280e3 0x118c03840c18772) (w 0x26406040718dea 0xb4c4fd8b268183 0x21437a80930182 0x115441f856f0772)))) (q (q (q (w 0x11242a983ad0796 0x12603880490146 0xb2c3d288030645 0x8a4038c11905ae) (w 0x1c209ec2830a96 0x4f441f422982ea 0x1241d68455022e 0xa8440141178146)) (q (w 0x1104425831f024a 0x2ce404f871b05b2 0x1e1c0ba8283010a 0x45c39782c3107e) (w 0x28c00083ad0092 0x124c25540498e86 0x45e1d6821a8147 0x98209ec2b50af9))) (q (q (w 0x2bd41e8421b8a6a 0xbac06a821f0202 0x87e231845d06aa 0x1ec435e860f0092) (w 0x1fcc1df80190d62 0x26841d685550d66 0x2be429a86828587 0x183c02482c30ec2)) (q (w 0xb0e2aa86b30d7a 0x98423c81e70621 0xe3625b81a8869f 0x100615382b10bd9) (w 0x10a637d80990e6d 0xb0a22ec21b0af1 0xca410f449d8a96 0x1ce404c86fc843f)))))) (q (q (q (q (q (w 0xeb410f8738896f 0x1ec435e860f13be 0xf041df80190d62 0x12742ad86b30fe6) (w 0x1652024c3ad0092 0x151c161421f8a0e 0xeb44f440498092 0x25c56b85a28587)) (q (w 0x3543e080e7123e 0x25c02886a4877f 0x40413980350b3a 0x1fcc3d883bf026a) (w 0x1acc358860f0b8a 0x4161855b0d7a 0xaa4407409781aa 0x242c356822b0462))) (q (q (w 0x5b437986d905d6 0x1bec24a814302de 0x154c1e583b9012e 0xd54320840b0892) (w 0x1241fd841f08c6 0x8c404b86ec8463 0x107c231864106aa 0x1e3204bc04907f6)) (q (w 0x1a0c29c89630a9e 0x183c1d6816f0ea2 0x1acc3d487f30d7a 0xe1c30889130ab6) (w 0x1c043c287190586 0x154c1e583b9012e 0x1241fd840b0892 0x32c0a28954812f)))) (q (q (q (w 0x25c21187010126 0x24e22a854b0092 0x273a04bc1c50e3d 0x7160578a3f05a2) (w 0x1ab44af82b70bd9 0x1af4312841f0da2 0x1d62118c1530ab6 0x27b436e42c388aa)) (q (w 0xbac34182570462 0x1af4307840b0892 0x25a1dfc0010ab6 0x2bc0b483bf101a) (w 0x108c22480010e0a 0x8c415486ac812f 0x5cc38486db05d6 0x108c0a1817502d2))) (q (q (w 0x9f40e287428553 0x27b437041c58816 0x183c34182570462 0x714175855b0d7a) (w 0x102c1548455012e 0x12404982c30892 0x24fc02484230e16 0x11c07340938e66)) (q (w 0xbec15e813a812f 0x183c08b87cd0d56 0xfec1aa85550d7a 0x118c0498049083e) (w 0x1460288aa88277 0x2c7419685470efd 0x1fcc1d683c30f0a 0x27820e2c55b0d66))))) (q (q (q (q (w 0x17140e28231818a 0x1bec214855b0d7a 0x4ec049825b08aa 0x20e41418070838b) (w 0x1e1438886830e92 0xaa635e860f04a2 0x1fc2ce84630c81 0x98c1e1801b022a)) (q (w 0xaa404f84211012 0x1acc35d85ad0fe6 0x155410882510d7a 0x4ec0e284550e4e) (w 0x1241fd8001075a 0x173c0c441c58126 0x5d40b487088553 0x17641c686a88587))) (q (q (w 0x23c08b80070ada 0xbd41b383c30142 0x184413883d105f6 0x4ec23180d50f9a) (w 0x11ec02483fb0002 0x9441d68211038a 0x1acc3f986bd0c1e 0x24c2aa86b10f62)) (q (w 0x1aa424f8188800f 0x168c2cb856d0b9e 0xaac08a82bb00fe 0x202413183c30036) (w 0x1fcc003809f0846 0x1acc35886bb0b5a 0x155410882510d7a 0xfec00083ad0126)))) (q (q (q (w 0x656587630092 0x100a003c3950b1d 0x89441040498ac6 0xac40c2826080ff) (w 0x5a40b986da8127 0x45e10581a8822b 0x14209dc0c50de9 0x183c2e287f30f62)) (q (w 0x5ce35e86b30d62 0x982000cab30001 0x24cc18841c583de 0x23c05088068423) (w 0x1d844fc870a871b 0x7a458243958e86 0x1af430781d2877f 0x139447084ca8807))) (q (q (w 0x10a60ab865a8843 0x131a231c3670c21 0x43af44958a2a 0x127e06a8a5e893b) (w 0x10a211ec23d1395 0x1652214c0d508aa 0x1a92044c24b0112 0x18343f985c30cc6)) (q (w 0xfcc51a44bb8c0e 0x13de2a2849c8983 0x279a28ac5410eb5 0x15b63bf856b8832) (w 0x16122b8c85f0ec5 0x13dc399457b8a6a 0x66e0cd81d489ef 0x176a2cac20f0b09)))))))) (q (q (q (q (q (q (q (w 0x5b44f645a38056 0xb3611082cc8b67 0x16ba2dac44911f5 0x16ee16482d50a32) (w 0x173e0f186570929 0xf32108c2f10421 0x16b41a745d38676 0x6c48c45d58c4a)) (q (w 0x984253813c8bd7 0xad441287bb0ca6 0x10a2308c251082e 0x13943ae4429882e) (w 0x18fe22a885c8c63 0x298232bc82b13e5 0x1e1422a865b85d6 0x107c208880e8d03))) (q (q (w 0x1b264b084f48d4b 0x195e1288657120d 0x15d423f85071385 0x1b462b0845314f6) (w 0x2322260c2890981 0x1bd236cc099056a 0x38a36dc49d0982 0x1b643a146dd829e)) (q (w 0x27ca36cc4f70db6 0x1ecc4ef46db904a 0x3140a780e30b7a 0x1d44380872d8132) (w 0x127427b84c10db2 0x53c17587b68db3 0x18fe339863e8e6f 0x1b641d684290eb1)))) (q (q (q (w 0x1b6434047b78e86 0x1a063db84f70ea2 0x16ba195c16f0655 0xb2408c46d98442) (w 0x1ede1428a348233 0x43ee849d0d02 0x59c16483248fb3 0x4660b381188ff3)) (q (w 0x1d8a12ec41704b9 0x141c12e880d842e 0x976318875d00e6 0x1b1433886d30da1) (w 0x18c62b086a90c86 0x1c2c0b385bb0649 0x115406a87e3013e 0x92c12886310ec6))) (q (q (w 0x125c14283ad09d6 0x97612e8493082e 0x46418282390645 0x1f6412e86f48233) (w 0x8e624e868109ee 0x188c19181dd0db1 0x4d43d0425d82de 0x183c0658ac3149a)) (q (w 0x19443d886590b8a 0x19642d687ac8647 0x9743858907057e 0x13ac12583ad0eb2) (w 0x50c453425d850a 0x127412e86808b77 0x97627b8239092e 0x97420b83230781))))) (q (q (q (q (w 0x13dc1d682390132 0x8e428a849c8473 0x59c08c42398ec2 0xcfc19e88648233) (w 0xc8e36d860684bb 0x1f9227bc6970f41 0x28da19fc1a7067e 0xb8c037462384a2)) (q (w 0x18c622a89ba80df 0x7b40ed46718832 0x1a5e06286dc8d03 0x8e232dc4490cb5) (w 0xcba11cc49d0a7e 0x5fc3df46d19082 0xcfe06b833e8db3 0xf0236dc2ff09ed))) (q (q (w 0x178c36846dd905a 0x60425586890d0a 0x25aa342c2510926 0x1ecc14c45218a42) (w 0x1b4616987328533 0x1b6a0b0c1610ca9 0x14043d2465588ca 0x1b3c25283c28db7)) (q (w 0x199432e85ad0fe6 0x2641d680cb0f42 0x127629f849c894b 0x94432ac0d50ca9) (w 0x1efe29f875e8cbb 0x144453986db0a4d 0x197438186db934a 0x1f6624e84cf0dfe)))) (q (q (q (w 0x208639384d70efd 0x20ae26786db0ec5 0x1e02416c5471525 0x1c540ba809f0ce2) (w 0x1cac141811900e2 0x19744158793105a 0x1c63df849d0fb2 0x152c39c84d70e39)) (q (w 0x1c43df849d0a8e 0x1c1c2b58834893b 0x1bc4141884b064a 0x1c42a5824b075a) (w 0x1c603886d1093a 0x1276415882d0e55 0x15ae1e58ab11369 0x17843488183065d))) (q (q (w 0x124c303860b0f52 0x279a338c2510302 0x15b438946f1875a 0x212c19281750a8e) (w 0x1c8414183ad0496 0x426a84d10dea 0x1bb22b6c0710f7e 0x27c4fe4707900a)) (q (w 0x1c1e15282510e0e 0xb642b783950e09 0x15b416c8706872b 0x1c43df800109aa) (w 0x1adc40188168e0b 0xb2c37787030dfa 0x1ca440b872e8ddf 0x75c0bc88088e0f)))))) (q (q (q (q (q (w 0x47c03081048e3b 0x1c7402c8ab70dc2 0x16b42e487b10f36 0x106444086590ca2) (w 0x27c00084cf075a 0x8a43b141058406 0x25e438381050eb2 0x426884d5099e)) (q (w 0xb6416582a50d6e 0x197438286ef072a 0x134426a84cf0ada 0x1ccc03887bf0002) (w 0xa3a038c56d05a6 0x1e2a082c25b0362 0x23943d0411f8a8e 0x6c424e84650196))) (q (q (w 0xd72114c00109aa 0x1974399428f8746 0x1b6c3a042cb8a96 0x133c26884a50e76) (w 0x50c30b43958002 0x32c12885c709ee 0xe542a38739096e 0x1c842a5824b01c2)) (q (w 0x302165c2290596 0x5cc2ac40c181c2 0x8a41e584550182 0x14fc03882cb0892) (w 0x142060c54b0f7e 0x1ecc3d885c31066 0x1ccc3d685f90c02 0xa9416982d91126)))) (q (q (q (w 0x1c43df80c10452 0x13843af40518e86 0x306085840880e3 0x1a12085c2510db9) (w 0x134c051417389a6 0x8a62d6886e8147 0x3a2165c39d0905 0x1002026c04d02be)) (q (w 0x5a424840e98b42 0xa7416e415f87e6 0xb7612889f285b3 0xf821cac17b04c1) (w 0xd9c4a0440988e6 0xb6e26982da893b 0x2b3a1edc3b307b5 0x9dc15744a589aa))) (q (q (w 0x4661418118855f 0x22225bc4230fed 0x30c39b408984ee 0x15b60d2895889ef) (w 0xcba2e3c4d30d15 0xafc461432f8302 0x196626986708c2f 0xcba338c2891365)) (q (w 0x1e52342c8410bc2 0x1a4c25e468b8fa6 0x1ade0ac80e28d27 0x32c11e85390fc9) (w 0x1b7645086f4847b 0x1c82377c2ed0b11 0x23944da47058cf2 0x174c26247078892))))) (q (q (q (q (w 0x89451745d38892 0x14442e988fa8e3b 0x156435887b10ec6 0x1efc00084cf075a) (w 0x1ce4268873a8ba7 0x1cae58185588e53 0x14400085d30e52 0x152c2a387d30f7e)) (q (w 0x1d6c268875c80a3 0x1ca62a187548ba7 0x8640f1472f8ebe 0x10e4220870c8433) (w 0xaac15d85ec8873 0x7b41498af68577 0x280c4ec820b15ae 0x16b43d88ac304e2))) (q (q (w 0x1af4358860f0b8a 0x32c128881d0ab2 0x100e20185588e6f 0x35c138803507a5) (w 0x1cee19386668e73 0x9440c0817b14b1 0x1e2e12889868e83 0xd661ab835908ed)) (q (w 0x2921d9c3b3079d 0x2b6223bc5970b72 0x67c43a479b876a 0x35c49647bf85fa) (w 0x199c1ea82688fb3 0x22c04d85a087ab 0x100c3b846678576 0x1442a487350eda)))) (q (q (q (w 0x10e41c8835c8807 0x10e615282b306e6 0x100a39ac7f515d1 0x94457444038a7e) (w 0x1fde57387cc8feb 0xa0614382810e61 0x1a443e1809b065d 0x181c30588250bc2)) (q (w 0xbec57b473184a2 0x13540d18a6e9007 0x354478480584a2 0x20160658804902f) (w 0x20ae0ee81df0611 0x20b616b87a51271 0x1f0a41ac1dd1139 0x1a242f185ad0cd2))) (q (q (w 0x134c0c081730146 0x2ba20b9c1a304a2 0x14dc34946898b5a 0x8f429d87e504e2) (w 0x1a4e23588fa847b 0x8f60d180cb0479 0x2a623f2c2510fed 0x1f923fbc5e30346)) (q (w 0x1a2435e47e585d6 0x11dc16281c68d13 0x20fe1138314858b 0x3543e386a10f4d) (w 0xbc441f46a185fe 0x1f1e0a589808f4f 0x21da41fc14b0e35 0x217618e848105c2))))))) (q (q (q (q (q (q (w 0x11da017c02f0ec5 0xcc56448658f36 0x1cca1e6c3cd079e 0xb8c2db45518aa2) (w 0x1a8623286a090ef 0x174a1dac3b51535 0xbc4188487d8a8e 0x224e45e86b09103)) (q (w 0x98244ec07708ed 0x17640c385b7054e 0x35c04981a90bb6 0x16b443a810104de) (w 0x502080c2510c1e 0x144c26241a9882e 0x22f60b7848a9143 0x38a461c13512cd))) (q (q (w 0x19bc46448c58132 0x235e0cf8af09193 0x1ff2470c4ef1339 0x104c23b47fd8a0e) (w 0x104e2ce86410cd6 0x9c2081c1030bcd 0x21c04a88d7018e 0x21e426240c784a2)) (q (w 0x278c48345e7898e 0x4840864879813e 0xd32090c081053e 0x944538429f8082) (w 0x1474263819d0e66 0x4842bf854b0a46 0x28b456f83dd017a 0x10bc1ad84870916)))) (q (q (q (w 0x1d5a090c0510eae 0x10406e451d80a2 0x1de206eca2d07ba 0x14406e85238a7e) (w 0x1fc43d640dd8242 0x94419186228a97 0x1cf43a787170f2a 0xf7405e80eb11ce)) (q (w 0x5a42918adf11f6 0x14409080dd13b6 0x376217848b06b6 0x374075c5490ea9) (w 0x4862a4874481bb 0x1b7a191c2eb0d59 0x26b2291c14f029a 0x23b41ae42d785ae))) (q (q (w 0x10bc21e83e902ea 0xe444d38976885f 0x269a36fc48b08d2 0x1cf6245839108d2) (w 0xfa40ba842f0dbd 0x1b7e1d28976885f 0x239607b89b71539 0x131206ec46901b9)) (q (w 0x28e2478c51b068a 0x440714907857e 0x5dc03a40e381ce 0x24bc0218ac680eb) (w 0xe5615e8394921b 0x39c015802d0979 0x8ac2f941bb8376 0x15644e889448457))))) (q (q (q (q (w 0xac40344bd9216 0x9cc07180e704ae 0x2fc2e284bd04de 0xae2ac86bd0c1e) (w 0x12c205fc53f0edd 0x98c0bc853511c2 0x1d9a25ec2b504d2 0x29fa403c0510a92)) (q (w 0xa642db48e1856a 0xa661a089170c6a 0x5f405181eb0381 0x1acc3d486bd0bc6) (w 0x9c412b85b68147 0xa64287894d0d3e 0x1af430786b10002 0xb403e863a8533))) (q (q (w 0x2c3c252827304da 0x178c30781a30ada 0xfa4247407d8532 0x109e1b684268683) (w 0x143e0a985f70469 0xf022fbc08f1625 0x18ee04786358762 0x20c234fc2a503f9)) (q (w 0xd32489c47f026a 0x1ad41e0492d871e 0xd0623783409267 0x1acc3f987bb1121) (w 0x1a142ff48918ab2 0x23da2ffc2510bf2 0x10b4245468588de 0x189451148f788d2)))) (q (q (q (w 0xbfc4cf49398d7a 0x2ad249fc0bd04a2 0x10442bc49418892 0x94415a897c928b) (w 0xc7c4118324929b 0x25560a888c49047 0x1024acc5350281 0x30c0b0495f88d2)) (q (w 0x11763dd845c82c3 0x20943dd88c115d1 0x1176412845c9183 0x228243cc2bf10f1) (w 0x68c45d48a1868a 0x222e15a888a92c3 0x20224b1c0870bb5 0x10cc1ae49679346))) (q (q (w 0xd1446c44338886 0x25de216835c91b3 0x286a4ccc4930d85 0x7ac310499f886e) (w 0xb843e549a183e2 0x4d609a83d29347 0x21c04a82ad11ad 0x9c4404886f072a)) (q (w 0x26b6128860f0b5a 0x8d24d9c25111c1 0x16842fa80c9012e 0xc4c10385ed0b6e) (w 0xe0c1d04097862e 0x2602064c4850902 0x6044cc4235883a 0x17d623483dc8743)))))) (q (q (q (q (q (w 0x266615a85490f2d 0x223208fc53f023d 0x26d612881590122 0x104c434838b0b09) (w 0x5c04580310fa2 0x22344be84250c3a 0x215c42c83131116 0xbb44da856104a2)) (q (w 0x54c50644258572 0x105c2d289828c3b 0x13ec274852e90af 0x26e606c83de936b) (w 0xc22036c22300d9 0x1a3c4434223853a 0x286c1ae43098c1e 0x24b6496848e8d1f))) (q (q (w 0x33e55e80cf0915 0x122c24884691521 0x23b44cf89769377 0xc824bbc3e31376) (w 0x95c46b43218592 0x59c48887f89377 0x1b5c18486d48ff3 0x1f243ce43098b0a)) (q (w 0x131c02181c88f93 0x14442764043898a 0xa7c4c941c98a5e 0x1b61cc806c853f) (w 0xd2a19cc54d0671 0x9c21a5c92f121a 0xe6629d83b111ae 0x24ca1c7c38f0f5d)))) (q (q (q (w 0x275444944ed908e 0x1ebe17f80c30ab2 0x1792377c45b0ddd 0x116c3d745e584ae) (w 0x211e1ab8a468f5f 0x163a449c2a50645 0x2282488c51708ea 0xbac58848a189b6)) (q (w 0xf7e1a483de9267 0x12ba4c9c0b515f5 0x112424444af83da 0x270e0f483148913) (w 0xcda4e8c1e90055 0x1bd2012c02506f2 0xde6399870b015e 0x7d614e81f50431))) (q (q (w 0x1b1c04a80131039 0x2402a819a8433 0x13941f585450842 0x10860a986e28337) (w 0x12de261809f096d 0x1d543b084c30e15 0x1b1e1d688788987 0x1261d784110091)) (q (w 0x8241c583fb0fcd 0x189418885870b0a 0xdb435887d10d7a 0xad44428561133a) (w 0x203a4efc6b30f76 0xc4c2be820706ca 0x81e4e38931062e 0x26fe29a89bf10a9))))) (q (q (q (q (w 0x45e137811704e1 0xadc18881eb0aed 0x32c43d827283d7 0x5d41a0487b875a) (w 0x12de15f84b68683 0x28a197c251065d 0x134c1d040a389a6 0x136119804c8743)) (q (w 0x44a3fbc4d30fed 0x13440dd41138456 0x11742778a3a8377 0x1eec19383bd027a) (w 0x262c4ab422b856a 0xd442088b2115c2 0x1acc3dd87f3075a 0xadc01543518ab2))) (q (q (w 0x10c450a402b829e 0xd442508956856f 0x1fcc000841115c2 0xd462ac86b30f76) (w 0x14443498a9103ed 0x844c644a1899e 0x14bc1d283370012 0x90c27e81cf031e)) (q (w 0x7742508a970ba6 0x1c1c2c74009899e 0x27c02888c88043 0x73c43c8750839f) (w 0x9441d680510e16 0xcde21880c0839f 0x73c218c54f0e65 0x145c1ae85d3066e)))) (q (q (q (w 0x78c3d2870711f6 0xee400480210a32 0x8638385930002 0x153c0b481cf0e65) (w 0x154c246848707ea 0xe944da824b0796 0x23ec54b80210ba6 0x73e00083b90e0e)) (q (w 0x64c399809f0215 0xdd438584b102f2 0x13ec0e7840b087e 0x23ec54b85d30042) (w 0x426783ad0e0e 0x42e31786428043 0x1d8a0e7c14315f9 0x21ba010c0210fa6))) (q (q (w 0x16b415e890303de 0xcde35987bb0d7a 0x15e21bac24b0e09 0x1da21fac56307f6) (w 0x843a3448d80a2 0x702250c74f0e8a 0xafc3ea44fb928e 0xa54149826e8a2f)) (q (w 0x14be059894e852b 0x17fc00a80110d85 0x68c2ee886f0386 0x70e0c0849304a2) (w 0x22e22a7c46f0081 0x1bd408884230dba 0x107c208818a8bbb 0x1f6413889cb079e)))))))))) (q (q (q (q (w 0x1fcc3d987b10782 0x32c1d685bf0b7a 0x254a0c5c09904a2 0x18dc3ad88330cd6) (w 0x1b3c1a184dd0c02 0x6d419d83870eba 0x272c1e7819d0346 0xeb43d987b104e2)) (q (w 0x3940258b1504a2 0x32c02887610316 0x12ec55143438132 0x1b3c3e18951036a) (w 0x12c1a185f90ca2 0x2640c58b1501ca 0x1d8406583ad04a2 0x50c157404b80a2))) (q (q (w 0x1c2c43c85dd0e66 0x1443b083ad0656 0x6d632a87628317 0x50c0b785dd0e15) (w 0xf6c32042af91aa 0x252c2e18663116a 0x22dc0a786070c1a 0x1ccc19e82af0e86)) (q (w 0x134c02581a3047a 0x85c3ae85410eb6 0x3142a1875501c2 0x163a11ec7610e42) (w 0x11241af85b301a6 0x22d43d083db0c82 0xcf446f85c30cc6 0x22a443d88890c1a)))) (q (q (q (w 0x34e06580e10346 0x53c06982170eb9 0x8f413d874305d6 0x144390804b0e66) (w 0x12e3b180210ebe 0x1d8406281450bb9 0x12c38580e100a2 0x1442a4876a8097)) (q (w 0x8f61c889a681a7 0xd7413dc46d103d 0xcae179891c855f 0xd0e1c2838312fd) (w 0x188219bc3370ab1 0x10b41474387856a 0x78c45e883487b7 0x282c0408221021a))) (w 0xf74518858f0b26 0x11bc243838f06ba 0xf9c24383a507ce 0x10d88de))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,9408974452874400833575),(3,140202632405191),(4,9408852904067873054825),(5,1035946675980648595),(15,846777897163235461),(16,123703179010133),(18,14228693133),(21,37783396267791064154447894),(23,1143967636028620853),(27,999917878961578119),(28,7969822193993922060423),(30,13825794191),(31,13134550210374361653293),(32,122060287959175),(33,1071984270166663345),(36,15385147559110341468186),(37,8301791507181768187929),(38,31434469571377318393446417),(40,16979255381),(49,66498484090639526938181777),(51,708130114515592900495888490500),(52,1121523315909263513),(54,16040190086),(55,222105711403052),(56,15638257784),(57,1121527164670107745),(58,68009752068149049088393352),(60,19345063877848428137775132),(62,1459362220142447741008965176352750726565142327558452601161234845581316),(63,1441256895997812768),(68,9408839382824771821737),(73,11363649248705133297709),(75,3568500362472524113080327141714204949563457540),(81,13909308957866978517030),(91,117108257234996),(93,954848893111279751),(95,136903425753172),(96,999920078253678749),(99,983018085083673099553510465557),(100,106397868775004646683181072),(103,8302034751047656013981),(105,139103656788055),(110,1139534415481471191),(113,1261025489527685125),(116,19647295310230786880356356),(117,2072660),(128,8782535928677774482651515548188712),(129,126035017979635242799349789),(130,1116994422614433833),(131,1144037465621504206),(133,8458066892923630353929916713107506),(134,1148554809278431447),(137,27203819665191654117556273),(138,1013398437112283152),(139,93702598165043754723098630),(140,1148524019194241177),(141,8707800057628622971040),(143,16979525732),(144,139101106503744),(149,124826092151012864009969687),(154,12617964798072049639446),(155,14020088505352013185053),(157,10201260055),(158,14020088505352482988085),(160,563017031751532604),(175,9187491979583754051737),(176,1261061224729354257),(181,7121289991448763277457),(185,486445391383273513),(193,107598235323386772274356229),(197,42373706385705487062197389122723004438),(205,616563963442894801631710593177),(212,4612235524108890841148),(218,139643815895090),(219,1026920227352682521),(221,7261795921103104352266216754323463),(225,38387232159458098866987049),(226,11363685274753373192237),(227,10920940892388331790341),(228,631424382254966689310895898792),(231,1013431976445321249),(233,170432825843765),(237,37479061866046405432672284),(240,1135011022027219100),(245,114859759342613973703311405),(249,4464580473187864035348),(250,12819341489),(251,130857454665901),(252,125355601207437),(254,4612100396326377136148),(259,63144820480369490933441471402379542560),(262,170427658133519),(264,115464222261428487545389103),(266,128452426897000134244352014),(267,17114800359),(268,10330721645971466559493),(269,1387176309222187044),(271,140202632265839),(273,139650796069038),(276,238048294379556),(277,8458339278116590225033410459901973),(278,1148524020670898357),(279,9335047902374241239068),(280,1261055727976554521),(282,4612231007314922176541),(283,2361444477154332344336),(284,92915712581717),(286,8302025744948584390816),(287,869299194305118383),(290,4685909895569302102041),(302,31133160660864922755940356),(317,1013430876934693071),(319,4612100396326712680473),(320,1121498022309003316),(327,123709689569484),(330,170428396429334),(331,1711436585126035507),(332,18933933461836196608030367164699259549822304638056644978458628),(333,130870721258093759498174490),(335,77077507502626044578029774),(340,14315123785353289572356),(343,8302025744948584440012),(347,8302034752697057943709),(349,1819487788119474205),(353,1013398437112578076),(354,221504823938215409391160097888951171349235512337645574),(356,106115557081245),(357,12986944728737727643665),(358,1139542110183596189),(363,139102986444973),(364,7084410015749225414812),(365,13134545706772720951337),(366,1387155418836803613),(370,1441220604597854240),(371,11806488233050628382752),(387,140202632282298),(388,38387896273771601955635238),(391,11400380605617169367072),(400,7121298993149788815517),(401,544992733879042080),(405,4686022485558174384160),(407,108209781791927237704228868),(411,572025880273395757),(412,117111680180356),(415,463918595878305799),(416,9408852905719489896601),(417,1720444885033164879),(419,8302007728900203028615),(421,1148544913942167758),(423,435612606965040863805064487948814198652934),(424,563016479982411861),(425,12839492374438441771036),(426,224306412503116),(428,123160269340877),(432,85767611654165),(433,1585320401457225760),(437,98966516178965),(441,9335065929974206136480),(442,1026926829791813737),(444,81917106159640),(451,4612230989719984799776),(452,115465033918169381509677135),(454,25691813727839492241530886),(455,1148536666665394383),(456,1013430876934627488),(457,9371954914522668687510),(458,11363757328498919055401),(459,131406606581964),(460,767548517093023330513600036868),(464,31133566403653505653219348),(469,36573843380487762640928788),(473,1540282755714834454),(474,1540282755445891091),(475,11363649242107861958661),(479,1387137825644093485),(486,846781817947993538733074399308),(490,567642167764628043597491691458048284762148),(493,1013431426489131212),(495,1040450275608019079),(504,136903761535060),(506,1711436584253612092),(507,74961665957369359715467414),(511,15237452008780970213426),(512,1819489987679658030),(513,139654956744791),(514,885524789128048197636),(516,1148538315932745878),(521,2535531480880623379406947543465988),(528,1008885487811174433),(530,4686035980413332357149),(531,32946770778245046251143196),(532,4612122915425703575617),(533,1475820599486753849348),(535,1139534415212847257),(536,1876020),(537,121510330744989),(540,5132006768635977921441615959269429),(550,1720444883154198590),(558,15385147558008749203492),(561,37480242601799905253564444),(571,25388475337673277540712452),(572,6247229764068414440926157362839558),(580,8302025743848334164063),(582,1139536064278200407),(586,127558852403366),(590,418872699906048006),(591,188022998622293),(592,9150598488138068787264),(594,10921017483819036778504),(596,17114579151),(599,107598382910851808959635501),(603,68725181423645),(604,13208364209916567396422),(606,7708078290577981584557795260669972),(607,13208364209916567142441),(608,136904298537113),(609,1135023664799326258),(612,945856316234855744563084771390),(622,1121523316177813670),(630,37783396443447943907213332),(635,46733606690841),(637,767612288704735226150615564324),(646,1765472083670319150),(647,119686054439279543999332385),(650,2039908),(651,11363757328498918924313),(654,16980295765),(656,140203370487985),(657,105562780213273),(662,1148545463832150192),(663,7121289988698641997957),(670,1945622115810689074),(677,1400666217383370777),(679,1148541614534877319),(680,1744948),(691,1612349146651205673),(693,1540370717047709781),(694,13209264929842041069615),(696,139646366048341),(701,1720444884026376243),(714,14093884496541143916583),(715,213856219611140),(716,170432825442329),(717,213858904293420),(718,218254266122244),(719,108202661339683947062591529),(720,222652312633348),(721,30829305680793252013350916),(722,14021056788617746849869),(723,1878069772278399068),(724,14020088513049064480837),(725,563017029335293981),(726,3547445),(727,9298230997419579277484),(730,17114652767),(731,216057927548972),(733,725149364699701273),(736,4095636594410358423596),(737,3514649),(738,3547417),(739,33249260523574189116170278),(740,3547421),(741,12987070831177568362525),(742,3547423),(743,1044962119626621097),(744,3219749),(745,126459139006569),(746,71946493673769882459112421467768373254),(747,1720444884832075841),(749,30829305680793252013326340),(751,68009936535594184767242373),(752,3481897),(753,3547433),(754,15237560078127516311578),(755,1071984270166573224),(756,217707194990636),(757,126033652911562739270451205),(758,222105241501740),(759,224854020571180),(760,869283249036984348),(761,405368501919383568),(762,1013430327178879126),(763,1787975784867209222),(765,169878909001766),(766,1585336894333091872),(767,11400551763843016368132),(769,125350030385157),(770,37783433354935644885319712),(772,3137847),(775,3547447),(776,126035128835760413234176053),(777,222657145061452),(778,224307217989731),(779,1878069769794920477),(780,13208337187768711561257),(781,14020088513049668362285),(782,1441187619047546897),(785,1396185707835727894),(786,3547457),(787,216060880781411),(789,1819489987478298665),(790,3252549),(792,436899747228983316),(794,1531274456545263635),(796,3318087),(797,1531274456545533971),(798,3252585),(799,1873550777474801729),(800,217709342736460),(802,3318097),(803,4464580475937112850464),(804,1860038328989302806),(805,572024229797994543),(806,107598382910851808959569961),(807,69827377963105),(809,15385147560759206117436),(810,69824827531314),(811,4612068869480053645341),(812,11474338740140002156585),(813,1004350551364214837),(814,69824827531317),(815,3449175),(816,4612122917624860639254),(819,2250741493063529701382),(820,10920940888539839766533),(821,1783494178157273166),(823,1134992872366907445),(824,1121523865664954521),(826,36573843403010710727557149),(827,2891897),(828,125352446599209),(829,12987070831176964505632),(830,762589200042650530362150666244),(831,762589200042650530363560067078),(832,37479061866046405432614940),(833,170430141308978),(834,1148541614467752086),(835,572025880273813601),(836,13909299928128272351273),(837,1144050652847726677),(839,8302025744948584366240),(840,3481959),(841,140203236532443),(843,1261055728781828116),(847,6973432260398871388180),(848,1040471),(849,1819515279198765102),(850,37782363340203724858834988),(851,69827377684533),(852,1860053722890649650),(853,544992733543440404),(854,4464580475937247166496),(855,572023677492101152),(858,4612231011163079073852),(859,10330469431197724491796),(863,4686017987456105152544),(864,117108257235078),(865,257522057164172478927826354196),(867,4612077878327770497053),(868,4021840609816753848364),(871,1387155418031357977),(872,139101174472756),(876,767561209891769560786784108550),(877,1148557008771539137),(879,8302025743298578620569),(887,1720444884026662977),(888,436899747228983325),(898,125355600846953),(910,1441249196060975164),(916,2039892),(917,66526292484149),(918,391859901187923993),(919,983124),(920,11474338740137854574621),(922,250083535267882063511752671273),(923,36573769570975876607320084),(924,12618969113984703545351),(925,126037785180420023637155881),(926,8302025743849005654176),(927,544992733879042077),(928,6287762396230233434063541922578436),(965,170428664815641),(972,68727597441053),(973,188022797295635),(974,1720444885033271358),(975,210015244755038),(977,1878069770868924493),(978,140200686117036),(979,11806488200064071442464),(980,3416421),(981,1540284404713701401),(982,1387155418501259289),(983,69827109330969),(984,3383639),(985,3383607),(986,130857454641328),(987,136903694753961),(988,210015244755041),(989,3416445),(990,37782916796576829731733536),(991,1396185707030372393),(992,1261055726567235604),(993,11363649242107862130708),(994,66498890031614532596768916),(995,544988887534764061),(996,4686035996358532907030),(997,170428463489046),(998,170430141284405),(999,12544348973408069525524),(1000,3383679),(1001,8523538517),(1003,126456656355462),(1004,1396163716596441095),(1005,119307280253024),(1006,119305065463832),(1007,4686036011203080994878),(1008,572025880273731646),(1009,3468402264857574031380),(1010,3726634151795065528361),(1011,4095636601008770613294),(1012,3514721),(1013,1387164214124421140),(1014,3121461),(1015,119307280056406),(1016,2548021),(1017,3416405),(1018,1387164214594281513),(1019,15976492713130697596969),(1020,9408708773486836031641),(1021,1720444884831944769),(1022,72238003618342918676676640),(1023,4611978786491584528416),(1024,6825997952935096811548),(1025,30829932951159301686484998),(1026,4464575984431643566105),(1027,139103254085719),(1028,169328347742228),(1029,84122639433780),(1030,16711999614),(1031,3320765255823988736044),(1032,2039860),(1033,983092),(1034,869299194305118377),(1035,544992735825420358),(1036,3088693),(1037,2531449),(1038,66524010545172),(1040,8412724196295184293984),(1041,7121289991448763343008),(1042,3416373),(1043,139102986543292),(1044,139101979771037),(1045,17047216301),(1046,140204712665277),(1047,119307280253014),(1048,4464580493531446640672),(1049,3514709),(1050,12886466733),(1051,8560158546095726952584),(1052,725165861937872960),(1053,3449209),(1054,21542936680),(1055,1144000075715584033),(1056,3383655),(1057,9335065933273479381197),(1058,1531270607113969684),(1059,139653010940109),(1060,279252316371206164),(1061,9334921797191997825177),(1062,9408974512256620175567),(1063,4686036011203080978492),(1064,37783433282875301464260644),(1065,38388006873149807557754918),(1066,1396185707835703334),(1067,940937193163787259717503000608),(1068,4686035995257544867872),(1069,65288783381671362859958405),(1070,32071438946931713826949519468458115104),(1071,69827377684565),(1072,1724930340168548422),(1073,4686035998006323879974),(1074,6936816843473492692218193844944900),(1075,1585320401323122720),(1076,1720444885033271361),(1077,11363487112520941248532),(1078,309514329740872988338164072470),(1079,169328817643556),(1080,3689754181594427990020),(1081,114861087508177387602190381),(1082,170428463489062),(1083,1769950391912742956),(1084,4612068869479248314397),(1086,139103656943721),(1087,1396185707835727910),(1088,11806488200064943915055),(1089,139104127500494),(1090,1711437685778513980),(1091,108210298332288151586324518),(1093,37781330218939061262123040),(1094,19647332235247982129446932),(1095,1071984268556165296),(1096,4612231013362102345748),(1097,851246857006358560),(1098,115465402853049207104331808),(1099,106115557138606),(1100,1711436584052219964),(1101,2039932),(1102,25388475337674377253666820),(1103,1071986469257322701),(1104,127008962699471),(1105,1391682108208332838),(1106,210015244501051),(1107,572003885477265433),(1109,1720444882952634419),(1110,7121298997548305088657),(1111,27808430103891370167156756),(1112,12986944728738130296861),(1113,27808430166941764950343700),(1114,14647975849153043628057),(1117,170427859386390),(1119,118761684983831),(1120,126035128835757662777286697),(1121,1261060126694121492),(1122,10330559516384881221654),(1123,9298230997419579277487),(1125,170428664815654),(1126,1540298698834763846),(1127,140203706294487),(1128,12544348967910376710164),(1129,9408708775686396182673),(1130,1148524020201070752),(1131,2140020493476518051844),(1132,1040455223477985487),(1133,1013430327178879174),(1134,77076142303933757819977876),(1136,4612230989719984816164),(1137,7748194943148349920961368431214636),(1138,65289927187891973176590468),(1139,136904701575352),(1140,1148541614803321039),(1141,1013431976446255264),(1142,1013428677844263072),(1143,8302021240249377882269),(1144,1148545463832207567),(1145,4464580491881843671062),(1146,1720444882952626235),(1147,8302021240249378316448),(1148,126451958226985),(1149,17114652894),(1150,140200484675759),(1151,127008962560166),(1152,1071984269764190384),(1153,1711437685778645052),(1154,13208413748962578186278),(1155,1387177408263856153),(1156,1720444885033402430),(1157,544971293200875552),(1158,140203236565127),(1159,170428463464473),(1160,17114521807),(1161,106389936706580898820784191),(1162,126035128867289459990429732),(1163,3136320334185749331972),(1164,15384967400829514850324),(1165,12544276913065118244884),(1166,38387896201692564689485856),(1167,1261054627055607827),(1168,77077322904563873509220500),(1169,4464580466589988847624),(1170,19932323944),(1171,1585320401255964704),(1172,3394583749617892139028),(1173,210015244632161),(1174,69521536662592224731857030),(1175,140203236565190),(1176,1711436584052072507),(1177,544992736026566716),(1178,1720444882952527919),(1179,140202632290476),(1180,207262304403481),(1181,1387177408666705956),(1182,121332028120386467543837097988),(1183,680113370842333237),(1184,1004372544281583720),(1185,113945944440104512735682601),(1186,14020088513048997437500),(1188,1711436584051941421),(1189,15385147564608570695757),(1190,4611978786491584479254),(1191,7121289988698641997972),(1194,10330613577174004998166),(1196,563016480049299507),(1197,140203706032300),(1198,13134568226422474448964),(1199,1013430327178879111),(1200,1396172512890789910),(1201,2068937015120757474300021983723524),(1202,140203236507838),(1203,544992733073539092),(1204,170427658059801),(1205,140203706032305),(1206,1612345298226110505),(1207,999917878961037335),(1208,4686035998008135876640),(1209,2072628),(1210,12987070831177568526368),(1211,123709488275616),(1212,12953534641),(1213,7121289990348714778769),(1214,2398355985747843219478),(1215,1720444885033402462),(1216,544988887534764064),(1217,544988887400448032),(1218,886461786031288140784654999584),(1219,170428664791065),(1220,4021840609817492029444),(1223,1396172513696170031),(1224,6287802010311379885769544899379204),(1225,8117540287059971874949),(1226,3407993),(1227,2793593),(1228,9371905325438677262389),(1229,4464580493531580956704),(1230,14020088513050138124341),(1231,1013428677710028960),(1232,544995482657988640),(1233,170437120532502),(1234,140203236270257),(1235,123709689569486),(1236,1044961021591658672),(1237,37783396443450693290033181),(1238,130870831898015358204977174),(1239,1035946675980648582),(1240,9408708775686396280992),(1241,563016478237302820),(1243,7969822190145161560199),(1244,972895730300821651),(1245,1881766076444584329220),(1246,707149264137109638),(1247,4686027004003826016294),(1248,106394253839212728713723936),(1249,11806208975238846586912),(1250,38387896215219308503482400),(1251,114859759342597481028755488),(1252,572025880273862718),(1254,544986138151632964),(1255,58337607600939420448153748),(1256,299601136839301775907113607190),(1257,2547833),(1258,67628085788694),(1259,66524614664214),(1260,169328817643540),(1261,8302034753247350628505),(1262,544992731664162836),(1263,113945944534679554819080245),(1266,140202632265903),(1267,436899747228958749),(1269,1261037034869596185),(1271,1148548761964372158),(1272,206716307021865),(1273,11363577191111095369757),(1274,544953148775776264),(1275,1139540462862344349),(1279,4612231000717047078932),(1280,544992735355478066),(1281,1261055726097432584),(1282,118761685901462),(1283,170428463489049),(1287,1121523865665151129),(1288,1878068121400131637),(1289,170432825565209),(1291,175928370536496),(1292,118761685573767),(1294,1387177408263856148),(1296,1441221704109490201),(1297,175926223011865),(1298,968373436022988947),(1299,9408852908468806017232),(1301,1071986467646464175),(1302,1139534415481462938),(1303,1441221704109490224),(1305,8302034751047790502041),(1310,8486502191785355886726),(1311,8117436686676624883865),(1312,1441205211435089980),(1314,38387859353240412939878429),(1316,17114603727),(1317,11806479192865823432736),(1319,139103322218702),(1320,1040432680737775752),(1321,4685878361574743728172),(1323,14020088513049064284205),(1325,15385147558008279416877),(1326,1697904893777821703),(1329,1540340480276619286),(1331,1441221704109490208),(1332,1540353673946349590),(1333,8301827550826086908040),(1334,140202833797310),(1337,17114652862),(1338,15089544747482167164932),(1339,1148549310646378630),(1340,8301904132363334844569),(1345,1945624866401779772),(1346,65289115463598735545761925),(1347,544992733677658150),(1348,1139538264174731440),(1349,1148541614467260561),(1350,139101979811997),(1351,12987070831177568526401),(1352,15101280465),(1353,1035953266741813289),(1354,544991083806138388),(1359,118207768879236),(1360,544992733677633561),(1362,15385147574503101579341),(1365,65289927187903518518485139),(1366,68009936535594184767340680),(1367,7121271967703197057160),(1368,139652338819167),(1370,572025880273813598),(1371,85771571437601),(1373,1148541614467629206),(1374,1013431975707672733),(1375,999917878961823879),(1376,3763487110841554223108),(1377,1396163717401845785),(1378,169334790332452),(1379,140203236565158),(1382,1396172513494868009),(1384,10330559516384411435016),(1385,4685936921012739637289),(1386,1711437685778645084),(1387,12618969110132251762695),(1389,1842007985816510510),(1390,4612122914324849532953),(1391,1035949974583173326),(1392,1711436585126027349),(1393,572025878662881333),(1394,65289853441461269392728214),(1396,11363649245956354228265),(1397,51509674068471730866171793022356987908),(1398,6287802010311490584249486452924437),(1403,30829748429675369062522886),(1407,1396185710385864745),(1408,238050106417205),(1411,13208422760010325221414),(1412,33551012273072582468943916),(1414,792375319292019495444523851813),(1420,807226369962101599172454383657),(1423,563016480049553468),(1426,1639370194458026028),(1428,1013431426824650909),(1429,123709890871453),(1431,940944446718610369150523506732),(1433,1015860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2712254,get4 s2712254 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2712254 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104630786251619 0x17fa25dc1a30b8d 0x199c40445b3865a 0x20f430e45c790de) (w 0x18860a186468bbb 0x1902317c27911a9 0xbac2ee463788b2 0x190e17f890e8bbb)) (q (w 0x191e04f82510741 0x7fe0ff837f0a09 0x1ea4279803f1205 0xcd41e446638f76) (w 0x1b7622c880e866b 0xbcc0ab845b1389 0x13d457047078ac2 0x167234ec69d06aa))) (q (q (w 0x941004047808e 0x8245838574804b 0x261448584f5040a 0xb944e3880f05de) (w 0x1212100c6130d36 0x18941004207840e 0x210435987bb0d7a 0x972100c55d0d62)) (q (w 0xd942ba420981c6 0x82212ec41b08fe 0x5443d580c5076a 0xba42cd420988aa) (w 0x5400d892285df 0x250c4b7827286cb 0x183c17681a309aa 0x30c015441b8d7a)))) (q (q (q (w 0xdbc1e4402b9446 0x120c0f48b088e9f 0x24d422688a506c6 0x1f443f48a670dde) (w 0x1af435886bb0c4a 0x7a617981571216 0x67c30785e309f5 0x13ee23888ea889b)) (q (w 0x1cca377c09f13b1 0xbd4575462f8c5e 0x1f5604f8a1c8f43 0x10b440fc46b13b5) (w 0x222644b873290f7 0x98a44bca730eed 0x27c12882b3061e 0xd9e1b385a8861f))) (q (q (w 0x156435e86250055 0x68c4df83088057 0x15243b0430985da 0x22a61f188f68b53) (w 0x11da45bc4190edd 0x25f400b80cd01a2 0xbac128888b111a 0x12362a4848c9173)) (q (w 0x21ba40dc81b0f59 0x168a208c5ad0822 0x10dc19a45a385f6 0x232606d83de917b) (w 0xf3246fc2591375 0x12ea1c4c4530712 0x1d74112896b0a0e 0x15043ad82170ff2))))) (q (q (q (q (w 0x21e438581b5050e 0xeb402887610e42 0x9441f88553105e 0x1fe41b58630836b) (w 0x6d412587d30ec6 0x1d8420b82870e66 0x20bc1f887db00a2 0x1c2a0dac5450aa6)) (q (w 0xb840b388750e62 0x70c152831d064a 0x1c840d18ad3044a 0x239c3ae85531026) (w 0x139c3ad84eb099e 0x17fa0e1c2870abe 0xafc32382670c06 0x9440c0870b06d6))) (q (q (w 0x204c3fc87610eaa 0x148429f85450a86 0x1c843ad81c30ec6 0x157c3ae84eb09ce) (w 0x6d4143855311ce 0x1f0c2d983a0836b 0x105c1e041c384a2 0xdae59283c684cf)) (q (w 0xe862fc87b31425 0x26421e6c0990385 0x20943d987ad057a 0xec419685bf0b7a) (w 0x22bc46282fb05ea 0x54406189291166 0xfc620b809904a2 0xa14125869f0649)))) (q (q (q (w 0x14fc3b084170132 0x294a25dc5430eaa 0xebc1948a5708ae 0xf1c2b0858512fe) (w 0x1b343b1850704ce 0x1c403987d11066 0x17e430085ad042e 0x154c0e186cf0eba)) (q (w 0x1c840c084170132 0x1d543b0875b0976 0x20442a1853f0a82 0x1d6c1d087c280e3) (w 0x6d403886f480e7 0x32c142818a80e3 0x1d8c1f387570096 0x70c3db87208097))) (q (q (w 0x85c2a0875d0eb6 0x1d643b180990096 0x150c12886f50eaa 0x12e0da881100e2) (w 0xf9c3aa865d0ead 0x1504039418b87da 0x1edc39087290132 0x204437a82510316)) (q (w 0x1c43ac804b036a 0x1c6483889a8097 0x1c430085c313d5 0x20343ae40718286) (w 0x15043ad83f1114e 0x14fc3b087590eaa 0x1c4385816f0a86 0x6d437a804b0286)))))) (q (q (q (q (q (w 0x15b410a404b9022 0xbf4106850b034a 0xab42b2814080e3 0x62e0c089ac80e7) (w 0x70e50986090f3d 0x9bc14a820b0d01 0xda44c4420b84e2 0x11742be84a7041b)) (q (w 0x2844e687bb14b6 0x15640fe85330d66 0x85612884170352 0xf1c00d84a71311) (w 0x1acc3f9881d1122 0x11cc1ee42858ab2 0xafc20e8958852b 0x82456043a18a2e))) (q (q (w 0x120c1b18381005a 0x1ec422a86610f56 0x39c35d87e90d62 0x54435e85c501c6) (w 0x156440c83a0805b 0xd8e1bd85048413 0xe863be80210ee1 0xebe38780210e19)) (q (w 0xfb63bb80210ed5 0x14ba03ac24f00e9 0x10743864195832a 0x34c3bb424f882e) (w 0xfc6403877281a7 0x267222bc48d0ee9 0xe9c248448d8fda 0x60441283d4874f)))) (q (q (q (w 0xf5420588c087ab 0xb4c4b8876087ab 0x6dc39942d3854a 0x12ee1f5855e836f) (w 0x139e02887cf0ec1 0xcd21d9c44b0765 0x276219ac35d0866 0x150c37b4433856a)) (q (w 0xad40ab88b88897 0x131c28385d68a43 0x214c362819d0fa2 0x112a297c561110a) (w 0x67443145b38512 0x157c338819b0ece 0x16cc22585430a82 0x16f6408880d09ca))) (q (q (w 0x2fe2de8543017d 0x239a26eca6309b9 0x9d40ce84dd0336 0x1b5c36a860f0cbe) (w 0x114c3cf80d505fe 0x16cc3b282170ec6 0x283c3b3853f0ede 0x1bdc27280bf0e8a)) (q (w 0x2fe2a2873304a2 0x1bdc05f83eb11cd 0x1a205fc5430b66 0x9d637c819b8512) (w 0x187c36982110201 0xeb41288a110a7a 0x4061768561056a 0x126c24c848d10dd))))) (q (q (q (q (w 0x40615a85610202 0x21a2229c65b11f5 0x19ac50884610da6 0x1a5431e852f0c4e) (w 0x1d8c2b0810109b2 0x1bcc11c82b508a6 0x6c425985530336 0x1514399825109ca)) (q (w 0x12c13a80bf075a 0x1dcc10b85708203 0x25f2080c0bf0202 0x40444d419b85d6) (w 0x2fc1d684290203 0x1d8a11cc04b0e86 0x8e43a382170e0e 0x40402580bf082e))) (q (q (w 0x189452040bf9136 0x188c05e83e08203 0x1bd414484ba8473 0x239a05fc0bf09ca) (w 0x1bea13ac6f5050e 0x9d613a83eb07ce 0x1be410b865d0ec5 0x9d440888e7050e)) (q (w 0x112a13ac5530fba 0x150c3b34287941e 0x9d427082870853 0x157c2a2828a84eb) (w 0x2fc2a987dd09c2 0x237c139428784ea 0xbfc3b1428b84de 0x114e28d89ee8897)))) (q (q (q (w 0x13d2225c2170895 0x1a6c0ec82270e6a 0xdb41c586130fce 0x15dc434858507f6) (w 0x104436686d7110a 0x1514399825103b3 0x2fc393844b0966 0x1d8c13a87490ac2)) (q (w 0xad440843fb842e 0xfee13a874907f6 0x226a1c6c1a10719 0x15840ec43fb87f6) (w 0x20340ecc2b504a2 0x12cc225853f0ec2 0x1b5c5808724891b 0x11241ae886908d2))) (q (q (w 0x57c1c8848b074a 0x108c205880102d2 0x150c3b187230a5e 0x12342708069042e) (w 0xfcc2a98251056a 0xa1c1fd853f0ec2 0x179a1c8c811017e 0xe32021c043118e)) (q (w 0x21d43e183951276 0x94430785ad0f7e 0xb0c067438d8302 0x1b1c3a340cf8e12) (w 0x1ecc13780bd07ba 0x33c15f8ae90bf2 0xe3436b858b0892 0x1d1402185070a26))))))) (q (q (q (q (q (q (w 0x1a410b85430ec6 0xfcc225849709c2 0xe4438f82510ade 0x9d414383fb017e) (w 0x10c2a0874a8087 0x2032021c2750722 0x239a021c0430ac2 0xfec1f980430502)) (q (w 0x1d42021c391050e 0x9d41c880430a7e 0x1a635087628087 0x116c17f814b1389) (w 0x234c11688ac817f 0x8b60258742819f 0xba0ecc2ed03b1 0x151439982b5042e))) (q (q (w 0x14fc3b0822d0086 0x1d1c15c870e805f 0x5b60b683a68087 0x133213ac51d0ec1) (w 0xa9c57b42818676 0xe3623281c2850f 0x24406186b70459 0x94428b86010b86)) (q (w 0x14fc3b0802f1022 0xbc56e87428723 0x12c394889b1022 0xfee124897a874f) (w 0xbb429781cf1299 0x122a0e7c251056a 0x73c3a28b2b0b76 0x73e46c83dd017a)))) (q (q (q (w 0x13840e784490385 0x1c2c1f38811005e 0x2034025853f0ec2 0xe441d387590a86) (w 0xbac4a6402f8eae 0xaf40e285768097 0x276406385e88387 0x1d52063c251072a)) (q (w 0x1d8c2a182510caa 0xbe10b8811005e 0x1eb42fc87b3130d 0x1ccc128822d056a) (w 0x14fc3b087550a8a 0x71633886f50a86 0x1e1ec800715bd 0x13ac0e241cf88de))) (q (q (w 0x85e3f8878a838b 0x12f21c8c51d0ea9 0x5a42234327864e 0xd6c1ab8487091e) (w 0xe9e176894c86af 0x1d82177c2e305dd 0x5b2223c05111a2 0xb44399416d887e)) (q (w 0xbc1f381ce85a3 0x112e4cf835c839f 0x119619681870d85 0x167423c84f10c81) (w 0x158c045809b14ba 0x5044ec857d0a66 0x16b412882bf14b6 0x26e35987bb0d7a))))) (q (q (q (q (w 0x10740a584551301 0x5041c088cc88f3 0x1ac43d882bf0136 0x123620c87c68703) (w 0x11642f980470c81 0x25d433d8927123e 0x2f43e5404782a2 0x215c0718046891f)) (q (w 0x17140a880c301ce 0x1acc3dd87f30d7a 0x11e2ac86bb0fd2 0x126648981330f95) (w 0xed42ac80c50059 0xb62ac86b10f62 0x126e05e82ff0f95 0x4b41a18049101d))) (q (q (w 0x11fc12e81f10602 0x2b543ce81410902 0x1acc3dd84170ac2 0x1f4445286bb0fd2) (w 0x12622d85590d62 0xb2096c45b03d1 0xbac015402d88aa 0x7a61d288428057)) (q (w 0xc0628c8a2b0b21 0x7f2057c0af0e65 0x11cc14f41fd856a 0x2d445e429f86b6) (w 0x9e439940b587de 0x26740f3821a84f3 0x86e15889a1062e 0x1cca18bc38f0681)))) (q (q (q (w 0xb1c399418d831a 0xb3e1678732858f 0x1cca135c26b0e65 0x2cc39940a98152) (w 0x9de13b87328167 0x1cca13ec27d0e65 0x96c16f41918322 0x64e0c9873285bf)) (q (w 0xa320cbc1970e65 0x7c399428d84b6 0xd0e4568732803f 0x1cca0f0c25b03c1) (w 0x2354399438f91ba 0x12f64e787328977 0x1cca266ca250e65 0x2aac39944d9947e))) (q (q (w 0x1386490873289bb 0xb62044c0890e65 0x96c20142d984b6 0x100e4a7873284b7) (w 0x1cca0cac1950e65 0x33c39942d385a6 0xcb442283b6819f 0xa7e1f4829e865b)) (q (w 0x1de2025c0d50095 0xbec2f643b78d16 0x2072272c5a105ea 0x9a227ac0a102fe) (w 0x16b435980a10bd6 0xb8450345178d7a 0x107404d85588a37 0x11441c0847e8137)))))) (q (q (q (q (q (w 0x156435d87e90136 0x128c445409b883a 0x158417682510c0a 0x15844714381856a) (w 0x9b429c86188947 0x1af4358860f1082 0x155c22e86b28a3b 0x14be0b8862e88bb)) (q (w 0x1d8229ec4730b1d 0x274c509454580a2 0x161622487e08ae3 0x1fcc448891b0509) (w 0x14760d1851c850b 0x2104170821f097d 0x1c5a10fc6b10a3a 0x52c2fe43af875e))) (q (q (w 0x6840688270897f 0xd041b889da8b17 0x293c248434188de 0x17ec4f945b391da) (w 0xaa22ddc1a304a2 0x16b4080886f05de 0x7d429341018142 0x6419741f58b22)) (q (w 0xaa612887c305b6 0x7f415a822b0ca5 0x84c543422b882e 0x4b42ac4213841e) (w 0x16f605780fc865f 0x1e122dfc83d0621 0x179e15a866f0876 0x22922f5c7a51029)))) (q (q (q (w 0x50c19545f388b6 0x203c3528b1e8bf3 0x8ae11589948bf7 0x27222fec1e710dd) (w 0xbac3e5460185fe 0x257c1a64603817a 0x1ab2302c3e711b6 0x119c1aa46099386)) (q (w 0x55c100435588be 0xbc1ad86048403 0x21d401887ca86b7 0x1acc52d81008063) (w 0x7f42ac82510d7a 0x11641004101856a 0xb342bf41fd889e 0x80622088cf14da))) (q (q (w 0x12ba166c0a10659 0x10f4413432d83e2 0x514307820a887b 0x259c4ee81f30d7a) (w 0x51612880c30aaa 0xe420f9c2830e41 0x1bd42a4820b885e 0x113e017875c8723)) (q (w 0x71439083cd0eb9 0x47c3af802f0eaa 0x240208fc3910a92 0x133c2e983750a26) (w 0xc2c2b78144838b 0x1d5404c811f028b 0x7121bac3910a92 0x71608f83750a8e))))) (q (q (q (q (w 0x7441d4803d00e9 0x1140de87210492 0x1b842e1817915a2 0xbfc0a6860d1092) (w 0x26426788a71426 0x243d240758186 0x1d43b1846f0b26 0x1443ab83b9038a)) (q (w 0x10bc37a853f0ebe 0x15243aa80510eae 0x1d404c814480eb 0x82c07586f5023e) (w 0x47e4b980758a92 0x51613b819104d5 0x1f2c2ec82e910ed 0x9440028077022e))) (q (q (w 0x1de128834e800b 0x21d208bc2f50f99 0xbf43d987d10b2a 0x7162b18944837b) (w 0x277a105c4171121 0xa0c41b424985da 0x93c45b87188507 0x1dc4028877c869f)) (q (w 0x14cc2d386b286eb 0x2a121c8c9cd0ab2 0x4fa1d4c3e902ea 0x81a035c46700d6) (w 0x1acc3dd86bd0c4a 0x1c8209fc6bb0fd2 0xe3c2c941d783ae 0x10c4382420788de)))) (q (q (q (w 0x15e4365883b0aae 0x1c2c3b184230ac2 0xb4415288110ebe 0x1d843aa8207003e) (w 0x5d44b983e901fa 0x9e405987590752 0x3200fc5510eae 0xfa413c817509ba)) (q (w 0x343f784dc840f 0xe3e3ab801f04f2 0x18402f85e5101d 0x17342e4806b023a) (w 0xbfc2bc86cd0d8a 0x101c49b87870ac2 0x2224087820307f2 0x3fc15282cf058e))) (q (q (w 0x1fbc1c9405f8286 0x3454f84cd0b02 0x1863ab801f040e 0x100c13c85eb0331) (w 0x43c3f7829480d7 0x1843c3806b03be 0x1b8c211805f0862 0xe3c41c81710be2)) (q (w 0x13343b38a9f0616 0x3405489730ec2 0x7c3ab8551040e 0x36c07783de803f) (w 0x186125872080bf 0x1c6a035c1930e41 0xdec08d40ef956a 0x3fe4448a910922)))))))) (q (q (q (q (q (q (q (w 0x2494252805f0f25 0x15439080450fbe 0x19e447f88f880bf 0xc94170822500be) (w 0x1c8401d8039063e 0x11bc236835d01fe 0x15401b844908d2 0x1d844db80db01f6)) (q (w 0x9e40ba842f07d2 0x1d5c00f87591026 0x1f443dc8762803f 0x59c31740398d62) (w 0x3fe3dc86ea80bf 0x46e05782d10805 0x65208ec4310cf1 0x52c1bc4195859e))) (q (q (w 0x38433b84490902 0x7c05780b7049e 0xd2430c875c8333 0x14dc06d83e10676) (w 0x21043ab800d0782 0x156435987f30d62 0x2a40598085023a 0x7c05780b7049e)) (q (w 0x2de39081991016 0x1d8a08ec5510ea9 0x66608e80490c5e 0x722101c0490ec5) (w 0x9ac2c7819703f6 0x80c49b82cf048e 0x26044c184490736 0x154c13c81990286)))) (q (q (q (w 0x7c05b811d082e 0x47620c84be816f 0x2cca0cbc4bf0e15 0x2adc4cd40b7816e) (w 0x29442e941998892 0x24dc12788890332 0x64c29781190bd6 0x25cc3b08279031a)) (q (w 0x3b455f41938aa2 0x22418c87d704d6 0x1aec3f484810892 0x93c31785550286) (w 0x46c0e684cf09c6 0x92c13c81930506 0x15443ab89730ec2 0x29ca044c01f016e))) (q (q (w 0x2814087834d0606 0x46407889b9052a 0x3406c84cd0c5e 0x1d5c05b808900aa) (w 0x93c26781988113 0x14bc08c89370506 0x2240ca819100ae 0x2dc2a889730ec2)) (q (w 0x213c3b14089803e 0x46c15284cf049e 0x2cc0c881450506 0x65c3b140b38aa2) (w 0x93c2aa86bb0fd2 0x158405f870a81db 0x1544044824f0ec6 0x2a7c07940bf803e))))) (q (q (q (q (w 0x2cc05f80af02ce 0x2dc00f808904f2 0x2172059cb330eae 0x1d8c2b082d308b6) (w 0x9e40a189730ec2 0x173c2e940bf8496 0x6340e582a101da 0x154412584030636)) (q (w 0x9e40548431099a 0x3b4169876281db 0xdfc09440ed817e 0xe6c29483630a0a) (w 0x173c11085d31062 0xc6c0c681cb03c6 0x3b4168811b0212 0x3405484cd0862))) (q (q (w 0x15c02a824b04f2 0x1d5c05b80b3017e 0x2a63b0801f0112 0x1ac43e8815501fd) (w 0x72c2e785d30aaa 0x10c408d8109031a 0x2a40068ab7099a 0x16402b80550ec2)) (q (w 0x7c05b80890166 0x1d5202cc9730eae 0x1644b98761082e 0x1c2a00fc01f0aa2) (w 0x1d7a02cc7550832 0x6fa00fc811003e 0x6342f54089802e 0x266c26b87210153)))) (q (q (q (w 0x9e4317814308aa 0x1bc438940b3803e 0x7c1a780b30ed2 0x405488208167) (w 0x7c13c80b30ece 0x154420184e100be 0xc7202fc43112e6 0x2a63d281e311fa)) (q (w 0x199404e85cd00cd 0xb8406a849f0fc6 0x25e4054831d03ca 0x101c1cb406788aa) (w 0xa8c2c9859106b2 0x1b9c38b80670606 0x105c317852f02ce 0x15443b087830eda))) (q (q (w 0x7c1e589731022 0x17e02f84e104f2 0x7e41be83fb00c9 0x77c26c81230046) (w 0x9e42188823097a 0x1d52011c1670806 0x3543e440658042 0x7c02f806880cf)) (q (w 0x1a6350801e80bf 0x1584558834f1389 0x7c35087868153 0x2de01083b68167) (w 0x5d4350862f0ee1 0x18bc1db40bf803e 0x20440ba80bf0042 0x2fe2a8801f0796)))))) (q (q (q (q (q (w 0x164205bc3cb016d 0xb3c44487a50a32 0x51c37140ed80be 0x2a2078cab70e22) (w 0xf2c38687710296 0x20fc11a87948153 0x2a42a180670e36 0xd0c05982e11562)) (q (w 0xb4400f83cb04f2 0x2fc02f86d10ec2 0x279a033c17101da 0xeb43c3871b082e) (w 0x1b443b082d110be 0x19c07680bf00be 0x3544364067803e 0x2ac4034871b083a))) (q (q (w 0xb44152801f0796 0x3b405986d10ec2 0xb4405f806701e2 0x19e405805f80be) (w 0x1c42034c99709cd 0x2bc042806913fe 0x841d6854500be 0x1543904069803e)) (q (w 0x5d431780b680ab 0x127c3c140a9803e 0x111c32887b10152 0x2bc04280690e2e) (w 0x2044033801f00be 0x17e2758720803f 0x1b7a033c4c10e41 0x3640054069887e)))) (q (q (q (w 0x1fda005c3eb005e 0x2abc39040a99082 0x1e344b381790302 0x1aac15f870a815f) (w 0x1d7c2e9801f015e 0x6d42a4854d1432 0x3e40428ae51192 0x269444740af81b6)) (q (w 0x136c49785110696 0x2de478835c8167 0x176a05fc0d50c91 0x1fc3da40ed840a) (w 0xfa418b407f8b22 0x175c1c585c081e3 0x3e629a88ab01e7 0xc407fc0171139))) (q (q (w 0x53c37d410f93ae 0x55c210411982ae 0xfbc40f882a8237 0xb6c0db4123885a) (w 0x5160a889dc8253 0xcd20a3c01f0de9 0xfa41a040b98172 0x646182823e82e3)) (q (w 0x11920c9c3510a89 0x52452241958142 0x66626a8308832f 0x4a20e4c5610421) (w 0x5fc3a04129892e 0x6ee24981ba8397 0x1c820fcc2890e41 0x90c39041fb8482))))) (q (q (q (q (w 0x6360c687208407 0x1c82103c4e90e41 0x138c390421189be 0x8d613b87208443) (w 0x1c8211fc24d0e41 0x15c390423b8476 0x6ae0d5872080af 0x1c820c7c18f0e41)) (q (w 0x734390424184fa 0x7560ea8720839b 0x6b20e8c1d10e41 0x6c402e41ad8362) (w 0x6c60d8828c80bb 0x90e48589d10625 0x1fe2123c40f10cd 0x8a435e424b83e6))) (q (q (w 0x936030824a8453 0x1ec35a841d08ed 0x156c1ea86b280f7 0x6b610e81ac849f) (w 0x157a014c02909c9 0x12aa02fc1f900be 0x99413485390ae6 0x95c10780f8843b)) (q (w 0x4fa07cc26f04e6 0xe0c35987bb07ea 0x4fe35d87e9090a 0xbb42eb861b01f1) (w 0x4c13240f98ac2 0x742009c09501ca 0x1682072c203031e 0x8d418e41d18c6a)))) (q (q (q (w 0x91622d824484d3 0x8ee101823b03c5 0x24b209ec4170279 0xf6405e83a70286) (w 0x21a4224804107ba 0xf9c01788111136 0x9de1f3827a8083 0x62213cc0570bbd)) (q (w 0x94c49d8263002e 0x6262e885b7055a 0x32057c055015d 0x95413240ab8156) (w 0x20e40924255810e 0x93a092c2a5056a 0x20a127c4d7056a 0x8ec29440838212))) (q (q (w 0x232400682210106 0xad419140838a22 0x178434882a88213 0x181c30588250f52) (w 0x9f62a0877e84f7 0xa0e22183330791 0x183c3e8857b121d 0x155c17f86bd0d62)) (q (w 0xf244c983388513 0x2ba083c847020e 0x8fc08d40af83e6 0xa3606680e88237) (w 0x183c3dd87d101f1 0x3e635e86b30d62 0xa5600d80191011 0x20744ec82ad0395))))))) (q (q (q (q (q (q (w 0x156435e85ad0c1e 0xaa609986ac8547 0xb1e178850b1211 0x61627981850955) (w 0xb4e03081f31095 0x11cc21a80c1060d 0x13fc0fa857e8183 0x1444110853d06ba)) (q (w 0x10641d541f59222 0xb6e0c084d7013e 0xb6c2bf8221113d 0xb6627f870905b2) (w 0x7d4152868913e1 0x94416c84451052 0x29cc3a58745106a 0x7d64b985490a22))) (q (q (w 0x2a635e80a90d61 0x9a4135818d0f49 0x7840c8426b846a 0x8a611485548323) (w 0x6ae11081ab0929 0x1af430781a3110d 0xf6216cc6b11082 0xbc6236834507d2)) (q (w 0x269a181c11f0e89 0xfa414f8a2711d2 0xc1e1d18356860b 0xc26237854f1479) (w 0x33a00ec01d00b5 0x5d4192405b82ee 0x7cc53c40cf83e6 0xc5e0b78abc82ef)))) (q (q (q (w 0x3c6078829f06b9 0xec25c80e50df9 0x29dc28f85070676 0x11bc15b853d0812) (w 0x3960b880f08077 0x9cc19d80bd1575 0x183c23781a3043e 0x13ec1ae40f18d7a)) (q (w 0x267c14e82df0246 0x5d43fc80cf02ee 0x1841f7801f03e6 0x5c60b783208247) (w 0x5d44cf887b06b9 0x1ed4147421f87de 0x1a4c11080610a5a 0x11bc47d428f8a22))) (q (q (w 0xb7e281852a856f 0x1e4218cc3ef1465 0x122a18fc79715fe 0x5d418c899f07b6) (w 0x1a41ae431987de 0x1a60ba88ed11de 0x3210fc471043d 0x76a02ac05500ae)) (q (w 0x4020edc2f505f6 0x1262080c611082e 0x1aec3f486bd0c1e 0x90a190c8310aaa) (w 0x1d72121c2eb0186 0x224c41441fd83fa 0x244438580c106ba 0x156435e85ad05ba))))) (q (q (q (q (w 0xc8e4b980010eae 0x105c42b81fd1301 0x1eec3f983230ec2 0x7f60ab85590d66) (w 0x21f43b0822b0861 0x7f60fe84cf0ba6 0xffa115c87d0ec1 0x7f43aa432387fa)) (q (w 0xc8423f41fd8e86 0xbac0d380768643 0x7f43ac40779196 0x7f60a78242834f) (w 0x90e23783e9000d 0x292410080c11105 0x206c12187010dda 0x157435e85ad05ba))) (q (q (w 0x151c3b040c1834e 0x1d5c11580c08403 0x15fa060c1a70042 0x90e4888501149e) (w 0xd740f182a11459 0x244421e82430a32 0x2ca2121ca6d119e 0xfa414f8305060e)) (q (w 0x13dc380429f88de 0xa94121866f053e 0x843ab81a70182 0x56c44640c1834e) (w 0x1b84385836105c2 0x1bd4545829f0b26 0x69c23782511036 0x1d5c06082b50ade)))) (q (q (q (w 0x30659981a70042 0x11bc1f483070611 0x306060856f034e 0xd72182c9390ab1) (w 0x7f437a43078952 0x3042ac86bd0c4a 0x1d540d380210eae 0x7ec4d840c18e86)) (q (w 0x1c642a38712834f 0x20b4377871883f7 0xca436e4309854a 0xf1c45882ab0eb6) (w 0x1642a3892713b2 0x6943b083610e16 0x1fa435987f30eba 0x21d419281430d76))) (q (q (w 0x1e940f2860f05c2 0x1af42d68309063a 0x1fe400f87590ab2 0x166060806103e6) (w 0x1fe400f82510985 0x15bc060806103e6 0x174c4ee405980b2 0x25cc2a3809902a2)) (q (w 0x1bd2184c7610dea 0x1d6402c8309008e 0xb440d3832480b3 0x90a0b7c23502de) (w 0xec18341a7905a 0x1f2c43a80bd033a 0x1bb418b817105c2 0x18437f87010faa)))))) (q (q (q (q (q (w 0x69c237893703ba 0x146c2c9403b81ca 0x183c2d688410076 0x242ac86bd0d62) (w 0x30402c846f126e 0x1f5c00e81cc8013 0x16c18e826b0176 0x8d40b782cf031a)) (q (w 0x240608061003e 0x30402c846f126e 0x59c42d40098eaa 0x92c04d870a803b) (w 0xee2a280610eb2 0x1acc3f984e70eb1 0xec37a80990ab2 0x1d5400480c10eae))) (q (q (w 0xec03287568077 0x32c4fa403b8012 0x12ec0eb8143008a 0x133c2e986f500d6) (w 0x2403087570002 0x30401d8235003e 0x296c14240098eaa 0xee2ac86b304a2)) (q (w 0x154c1d78043026d 0x1160b485bc8087 0x1fcc3dd889904cd 0x18940fe4059882e) (w 0x1e840a2405b8d7a 0x155435e860f1542 0x30c4aa406584a2 0x132c1a4806c80d7)))) (q (q (q (w 0xa1a01ec03d098e 0x24cc10280310c12 0x232c0ab82eb142e 0x156435e860f0c4a) (w 0x1ed408d807e80db 0x1894488853d06ba 0x88428885590d7a 0x4043ac40bb8012)) (q (w 0xd72060c5590d66 0x1d4448881f50a7a 0x2ec3a140cb8a22 0x2ec06082748177) (w 0x843ab40bb8e86 0x2405d80c1856e 0x4c409c89808177 0x144429e80b681cb))) (q (q (w 0x1fa42da847e816f 0x1d8420b85590d76 0x1d6429686db0736 0x2ec00480610442) (w 0x2ee00480bb051e 0x1212080c05b0ab1 0x249c50b84590226 0x1d6c3d18157151e)) (q (w 0x1aec3f486bd0c4a 0x156435987bb1262 0x1d0c5998431082e 0x2da089c7590176) (w 0x18428882210f6a 0x46e0048113016f 0x1fcc135808509cd 0x12143de8673054a))))) (q (q (q (q (w 0x1d841cd84ef082e 0x1d5c29685270286 0x8843ac84bb12e6 0x8d408d80610a22) (w 0x44e05d80090226 0x1fc0a181270085 0x1af435986250f76 0x13bc01085530942)) (q (w 0xa742ac83a50a4a 0xd8c53981ff0542 0x1ed40fb85250476 0x10c4426835d074a) (w 0x1a4c15b89730ec2 0x2ec00485110442 0x24089828f0226 0x43c17785b88087))) (q (q (w 0x156435e860f014a 0x168a03fc005002e 0x25a407189f5010e 0x5440a28a070186) (w 0x1af42e2860f04a2 0x10c3aa40a58ab2 0x258405e83dc8087 0x18e0b280628177)) (q (w 0x6a2071c5f70cf9 0x17a2087c2ad0aca 0x1ce31d859d00e6 0x67c3e5828d0821) (w 0x183c2c588cb05d6 0xbec2f4411384a2 0x1aa208dc28b05ea 0x171a093c2590762)))) (q (q (q (w 0x1af42d68251089a 0x19a440441318aae 0x68c06684e502fe 0x16b42f18acd12c2) (w 0x4de30782510b16 0x9443ec84770545 0x4e62ac86bd0c1e 0x5160218a7311f1)) (q (w 0x25d442b82470c6d 0x1b220b2c151116a 0x2cbc329416f86d2 0xa620c6c4170f76) (w 0x124c48280a30306 0x1ea40d1856712da 0x28e35888410d66 0xbd42c580e30bd1))) (q (q (w 0x16b4307825105f6 0x10c27a85590d7a 0x27c20c81d081c7 0xbec2c581db0bda) (w 0x1acc3f986bd0c1e 0xa4c12884f50ab2 0xbac071c04301c6 0x7ec41480028307)) (q (w 0x55420240038086 0xc19683bd0902 0x27c15281a106ba 0x112423a8473011e) (w 0x207411481c11246 0x60c0bd85930d9e 0x1af42d685e309ea 0x1aec3f486b30f52))))))))) (q (q (q (q (q (q (q (q (w 0x1d5c0a280430ab2 0xe59982e10a8a 0x1fcc31d84f50051 0x16b412883950d66) (w 0xea014c5590d7a 0xa40df821504be 0x18ec1ca88d71176 0x183c27a8251021e)) (q (w 0x1fcc35e85ad0bc6 0xa62ac86b3082e 0x194c2be81c70419 0x105c35e85e309da) (w 0xee2ac86b30f76 0x169431483311399 0x394489859b0732 0x1fcc35e860f05f6))) (q (q (w 0x1eec20b86bb0fd2 0x27e14985590d66 0x5ee20b836b0415 0xf1a01dc09f0075) (w 0x1af42f18365038e 0x27e2ac86b30fe6 0x244c2d8839d009d 0x248c2cd85fb0342)) (q (w 0x1594253844d0382 0x15e4329857d0a6a 0x1aec3f486bd0bc6 0x252c20b809f0f76) (w 0x19d2027c5590d66 0x1e40a582470dba 0x6dc027829305f6 0x1fa401d84971296)))) (q (q (q (w 0xa42ac86b30d76 0x29d201dc417013e 0xcc44388633073a 0x1af42e281651226) (w 0x105c35d87e90fe6 0x13e2ac86b30f76 0x7bc0e089230342 0x194c0e2857d06d2)) (q (w 0x1acc3dd86bd0bc6 0x60e20b809f0ab2 0x1fcc48985a5009d 0x1aec3f486b30f76) (w 0xe440d084170ab2 0x7c40e0892315c2 0x1af42f1818303da 0x27c2ac86b30f76))) (q (q (w 0x13cc48a404f882e 0x1acc01d804f02fa 0x83201dc4170ab2 0x164329857d0032) (w 0xcc2027c4170f76 0x18b40a589cd10ae 0x39408d80790732 0x1fcc35e860f05f6)) (q (w 0x156435987bb082e 0x135c02780290526 0x46e2ac86b30076 0x1e434c809d02f5) (w 0x540df40798b36 0x4404440158036 0x1e40cf8015078e 0x178c02782930236))))) (q (q (q (q (w 0x1acc20b87f30d7a 0xec26b80290ab2 0x1c5416880228023 0x19e200ac74d0dfe) (w 0x23400a801b958e 0x162c1388597033a 0xcc4314816501ca 0x15f429a808506d2)) (q (w 0x183c2bc80590ca6 0x1fa43f986bd0b8a 0x1acc3dd84170d76 0x10c26b84d50ab2) (w 0x6e0ce801a8047 0x594072801504e2 0x1fcc35e85c50c1e 0x1eec20b86bb0fd2))) (q (q (w 0x10c26a85590d66 0x7c41058297010a 0x1acc3dd80230582 0x194a00ac4170ab2) (w 0xe42011c0590032 0x8c0f8820b0032 0xa401d8011002a 0xbac02185590d66)) (q (w 0xe3ac8003082e 0x460108a6d0ead 0x23e2001c2e10006 0x563ab8043056e) (w 0x1af43128a170eb1 0x1c52011c5550033 0x1e443a68a8d091a 0x10c5668a730053)))) (q (q (q (w 0x11cc23a835d0892 0x183c3ac85931666 0x235a01dc5550d7a 0x1fcc543810f0c76) (w 0x13e2aa86b3082e 0x1f202cc4f50eb2 0xb6428e8385096a 0x210435e80010346)) (q (w 0x30c37f40798d62 0x1f6539874d003e 0x27c23f828b00f2 0x10c0018581082e) (w 0x1aec3f486bd0c1e 0xd741af84490aaa 0x1643ac847308ea 0x10c011803b0b26))) (q (q (w 0x24340d640798006 0x2b343ae4089958e 0x155435e860f0086 0x1d82046cb3311f6) (w 0x140c295837105ae 0x22406587a512d6 0x183c0218acd0052 0xd7459985550d7a)) (q (w 0x112423a84730b1a 0x7c1fb4029811a 0x23605e85530e86 0x1e944b5839b05bd) (w 0x16343a1847f06ba 0x234224847508e6 0x105c02c809f0516 0x10c03c80030052)))))) (q (q (q (q (q (w 0x1aec3f486bd0c1e 0x1d5c3ac80230aaa 0x55c3ac40238002 0x157435e8625062a) (w 0xa401d40598006 0xe52014c0010eae 0x7c42ba403b84a2 0x1e943a140798282)) (q (w 0x275413681a300fa 0x105c01d80790a6a 0x8c0f280030052 0x16b4307804300b2) (w 0x155435987bb0d7a 0xad42df40238eb2 0x3c415b875c80b3 0xc02180230aae))) (q (q (w 0x8c00087568047 0xa5c55286c88003 0x6600c85588047 0x2023c0470dfd) (w 0x21d203cc04311f2 0x183c00080030036 0x1e402185590d7a 0x6dc00f86fc8007)) (q (w 0x10c26b84310e96 0x1d6400c80030037 0x23e402140038002 0x1e604487748033) (w 0x400180210029 0x194c498816e8003 0xad43dd8417027a 0xc3442b80c88007)))) (q (q (q (w 0x166c3228699031a 0x1fcc20b89310bda 0x55c06440158f76 0x5633b801480fb) (w 0x23635e84f50225 0x27659980430ab2 0x16b400083bf01c5 0x2ccc12885590d7a)) (q (w 0xa63ac809d0052 0x235c04ec0e51175 0x13d4087863b009e 0x25243f986bd0c1e) (w 0x156435987bb082e 0x19143d1807c809f 0x89c498862b002a 0x252435d87e90466))) (q (q (w 0x156435987bb082e 0x27e021800100fb 0x17bc1cf839d0d39 0x252417a8913046e) (w 0x95c01140c9882e 0x8e3dd85350a76 0x15b401180c904d9 0x210435e860f0346)) (q (w 0x252435d87e90d62 0x156435987bb082e 0x1d3400f80468047 0x8c3d180a2808f) (w 0x13c04f80470ada 0x1af430780010b02 0x156435888410d66 0x8e01487590086))))) (q (q (q (q (w 0x252411982270029 0x8a00ac7bb082e 0xc344e040198032 0x11241ae841109fe) (w 0x25cc2c7853d05c2 0x1444112891114e6 0xa402784308047 0x1d0a023c0430002)) (q (w 0x1f402381b7028e 0xa40008043009e 0x8c3c640298eb2 0x1e444b40238402) (w 0x21d400d40478966 0x11c0a2802305c2 0x1af435d860f0fd2 0x135c00c85450ab2))) (q (q (w 0x10c00080290372 0x8e15a88508033 0x1af4307809d10e9 0x1acc00a801b0ab2) (w 0x135c00c84170ab2 0x10c00080290372 0xb8400840018eb2 0x843ab875d01e2)) (q (w 0x4602180010aba 0x42000c0c10001 0x1d54021800111f2 0x183c15a80c68003) (w 0x4617482e30b5a 0x268a00ac2b50821 0x662c983dd017a 0x41f2860307b9)))) (q (q (q (w 0x6e2ac86bd0c1e 0x107409f40298dea 0x1aec3f482b90b96 0x401485508087) (w 0x2014c1010e86 0x10a023c7610a92 0xac3b0404382ba 0xa601487428057)) (q (w 0x281c10c82fb00c9 0x13e3ae86f502a2 0x183c2e2801907ca 0x79400085570d7a) (w 0x660148759126e 0x2f445d819d098d 0xa600083e507ba 0xa4052806d0de5))) (q (q (w 0x12cc2ab86bd0c1e 0x1d6405b82210a22 0x1fc21940198032 0x183c37989b30086) (w 0x1542014c6bd0b5a 0x200cc0010032 0x15342e940658aa2 0x6600c800100db)) (q (w 0x26cc1c381e70051 0x6c08c83050ab2 0x405b84b30772 0x1d0c00c8047056a) (w 0x1943ac8019016e 0xf8c15b80068033 0x52003c0010032 0x268c4b240118022))))))) (q (q (q (q (q (q (w 0x2a435e875d0c1e 0x153433c875b0aae 0x1bd41f283dd017a 0x1af200cc0070002) (w 0x1c3a185590022 0x17140b086e08023 0x156416a86bd02d6 0x4449b81df0e16)) (q (w 0x640708209020a 0x460038553008e 0x1d6200cc2eb0029 0x2592008c0650022) (w 0x2ec3e5875d05c2 0x1af43078685017a 0xf8c2a686790aae 0x154400380110002))) (q (q (w 0x2c403140078002 0xa9439d878c8023 0x2c4008854d0792 0xb22008c3e506ba) (w 0xf243e283770602 0x2c43a780b102ce 0x15243c2401b8886 0xf5c2624029856a)) (q (w 0xf241b783770106 0xd7422180b90162 0x8841f2847508e6 0x4243a140638a22) (w 0x18c3cc870a80f3 0x4003874300da 0x15243b086f500f2 0x5e422e40638002)))) (q (q (q (w 0x1540ea81cd099e 0x6bc15f841d01b2 0x92c0c8870b135e 0x41f280af03e6) (w 0x1bd405b80610ade 0x1d6a031c063008e 0x1e60588283049e 0x1e403ec9ab0e15)) (q (w 0x11d4239835d0892 0x1e600083e5000e 0x1e403fc54d0cf1 0x1bd402380010e86) (w 0x6c03e407980c6 0x11d4239835d0892 0x11c00083e5000e 0x18c000807f00f2))) (q (q (w 0x55c3a140638dea 0x52c00d870a80f3 0x11d4239835d07ca 0x1e437a8001000e) (w 0x6e000855100c6 0x43a185490055 0x81c4d4402b8036 0x124c0c2804e80c7)) (q (w 0x1d843ae80630eb6 0xe6c2a48061016e 0x17143d487e90906 0x1af435986bb0c1e) (w 0x11cc1ae84490aba 0x6c00080e108ea 0x1b2027c0070056 0xac000804f016e))))) (q (q (q (q (w 0x18e2a68000809f 0x1b609481bb0939 0x2694295850312b5 0x954036875d0a22) (w 0x18c3ad8181043a 0x1204241839b008e 0x16b43d488410fd2 0x1acc35886bb0b8a)) (q (w 0xd74224855d0d7a 0x6c003847508e6 0x403f804f0056 0x6c0a88065009e) (w 0x1e003846f0eb2 0x6e4b386810d55 0x6c17e82130b11 0xae23e8417114a))) (q (q (w 0x4b4023c0070ec5 0x1d82027c7430ab2 0x1f4437a82d30f72 0x11c02785590d62) (w 0x156435e85c500d6 0x1fa408e870a809f 0x13c02385590d76 0x245c085404f8eaa)) (q (w 0xbdc44a8acd0062 0x1acc00d802b0ad2 0x1aec3f486b10fa2 0x103420b84f504a2) (w 0x1af430787bf082a 0x1d6a015ca950aba 0x27dc27784f90c9a 0x2343a1802b077a)))) (q (q (q (w 0x1ea420584170ec2 0x1d8c088855d0d66 0xc4074402b800e 0x183c3df82ed0822) (w 0x2b341c286a280c7 0x24ac17f83210b42 0x1fa435887d10b16 0x183c3df82510d76)) (q (w 0xac31d855d0d7a 0x1acc3f980070ec6 0xae02784f50aba 0x1d6a031c0630d79) (w 0x130c16d80658a8e 0x13c128802b0e16 0x1ae066859c8057 0xad412880c30335))) (q (q (w 0x94258406d82c6 0x9610184fd031e 0x105c20e806d0a41 0x1e60d1887e80db) (w 0x1b6036889b0ebd 0x1f60d186591195 0x9dc0af835b134d 0x2362a187670107)) (q (w 0x148c3b880c3074d 0xd741d2816d144e 0x1bdc1f3827706b6 0xc2c04685430ece) (w 0x1b4205853f0ec2 0x27627b86fa811b 0x9f204fc06d011a 0x1e040d188cb0cb2)))))) (q (q (q (q (q (w 0xfac02f40a3805e 0x1b404f80a3014b 0x1584195409f811a 0x2a622480a3856a) (w 0x134c0c080990099 0x1e4c3c786eb0e06 0x121c24881430152 0xd741d2816d144e)) (q (w 0x102c2a0827706b6 0x14fc3b083e7005e 0x102c041809f011a 0x152c3c5404d813e) (w 0x11240a180a30e06 0xe9451384870922 0xad413b835b06ba 0xeec219408387ce))) (q (q (w 0x1b5c36985ad1422 0x3f406d89bc8147 0x7e4005805501f6 0xf9c026808302d2) (w 0x23429f8761013e 0x10943b8400b8816 0xd6c1ae83a5144e 0x1bdc0ac83e704ee)) (q (w 0x150c44d87670e1a 0x124c0518040809b 0xbc38a85410e26 0x434211871b0ac2) (w 0x13404e889b0816 0x136005806d0816 0x121c24884490bf1 0xd6c1ae83a50107)))) (q (q (q (w 0x19bc2b083eb04ee 0x236214853f0ec2 0x43404685430ee1 0x1584041408d8852) (w 0xd743b0866f074a 0x102c13b835b0a7e 0x1e4a041c75907d6 0xbc041871b0b76)) (q (w 0x19c2058759021a 0x2c026808d0eb2 0x16ca005c06d0816 0x2c3af404d8e7a) (w 0x7a406e82ae8017 0x1d7c005822c80db 0x3dc02b8a9e8017 0x2bc13c80aa80af))) (q (q (w 0xfa4034408387d2 0x23610b843280d3 0x15204ec14910b1 0x27e07d80f7014e) (w 0x36454f80550039 0x1844001401d813e 0x1ffc30f81a514b6 0x55c12882eb0626)) (q (w 0x3440354003856a 0x27e1f4834680d7 0xbb415a80151505 0x1a342b2859e8147) (w 0x8e460802309e6 0x226a054c22d0ebd 0x1d8a055c75515ba 0x1043b340b7848a))))) (q (q (q (q (w 0x221436287d104fe 0x14fc3b08763056a 0x1d7c37a80b70a86 0x2aa020c0a90016) (w 0x2ae3af80a90a86 0x10405581cf0eb1 0x1e42020c6f50ebe 0x6d43a140ab83b2)) (q (w 0x14fc0518760816f 0x2963b180a5016e 0x68c3c6827b1195 0x1da4001878c8173) (w 0x2e415a80228007 0x14fc001818102e6 0x15042a180b704a2 0xe22783eb00be))) (q (q (w 0x56c11982e1061d 0xa7c37285930e26 0x1da43bf8a8b08de 0x150402f85430e86) (w 0x14fc01783eb036a 0x17fc0ca87548047 0x134c24982510fea 0x14fc3b082b50046)) (q (w 0xc2a18743089e 0x6d41f580a500be 0xe005875f0082 0x158444284270aed) (w 0xf4c0ce82808017 0x10643085828047 0x17e130866704c9 0x10ca052c0b70de9)))) (q (q (q (w 0x2de12881a31146 0x1e4205cc0030ead 0x1cb439740bb81a6 0x19fa054c0b90152) (w 0xcf402040b98392 0x292020c4610a12 0x1bd2052c75f0152 0x2ac3c940c18152)) (q (w 0x1f943c440ab805e 0xc3ab875f005e 0xfcc11e815e805f 0x1eec19389188187) (w 0x30a063c2b5104a 0x5a41f9848b08d6 0x30e0b484fb1656 0x151420b86110c7d))) (q (q (w 0x32428a875e8193 0xc3ab872f0eb2 0x14405540c9814a 0x19c00187570e5e) (w 0x2943af80c10192 0x28420f841280a3 0x2dc051833f011e 0x1d7c060806704a2)) (q (w 0x2941d680410192 0x1d5c39785450ac2 0x1443b180030152 0xad401780668083) (w 0x1d5c3978545014a 0x1d7c06485410006 0xfcc061402f8182 0x195c03e871280a3)))))))) (q (q (q (q (q (q (w 0x1042a0802f00a2 0x3040648067014a 0x1d7c3978545075a 0x1dc2001c0030eae) (w 0x1d1a017c0030056 0x4bc14d4041823e 0xab412988a505f2 0x158435887d10d7a)) (q (w 0x19e181876e80a3 0x1d92020c0410ef5 0x1f60018767009e 0x1dc43c3802b0ef9) (w 0xa051c0030002 0x1c3bd40a58ae2 0xac3b540a98f2e 0x1c3a340ab8006))) (q (q (w 0x1c3c340b78ea6 0x94457640c18ee6 0x32609087508187 0xbb431182a90ff5) (w 0x1ac43e886bd0c1e 0x28ba065c0030aae 0x32a068c2b10bfa 0x114a065c2b50ac2)) (q (w 0x1dca044c34b0112 0x19c3b340418082 0x1c08f878681c7 0x1dd2072c0a90082) (w 0x1d62074c78f000e 0x132203ac74300ea 0x21fc11c819d0892 0x1f4435e860f05da)))) (q (q (q (w 0x2943b140f18d62 0x3f63ab8003000e 0x152400086a106e9 0x40600180fd0796) (w 0x1d52082c32f0005 0x1d62084c7570a8a 0x4363a1810b823e 0x104010854900cd)) (q (w 0x39405b404187e2 0x3960cb800280cf 0x1d5a080c1010ec1 0x1c387410f808e) (w 0x43b841118e36 0x43c32780028233 0xa08dc1010006 0x46e080811b005a))) (q (q (w 0x4761b384f112b9 0x2b5c01a813501cd 0x258c39b4035818a 0xed421540e78006) (w 0x1f0450188c3029a 0x14cc53489e48243 0x30c03081c302e2 0x16b43a187630e16)) (q (w 0xb8412886b30f76 0x1ec435e860f1586 0x1d6400185590d62 0xbec01a80e70242) (w 0x2b0c08b89690026 0x1ec4118838d04a2 0x1ac430785c50b5a 0x3f406285590d7a))))) (q (q (q (q (w 0x4e08d81010006 0x53c172821b012d 0x16b42e28625056a 0x156435987bb0d7a) (w 0x4c04380950006 0x1af42e286970202 0xd600980030ab2 0x1eec22f84670015)) (q (w 0x2884179861f123a 0x24404c82b5029e 0x4c08d81010ac2 0x23401a8003021e) (w 0x2e2005c1010026 0x4ec0c54013856a 0x3f400185590d7a 0x1d7201ac1010016))) (q (q (w 0xd43ad8089100a 0x3f41e5800b0ec6 0x1d62005c003014a 0x2c0808003005a) (w 0x54c1c0400b81fa 0x2e00586f4805b 0x29aa01ac2490ab1 0x7cc5564087847e)) (q (w 0x21c370802d0e86 0xf72016c75b0016 0xb402a80d90b0a 0xbfc46c84cf007a) (w 0x15243b080070ec6 0x2c1f488c90d82 0x1d0a016c0030eae 0x16ac3858069006a)))) (q (q (q (w 0x1c3b1800b0ac2 0x50c3fe403d8006 0x11242488525044a 0x1b41d284ff1512) (w 0xbb41788a4f06ba 0x1d84217874301ba 0xfa40168755007a 0x1c3b184cf0016)) (q (w 0xb63ac80030eae 0x174a01ac0350005 0x33a016c003005a 0xf603081770446) (w 0x24240c484670a19 0x1f440de82ff0f3e 0xcdc35e86b10b5a 0x15600185610ab2))) (q (q (w 0x23c17580310ba9 0x1acc30780c700db 0x1dc415a85590d7a 0x94401e8055016e) (w 0x133c00581ab0a9a 0x21e0018007092e 0xa440188af710e9 0x9418d81e305c2)) (q (w 0x12dc38885f10592 0x7cc030854d00fa 0x92430781bd0e92 0xcdc0d586bd0d62) (w 0x21c06085610ab2 0x1d5c01684cf0016 0x12242c440258006 0x5a4595850706ba)))))) (q (q (q (q (q (w 0x2f438c84c70bea 0x21fc31189f3033a 0x1ac430785ad0fa2 0xbb412885590d7a) (w 0x151c3a880a90ede 0x22840d5854d007a 0x2c1f48003000e 0x1f42a3878480fb)) (q (w 0xb42678757004a 0xb60ba8976804b 0x1c72012c0250eb9 0x1d8421e8a89054a) (w 0x2f41a285f506ba 0xfa4124862301e2 0x1af430786250442 0x21e001800b0aae))) (q (q (w 0x232c01880ed0621 0x21bc002818705d6 0x94404982b50866 0xa941128620800b) (w 0xe9421e8a890922 0x374178835d149e 0x21c07480050152 0x1af4312860f0b5a)) (q (w 0x8841f480250aae 0x33a002c0030016 0x1a4030803d03c2 0xf60058003000e) (w 0xbfc3cf88bf0f95 0x1d0a043c00b07d2 0x1d42046c56f007a 0x140468075007a)))) (q (q (q (w 0x163ac875d0eae 0x239200ec1f30039 0x5d41f4808304f2 0x125c02a408383e6) (w 0x1d5c002821100fa 0xad4036843280ab 0x1af43a9860f0b5a 0x15342ab803d0ee2)) (q (w 0x15403e82510ade 0x1d5c003875d0422 0x1424b80250006 0x7600e800a800b) (w 0x1a84002c0050eb1 0xd412d8760804b 0x38a01ac581000a 0x112a01ac0350d4e))) (q (q (w 0x12c349884d0286 0xfbc2a487610ec6 0xc00580210232 0x143ac80250442) (w 0x2c433786aa807b 0x12e0058003010a 0x1d0c02ac1230ec5 0x8408c85490016)) (q (w 0x1d64012803d0006 0x1cac0014025800a 0x2874384403d800a 0x1b600580850162) (w 0x1dc2012c54d0049 0x840128001006a 0x9600180050eb2 0x1d3435381230f25))))) (q (q (q (q (w 0xfb406980bb007a 0x141e58759004a 0x98a012c00b0006 0x2c070826101fe) (w 0xf61f283dc806b 0xd203ec10f0005 0x2192046c25101ae 0x183c00580e10e72)) (q (w 0x98400b86b10f62 0x1af42d6825104c6 0x115400bc0030ab2 0x24601280030136) (w 0x3543e688031175 0xc2ac86bd0c1e 0x183c12884550e72 0x156435887b10d7a))) (q (q (w 0xab415e8003004a 0x12cc1dc807d0122 0x193c012407d8b52 0x1f603e80030966) (w 0x1d4200ec1670039 0x1f42d440918a92 0x1dc424f877c80fb 0x1ac43d880010127)) (q (w 0x12cc01280030ab2 0x74c3ab409580fa 0xc2ac86bd0c1e 0x12cc012804f012a) (w 0x1d0a012c00300fa 0x1af430782510d06 0x205a03ec0030ab2 0x1c2a04ac00308aa)))) (w 0x2c04d8763049a 0x1f42a487610006 0x12f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17114497145),(1,983093),(2,459419944321720360),(3,17114521721),(4,1148544363044741160),(5,1245237),(8,312059466680863792158767888513385703378619711028109353),(9,520004632022322001282975708005447023886342),(10,15975443353524182097961),(11,3468379745208492269596),(12,1950127362490671145),(13,2515318403776746949055696645357588),(14,65289927228422720554704936),(15,12953264180),(16,123703179010133),(17,103371939267613076991827990),(18,15502581800),(20,8265100664523429748789),(21,64987584768766307017072693),(22,1013428127954116761),(23,76774722600313044916248629),(24,170428463489031),(26,762596453855854163665596112902),(27,999917878961578119),(28,207274988511329),(29,1387177408263987241),(30,999917329071677590),(31,13134550210374361653293),(32,9335016339795132284992),(33,1697925785505505309),(34,68010047175511386971242548),(35,14429438073),(36,572025880273756245),(37,9298118361790840053813),(38,9335065932173967810720),(39,7933054781343073214504),(40,13909417057453114564641),(42,76170628629927641075400744),(43,534855083523211044262629154856),(44,37783396443433098956677168),(45,207266062540825),(46,648593671881523241),(47,93089243690403532216967174),(48,12953460776),(49,113945944264436637530996740),(50,2072676),(51,4649138019455497584704),(52,1013428126611644569),(53,26642407428),(54,93095147288074897181900853),(55,222105711403052),(56,1052357243690982083009507115055),(57,56494725421668678994313165067526389764),(58,139094663888949),(59,53175408140975964663274613804816990226),(60,11437553339481809395753),(61,170161290143516263122164703314137055281156),(62,12885614645),(63,117106109390889),(65,8302003224200124506152),(67,115463853767950908288639029),(68,9408879935014976536617),(70,93090498222130629519310871),(72,117110874275904),(73,12618716978384657694817),(74,468427693399523381),(75,7858880482285470523432),(78,4686035995257544867869),(79,1013428127551135879),(81,8265096177419094245429),(84,1134976383652405334),(85,69521167682613175105888309),(87,65289927318514504312086568),(89,1148544913942167745),(90,1013427027905290373),(91,864760405808562240),(95,227055460081702),(96,1008875593884500054),(100,105561438453824),(101,572025879132643381),(104,11807303385682694021165),(110,1139534415481471191),(114,572014331643207709),(117,2072660),(119,76772545492696430828830748),(121,7748194942240917650452603566669868),(124,113945944534679557235023894),(127,25388807397082652425232390),(129,126035017979635242799349789),(130,69825498456117),(131,5152286703870708534381156246913161),(132,14363033724),(133,16980123744),(134,16979329088),(135,8456708182),(136,702630819223224348),(137,1950094376336433156),(138,1013398437112283152),(139,170430141259829),(142,940942028867070225683328049229),(143,16980385985),(146,4462518872524992528125962727432245),(147,1860053722890674195),(149,124826092151012864009969687),(150,1697926886628008001),(152,36573843204823186776760326),(155,15975348798822124191785),(156,170161289798683104048524639578862100037636),(160,563017031751532604),(163,12952436760),(201,66526561099861),(204,4686017990757190213673),(216,1116998273119723561),(227,10920940892388331790341),(229,767549120633573417244084707346),(233,170432825843765),(236,4686036000755102949417),(245,114859759342613973703311405),(271,9408852910117871952025),(276,544992733543440420),(277,126452159684713),(279,9335047902374241239068),(283,2361444477154332344336),(288,101715093651496),(302,114860939934234693262360653),(308,7121298999746991915048),(324,572023680512360473),(330,169329421623301),(337,309521583037360596154547601426),(349,1819487788119474205),(353,1013398437112578076),(354,221504823938215409391160097888951171349235512337645574),(355,14093884498193162969135),(357,12986944728737727643665),(358,12545173134338767101957),(359,106115557072948),(366,1387155418836803613),(371,11806488233050628382752),(396,1013431976244813977),(399,93701123101156763748442153),(401,1860040528415645746),(407,69827109331009),(411,572025880273395757),(425,12839492374438441771036),(426,224308895670348),(435,1711436586065436741),(441,9335065929974206136480),(442,1144053407936053374),(444,81917106159640),(452,63477573697288734476364013758879252556),(464,9371959417022582866041),(473,1540284404982276118),(512,1819489987679658030),(520,15975173135897138208809),(525,7647018131244049389835519529590825),(535,1139534415212847257),(536,1876020),(537,1387177409069359124),(540,5132006768635977921441615959269429),(549,8302016736649616670880),(555,139103523487844),(561,37480242601799905253564444),(572,563016480385064989),(583,170434436251701),(589,170434436784181),(592,9150598488138068787264),(593,945824578020953225473837973548),(603,68725181423645),(634,544982287713116165),(647,119686054439279543999332385),(651,1697903792789823493),(680,1744948),(693,1540370717047709781),(709,170427658084359),(716,170432825442329),(718,218254266122244),(720,222652312633348),(725,563017029335293981),(726,3547445),(727,9298230997419579277484),(736,4095636594410358423596),(745,126459139006569),(750,544992733878886417),(753,3547433),(755,76170481055921719178928181),(756,217707194990636),(759,224854020571180),(761,210015244525627),(762,1013430327178879126),(763,1787975784867209222),(765,2535600807638517566212861573054508),(768,69827377963118),(775,3547447),(778,224307217989731),(779,1878069769794920477),(781,14020088513049668362285),(782,1441187619047546897),(785,1396185707835727894),(786,3547457),(794,1531274456545263635),(796,3318087),(801,170432825540633),(805,572024229797994543),(807,69827377963105),(817,126035202730826948493983789),(820,10920940888539839766533),(821,1783494178157273166),(828,125352446599209),(831,762589200042650530363560067078),(833,170430141308978),(835,572025880273813601),(839,8302025744948584366240),(848,1040471),(850,37782363340203724858834988),(851,69827377684533),(853,544992733543440404),(855,572023677492101152),(863,4686017987456105152544),(864,117108257235078),(876,767561209891769560786784108550),(887,1387155418501259293),(927,544992733879042077),(973,188022797295635),(979,11806488200064071442464),(980,3416421),(983,69827109330969),(984,3383639),(988,210015244755041),(989,3416445),(991,1396185707030372393),(994,66498890031614532596768916),(997,170428463489046),(998,170430141284405),(1000,3383679),(1004,1396163716596441095),(1007,4686036011203080994878),(1012,3514721),(1013,1387164214124421140),(1015,119307280056406),(1017,3416405),(1018,1387164214594281513),(1028,169328347742228),(1031,3320765255823988736044),(1032,2039860),(1045,17047216301),(1052,725165861937872960),(1056,3383655),(1063,4686036011203080978492),(1066,1396185707835703334),(1076,1720444885033271361),(1077,11363487112520941248532),(1081,114861087508177387602190381),(1087,1396185707835727910),(1088,11806488200064943915055),(1108,1013430327111753888),(1117,170427859386390),(1118,8302007727800557142149),(1124,1040450275608043655),(1131,2140020493476518051844),(1132,1040455223477985487),(1136,4612230989719984816164),(1142,1013428677844263072),(1145,4464580491881843671062),(1146,1720444882952626235),(1148,126451958226985),(1175,140203236565190),(1177,544992736026566716),(1182,121332028120386467543837097988),(1183,680113370842333237),(1184,1004372544281583720),(1185,113945944440104512735682601),(1200,1396172512890789910),(1209,2072628),(1211,123709488275616),(1223,1396172513696170031),(1228,9371905325438677262389),(1230,14020088513050138124341),(1239,1035946675980648582),(1243,7969822190145161560199),(1252,572025880273862718),(1280,544992735355478066),(1282,118761685901462),(1294,1387177408263856148),(1317,11806479192865823432736),(1347,544992733677658150),(1353,1035953266741813289),(1359,118207768879236),(1362,15385147574503101579341),(1370,572025880273813598),(1378,169334790332452),(1379,140203236565158),(1389,1842007985816510510),(1393,572025878662881333),(1407,1396185710385864745),(1420,807226369962101599172454383657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2712254 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x25c3ac80550015 0xc087854900fa 0x15aa02ac7570d42 0x1d642ac86b10f62) (w 0x15400487710742 0x263508003004a 0x17ec525812b0c45 0x107c28486250c1e)) (q (w 0x5044e486bd0d62 0x192c1288559066e 0xbb415a80030ac2 0x126024875880ab) (w 0x17ba004c0090ead 0x1afc1aa805103d6 0xad4001856105e6 0x1acc3dd86bd0c4a))) (q (q (w 0xc023800880a3 0x1f63438002808f 0x155c0968091008e 0x21a04bc0470006) (w 0x1ac43e886bd0c1e 0x2463a48091010f 0xdb417980510fbd 0xb1c15a899d109e)) (q (w 0x1435987bb0ac2 0xf2c2ab86b10fa2 0x1f12028c0030012 0x12c38c85e702d2) (w 0xd415280290a92 0xbb407286230062 0x1af42d6860f04a2 0xf941dc80030aae)))) (q (q (q (w 0x24402880090016 0xc0048557012e 0x13c004404b808e 0x10e2048c0030096) (w 0x24f204bc03501ba 0x145c357831102a6 0xfa40b480968133 0x944005870d0ece)) (q (w 0x18940688098812f 0x33417680310b5a 0x155c35e860f0c46 0xb3403240998006) (w 0x16b404c84010b42 0xbb401886b30fe6 0x9440388623019a 0x1ac442083cb000a))) (q (q (w 0x155c35c86bd0c1e 0x1d8404b80030012 0x188c072804b0b5a 0x183c17680310122) (w 0xc00485570d7a 0x8bc476868e812f 0x1d241f480dd0586 0x1684166874a8133)) (q (w 0x26437782bb0a8e 0xbfc1378031019a 0x1d4435987f30b5a 0x1412880710016) (w 0x183c35888410796 0x242ab86b90d7a 0x12c04b87450006 0x5a402640318122))))) (q (q (q (q (w 0xb741f481110882 0x1dc405b80a90182 0x1af42d6800b0062 0x12c00180070aae) (w 0xc600483cb0122 0xc00480870aad 0xc404880510e92 0x21cc035850e809b)) (q (w 0x1dc1378a4b00b2 0x1eec3d4862505d6 0x9444c782b50d66 0x10cc050808f0c1e) (w 0xc2ab86bd0b5a 0xc40268771016e 0xf2c0258091000a 0xc60018009000e))) (q (q (w 0x1426880650ec1 0xc400483cb020a 0x2b8c025c7430006 0x153402a8754809b) (w 0xc00280250ba6 0xc402680090796 0x1c3b187430096 0x26ba002c0030012)) (q (w 0x9417f826f017a 0x13c1f280af04a2 0x183c00580030012 0xc00285570d7a) (w 0x2400e800a8063 0xc1158030803b 0x11c001864f004a 0x1c442178718804b)))) (q (q (q (w 0xc2c03a87608063 0x16ac4bb8754808f 0x743ac870b02ea 0x2c00483cb0fde) (w 0x442023c0470ac2 0x20c00e8771096e 0x11c03380c107d2 0x1c1e5800b004a)) (q (w 0x1418580030012 0x144b0874c800b 0x7608287428013 0x2dc05189991265) (w 0xc00383cb003a 0xd4c1918462803b 0xec431a86150786 0x13d42fb80630fd6))) (q (q (w 0x2b6c2f487670cda 0x68420882a70052 0x1e417680cb01ca 0x944068887f0f7e) (w 0x1ac41e580c10e92 0x1af42d6860f0c4a 0x142ab86b30fe6 0x220200ec01d0006)) (q (w 0x21ac33f8005044e 0x3c0894025800a 0x26dc35e80d9001a 0x154c0d8855701ee) (w 0x5a41f48003000a 0x1ba2007c00b003a 0xdcc00280030bba 0x14c01b846906ba)))))) (q (q (q (q (q (w 0xfa42a981b101f6 0xa9406d809f02d2 0x340138013004a 0x1ac43e8862510d6) (w 0x142ab86bd0b5a 0x2c05380ad0006 0x4e00e800f010a 0x3ec2ee80530dd5)) (q (w 0x1c00285530362 0x36c00e816907d2 0x3c05380ad001a 0x3600180130016) (w 0x4540bf8ac501ed 0x394179861d0226 0x1af42d686250016 0x123c00180050aae))) (q (q (w 0x183c2a981b105e6 0xc00285570d7a 0x3e00e800b07d2 0x3c08882b30e7d) (w 0x3600680030796 0x202422488f50db1 0x3dc04283dd0d56 0x162c13780bd019a)) (q (w 0x154c0d8825105fe 0x183c005801d07d2 0x1ac43e886bd0b5a 0x1c00687530aae) (w 0x11ec41c8003000a 0x3e005801d001a 0x1b642b482ab0205 0x162c1378131019a)))) (q (q (q (w 0x183c359825105fe 0xc00285570d7a 0xc00387530027 0x36006800f0e12) (w 0x43c2a381d90ec1 0xc26a83cb0cf2 0x363a1800d000a 0xc0608aff0f01)) (q (w 0x185c38a400f800a 0x2aa00ec7910ed6 0x1524012c00515fe 0x2c18f842f001e) (w 0x1af4307800d0796 0xc00280070aae 0x2a42a4802e804f 0xc2c1e5802700ce))) (q (q (w 0x9e0018007001a 0x2c03e802d001d 0x1af4307800d0796 0xa601380030aae) (w 0x3c0348aff0039 0x341e5800b004a 0x155c35e860f0d66 0x9c2b78003000a)) (q (w 0x4dc3c9400f8052 0x16b4013803b001e 0x1400385570d7a 0x41c07a400f8006) (w 0x23243608a05007a 0x24fc001401d87ca 0x9e0098718804b 0x3400e81670a92))))) (q (q (q (q (w 0x2c0078003000e 0x9623d8025003b 0xf2c01285490151 0x1c2ab80390006) (w 0x4401840258006 0x22f421b801300ba 0x5d4217835d01ea 0x281401e801d08d2)) (q (w 0x1b0400285570d66 0x2c1f2800f1192 0x34185800300ce 0x19c24d80250796) (w 0x183c006830b0796 0x9400185570d7a 0x762fa844a8023 0x2c00189410079))) (q (q (w 0x22a41ae40118022 0x126c0084029816a 0xc2ab86bd0c1e 0x340ba801c8023) (w 0x7600583e511b2 0x236400e8029153d 0xf2c00880c102ea 0xf940078003001a)) (q (w 0xd2007c0250016 0x6c3e580cd058a 0xbfc2c587b90be6 0x178c00580e10026) (w 0x94435887d10b5a 0x155c35e860f0f7e 0xbc008c003000a 0xac006830b000e)))) (q (q (q (w 0x1e1200dc00f0006 0x19c005802700d2 0xf2c006830b0006 0x6c085800c803b) (w 0x19aa00ec01b003a 0x1f2c039846700d6 0x13d417f858b156a 0x183c3c387670f7e)) (q (w 0xec12886b30fe6 0x142ab86bd0b5a 0x1a438640258006 0x1c00587710026) (w 0x1ca009c00d0006 0x11242c5848b0816 0x1a408880ef0f7e 0xf2c009861709ea))) (q (q (w 0x94435987f30c1e 0x155c35e85ad0076 0xfa40068175000a 0x3c00d801d004a) (w 0x1e0058003000e 0x3e002800300fe 0x16ac38580690091 0x19e42a387610ac2)) (q (w 0xf2c087800b001a 0x14003800f0eaa 0x4b400840078006 0x1dea006c0030aae) (w 0x1af430786830a92 0x94400180070aae 0x32007c3b90192 0x17c16240118772))))))) (q (q (q (q (q (q (w 0x1e6c0e582291012 0x1f3408b845505f6 0x183c002800b01c2 0x1ec435e85ad0bc6) (w 0x1d5c12880030d62 0x1af430780070b16 0xee400180050aae 0x4e007830b04a2)) (q (w 0xc2c00980410ec1 0x3e0018007001e 0x4e00380190e8d 0xf4200cc6bd000a) (w 0x22ec03d81b31632 0x5fc31c845112c2 0x10c037801701fe 0x5415a843311c2))) (q (q (w 0x1ec42f1800b01c2 0x1f642d6803b0d62 0x155c35e860f04a2 0x12b200ac003000a) (w 0x72c29b874b052a 0x1e6c479892f0272 0x11e417d80090676 0x35404a811708aa)) (q (w 0x183c00580e10f9a 0x1ec43d486bd0b5a 0x6400a87530d62 0x3c00285570d66) (w 0x2600880030772 0x142ab80130d79 0x280400140118006 0x4943fa401384a2)))) (q (q (q (w 0x153406f874b0102 0xb0c21d80f7136e 0xc2a981b10e12 0x1c3ac83ef000a) (w 0x72a00ac06d0016 0x5450e81310116 0x16b43e6811705f6 0x1af430782510fb2)) (q (w 0x155c00480110026 0x26001800f000a 0xb2a008c0070ead 0x97411b880f02aa) (w 0x235c29982a3038e 0x22ec1d983cf0f36 0x35408b845505f6 0x1eec2f1860f0f9a))) (q (q (w 0x1fa435887b10d66 0x1af42d6803b0d76 0x4400180050aae 0x250418c40138616) (w 0x4c3ac80030016 0xc6410f8762802b 0x5400987590016 0x8a2004c00f0012)) (q (w 0x1b6446b8457007e 0x161c06685310a8e 0x116c27a8a870f96 0x162c00682ff0be6) (w 0x1acc3d486bd0c1e 0x142ab86b10fa2 0x1d841ba875904a2 0xc0048001000e))))) (q (q (q (q (w 0x1c3dc80928017 0x1d6400580030002 0x1ac43d887d10012 0x42005c0030aae) (w 0x183c00583a103a6 0x2400085570d7a 0x3aa004c003000e 0x193c3b0400b8772)) (q (w 0x22ea006c0030016 0x67415a8043011a 0x1d8c0598ac70e86 0xee400388f9001a) (w 0x156435e85ad0c1e 0x2400587610022 0x42006c0050006 0x8c05f400f8d42))) (q (q (w 0x1ac43d880d508aa 0x1d8c28880110ab2 0x240068a93001e 0x1d8a006c003000a) (w 0x1d8447c80890d4e 0x1400180090016 0x1c00687590022 0x1400180090cf2)) (q (w 0x1ec43e883888017 0x1acc3588aa50eb2 0xeb401081930ac2 0x1d5c3aa87630ab2) (w 0x1400484d50212 0x1c001800b0002 0x16224841a8007 0x2042003c0030aa1)))) (q (q (q (w 0x2e3af80098006 0x272006c0030861 0xc0a3400f8572 0xb9c07988688023) (w 0x1f7a009c5610f4e 0xbb426a8557000a 0xc00f8742800b 0x5e00182ce802b)) (q (w 0xde200cc00312e5 0xc120401b8006 0x7e0018268803b 0x3a001c0030089) (w 0x19a41e2400f8846 0x17a4251859d06ce 0x14ec12b80330d4a 0x215413981eb024e))) (q (q (w 0x1fcc3dd87d1096a 0x1424312860f0bc6 0x1acc35889430a16 0x158417681990d7a) (w 0x13541d084a10aae 0x860d185530002 0xa011c10d0ec1 0x3e2001c16900ae)) (q (w 0x1d62009c0130266 0x963a1875f065e 0x1d6401287af0021 0x343ad40118ebe) (w 0x460048010804b 0x1d82013c4d10239 0xc38540198032 0x743aa800f0036)))))) (q (q (q (w 0x64003801107d2 0x3e013880e8007 0x21a2001c0030ead 0x189400280138026) (w 0x1acc3dd861b0d7a 0x1ac43e880190ac2 0xfa401284d70aae 0x4a002c0030022)) (q (w 0x189418580110042 0x1acc3dd861b0d7a 0x1ac43e880190ac2 0x9400184d70aae) (w 0x1bd400380050eca 0x7a001c0150016 0x1bd2002c0171056 0x156402d80038006))) (q (q (w 0x4e23d80228017 0x170200ac00b0022 0x14e412b8663001e 0x190c233845f041e) (w 0x183c1448ab50b32 0x1acc3dd87a90d7a 0x542b080250aae 0x180400940038006)) (q (w 0x18400285af0a0e 0x442c08743023e 0xc26b800d099e 0x243af800b004a) (w 0x2001c7630d42 0x243af8003000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h64 h91 h100 h120 h122 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2712254 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1128,(R u37 Z2287 37),Z3569⟩,⟨(R u65 Z443 65),Z1436,(R (R Z2458 u44 44) u64 64),Z3773⟩,⟨(R u15 Z619 15),(R u15 Z1573 15),(R u120 Z2794 120),Z3938⟩,⟨Z898,(R u37 Z1959 37),Z3211,Z4134⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),Z2347,Z3616⟩,⟨Z479,(R u85 Z1487 85),Z2553,Z3823⟩,⟨Z700,(R Z1656 u128 128),(R u120 Z2892 120),(R (R Z4022 u36 36) u100 100)⟩,⟨(R u27 Z944 27),(R (R Z2034 u36 36) u56 56),Z3325,(R u27 Z944 27)⟩⟩,⟨⟨(R u65 Z129 65),Z1219,Z2371,Z3665⟩,⟨Z516,Z1520,Z2630,Z3868⟩,⟨(R u15 Z749 15),(R (R Z1787 u33 33) u36 36),(R u122 (R u121 Z2974 121) 122),Z4049⟩,⟨(R Z1011 u28 28),(R (R Z2140 u44 44) u58 58),Z3436,(R Z1011 u28 28)⟩⟩,⟨⟨Z262,(R (R Z1310 u28 28) u58 58),Z2399,Z3721⟩,⟨Z565,Z1553,(R u120 Z2678 120),(R (R Z3906 u36 36) u100 100)⟩,⟨Z795,(R u37 Z1906 37),(R u57 Z3106 57),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u85 Z1066 85),(R (R Z2222 u105 105) u123 123),Z3512,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),(R (R Z2325 u105 105) u125 125),Z3575⟩,⟨Z463,Z1440,Z2483,Z3783⟩,⟨Z650,(R (R Z1605 u79 79) u91 91),Z2823,Z3946⟩,⟨(R Z906 u17 17),(R u37 Z1970 37),(R (R Z3236 u59 59) u64 64),Z4141⟩⟩,⟨⟨(R u1 Z90 1),Z1188,Z2353,Z3632⟩,⟨Z488,Z1504,(R Z2562 u58 58),Z3833⟩,⟨Z723,Z1729,(R u120 Z2908 120),Z4026⟩,⟨(R Z959 u17 17),(R u120 Z2057 120),Z3333,(R Z959 u17 17)⟩⟩,⟨⟨Z149,Z1225,Z2382,Z3689⟩,⟨Z521,Z1529,(R Z2643 u113 113),Z3875⟩,⟨(R u15 Z780 15),Z1811,(R u122 (R u121 Z2978 121) 122),Z4070⟩,⟨Z1020,(R Z2165 u105 105),Z3458,Z1020⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1314 u28 28) u58 58),Z2409,Z3742⟩,⟨(R (R Z591 u28 28) u44 44),(R u27 Z1558 27),(R u120 Z2686 120),Z3916⟩,⟨Z816,(R u37 Z1911 37),(R u57 Z3118 57),Z4116⟩,⟨(R u21 Z1078 21),Z2256,Z3521,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1143 21),Z2335,Z3589⟩,⟨Z471,Z1447,(R Z2487 u128 128),Z3789⟩,⟨Z671,(R (R Z1628 u28 28) u64 64),(R u120 Z2837 120),Z3952⟩,⟨Z923,(R u101 Z1986 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4152⟩⟩,⟨⟨(R u1 Z102 1),Z1196,Z2359,Z3639⟩,⟨Z498,Z1511,(R Z2590 u113 113),Z3858⟩,⟨(R u15 Z730 15),(R (R Z1735 u33 33) u36 36),(R u57 Z2923 57),Z4035⟩,⟨Z989,(R u57 Z2074 57),Z3351,Z989⟩⟩,⟨⟨(R Z164 u36 36),(R u57 (R u27 Z1239 27) 57),Z2387,Z3707⟩,⟨(R u27 (R u15 Z529 15) 27),Z1538,Z2649,Z3881⟩,⟨(R u15 Z784 15),(R u37 Z1875 37),(R u122 (R u121 Z2982 121) 122),Z4077⟩,⟨Z1038,(R (R Z2194 u44 44) u59 59),Z3489,Z1038⟩⟩,⟨⟨Z377,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2416,Z3758⟩,⟨Z609,Z1562,Z2770,Z3923⟩,⟨Z820,(R u101 Z1933 101),Z3168,Z4123⟩,⟨(R u21 Z1085 21),Z2265,Z3540,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1157 85),Z2342,Z3602⟩,⟨Z475,(R u21 Z1462 21),Z2542,Z3810⟩,⟨Z688,Z1635,(R u120 Z2841 120),Z3959⟩,⟨(R Z932 u81 81),(R u101 Z2000 101),Z3318,(R Z932 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),Z1213,Z2367,Z3649⟩,⟨Z503,Z1516,(R Z2615 u59 59),Z3862⟩,⟨(R u15 Z743 15),(R (R Z1761 u97 97) u100 100),(R u57 Z2927 57),Z4042⟩,⟨Z996,Z2117,Z3412,Z996⟩⟩,⟨⟨Z184,(R u57 (R u27 Z1251 27) 57),(R u15 Z2391 15),Z3715⟩,⟨Z542,Z1542,(R Z2669 u56 56),Z3895⟩,⟨Z789,(R u101 Z1891 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z4105 u36 36) u100 100)⟩,⟨(R u21 Z1044 21),(R (R Z2217 u105 105) u123 123),Z3500,(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z414 1),Z1432,(R Z2432 u79 79),Z3763⟩,⟨Z615,(R u15 Z1569 15),(R u120 Z2790 120),Z3930⟩,⟨Z883,(R u101 Z1938 101),(R (R Z3181 u58 58) u64 64),Z4130⟩,⟨(R u85 Z1108 85),Z2276,Z3563,(R u85 Z1108 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,Z2299,Z3570⟩,⟨(R (R Z455 u89 89) u105 105),Z1437,(R (R Z2460 u44 44) u64 64),Z3774⟩,⟨(R u15 Z621 15),Z1583,(R u120 Z2795 120),Z3939⟩,⟨Z899,(R u37 Z1960 37),(R (R Z3232 u59 59) u64 64),Z4138⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1171 85),Z2348,Z3618⟩,⟨Z480,(R (R Z1496 u89 89) u125 125),Z2554,Z3824⟩,⟨Z718,(R Z1657 u128 128),(R u120 Z2897 120),Z4023⟩,⟨(R u27 Z945 27),(R u120 Z2045 120),Z3327,(R u27 Z945 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1221 120),Z2373,Z3666⟩,⟨(R u27 (R u15 Z518 15) 27),Z1521,Z2639,Z3872⟩,⟨Z777,(R (R Z1788 u33 33) u36 36),(R u122 (R u121 Z2975 121) 122),(R (R Z4067 u36 36) u100 100)⟩,⟨(R Z1013 u28 28),(R (R Z2141 u44 44) u58 58),Z3437,(R Z1013 u28 28)⟩⟩,⟨⟨Z288,(R (R Z1311 u28 28) u58 58),(R u15 Z2400 15),Z3722⟩,⟨(R (R Z588 u28 28) u44 44),(R u27 Z1554 27),(R u120 Z2680 120),Z3909⟩,⟨Z796,(R u37 Z1907 37),(R u57 Z3111 57),(R (R Z4113 u36 36) u100 100)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2250,Z3515,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1140 21),Z2329,Z3577⟩,⟨Z465,(R Z1441 u91 91),(R Z2484 u128 128),Z3784⟩,⟨Z654,Z1606,Z2824,(R (R Z3949 u36 36) u100 100)⟩,⟨(R Z908 u17 17),(R u37 Z1972 37),(R Z3237 u59 59),Z4145⟩⟩,⟨⟨(R u1 Z91 1),Z1190,Z2354,Z3633⟩,⟨Z489,Z1506,(R Z2563 u58 58),Z3835⟩,⟨(R u15 Z725 15),Z1730,(R (R u120 Z2909 120) u128 128),Z4027⟩,⟨Z969,(R Z2059 u100 100),Z3337,Z969⟩⟩,⟨⟨Z155,(R u120 Z1226 120),Z2383,Z3690⟩,⟨(R u27 Z522 27),Z1530,(R (R Z2644 u113 113) u123 123),Z3876⟩,⟨(R u15 Z781 15),(R (R Z1813 u97 97) u100 100),(R u122 (R u121 Z2979 121) 122),Z4071⟩,⟨Z1031,Z2170,Z3460,Z1031⟩⟩,⟨⟨(R u15 Z309 15),(R Z1335 u89 89),Z2411,Z3746⟩,⟨Z597,(R u27 (R u15 Z1559 15) 27),(R u120 Z2691 120),Z3917⟩,⟨Z817,(R u37 Z1912 37),(R u57 Z3124 57),Z4117⟩,⟨(R u21 Z1080 21),Z2259,Z3522,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u21 Z1144 21),Z2339,Z3591⟩,⟨Z472,(R u21 Z1449 21),(R u57 Z2490 57),Z3792⟩,⟨Z678,(R (R Z1629 u28 28) u64 64),(R u120 Z2838 120),Z3953⟩,⟨Z924,(R u101 Z1995 101),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4153⟩⟩,⟨⟨(R u1 Z103 1),Z1199,Z2362,Z3641⟩,⟨Z499,Z1512,Z2594,Z3859⟩,⟨(R u15 Z731 15),Z1755,(R u57 Z2924 57),(R (R Z4038 u36 36) u100 100)⟩,⟨Z990,(R u57 Z2076 57),Z3359,Z990⟩⟩,⟨⟨Z172,(R u57 Z1242 57),Z2388,Z3708⟩,⟨(R u15 Z530 15),Z1539,Z2651,Z3882⟩,⟨(R u15 Z785 15),(R u37 Z1879 37),Z3052,Z4078⟩,⟨Z1039,(R (R Z2195 u44 44) u59 59),Z3491,Z1039⟩⟩,⟨⟨Z397,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2420,Z3759⟩,⟨Z612,(R u15 Z1563 15),Z2771,Z3925⟩,⟨Z821,(R u101 Z1934 101),Z3178,Z4124⟩,⟨(R u85 Z1103 85),Z2268,Z3545,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1159 85),Z2343,Z3613⟩,⟨Z476,Z1470,Z2545,Z3816⟩,⟨Z694,Z1653,Z2849,Z3960⟩,⟨(R Z934 u81 81),Z2011,Z3319,(R Z934 u81 81)⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1215 120),Z2368,Z3651⟩,⟨Z507,Z1517,(R Z2616 u59 59),Z3863⟩,⟨(R u15 Z744 15),Z1765,(R u57 Z2928 57),Z4043⟩,⟨Z1001,Z2124,Z3415,Z1001⟩⟩,⟨⟨(R Z189 u100 100),Z1288,(R u15 Z2392 15),Z3716⟩,⟨Z547,Z1546,(R u120 Z2674 120),Z3896⟩,⟨Z791,(R u101 Z1895 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R (R Z4106 u36 36) u100 100)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2218 u105 105),Z3505,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z415 1),Z1433,Z2435,Z3764⟩,⟨Z616,(R u27 (R u15 Z1570 15) 27),(R u120 Z2791 120),Z3931⟩,⟨Z894,(R u101 Z1939 101),(R Z3183 u58 58),Z4131⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3564,(R u85 Z1109 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),(R u101 Z2304 101),Z3572⟩,⟨Z459,Z1438,(R (R Z2461 u44 44) u64 64),Z3775⟩,⟨(R u15 Z622 15),Z1588,(R Z2804 u117 117),Z3943⟩,⟨Z901,(R u37 Z1961 37),(R (R Z3233 u59 59) u64 64),Z4139⟩⟩,⟨⟨(R u65 Z68 65),Z1182,Z2349,Z3619⟩,⟨Z481,Z1500,Z2557,Z3825⟩,⟨Z720,(R Z1658 u128 128),(R (R u120 Z2906 120) u128 128),Z4024⟩,⟨(R u27 Z954 27),(R u120 Z2051 120),Z3328,(R u27 Z954 27)⟩⟩,⟨⟨Z141,Z1222,Z2375,Z3668⟩,⟨(R u15 Z519 15),Z1524,(R (R Z2641 u113 113) u123 123),Z3873⟩,⟨(R u15 Z778 15),Z1808,(R u122 (R u121 Z2976 121) 122),Z4068⟩,⟨(R Z1014 u28 28),(R Z2142 u58 58),Z3439,(R Z1014 u28 28)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z1312 u28 28) u58 58),(R u15 Z2401 15),Z3724⟩,⟨(R (R Z589 u28 28) u44 44),(R u15 Z1556 15),Z2682,Z3910⟩,⟨Z814,(R u37 Z1908 37),(R u57 Z3112 57),Z4114⟩,⟨Z1076,Z2253,Z3517,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1141 21),Z2330,Z3578⟩,⟨Z466,(R Z1442 u91 91),(R Z2485 u128 128),Z3786⟩,⟨(R (R Z665 u69 69) u79 79),Z1620,(R (R Z2829 u53 53) u56 56),Z3950⟩,⟨Z920,(R u37 Z1973 37),Z3257,Z4146⟩⟩,⟨⟨(R u1 Z92 1),Z1193,Z2356,Z3635⟩,⟨Z496,Z1507,(R Z2565 u58 58),Z3841⟩,⟨(R u15 Z727 15),Z1732,(R (R u120 Z2910 120) u128 128),Z4032⟩,⟨(R (R Z983 u81 81) u91 91),(R u57 Z2067 57),Z3339,(R (R Z983 u81 81) u91 91)⟩⟩,⟨⟨Z158,(R u120 Z1227 120),Z2385,Z3694⟩,⟨(R u27 (R u15 Z524 15) 27),Z1536,(R (R Z2646 u113 113) u123 123),Z3879⟩,⟨(R u15 Z782 15),(R (R Z1814 u97 97) u100 100),(R u122 (R u121 Z2980 121) 122),Z4072⟩,⟨Z1036,(R (R Z2191 u44 44) u59 59),Z3467,Z1036⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2413,Z3749⟩,⟨Z604,(R u27 Z1560 27),(R Z2697 u100 100),Z3918⟩,⟨Z818,(R u37 Z1913 37),(R Z3129 u53 53),Z4121⟩,⟨(R u21 Z1081 21),Z2261,Z3524,(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1154,Z2340,Z3596⟩,⟨Z473,(R u21 Z1452 21),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3794⟩,⟨Z681,(R (R Z1631 u28 28) u64 64),(R u120 Z2839 120),Z3954⟩,⟨Z926,(R u101 Z1996 101),(R (R Z3261 u125 125) u128 128),Z4166⟩⟩,⟨⟨(R u1 Z104 1),(R Z1205 u56 56),Z2365,Z3644⟩,⟨Z500,Z1513,Z2606,Z3860⟩,⟨(R u15 Z734 15),Z1756,(R u57 Z2925 57),Z4039⟩,⟨Z992,(R u57 Z2080 57),Z3399,Z992⟩⟩,⟨⟨Z175,(R u57 Z1245 57),(R u15 Z2389 15),Z3710⟩,⟨(R u27 (R u15 Z531 15) 27),Z1540,Z2656,Z3883⟩,⟨(R u15 Z786 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R (R Z4103 u36 36) u100 100)⟩,⟨Z1040,Z2201,Z3495,Z1040⟩⟩,⟨⟨Z404,(R (R u27 Z1367 27) u59 59),Z2425,Z3760⟩,⟨Z613,(R u27 (R u15 Z1565 15) 27),(R (R Z2776 u53 53) u56 56),(R (R Z3928 u36 36) u100 100)⟩,⟨Z822,(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64),Z4125⟩,⟨(R u85 Z1104 85),(R Z2273 u100 100),Z3546,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1166 85),Z2345,Z3614⟩,⟨Z477,(R u85 Z1475 85),Z2547,Z3817⟩,⟨Z695,(R Z1654 u128 128),(R u120 Z2888 120),Z4017⟩,⟨Z936,Z2020,Z3321,Z936⟩⟩,⟨⟨(R u65 Z126 65),Z1216,Z2369,Z3661⟩,⟨Z512,Z1518,(R Z2618 u59 59),Z3864⟩,⟨(R u15 Z747 15),Z1782,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4047⟩,⟨Z1005,Z2135,Z3432,Z1005⟩⟩,⟨⟨(R Z190 u100 100),Z1294,(R u15 Z2395 15),Z3718⟩,⟨(R (R Z559 u79 79) u91 91),Z1547,Z2675,Z3900⟩,⟨Z793,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R (R Z4107 u36 36) u100 100)⟩,⟨(R u85 Z1060 85),(R (R Z2219 u105 105) u123 123),Z3508,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z420 1),Z1434,Z2439,Z3765⟩,⟨Z617,(R u27 Z1571 27),(R u120 Z2792 120),Z3932⟩,⟨Z896,(R u101 Z1940 101),(R (R Z3184 u58 58) u64 64),Z4132⟩,⟨(R u85 Z1111 85),(R u37 Z2281 37),Z3566,(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),(R u101 Z2317 101),Z3574⟩,⟨Z462,Z1439,(R Z2482 u128 128),Z3776⟩,⟨(R Z643 u5 5),(R (R Z1600 u79 79) u91 91),Z2806,Z3944⟩,⟨Z903,(R u37 Z1969 37),(R (R Z3234 u59 59) u64 64),Z4140⟩⟩,⟨⟨Z88,Z1187,Z2351,Z3620⟩,⟨Z486,Z1501,Z2560,Z3830⟩,⟨Z721,Z1712,(R (R u120 Z2907 120) u128 128),Z4025⟩,⟨(R u27 Z956 27),Z2052,Z3331,(R u27 Z956 27)⟩⟩,⟨⟨Z146,(R u120 Z1223 120),Z2380,Z3670⟩,⟨(R u27 Z520 27),Z1527,(R (R Z2642 u113 113) u123 123),Z3874⟩,⟨(R u15 Z779 15),Z1809,(R u122 (R u121 Z2977 121) 122),Z4069⟩,⟨(R Z1015 u28 28),(R (R Z2143 u44 44) u58 58),Z3449,(R Z1015 u28 28)⟩⟩,⟨⟨(R u15 Z305 15),(R Z1313 u58 58),(R u15 Z2402 15),Z3735⟩,⟨(R (R Z590 u28 28) u44 44),Z1557,(R u120 Z2684 120),Z3915⟩,⟨Z815,(R u37 Z1910 37),(R u57 Z3117 57),Z4115⟩,⟨(R u21 Z1077 21),Z2255,Z3519,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1142 21),Z2332,Z3579⟩,⟨Z469,(R Z1444 u91 91),(R Z2486 u128 128),Z3787⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1627 u28 28),(R (R Z2830 u53 53) u56 56),Z3951⟩,⟨Z922,(R u101 Z1985 101),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4147⟩⟩,⟨⟨(R u1 Z99 1),Z1194,Z2358,Z3637⟩,⟨Z497,Z1510,(R Z2567 u58 58),Z3854⟩,⟨(R u15 Z728 15),(R (R Z1734 u33 33) u36 36),(R (R u120 Z2911 120) u128 128),Z4033⟩,⟨(R (R Z988 u81 81) u91 91),(R u57 Z2070 57),Z3341,(R (R Z988 u81 81) u91 91)⟩⟩,⟨⟨(R Z163 u36 36),(R u120 Z1228 120),(R u15 Z2386 15),Z3696⟩,⟨(R u27 Z528 27),Z1537,Z2647,Z3880⟩,⟨(R u15 Z783 15),(R u37 Z1873 37),(R u122 (R u121 Z2981 121) 122),Z4076⟩,⟨Z1037,(R (R Z2193 u44 44) u59 59),Z3488,Z1037⟩⟩,⟨⟨Z370,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2414,Z3756⟩,⟨Z606,(R u15 Z1561 15),Z2753,Z3922⟩,⟨Z819,(R u101 Z1932 101),Z3158,Z4122⟩,⟨(R u21 Z1083 21),Z2262,Z3525,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1156 85),Z2341,Z3598⟩,⟨Z474,(R u21 Z1461 21),Z2541,Z3795⟩,⟨Z683,(R (R Z1632 u28 28) u64 64),(R u120 Z2840 120),Z3958⟩,⟨Z927,(R u101 Z1998 101),Z3317,Z4167⟩⟩,⟨⟨(R u65 Z116 65),(R Z1206 u56 56),Z2366,Z3645⟩,⟨Z501,Z1515,Z2610,Z3861⟩,⟨(R u15 Z740 15),(R (R Z1760 u97 97) u100 100),(R u57 Z2926 57),Z4041⟩,⟨Z995,(R u57 Z2083 57),Z3408,Z995⟩⟩,⟨⟨Z181,(R u57 (R u27 Z1248 27) 57),Z2390,Z3713⟩,⟨(R u27 Z532 27),Z1541,Z2662,Z3886⟩,⟨(R u15 Z787 15),(R u101 Z1889 101),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R (R Z4104 u36 36) u100 100)⟩,⟨Z1041,Z2214,Z3496,Z1041⟩⟩,⟨⟨(R u1 Z408 1),Z1431,(R Z2430 u79 79),Z3762⟩,⟨Z614,(R u27 Z1566 27),(R (R Z2777 u53 53) u56 56),Z3929⟩,⟨Z823,(R u101 Z1937 101),(R (R Z3180 u58 58) u64 64),Z4126⟩,⟨(R u85 Z1106 85),(R Z2275 u100 100),Z3547,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u85 Z1167 85),Z2346,Z3615⟩,⟨Z478,(R u85 Z1481 85),Z2551,Z3820⟩,⟨Z697,(R Z1655 u128 128),(R u120 Z2891 120),Z4019⟩,⟨(R u27 Z941 27),Z2026,Z3322,(R u27 Z941 27)⟩⟩,⟨⟨(R u65 Z128 65),(R u120 Z1217 120),Z2370,Z3663⟩,⟨(R u27 Z515 27),Z1519,(R Z2619 u59 59),Z3866⟩,⟨(R u15 Z748 15),Z1785,(R u122 (R u121 Z2973 121) 122),Z4048⟩,⟨(R Z1010 u28 28),(R (R Z2138 u44 44) u58 58),Z3433,(R Z1010 u28 28)⟩⟩,⟨⟨Z261,Z1305,(R u15 Z2398 15),Z3719⟩,⟨(R (R Z564 u79 79) u91 91),Z1551,Z2677,Z3903⟩,⟨Z794,Z1905,(R (R Z3103 u123 123) u128 128),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u85 Z1062 85),(R (R Z2220 u105 105) u123 123),Z3509,(R u85 Z1062 85)⟩⟩,⟨⟨Z429,Z1435,(R (R Z2456 u44 44) u64 64),Z3767⟩,⟨Z618,(R u27 (R u15 Z1572 15) 27),(R u120 Z2793 120),Z3933⟩,⟨Z897,(R u101 Z1941 101),(R (R Z3208 u125 125) u128 128),Z4133⟩,⟨(R u85 Z1112 85),(R u37 Z2284 37),Z3568,(R u85 Z1112 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
