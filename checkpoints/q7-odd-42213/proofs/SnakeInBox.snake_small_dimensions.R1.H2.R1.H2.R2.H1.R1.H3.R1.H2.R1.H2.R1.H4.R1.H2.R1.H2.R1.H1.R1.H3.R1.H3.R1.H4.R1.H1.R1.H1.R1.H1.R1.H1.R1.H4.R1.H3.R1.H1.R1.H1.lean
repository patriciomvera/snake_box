import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s2725174 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 35737416605713) (lf 14027448465) (lf 3383707)) (node (lf 6493974569610265067656) (lf 106115288719529) (lf 69825364451359) (lf 3162451)) (node (lf 120407194820755) (lf 139100905906333) (lf 69826438291535) (lf 1376296)) (node (lf 100616656707719) (lf 1459221259950268420) (lf 8523849851) (lf 100616656707719))) (node (node (lf 11074183301) (lf 7084346957107568115856) (lf 1810581) (lf 3178789)) (node (lf 29139004465171) (lf 4228358203) (lf 193520556818512) (lf 3309933)) (node (lf 88521357582479) (lf 69823216705591) (lf 17248936113) (lf 123158187999296)) (node (lf 101716705222821) (lf 126457663250566) (lf 1711436586065559612) (lf 101716705222821))) (node (node (lf 13356032135) (lf 1387137825643986964) (lf 14967087323) (lf 3375413)) (node (lf 1237015) (lf 35738222026805) (lf 1892455) (lf 3219847)) (node (lf 106113677861009) (lf 140200686117023) (lf 2023651) (lf 138553498501216)) (node (lf 4094042157) (lf 6241787981) (lf 141304358887615) (lf 4094042157))) (node (node (lf 92919001325701) (lf 1396146124410372118) (lf 16980353243) (lf 3375425)) (node (lf 1253401) (lf 95509714816837451367415836) (lf 6778593321) (lf 125354526933016)) (node (lf 125905424130181) (lf 175926223028284) (lf 16980549813) (lf 125905424130181)) (node (lf 7449485359) (lf 14027448519) (lf 17249050817) (lf 7449485359)))) (node (node (node (lf 9798992004) (lf 97318524493969) (lf 15101206729) (lf 3277079)) (node (lf 1543675923) (lf 136901614297257) (lf 140202833862863) (lf 3293533)) (node (lf 10478164998020038557708) (lf 9298023808193998979228) (lf 17114718439) (lf 138549740404776)) (node (lf 127005875298439) (lf 125907571875973) (lf 8523833403) (lf 127005875298439))) (node (node (lf 1543577607) (lf 3557187603) (lf 2040033) (lf 3211559)) (node (lf 29139004465157) (lf 94905178124558541550665754) (lf 6913040483) (lf 3342703)) (node (lf 8191210140627843072142) (lf 69823216672799) (lf 140753462198448) (lf 126457259802696)) (node (lf 792726454291169416) (lf 14027399367) (lf 9445872513900345131196) (lf 792726454291169416))) (node (node (lf 40133852209159) (lf 103916265447589) (lf 14967070875) (lf 3522869)) (node (lf 30238650327059) (lf 68723570860085) (lf 1108016365720846502) (lf 3441021)) (node (lf 1351717) (lf 105015642808479) (lf 2056403) (lf 139653278580836)) (node (lf 7315365933) (lf 14832771277) (lf 9445881521099197104318) (lf 7315365933))) (node (node (lf 86321394720901) (lf 105015777091735) (lf 123709890863261) (lf 3522881)) (node (lf 153933305774088) (lf 103916399665309) (lf 68726792429613) (lf 105563585773596)) (node (lf 810742502202318980) (lf 141300197744829) (lf 17114800375) (lf 810742502202318980)) (node (lf 7449600047) (lf 16040714439) (lf 3162371) (lf 7449600047)))) (node (node (node (lf 1409392645) (lf 106114751766697) (lf 185823505571858) (lf 3424537)) (node (lf 10134659219) (lf 101716973658265) (lf 1144037465621479630) (lf 3375457)) (node (lf 6936696433977169445004) (lf 69823350956091) (lf 17114718383) (lf 109963377180726)) (node (lf 1384489) (lf 56630151028807) (lf 17114816731) (lf 1384489))) (node (node (lf 9597689991) (lf 12550840499) (lf 2039961) (lf 3195179)) (node (lf 12147925139) (lf 16845873339) (lf 1876069) (lf 3375481)) (node (lf 106113677910173) (lf 106115691405495) (lf 1007667) (lf 1867876)) (node (lf 483373) (lf 14027399305) (lf 9445872510601273245884) (lf 483373))) (node (node (lf 22541666230281) (lf 9002857885867424759972) (lf 68725987057755) (lf 3522871)) (node (lf 100615582834835) (lf 35738221912093) (lf 8121016421) (lf 3441023)) (node (lf 55528894341157) (lf 7084410014100092207262) (lf 1728691) (lf 139654620758136)) (node (lf 12684992677) (lf 13758931085) (lf 17249067261) (lf 12684992677))) (node (node (lf 9961593105864873598982) (lf 9076653869361651925158) (lf 139103053652125) (lf 3424585)) (node (lf 6789122479188201341064) (lf 106115557138589) (lf 15906676909) (lf 126454307012636)) (node (lf 30239724216359) (lf 141300197695665) (lf 17114783927) (lf 30239724216359)) (node (lf 12819226791) (lf 1712209) (lf 3260675) (lf 12819226791)))) (node (node (node (lf 11074084997) (lf 11879686289) (lf 1810643) (lf 3277083)) (node (lf 7748434236364146507923) (lf 7084382990303170461848) (lf 1843297) (lf 3539297)) (node (lf 8117414155484147122316) (lf 35738356146207) (lf 1144045712428351662) (lf 136351656640566)) (node (lf 97318121824421) (lf 127007083520135) (lf 2072701) (lf 97318121824421))) (node (node (lf 10134610055) (lf 12550824083) (lf 1794139) (lf 3326251)) (node (lf 99516339626117) (lf 12550824091) (lf 1062975421309026468) (lf 3473785)) (node (lf 123705863954577) (lf 106115691372703) (lf 2007267) (lf 2080894)) (node (lf 1532079) (lf 1695949) (lf 1720444884832075838) (lf 1532079))) (node (node (lf 110510650499207) (lf 9002857885867424645268) (lf 68725987057693) (lf 3277117)) (node (lf 100615985488019) (lf 68723570810925) (lf 8121016361) (lf 125353990062096)) (node (lf 95119098552453) (lf 9371810785588483047582) (lf 2040053) (lf 95119098552453)) (node (lf 15906218125) (lf 1695823) (lf 17249067201) (lf 15906218125))) (node (node (lf 927828394321764486) (lf 9076653868811560468630) (lf 53332690034719) (lf 3260747)) (node (lf 87421711769747) (lf 139101174472861) (lf 139104127590605) (lf 1294366)) (node (lf 10847144907794660253702) (lf 9445602264933595545760) (lf 3080313) (lf 10847144907794660253702)) (node (lf 8781505959783715618958) (lf 53331750363153) (lf 3416479) (lf 8781505959783715618958))))) (node (node (node (node (lf 1106053) (lf 35737416572945) (lf 14027432137) (lf 3326223)) (node (lf 7674638247921714299016) (lf 106115288719513) (lf 69825364353055) (lf 3277139)) (node (lf 981886983952629915) (lf 7084401006900703232156) (lf 69826438291503) (lf 123156577386536)) (node (lf 127005875314855) (lf 125907840344261) (lf 8389615707) (lf 127005875314855))) (node (node (lf 13221798021) (lf 1466419) (lf 1613973) (lf 3195173)) (node (lf 15944596496389) (lf 4094124083) (lf 193520556802128) (lf 3211631)) (node (lf 122606352326807) (lf 69823216705567) (lf 17248919761) (lf 125357211287616)) (node (lf 97318121808009) (lf 1646665) (lf 1711436585126035516) (lf 97318121808009))) (node (node (lf 7305658333200028598407) (lf 1387141674136010772) (lf 16846135515) (lf 3391797)) (node (lf 30238247673875) (lf 35738222026781) (lf 127008828350631) (lf 3375485)) (node (lf 123708011454617) (lf 105015911309471) (lf 2023635) (lf 139653010145376)) (node (lf 7315267629) (lf 7315529805) (lf 9445881521099734106334) (lf 7315267629))) (node (node (lf 110512261111941) (lf 1396149973036613654) (lf 14832853149) (lf 3408193)) (node (lf 153933305790484) (lf 106115557187765) (lf 8120770601) (lf 126454038577176)) (node (lf 125906229502117) (lf 175926223028272) (lf 2007269) (lf 125906229502117)) (node (lf 3154436111) (lf 14966989007) (lf 17249018049) (lf 3154436111)))) (node (node (node (lf 872488965) (lf 11879702697) (lf 14027399313) (lf 3326231)) (node (lf 5570207763) (lf 106115288703145) (lf 140202833862815) (lf 3342685)) (node (lf 121506572230797) (lf 1564735) (lf 16040911055) (lf 139649252048936)) (node (lf 819750800968704134) (lf 15369609413) (lf 17114833147) (lf 819750800968704134))) (node (node (lf 2617319431) (lf 3959873587) (lf 1843353) (lf 3227943)) (node (lf 10182728842672787832836) (lf 12819341499) (lf 194620404039779) (lf 3482023)) (node (lf 8191210140077751713934) (lf 69823216607263) (lf 130857723101360) (lf 136352864600136)) (node (lf 828755251310133384) (lf 114912455614601) (lf 9445872513900345000124) (lf 828755251310133384))) (node (node (lf 13745036271621) (lf 101716973625493) (lf 16846119067) (lf 3359031)) (node (lf 30238650327047) (lf 35738221977645) (lf 1071983720075411622) (lf 3539325)) (node (lf 29140078370853) (lf 140200551833775) (lf 2056371) (lf 136354877866086)) (node (lf 11879686309) (lf 15906513101) (lf 9445881518900173848766) (lf 11879686309))) (node (node (lf 112710479126669) (lf 101717107859607) (lf 16980353229) (lf 3547567)) (node (lf 10805780631) (lf 139100906021045) (lf 1639370194458083372) (lf 109961632350236)) (node (lf 1026915284316102788) (lf 106115557171377) (lf 16712130791) (lf 1026915284316102788)) (node (lf 91277957943850287122137102) (lf 13893165199) (lf 3187075) (lf 91277957943850287122137102)))) (node (node (node (lf 2483200005) (lf 11879686313) (lf 1794259) (lf 3490073)) (node (lf 10403111059) (lf 136901614280873) (lf 1008928926708908190) (lf 3408225)) (node (lf 8117288054694580748428) (lf 35738356211759) (lf 16040714415) (lf 1490998)) (node (lf 26940786663461) (lf 56629748359175) (lf 17114816699) (lf 26940786663461))) (node (node (lf 10134560903) (lf 12148170899) (lf 16711950537) (lf 3244331)) (node (lf 10537345173) (lf 12819325107) (lf 130307497681061) (lf 3408249)) (node (lf 123705863954589) (lf 106115691405471) (lf 1666398938913718322) (lf 1884262)) (node (lf 163831125229612) (lf 936859236700815496) (lf 2089087) (lf 163831125229612))) (node (node (lf 40133852274697) (lf 9002857885867424759956) (lf 53332555816989) (lf 3440955)) (node (lf 87421443301511) (lf 68723839311917) (lf 6913040457) (lf 3539327)) (node (lf 55528894275589) (lf 9371810785588751548590) (lf 9224480056518695862450) (lf 55528894275589)) (node (lf 11611185293) (lf 15906611405) (lf 141304359002305) (lf 11611185293))) (node (node (lf 87420906365063) (lf 9076653869361651925142) (lf 9298167940976811278492) (lf 3162443)) (node (lf 32437673631771) (lf 139101174472885) (lf 16980484301) (lf 138548935098396)) (node (lf 30239321546759) (lf 141300197695649) (lf 16577781943) (lf 30239321546759)) (node (lf 16040452263) (lf 53331750412361) (lf 3293443) (lf 16040452263)))) (node (node (node (lf 13221568645) (lf 106114751733905) (lf 1728709) (lf 3440925)) (node (lf 1220629) (lf 9150449853405433594008) (lf 53332690051153) (lf 3342691)) (node (lf 1302559) (lf 69823350956079) (lf 17248936173) (lf 138550679928886)) (node (lf 101716168335525) (lf 127007486173319) (lf 68726792364093) (lf 101716168335525))) (node (node (lf 13355835527) (lf 1482805) (lf 6376104027) (lf 3457327)) (node (lf 10537312389) (lf 16845856923) (lf 1099004218327990436) (lf 3506553)) (node (lf 123708011454623) (lf 140200686117047) (lf 2007251) (lf 125359358771296)) (node (lf 12483674284) (lf 1794253) (lf 1720444884831944766) (lf 12483674284))) (node (node (lf 92919001325703) (lf 1499191) (lf 12839366271999406604316) (lf 3277119)) (node (lf 100615985488007) (lf 68723570810909) (lf 6912811049) (lf 138548129792016)) (node (lf 125905692598437) (lf 1581121) (lf 16712114357) (lf 125905692598437)) (node (lf 1433647) (lf 6376005711) (lf 17249050873) (lf 1433647))) (node (node (lf 44533509398537) (lf 106115288719541) (lf 69825498701903) (lf 3293515)) (node (lf 102815008792731) (lf 103915996946589) (lf 139104127590573) (lf 123155906297886)) (node (lf 100617059377319) (lf 9445602264933595480224) (lf 17249018041) (lf 100617059377319)) (node (lf 1450033) (lf 12396576851988690042896) (lf 3449251) (lf 1450033))))) (node (node (node (node (lf 1204357) (lf 11215841098488869093392) (lf 15101206733) (lf 3522833)) (node (lf 7674638256168252850312) (lf 136902151184567) (lf 12913153249393756454942) (lf 3342675)) (node (lf 51129237069845) (lf 9298023808194401697948) (lf 69826438094895) (lf 125355600674856)) (node (lf 127004935774343) (lf 15369576645) (lf 8389615675) (lf 127004935774343))) (node (node (lf 7231862348606289805445) (lf 3691421747) (lf 1098999269451923604) (lf 3227941)) (node (lf 29139004497941) (lf 8254890043) (lf 9445746397716005126304) (lf 3244399)) (node (lf 7010483411371519295630) (lf 34638307647519) (lf 17248919729) (lf 139650862661696)) (node (lf 6789194545579406164104) (lf 12101424440460528091144) (lf 141304224522429) (lf 6789194545579406164104))) (node (node (lf 1122313) (lf 103916265447603) (lf 14832853147) (lf 3424565)) (node (lf 30238650343447) (lf 68723839311931) (lf 131407143297191) (lf 3391869)) (node (lf 123708011454609) (lf 140200551866551) (lf 2023603) (lf 126459138850916)) (node (lf 4094009381) (lf 7315628109) (lf 9445881521099734106302) (lf 4094009381))) (node (node (lf 92919001391241) (lf 101717107957927) (lf 16980386013) (lf 3440961)) (node (lf 1261021641035644936) (lf 106115557187741) (lf 1941613) (lf 86871887822876)) (node (lf 125905692565637) (lf 175926223011888) (lf 16443547829) (lf 125905692565637)) (node (lf 7449468967) (lf 16040730831) (lf 17248821441) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 12953460911) (lf 15101206673) (lf 3375385)) (node (lf 1812127763) (lf 106115288703129) (lf 140202699612319) (lf 3293535)) (node (lf 121506840682645) (lf 35738356244535) (lf 16040911023) (lf 1474612)) (node (lf 1035923583082487942) (lf 15369543813) (lf 16980599003) (lf 1035923583082487942))) (node (node (lf 1543626759) (lf 3691405331) (lf 2040009) (lf 3309863)) (node (lf 99516071190675) (lf 12685107379) (lf 15504023779) (lf 3359091)) (node (lf 88521357631641) (lf 96111964126363120197550110) (lf 140753461969072) (lf 139651399532616)) (node (lf 828759099802173576) (lf 13490512009) (lf 9445872513899808129212) (lf 828759099802173576))) (node (node (lf 22541666164741) (lf 103915996881045) (lf 9224371956933029675162) (lf 3408183)) (node (lf 10256632915856606773254) (lf 35738221977629) (lf 1108012517094375590) (lf 3359103)) (node (lf 29139809902597) (lf 140200551833759) (lf 1859795) (lf 139653412798566)) (node (lf 12685025453) (lf 14832738501) (lf 9408965512754617893054) (lf 12685025453))) (node (node (lf 112710479093893) (lf 105015642742935) (lf 14832738461) (lf 3178821)) (node (lf 10268893321) (lf 139100906021021) (lf 16980484325) (lf 1277980)) (node (lf 1026919682631049348) (lf 106115557105825) (lf 16712130743) (lf 1026919682631049348)) (node (lf 11879702695) (lf 16040845519) (lf 3227907) (lf 11879702695)))) (node (node (node (lf 4630814725) (lf 106114751766673) (lf 1728659) (lf 3522841)) (node (lf 12013723795) (lf 106115288604825) (lf 1144037465621479582) (lf 3490145)) (node (lf 8117414157133615939732) (lf 35738356211743) (lf 140203773452495) (lf 123157516910646)) (node (lf 26940786647049) (lf 127007486189767) (lf 16846119099) (lf 26940786647049))) (node (node (lf 11208302727) (lf 12550856883) (lf 16711753881) (lf 3260715)) (node (lf 99516071190661) (lf 12819325083) (lf 1099008066820260036) (lf 3424633)) (node (lf 106113677910169) (lf 140200686117051) (lf 2023669) (lf 2031736)) (node (lf 1433773) (lf 745551) (lf 69827243532351) (lf 1433773))) (node (node (lf 40134926082057) (lf 9002839869819446395028) (lf 68725987057741) (lf 3522875)) (node (lf 100615985504407) (lf 68723839311901) (lf 6913040425) (lf 92368640737296)) (node (lf 10773348923201055662084) (lf 9371810785588751548574) (lf 16980582645) (lf 10773348923201055662084)) (node (lf 15906218149) (lf 15906480269) (lf 17249067257) (lf 15906218149))) (node (node (lf 96217938927759) (lf 9076626847213796245654) (lf 1826911) (lf 3195211)) (node (lf 10404368998033204142098) (lf 106115557073053) (lf 16980484269) (lf 92369580261406)) (node (lf 56628540203047) (lf 7121298999747529801888) (lf 1144050661371723958) (lf 56628540203047)) (node (lf 16040583343) (lf 53331750395977) (lf 3326211) (lf 16040583343)))) (node (node (node (lf 11074117765) (lf 12953460905) (lf 1728661) (lf 3490077)) (node (lf 15944596496403) (lf 9150418326558640242840) (lf 1585320401457348688) (lf 3178861)) (node (lf 10551960982613777399830) (lf 69823350956063) (lf 16040960209) (lf 139650191573046)) (node (lf 92919941079177) (lf 113263121064070) (lf 1711436586065690716) (lf 92919941079177))) (node (node (lf 11208417415) (lf 1387141674136125476) (lf 6376087635) (lf 3178801)) (node (lf 12147990677) (lf 9224227824150620029082) (lf 9003074083391570215076) (lf 3539321)) (node (lf 106113677893785) (lf 106115691307167) (lf 2007219) (lf 126458870415456)) (node (lf 1417261) (lf 1794255) (lf 1720444884026638398) (lf 1417261))) (node (node (lf 110512261111943) (lf 1396149973036711974) (lf 12839492372788972978204) (lf 3309887)) (node (lf 711652314142883974) (lf 68723570745373) (lf 8121000009) (lf 92369177608216)) (node (lf 99517145063557) (lf 1441187619047702576) (lf 16980549861) (lf 99517145063557)) (node (lf 3288719399) (lf 7449747535) (lf 141304224751809) (lf 3288719399))) (node (node (lf 10035389073414974177288) (lf 101717107974313) (lf 53332689936415) (lf 3342667)) (node (lf 120407194837147) (lf 139100905971885) (lf 1135037413527748780) (lf 125354929586206)) (node (lf 96218610196615) (lf 9445602264933327044768) (lf 1153058410315284664) (lf 96218610196615)) (node (lf 35737416622121) (lf 14027448521) (lf 3514795) (lf 35737416622121))))) (node (node (node (node (lf 1204359) (lf 106114751783081) (lf 14027432081) (lf 3178773)) (node (lf 7674638256168252833928) (lf 101717107875993) (lf 140202833862875) (lf 3178845)) (node (lf 10478164998020038606868) (lf 9298023808194401632412) (lf 1648378493358686254) (lf 126455112319016)) (node (lf 127005875364007) (lf 13490495621) (lf 8523833435) (lf 127005875364007))) (node (node (lf 1105927) (lf 3959857203) (lf 1843401) (lf 3309861)) (node (lf 29138736029701) (lf 8254873627) (lf 1859683) (lf 3285391)) (node (lf 8191210140627843104910) (lf 69823216672815) (lf 140753462198480) (lf 1638472)) (node (lf 828759099802173604) (lf 13490512069) (lf 9445872513900345131228) (lf 828759099802173604))) (node (node (lf 22541666164743) (lf 103915996995749) (lf 14967070931) (lf 3506485)) (node (lf 30238247673863) (lf 33539064504349) (lf 1108016365720846534) (lf 3416479)) (node (lf 8264866511433774596240) (lf 140200551866527) (lf 2056419) (lf 138553766936676)) (node (lf 7315234853) (lf 14027432133) (lf 9445881521099733975230) (lf 7315234853))) (node (node (lf 110512261177481) (lf 105015777091751) (lf 15101304989) (lf 3506497)) (node (lf 153933305790472) (lf 139101174472891) (lf 68726792429645) (lf 92369446043676)) (node (lf 125906229436549) (lf 106115691421873) (lf 2007221) (lf 125906229436549)) (node (lf 4228243471) (lf 14966972615) (lf 9482770506747171569856) (lf 4228243471)))) (node (node (node (lf 2483101701) (lf 11879702673) (lf 8265082710607389065360) (lf 3408153)) (node (lf 5570224147) (lf 136902151184565) (lf 140202699514015) (lf 3318163)) (node (lf 121506840682637) (lf 35738356244511) (lf 17114718415) (lf 105565330604086)) (node (lf 1035927981531652230) (lf 1026932878649892996) (lf 16980598971) (lf 1035927981531652230))) (node (node (lf 2617434119) (lf 12282405043) (lf 1646745) (lf 3162411)) (node (lf 10537312403) (lf 12685107355) (lf 15436906723) (lf 3252619)) (node (lf 88521357631633) (lf 96114251522628260181950494) (lf 140753327751344) (lf 1835104)) (node (lf 828759099802157192) (lf 14027399365) (lf 9335178535360133824700) (lf 828759099802157192))) (node (node (lf 40133852209157) (lf 6936804533563976614036) (lf 1810525) (lf 3424567)) (node (lf 87421443301523) (lf 68723839311925) (lf 1108016365720617126) (lf 3383707)) (node (lf 55528894308389) (lf 140200551768223) (lf 1859763) (lf 138555109113976)) (node (lf 15906250925) (lf 15906480325) (lf 141304359002361) (lf 15906250925))) (node (node (lf 918828891648401540) (lf 7010591510958326464662) (lf 16980353181) (lf 3342661)) (node (lf 10805780617) (lf 106115557138605) (lf 15906676941) (lf 125354795368476)) (node (lf 1368103) (lf 141300197728433) (lf 17114783975) (lf 1368103)) (node (lf 12819243183) (lf 8781650092566125265038) (lf 3252619) (lf 12819243183)))) (node (node (node (lf 10000343173) (lf 12953460909) (lf 14698569875) (lf 3244315)) (node (lf 14161207443) (lf 136902151184553) (lf 1144037465621381278) (lf 3514795)) (node (lf 8117414157133615939724) (lf 69823350956087) (lf 140203773452463) (lf 125356540198966)) (node (lf 3288670245) (lf 113812943986823) (lf 1144052860663316666) (lf 3288670245))) (node (node (lf 13355786375) (lf 12282388627) (lf 136354475868312) (lf 3309867)) (node (lf 12147957909) (lf 16845889723) (lf 1099008066820260004) (lf 3449251)) (node (lf 106113677910161) (lf 106115691372719) (lf 2056437) (lf 2064508)) (node (lf 1532077) (lf 181425459019852) (lf 1720444884832075870) (lf 1532077))) (node (node (lf 92918464454791) (lf 9002857884217955877012) (lf 53332555702301) (lf 3178813)) (node (lf 100615582834823) (lf 33538661785629) (lf 8121016393) (lf 1179664)) (node (lf 99517413531813) (lf 9371810785588751483038) (lf 16712114405) (lf 99517413531813)) (node (lf 15906349229) (lf 8707854109071898083468) (lf 17249067233) (lf 15906349229))) (node (node (lf 113810124972175) (lf 9076653869361651826838) (lf 69825498701915) (lf 3244363)) (node (lf 10404369013426501148690) (lf 139101174472877) (lf 15906480301) (lf 109961766567966)) (node (lf 56628540137479) (lf 9445602264933595545776) (lf 2039929) (lf 56628540137479)) (node (lf 16040452239) (lf 53331750395921) (lf 3350935) (lf 16040452239)))) (node (node (node (lf 13221601413) (lf 11879653521) (lf 1810629) (lf 3359007)) (node (lf 29138736029715) (lf 9150449853405299277976) (lf 193520556818524) (lf 3244397)) (node (lf 10551960982613777399822) (lf 34638576148511) (lf 16040960177) (lf 1572928)) (node (lf 101716705222823) (lf 126457260597382) (lf 1711436586065690684) (lf 101716705222823))) (node (node (lf 13355901063) (lf 1387141674136125460) (lf 8255135771) (lf 3211569)) (node (lf 12147925125) (lf 1548349) (lf 1099008066820014244) (lf 3187075)) (node (lf 123708011454621) (lf 140200686117039) (lf 2056439) (lf 136354475212896)) (node (lf 3288703013) (lf 14631420108) (lf 141304358985919) (lf 3288703013))) (node (node (lf 92918464454789) (lf 1396149973036711958) (lf 139103322218715) (lf 3350935)) (node (lf 819738705199775878) (lf 95507501207548606221221916) (lf 8120999977) (lf 1245208)) (node (lf 125906229469349) (lf 1441187619047702576) (lf 2072821) (lf 125906229469349)) (node (lf 4228259887) (lf 7449862223) (lf 17249050849) (lf 4228259887))) (node (node (lf 97317584773261) (lf 136901614297269) (lf 69825498701855) (lf 3293521)) (node (lf 102814874558611) (lf 139100905971869) (lf 1957999) (lf 126454441230366)) (node (lf 127005338443943) (lf 9445602263833815416992) (lf 2056315) (lf 127005338443943)) (node (lf 35737416605737) (lf 15101206735) (lf 3547567) (lf 35737416605737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9da3a9c31506c1 0x962137c26f0a8a 0x9ca127c24f0a7a 0x5741274277845e) (w 0x16042dd47558172 0x4423acc3290eaf 0x6ea3adc1d103a6 0x1ba19ac335067e)) (q (w 0x14dc2d6406f87a2 0x1b3c32545ad8b62 0x38c12f860d0b63 0x11fc3ac475d844a) (w 0x1d8636386c48ebf 0x127c2ce87638d26 0xf441e681188ecb 0x12e429c84be8ecf))) (q (q (w 0x15142a784c88973 0x1da6112825e897f 0x1dae2af858b0b4d 0x223b6c6cf0d99) (w 0x8fa067c0cf01a6 0xcf40dd40d3814a 0x1b3c35843338666 0x16aa3b7c5790d9a)) (q (w 0x186a3b8c58b0ba6 0x198a30dc6450d6e 0x1b0433a47738d8e 0x1dd62c585aa8ceb) (w 0x1a4636686cf0d21 0x1ab429947778942 0x1adc32245338c02 0x1ab634b86948c8b)))) (q (q (q (w 0x1dcc32147798cce 0x10fc15380f68ef7 0xa9e2c585a881ef 0x16ea21fc1570375) (w 0x1b3c330477d862e 0x1e06268873a8eff 0x19823c1c13d0dc9 0x191412147858b62)) (q (w 0x6ea1aec35d0cca 0x78c12e47878422 0x89412041e383ce 0x1e262b4873883cf) (w 0x18723c5c4ed0b59 0x17f435d461d8bfa 0x19ea2fec6950af2 0x6cc1db86370d1e))) (q (q (w 0x1e3628881ba8d2b 0x1e3e058823304a5 0xdda3c8c0b10011 0x17dc31c4793843a) (w 0x1b1c35946398366 0x1e5e2bc87958c86 0x15c4139479983ce 0xbfc2b085aa8f37)) (q (w 0x1e7e2c781ba8f3b 0x6ea305c5f70c15 0x1b1c32147a18396 0x1e9634b86468f47) (w 0x1e9e0c18573099d 0x6ea3d4c17b04dd 0x1dfc36647ab868a 0x95c2a884248eff))))) (q (q (q (q (w 0x1eb62b3815f070a 0x1c7a3d7c2930af9 0x1ad20a1c72f0286 0x1ece33287b18d6e) (w 0x149a3dac5870b75 0x18dc0d947b789da 0x1ee61f485188c6f 0x1eee1088157035d)) (q (w 0x1be23dec21d06f9 0x116408447bf819e 0x1f0610e81ac8213 0x1f0e09e82f906fd) (w 0xd823e2c3950e4d 0x192c13047858f0a 0x1914364464b8c02 0xb6c2d0823f0c8b))) (q (q (w 0x1b223e3c0a508b2 0x19142d047c98d6e 0x1e4605f87908c8b 0x14aa3e5c4590b41) (w 0xc5c12e47cd89fa 0xc5c3c2825c8f9f 0x1dce3b986c48f0b 0x112424847d186c2)) (q (w 0x1f4e1c284ba8893 0x104c3eac5950aa5 0x1164322823c8faf 0x19d4351464585b6) (w 0x19c233ac507076e 0x162c2e146718d6e 0x1b4435b864e8fb3 0x1b460f6852c8c9f)))) (q (q (q (w 0x431986af0bd9 0xbac17e81ba8fb7 0x1f76228849e85d7 0x128c3efc7630b41) (w 0x1f8e21f82548fc3 0x9523f2c2250479 0x8c40dd47e7845e 0x13e627c84b48fd3)) (q (w 0x9723f5c31706c5 0xc040dd47ed844a 0x1a442dd42ed85da 0x17d62fb85f48fdf) (w 0x6ea2fbc2330131 0x954129834303a2 0x154a3f8c22f04ee 0x8d40dd47f3846a))) (q (q (w 0x1fde18b87ec8feb 0x128a3fcc5810b41 0x1f442d047638ec6 0x1dee3bd83608ff7) (w 0x13dc1df47fd847e 0x13de296852907c2 0x149a3efc7df093d 0xd423ffc52d039e)) (q (w 0x15642a94801852e 0x7c414b83510566 0x149c3ff84fc8567 0x20162ac857c9007) (w 0xf9c24984470566 0x1040f8818b0b86 0x164c400857c8567 0x7c40c582b30a6e)))))) (q (q (q (q (q (w 0x67c27b42b38082 0x14dc2c881bb0afa 0xe72223c0410316 0x201e1f38801885a) (w 0xd1c22388098b86 0x10424c81f10566 0x7b40cf818a8567 0x201e40385ca888f)) (q (w 0x2012159c0410566 0x15ac159880704ce 0xace26184c50082 0x167a405c5930375) (w 0xb3c1b287738ee6 0xa1413f871f0e1a 0x7ec0cf84e50316 0x1e12406c52d0a4e))) (q (q (w 0x20323c2c225059e 0xe741f086d10b02 0x13140208739085a 0x20361f0852c8da3) (w 0x67c407c42d073a 0x18562ff86149023 0xcca159c2b30da1 0x4c41bf837d05ea)) (q (w 0x204e06080e68da3 0xace2b582b31009 0x23d7c55b0f5d 0x12d22f6c5ef0bda) (w 0x7b41bb45ef8aae 0x112c04c481583e2 0x14b41e584fc902f 0x14407348198a52)))) (q (q (q (w 0x207631c86a89037 0x38a40fc4e50a55 0x15437548218182 0x1fd413946eb8dce) (w 0x8bc12847f5830e 0x8d415b85529047 0x20960c381bb0fea 0x22328c5ff0ca1)) (q (w 0x94c3aa88278466 0x20a60bf81ba8eab 0x6ca2ffc5ff0c91 0x9fc3f347db8fb6) (w 0x18ce31981b28fcf 0x6ea33bc677076d 0xba40dd482b85c6 0xa4c3aa82fb85f6))) (q (q (w 0x94c0ae88268eab 0xac43f1482784b2 0x163c3f947e38a96 0x7b40cf81bb0316) (w 0x11320cfc52d0ffe 0x1644246844d81fa 0x190c363860e905b 0x20c60e88252905f)) (q (w 0x1b5602a80530da9 0x12da419c27f04ed 0x14c42dd483589f6 0x17ac2f48000906f) (w 0x17ae24685cc8bd3 0x11d424f48398b22 0x1d563aa818a9077 0x199435bc6b70c21))))) (q (q (q (q (w 0x20fe11a82bc907b 0x203a420c58b0b89 0x210e0f684c50082 0xbb415781d70605) (w 0x154c20c85ab0b4e 0x141c188881c855f 0xc0e2db85bb03d2 0x20421aec0a506b9)) (q (w 0x15ac2be84c50082 0xc741ae48118aaa 0xbb40a786f90dda 0x16ac398812b057e) (w 0x152420c84ed055e 0x20340fd819f0a4e 0x1ce41f583e107ce 0x1c7c38088010e1a))) (q (q (w 0x9ac13382651082 0x210c408818b04fe 0x1b7c26184c50082 0x4ae2aa856b0afa) (w 0x203a0cfc22504c1 0x15f40958285088e 0x155426280410ad6 0x6c004412b8bb6)) (q (w 0x6bc2a88233084a 0x209c0ab81cd04aa 0x105400442af8f22 0x9542a9815d06bb) (w 0x11cc15787e90f22 0xe741dc83bd0eaa 0xa4c41387e3085a 0x130c2b5818302fe)))) (q (q (q (w 0xabe02087910ab6 0x154609584990e02 0x15ac2cb857b0b95 0xf9c1de812b098a) (w 0x12ea3aac041073a 0x243e687e3871a 0x1d542a984150fd3 0x13142b582450492)) (q (w 0x6d4095855b0986 0xee40f681f10372 0x104216839d07c2 0x95411987e8848b) (w 0xe741f083b90f22 0x59c3e642498ab6 0x154c20a87558012 0x156c1ce83e10772))) (q (q (w 0x10b41228249048e 0x130c09581b503da 0x9262b58041098a 0x15f412485d50b2d) (w 0x4ac2ad856b048a 0x10b41ce83bd0372 0x15ec40642458082 0x926020839d098a)) (q (w 0x94c12782330ea9 0x1e4426282490ab6 0x9140f681b50256 0x10b41ce83e10772) (w 0x20f407342458082 0x1c9c38f805506ca 0x59c27e852b03f6 0x20cc20a80c10012))))))) (q (q (q (q (q (q (w 0xb8c15882ab0aa6 0xe741dc83e10376 0x94c0e8842d057e 0x62c13f822f0fce) (w 0x1e441578551048a 0x131402084990ad6 0x156c09586df0986 0x160418b87fa848b)) (q (w 0xabe05380e88493 0x4522a8c0411001 0x178c38f475581f2 0x4ac39b87850fd3) (w 0x1682407c71302de 0x190c362823f0a62 0x7ec40f48118bf2 0x1ce240ec3650b3e))) (q (q (w 0x203e40788278baa 0x1e9630987a5047d 0x165a419c12b0e6d 0x209413981b70b7e) (w 0x14aa2dfc54b0a92 0x199440e482583f6 0x18442fc85fb0d8a 0x16fc06080e30c1e)) (q (w 0x1564261856b0af6 0xf841de857f059e 0x203c3f488330aa2 0x207626286df0256) (w 0xd92372c1190dc9 0x18442fd8665104a 0x46403f81148bf7 0xaec15882210dd6)))) (q (q (q (w 0x17542958597036e 0x113c27285fb01ce 0x15fc1ad85a10b3e 0x15437a407f8182) (w 0xc7441342218dee 0x6dc27e42218442 0x17ee2ea852b0b2e 0x20c36b4611871a)) (q (w 0x1ec2fd84bb003a 0x1844212844f0946 0x7ec11080d90012 0x39c1b08365008a) (w 0x17e430786630d26 0x1564060807f0d8a 0x2203dc549059e 0x165c1c682bb0132))) (q (q (w 0x152c2a485d50bf6 0x1ec2bd85be80ff 0xf841ca881d0136 0x15441dc83bd07d6) (w 0x130c26280410ad6 0x61c0c185590256 0x1fa441986df101e 0xc7423f875680f7)) (q (w 0x88636687390df2 0x13942cf85810e71 0x1b0c1b281fb0a56 0x131411086010cc2) (w 0x1c9a110c3e1059e 0x154605280e900aa 0x4bc07380c10251 0x1c9c36b86ed00aa))))) (q (q (q (q (w 0xf9c10185510442 0x183c36f839507d6 0x13942cf86c50d8e 0x13141f081fb0a56) (w 0x1c044198581059e 0xb3c1b083650616 0x1cc2110c8330e72 0x16fe393855189c2)) (q (w 0x167c27284b50e02 0x88433186c70d8a 0x156426187390b02 0x175441982cf072a) (w 0x7c04186d88443 0x1054004838d0036 0x1fc11e82230aa6 0x3a4060809b032e))) (q (q (w 0x1f1402a84e101ce 0x19ac32487010406 0x14ac27285a30d96 0x198c307836503f6) (w 0x131426180410ad6 0xef41dc85590256 0xb3c36f83eb07c2 0x1d2200dc2211066)) (q (w 0x12dc385872d09c2 0x139411e81490baa 0x16842d185310b02 0x6c36386430d8a) (w 0xb3c1ca85590986 0x8dc2a9401b9066 0x15443804055882a 0x241c687c500ff)))) (q (q (q (w 0x6c22c807b00aa 0x15ac40788330442 0x6e2ac84c30082 0x1ee05780f90131) (w 0x1fa4122801b0e19 0x60c407870c8037 0x1cda00dc2450036 0x2004095801b0566)) (q (w 0x3c200dc4310082 0x3f408a412b8182 0x80e18a87ec832f 0x154a110c77b0479) (w 0x20aa122c2bb0572 0x74418342b385de 0xc140db83088573 0x62c0f888068577))) (q (q (w 0x13dc40543058082 0x10422388090b22 0x15ac262830502fe 0xe741d487fe860b) (w 0x17142e5880b07ce 0x15ac182818704ce 0x15ac40284c50082 0xc16214874284cf)) (q (w 0x15f2133c01b04ce 0xc1213fc55b04fe 0x99e13385d50036 0x14a2182c2d506c9) (w 0xd5a184c52d0796 0x13321d4c1b5036e 0x3721e5c56b095a 0x6ea06ec0050006)))))) (q (q (q (q (q (w 0x942172c2e505ea 0x111e0db823102d6 0x130e01f804104e9 0x154628085030d29) (w 0xdf22fcc4ad0991 0x85c19945fb841a 0x632300c37906fe 0x9c413981ed01ae)) (q (w 0x94c15582b88c23 0x85419942b984aa 0x9c210ac37906fe 0x1f2435a4643830e) (w 0xaf2349c5a10c93 0x11942d646b581f6 0x15c419d82708d87 0x159c04882528d8b))) (q (q (w 0x45607d81148d8f 0x1b3627184d90e51 0x1e8236cc4ed0b51 0xdc26646eb83de) (w 0x96411886ea8def 0x171212cc37f04a6 0x153c12847298a8e 0x153c12a47438a72)) (q (w 0x1024296477b8a72 0x17d62fa80008f43 0x1f2615f830b06f1 0x1eaa1abc2ab06ad) (w 0x59c12a47ab8696 0x7cc13847ff8aca 0x9dc0f882749003 0x15cc3214805845e)))) (q (q (q (w 0x9dc4028356900f 0x2026418825486af 0xd5a334c66b0cd1 0x8bc12988050fe2) (w 0xcec2b8827686af 0x1fc603b83ee84ef 0x12d2402c80b0b89 0x6ea407c4ef0706)) (q (w 0x171240ec2f705ce 0x12b426348258a96 0x20ae2c085b8904f 0x20c62bc87b306c5) (w 0x172c2e385111015 0xbbc10b837e9067 0x169c2a384bc9087 0xbcc12c8378897b))) (q (q (w 0x172429f85ca84b3 0x7e00f806e8b93 0x9fa037c55b0fcd 0x9ec13b427f8ada) (w 0x172e14587ba84ef 0x20d23ddc5630fa5 0x158c3f147d38aba 0x12f62ae84bc8fc7)) (q (w 0x8523f3c5730fe9 0x17cc0004215826e 0x62f880008be7 0x6ca2f8c62f0365) (w 0x18d40d9462f8c62 0x7ae31d81ea8367 0xaa2318c6530551 0x19cc1db42a98caa))))) (q (q (q (q (w 0x18ee33c83b68c6b 0xeda329c67b076d 0x1a0c20843b78cfa 0x19ce34284108cab) (w 0x12aa208c6810821 0x1b3c30f44ab8d36 0x7ae35581ea8c3f 0x1812309c6970c25)) (q (w 0x19ac15446058cd6 0x17c635f85f08553 0x104231ac6bf0c69 0x1b0431144118d7e) (w 0x18be360862e8c47 0x18aa312c6af0c49 0x1a9c000462b8d5e 0x6ce35381b28003))) (q (q (w 0x19fa31dc6a70c75 0x1a3c344466b8d1e 0x19ee347868c8cf3 0x194a2f9c68f0be5) (w 0x197c30146538d1e 0x197e3f3826e8c07 0x19f616682cf0de5 0x19fe11482270fb5)) (q (w 0x60c340c5730999 0x1a160eb85aa8d07 0x1a260d581cb02d9 0x164c404830704a5) (w 0x1eac3cd43078a96 0x1a3e28485288d1b 0x1c4234bc15d04a9 0xc1a34dc71709ba)))) (q (q (q (w 0x1ecc2bc43078a6e 0x1aae16a87530d4f 0x35e06b80d10011 0xdf2357c1830991) (w 0x8412846bf866e 0x111e22382310d83 0x16b42d581cf0f3d 0x840ea816a839f)) (q (w 0x16ac2a5825104a6 0x111c12946cf8b5a 0x30c2f644478462 0x1c4623b87b48de7) (w 0x182223cc479093d 0x97a304c0cd0002 0x127a116c0c3045a 0x9ec411479b88ee))) (q (q (w 0x1ece2c785aa8f3f 0xb8617081b30cb1 0x16f2229c4530f35 0xefa32cc32908fe) (w 0x2742f9479b88c2 0x1ed6298825c813b 0xdd23f3c34106f5 0x9ec13947f584f6)) (q (w 0x1fd619c87f4906b 0x1bca191c3230b75 0x31412f46f3818e 0xb7e32b82de908b) (w 0x16e232bc5850b41 0x16f2423c1df03c2 0x211a424c1df03c2 0x1ed60ef81dd0f6a)))))))) (q (q (q (q (q (q (q (w 0x94a3f3c5d90fcd 0xeda425c22f04f6 0xbbc419460b8c16 0x176413d833b06ee) (w 0x77c0ee8262909b 0x21460e085a2909f 0x1f9a32bc2c50cad 0xbcc42547e78262)) (q (w 0x185435e48538ac2 0x215e284852c90ab 0x208a42cc3f30ced 0x216e13d856105e6) (w 0x16aa42ec33b06ed 0x217e2b082570a96 0x11ec25083dd0b6d 0x218e188836090c3))) (q (q (w 0x2241ac22f1069 0xc3c1b048658046 0x70c4284867858a 0x21a628485cc90a3) (w 0x16e2435c47b0b75 0x13d4153486d8b12 0x1dd2437c56105fa 0x21ce2b088718ba2)) (q (w 0x1322354c6a90a0d 0xb1443148758a12 0x7f40ff863690c7 0x21e618d836290ef) (w 0x21ee28681870991 0x20ca43ec5d110dd 0x15c419d884d042e 0xce41bb484d8bb2)))) (q (q (q (w 0x137c398487f84f6 0x220e3b685ba9103 0x196c19748858cc2 0x196e2a385cc865f) (w 0xd82443c8810e69 0x22141b048898cd2 0x1adc3328360910b 0x20f641e80e89117)) (q (w 0x22362ec83351065 0x85c10683351009 0x2f442548058bb2 0xefa447c56705e2) (w 0x484041489188d6 0x193c3af4083810e 0x225615884469127 0x16a23e8c7d10ff1))) (q (q (w 0x143426748978b1e 0xbac27a85a89133 0x16043ef489b8376 0x151c264489d88fe) (w 0x227e2ea85090b86 0x6c2e18547098d 0x227e2ea889f0a12 0x1fee22c82d50ff5)) (q (w 0x194a3b9c77306c1 0x19da450c47b08ee 0x133a451c47b08ee 0x1732452c50b0f8a) (w 0xfdc25148a787d2 0x22ae22c849e9153 0x22b610b820d0375 0x97a437c86f0669))))) (q (q (q (q (w 0x62a457c6610b62 0x22c626684c703e6 0x165a360c6c104a5 0x1a442db48b38886) (w 0x16042db4691893e 0x13cc235876a916b 0x190e1a48642916f 0x22e605e82fb04a5)) (q (w 0x16fe443842d0b7d 0x97a45dc0c50df1 0x97245ec0c5062a 0x98245fc31302ea) (w 0x18cc2f986f302ee 0x17f424f48c18c6e 0x1c1e26887069187 0xd92462c5090a55))) (q (q (w 0x11f425042018402 0x231e0bd827088fb 0x131c133c2670991 0x167a464c5690b66) (w 0x1ab435d48cb859e 0xd540dc8358919b 0x9662b0825886ab 0x20121acc4ed0b4d)) (q (w 0x1bda402c56f0a12 0x13bc29746f7806a 0x7cc262818c919f 0x174c42048d18082) (w 0x210c19a837891a7 0x235e3bd84ba91ab 0x12da3b1c7630b45 0x15f246cc4f102c6)))) (q (q (q (w 0x6c26448db8ad6 0x12b425b48dd898e 0x23862ea857c91bf 0x2002471c4ad0bdd) (w 0x6241e5480183ea 0x239e2ed857c91cb 0x1dc2474c03d0319 0x127a475c2f908de)) (q (w 0x12b446e47ef8fde 0x7b40c648ed8ad6 0xb4c428836491df 0x16043b785b890a3) (w 0x23ce2d886b091e3 0x89447ac25f0af2 0x23e6256855291ef 0x29407148fb8aae))) (q (q (w 0x23fe28885c891fb 0x15e20fbc1f70251 0x103425249018f62 0x21a62b78868881b) (w 0x1454481c395098d 0x14242e149058ade 0xb3c1b049078ade 0x242e35e85789213)) (q (w 0x5a2486c6bb0af1 0xbe42d5490f83aa 0x143c24785c89223 0x157c23785ae9227) (w 0x162c17b85a8922b 0xd622d4c4fb0aba 0x12b43dd43598ac6 0x8fc30d8106922f)))))) (q (q (q (q (q (w 0x246614782528c37 0xd8248dc2251089 0x84c18448af915e 0x1df62c0877c923b) (w 0xd8a48fc3291235 0x14c0734921862a 0x24662ad89189247 0x6b2492c225047d)) (q (w 0x23d2493c05b052a 0xccc1ba48f58a62 0x2436309890c9253 0x119c252492b81ce) (w 0x24be10e852e925b 0x225a353c6a706c9 0xf40d5489789da 0x24ce25684ba9263))) (q (q (w 0xd7a36cc55d0db1 0x157c4754935862e 0xf8c1f285c891d7 0x89418b825e926f) (w 0x24ee3bb85bc9273 0x21a49ec42304a9 0x15f2043c40700d6 0x12d2147c55b051e)) (q (w 0x11d42504407895a 0x25062898528927f 0x12d24a1c1850355 0x14ec2a684bb121e) (w 0x25160c181aa8a77 0x162c27685d10b4d 0x155447349478aba 0x25260c1827491cf)))) (q (q (q (w 0x9524a5c0b710a5 0x9524a6c22f0aca 0x2b62b2815f015a 0x12da4a7c1d302d1) (w 0x9f4129495189e2 0x9f40af894c92a7 0x255621184ba929b 0x255e0af823104a1)) (q (w 0x6b23c3c2070f0d 0x9c24acc17f0416 0x15bc263495b8ae6 0xf1421d83b692bb) (w 0x1fce2b987f292bf 0x2586284856f099d 0x258e19083270d29 0x1a0a4b2c02302d1))) (q (q (w 0x17842d64967895a 0x2c42fb496985f2 0xaac0dd496b882a 0x169e2d585a703ae) (w 0x167c00985f512bd 0x257e11e85a1047e 0x1f2a33fc67f047d 0x1f7a3e5c58105b6)) (q (w 0x38a4b6c45905aa 0xcdc463488b9116 0x25be23f849e918f 0x1a5e2b380bf0d2d) (w 0x6aa4b8c85501d1 0x17e200bc15d002e 0x14407445f9830e 0x14242b7884092e7))))) (q (q (q (q (w 0x25de0ab81a692eb 0x16e24bcc4750b91 0x1164251464f8c9e 0x25f61fc84a292f7) (w 0x255a44cc17f1131 0x255e145856505c6 0x210c15983350bf5 0xcec3de45fb91aa)) (q (w 0x23561f4839c9087 0xe14212497f8992 0x5640d749818ac6 0x261628488c89307) (w 0x8f24c3c5490849 0xc741b049898f2e 0x11761e0845c9317 0x15cc2fc498d893e))) (q (q (w 0x263e1f884a08bf3 0x14242be85391191 0xf9428c49918baa 0x16a24c9c5290a5e) (w 0x17444ba45a98ba6 0x26462b7899092eb 0x237244fc56f113d 0x15cc32148dd8ad6)) (q (w 0x225e2ae88968c87 0x2b247dc56b11f5 0x162c18340ad8522 0x22e62b388b8860f) (w 0x17ea367c5610d9d 0x176443745fb8bb2 0x226e2b0889a90df 0x125624a83bd092d)))) (q (q (q (w 0x125e2658541099d 0x1d12056c2330159 0x1e62265c4d909be 0xf4408b44cf829e) (w 0x55c42d4117879a 0x276051809c879b 0xebc2968513077d 0xf3c0b5838f0342)) (q (w 0x109412981bb0046 0x152c2c7858d03aa 0x1e7442f85ad0a92 0x157c23780bd05fe) (w 0x1d160a9824087a3 0x15f2206c5d70819 0x14ba3cec56d0512 0xf4210cc4f50432))) (q (q (w 0xbfe17f85db0f16 0xbfa1e8c4af0aa5 0x19ac35042ff88de 0xa84151825c8cd7) (w 0x13d417e85ac8547 0x217e46684a28d43 0x6ec02d817d0359 0xa340ae81570012)) (q (w 0x93a4cac2310466 0x26561468995016e 0x265e3c883a70849 0x1844ccc36d035d) (w 0xa3405b815d049e 0x1ef41b781ae9337 0xd9c0d7436f82ba 0x266c0ae824f06de))))))) (q (q (q (q (q (q (w 0xdbe14680b700c2 0x223dec4730849 0x159c12a82331262 0x266e1c784249263) (w 0x17ec2cb83bb0886 0x110e17182f30ace 0x165e37c847f0e71 0x267601e821d124d)) (q (w 0xf423b1c4590ec5 0xacc2fd89590aea 0x267400480d10886 0x24c412380eb0ace) (w 0xdbc217843101da 0x22123c0b7051a 0xdbc1238415133a 0xf43c381a4848f))) (q (q (w 0x91c056815f0012 0xb8c1b7828d01da 0x16c4cc80f0848f 0x2dc056815f0012) (w 0xf46123836f051a 0xacc004817d124d 0x110e171836f0f0e 0x40c1dd84451335)) (q (w 0x110c081c41512d6 0x2dc2b380f1026a 0xb8c217836f051a 0x3c61e8824705e2) (w 0x1ef2081c5670205 0x145c24b4443871e 0x14ac24881f68aeb 0xf4c1e481f78bb2)))) (q (q (q (w 0xf261dc828d06fa 0x10941e783c703ed 0xdf422183b90792 0x25ac08181010666) (w 0x3bc02d8009082a 0xf44159878701e2 0xbcc17182f1048e 0xa3405b856705de)) (q (w 0x94a077c42f06de 0x8742b380b7132a 0x1f62077c0ef051a 0x11a425240f18b9e) (w 0x10f432a4101880a 0x7de11789528207 0x1092123c6930af1 0x127a1b7c5390a9a))) (q (q (w 0x1a521e0c4a10782 0x10c436f43c987e6 0x1e721e8c735079f 0x20dc3fe43d38bb6) (w 0x5e2218c31d08fe 0x17d221ec5f30c5a 0x28408e811f005a 0x1a1c22e80a9020a)) (q (w 0xf041ee83b70c6a 0x198430f849f0942 0x1cca016c6670d5a 0x4163938731122e) (w 0x1c44218802d06c1 0x11fc18e85bd0eae 0x47625f8274805b 0x1c0208fc4ad0d5d))))) (q (q (q (q (w 0x1b4a218c731029e 0xc7401684439112 0x7540e5852a805b 0x5542f9862688bb) (w 0x3c62b480f088d3 0x1d321e9c55507a5 0xeda248c5690ad6 0x193c3f6461f8bea)) (q (w 0x189e0ba8503064e 0x69a316c14f0481 0x125a327c1ad0032 0x4c23446559052) (w 0x12e2234c23d047e 0x9f4411416582ca 0x1a4e0f085068d0f 0x2522357c7ab0b99))) (q (q (w 0x15cc08f47bd8ae6 0x20de2cb8756823f 0x9ca01bc0370739 0x9c2444c27111d2) (w 0x23a6117883511d2 0x16722e2c56f0b89 0x259425a49278b02 0x15bc4694931896e)) (q (w 0x2526117827091a7 0x254e16082cb0c71 0x167a0ccc1990971 0x25e425049658b02) (w 0x29c04f88c092d7 0x2656379863292f3 0x187a474c27b11d1 0x89c11e461f813e)))) (q (q (q (w 0x11ec28085b69333 0x1a762f8869c9337 0x105411b80d900f5 0x18cc0b985ec80f7) (w 0x1614164859e933b 0x268601f839c933f 0x18a60bc862f0c51 0x268e18d83110c6d)) (q (w 0x1a524d2c4e90d29 0x115445449a787ba 0x17a430380aa9153 0x1fb40c9823c8157) (w 0x19a432885ff06be 0x17a60b681a88327 0x167a206c48b0819 0x16142cf460789d2))) (q (q (w 0x15cc2b8874c9353 0x54412149ab84ea 0xb4c30349ad8596 0x26be276852e8c0f) (w 0x14ca4d4c2c51351 0x62426642a5854a 0xcc419b81ba9363 0xc8a4dac2731367)) (q (w 0x1cc02143238b12 0x162415085ba8087 0x1424256895c80e7 0x26de27684b892bb) (w 0x18ca4ccc2c91331 0x1e32187c30f0632 0x150441987d90556 0x15744db84b503a2)))))) (q (q (q (q (q (w 0xc662c586d909da 0x21d200ec01d129d 0x12d243ac56f095a 0x8ac152494f8a8e) (w 0x26e606d826e854b 0xb7a4ddc3130c6d 0x159446b42df8be2 0x5ec15948d782be)) (q (w 0x1f9c28882e4937b 0xd042ec821d0b92 0xdfc10883348fcf 0x56c4a849bf86f2) (w 0x270e02d818e9383 0x27160ad84f10971 0xbcc2e9886f0f25 0x1e0e09a87828ba7))) (q (q (w 0xdfc1bc83310f0d 0x20743c386be90df 0x23fa35fc86f05ce 0x271e175886f869e) (w 0x168a4e4c34f0375 0x14c411e49cb859e 0x11a40df835e939b 0xb2c31b49cf847a)) (q (w 0x27342d049d18582 0xc662e8831893a7 0x21ce2e889c710e5 0x24ce2b2815f1265) (w 0x6ea4e3c0750101 0x5524eac20b0426 0x57c34346218c42 0xd0c0dd46878aca)))) (q (q (q (w 0x54411e43438692 0x8bc3de49d78596 0xbb408a81ba93b3 0x1ef42a78682822b) (w 0x27760c1895a93b7 0xcca4efc9d50359 0x6043e049e18422 0x36406d800893c7)) (q (w 0xeb411a89de93cb 0x277e0c189db0f7a 0xd7a252c3ff0949 0x15744a749e7908e) (w 0x69a4a7c35909da 0x14624f4c64f02da 0x22b41bd49eb87fa 0x25fe4bf84cc93db))) (q (q (w 0xaca16fc1c905bd 0x1dd24f7c22f118e 0xdc0d647758b9e 0x6ec10989df13e3) (w 0x12fc34181f507d2 0x9d411a854f04de 0x56c3e949df8ada 0x27ce28684c88fa7)) (q (w 0x10fa4fac5df06b1 0x10fe129824f0462 0x1a240d649f785f6 0x27e60f285b88d13) (w 0x27ee27783830971 0x121e2438489077d 0x27ca470c56911c1 0x27c2414c1bb1052))))) (q (q (q (q (w 0x8d425f83e913aa 0x276e0c187bd13b6 0x277a4f3c31b13cd 0x14541ce49df8306) (w 0x19a42ff89ce93e3 0x27f60c1897e939f 0x27fe29a85410975 0x22500c82f01c5)) (q (w 0x1a742754a038986 0x27f62b689fc8d3b 0x1e7241ec83d06c1 0x3f40894a058aae) (w 0x281e2ab857c81fb 0x282609e82e5137d 0x282419f820706f9 0x25fe2b5897e9413))) (q (q (w 0x60c34183ad0359 0x282609e8a089417 0x21024ddc30d1375 0xd3e2b78517069e) (w 0x153c11a89f30375 0x28362b9834304f2 0x16aa4efc28913bd 0x27841bc4a0f85da)) (q (w 0x73a4f0c1310da2 0x16a419a41cf83de 0x22c646a88b08b53 0x222246ac2bf0485) (w 0x90a40ac271102a 0x142c24b4a118bfe 0x285627a83349427 0x285e4ba84f50f55)))) (q (q (q (w 0x14a250cc50b0a59 0x20142848975142a 0xe240b384ba942b 0xefc1fe852e8713) (w 0x12d42c688ad0706 0x1c0c26f873a9437 0x225c2a38a1a8e77 0x286e276855d0db2)) (q (w 0x1b82469c51711a5 0xcd44694a1d89be 0x26ca469c81d05ee 0x10244d743cd879a) (w 0x26be19989ec8813 0x27a24f6c50d0f41 0x90a4f4c28102f6 0x225c4564a1f905e))) (q (q (w 0x284e1ca8a12912f 0x286227cc38309f1 0x14340dd4a1987fa 0x13d42a3858f11ba) (w 0x288e27a81ba9443 0x472512c3470375 0x142c481411d8ae6 0x7cc0f685289207)) (q (w 0xebc0e5852e83db 0xebe2f78931096e 0x289e49881cb096d 0x6ea4e4c3471391) (w 0x28a62a3858f10f6 0x197a515c1d90221 0x17cc4e84a2d8686 0x28c61138694945f))))))))) (q (q (q (q (q (q (q (q (w 0x8f2519c5170bf1 0x9f44ec414b8296 0x4e609c840c93b3 0xe22206c28b0ba5) (w 0x177c20443898aca 0x174e2b9887a8813 0x27ba357c5710d5d 0x1764421487b8516)) (q (w 0x27be14a8a089087 0x285235fc2810d7d 0x159c4cb4a098bb2 0xebe2ab83ae932f) (w 0x239a421c2811085 0x130c4724a158ad6 0xd1e1a3889a946b 0x16ac2d6858f1445))) (q (q (w 0xeca511c2ed1137 0x14c0744a37872e 0x28ee2a385ae9473 0x259c4ed83e91341) (w 0xd1c4ba411f823e 0xd1e2e8858b069e 0x902325c64b0c19 0xd41d94967829a)) (q (w 0x12b428a88c892eb 0x1bd426f86fc8a2b 0x132c38387049193 0x1c0c26c873c8997) (w 0x1b7426c86e28e07 0x1b7650e86dc8e0b 0x1c1e38584d90e99 0x12b446f81d11261)))) (q (q (q (w 0x1cf63c0873c8e17 0x1e062bc885501c5 0x1b8637084d10dc5 0x6ea371c4d10ddd) (w 0x1ece2b082eb0f66 0x14344ac80370ca9 0x14e42d541b98372 0xb0423446558a8e)) (q (w 0x54c33f41b18362 0xd82234c9ad0486 0x118444848559346 0x36c02c80429123) (w 0x236a021c1890732 0x234c3b840598bba 0x162c342876a8bbb 0x13d448a46858abe))) (q (q (w 0x4a41f180848ed7 0x73c1bf477180ee 0xfc34141cf86f2 0x6cc19748d393fa) (w 0xcbe0f781ba8367 0x1624acca210b55 0x5644a24059852e 0x36400482690686)) (q (w 0xb4431b426981b6 0xb5c31b42d18586 0x89c11f42d7858e 0x1d5605787549343) (w 0xb2c12181bf06c9 0x276e17388ac935b 0x27f62af846f141d 0x9ba507c38b077d))))) (q (q (q (q (w 0xe340044a1d807e 0x10de24c84369443 0x25a251ec02b01cd 0x155423782f912b2) (w 0xc4443b49598bb6 0x27f243bc36506c2 0x3c24b4c58b069e 0xeec24940f1891e)) (q (w 0x114c42c43bb8772 0x1fb2249c3c10942 0x131a42cc32702e2 0x18e435443e587ca) (w 0x197e4d9865e8d53 0x16b42c784f5135d 0x2a42f949af8b56 0x237a050c2d70142))) (q (q (w 0x7c440e42d78aba 0x1d1251fc37d06fe 0x20bc49240a98152 0x544460482f81c6) (w 0x290626c86e682a3 0x290e10e829506ed 0x1e9605287a501c5 0x26ba522c4ed0e15)) (q (w 0x26be2af846f0262 0x1dc409284490251 0x134438b407580ea 0x8741458376824b) (w 0xa2c0ab82508253 0x1c5e14b8a068893 0x6de0da81b706a1 0x18b2078c50f01e1)))) (q (q (q (w 0x3a21a8c0a51402 0x11bc4884771943e 0xb343d249118abe 0x163450747a5844a) (w 0xd624a7c359129e 0x142c20f8a0f0b1a 0x280627688ed11c6 0x226a437c48f10dd)) (q (w 0x25040dd489b903a 0x151c2c787d313aa 0x250440e458f89da 0xc2f447d3843a) (w 0x1a9201bc39d006e 0x163c4a745e98c56 0x18ae140885c8b1f 0x2892350c6a10f65))) (q (q (w 0x26ba352c91310de 0x115c25147b385f2 0x7f41b1485d87ea 0x93421241fd8636) (w 0xaba25ec55f097a 0x7a4283404d809a 0x83c03a45b78b6e 0x83e19585bc80eb)) (q (w 0x17d2195c5e1125d 0xeca437c0a7013e 0x17840944913870a 0x1f021e6c2f3079a) (w 0x263c29641ed83da 0x16bc04d88d4925f 0x16be2a3855f06de 0x20b204ec09d05a1)))))) (q (q (q (q (q (w 0x100c1df42d18826 0x163c4fa482d87fa 0x6c246ac5df08ca 0xfac09341b1844e) (w 0x220c358412787ce 0x9f42b9894887d7 0x22405548838306 0x8142f8863c8113)) (q (w 0x250629f8a288157 0x25262c483210b75 0x174c26384f70375 0x17142a385910b26) (w 0xcec2ec8509100a 0x1ffe05f87fe89ef 0x232a4a7c0631305 0x1dfc2dc49838c92))) (q (q (w 0x26be2858826931f 0x26724eac5db1401 0x1394465499d82e2 0x142c261839c9403) (w 0x982261c4c9099a 0x27c053899d0de6 0x1040c54a1f844a 0x1ad20c5c4c9098e)) (q (w 0x1cca512c53f0a8a 0xa043d44a2989ae 0x291e01480e88f53 0x9e21a9c1f506a5) (w 0x13643994a498082 0x221c3804a4b8e02 0x12dc0e98930910f 0xb4623182d083a7)))) (q (q (q (w 0x36073800d01c5 0x293642886570c65 0xcca413c56b104d 0x10443a4a4f85ee) (w 0xb640a5404192ba 0x59c3bd87e28297 0x15e4479884e94a3 0xac3ed484f9062)) (q (w 0x98c00680e70456 0x8b430a884f04be 0x362bc86bd0ca2 0xb2131c76f0f69) (w 0xb3c016476f859a 0x213e11a88ac8fb7 0xd0a479c2891289 0x12e24a2c64f0426))) (q (q (w 0x8fc0a485311402 0x22500c2cf0486 0xb3c4c44a5380c2 0xa2c159843e9313) (w 0xaac37587cc887f 0x1c3412982550b4a 0x15ec4ad85d50752 0x16fc38043a991da)) (q (w 0xf841d4879d0b4b 0xe3c212801b012a 0xee400283e911da 0x244216803f073a) (w 0x3641ad80970ab2 0x12ec48785ee8037 0x13b416b40958aae 0x162c2e886d885af))))) (q (q (q (q (w 0xea62388870871f 0x21b2238c8a11345 0xb3c45744bb8642 0x113c123486d844a) (w 0x243e298824690e3 0x1b1252ac0c51035 0x8bc13d8277007a 0x294e02d8a5294af)) (q (w 0x274e3d1876113a5 0x1d2246fc56311bd 0x1154251474989a6 0x7544c94a5987ea) (w 0x281a0eac1b50396 0xa162b682850bc6 0x8824c9c4ef0969 0x192c0734a5b859e))) (q (q (w 0xcca0bbc04902ee 0x85410d837d03a2 0x118c1df4215826e 0x1e5c121421b88da) (w 0x7240e186a68c97 0x297e14087c094bb 0x298604880930221 0x1f92531c2251311)) (q (w 0x1d8450047978f2e 0x299635e86b30bfe 0x12b42488267104d 0x89405287fc84cf) (w 0xee41de84728923 0x11ce2ac88e0877b 0x1ca62b4872911b9 0x2062413c84f06ed)))) (q (q (q (w 0x299e17282f50a1a 0x29a6300820d05c9 0x236a535c6d10262 0x100c4674a6d8aae) (w 0x83440e889694df 0x3ee07d8110912f 0x101a088c2390131 0x217c2bc423989de)) (q (w 0x25c64b8857890bf 0x17b2538c5fd0941 0xe72024c04f0092 0x22322f6c95d0082) (w 0xc5c2dc488d8ae2 0x1f400880e894e7 0x13c420340118096 0x15e447a83ea80fb))) (q (q (w 0x16f21f5c329018a 0x225a2dec47f063a 0x11fc25048978bc2 0xfae23f83ea91eb) (w 0x16ea036c06d07ad 0x174445b43d78b6e 0x1741cb89128b6f 0x1a54169832c916f)) (q (w 0x16ec45a81e900e6 0x1ce329865d0b02 0x3f2196c4630899 0x228c24940fd88c6) (w 0x124e1728374889b 0x1f6232ec1c10019 0x162c2e385a703ea 0x11f61f9847c8fb3))))))) (q (q (q (q (q (q (w 0xcba3c6c78d0d5d 0x1ba0e6c2ab039a 0x5740c1827d002e 0x29c0078798802f) (w 0x294376406f855e 0xcbe38682af8dbe 0x6e41dc83e10f99 0x153c45c820b1132)) (q (w 0x15ac149842d11ba 0xc02d86888373 0x236c3d7853912fe 0x229a21ac4350ad6) (w 0x26c2344c39d07ce 0x1f523e6c5730732 0x9ac2fb4417882e 0x9e2129c22f04a6))) (q (q (w 0x15cc0c385f903ea 0xefc407839c83eb 0x1c34084c907d2 0x8bc20a85530b2a) (w 0x9ae2b28573095a 0xac413580b104a5 0x15cc20a8553048a 0x94e2b2822f095a)) (q (w 0x12dc0eb80b104ad 0x12b40c381bb02c6 0x9ae1298565045e 0x9d40dd824b12a1) (w 0x1594117809103ea 0x15cc256826b04a6 0x12dc0eb82568497 0xefa158c56502c6)))) (q (q (q (w 0x265a27cc4f90b1a 0xe742a984f91166 0x6ec51981f5012e 0x13241f4824b0562) (w 0x1c129826b0d02 0x159411784ad0ae6 0x7d62b288d8800f 0x104c5078993077d)) (q (w 0xfc13c82b70aa6 0x159411784c5073a 0x12b42e981f50376 0x22125c50b0ae6) (w 0x220b3c18902ce 0x59e0c481670fc6 0x12b4003824b099a 0x59c264424b8ae6))) (q (q (w 0x59e2b98007095a 0x92c3e683890011 0x1e00384ad02ce 0x1e7a05cc0b90049) (w 0x15944d982b302c6 0x2024346835682cf 0x10ec33a424b845e 0x16ec2dc81e107be)) (q (w 0x1db435e866906be 0x160446583c50d62 0x1acc3b082cf0ff2 0x94e11a86ea83c3) (w 0x1f62b1838500f9 0x1a52135c4df0ddd 0xd842d181df0786 0xac6428865706ca))))) (q (q (q (q (w 0x3a2150c2a105bd 0x158c47c42df814a 0x128422883c886af 0x1bfa1cec3c1093e) (w 0xa0446343c9800e 0xd7c0e1859e898b 0x155402c435f85a6 0x99e260826680b3)) (q (w 0x1ea227cc5670f1d 0xbbc224459f866e 0x16e605f8a508893 0x22522ddc5571325) (w 0x104c19645f78a6e 0x59e19b8166865b 0x29122fcc5e11435 0x178444d46578aba))) (q (q (w 0x1a362f087b28d03 0x27a227bc57109ed 0x17843e946eb836a 0x12f625e85ac8ddf) (w 0x5da261c5730985 0x134437e4177818e 0x25da37fc6ff0dfb 0x220c19889b30f0e)) (q (w 0xe0c11c43318306 0xe0e169800c8473 0x8023c7c7ab1065 0x15c43c7479f85a6) (w 0x14e413e89f68f1f 0x1a0e2b986831132 0xb644b281c70fc9 0x1acc3b086bd0bfe)))) (q (q (q (w 0xa3e2f1828e8f53 0x10ee2c1843b0b41 0x160e13d89b304e1 0x26ba069c2db01a5) (w 0x12b42dd83bf0736 0x177c36147b38ad6 0xc5c2218a728d87 0xf741ed88b48887)) (q (w 0x1ea63d4857887bb 0x153c11a89c10375 0x1f5617689148fa7 0x89412f87c9047d) (w 0x9a414489dc84bf 0x1600280dd01be 0x57c4ab8787034d 0x282c26140df8516))) (q (q (w 0xa541be42698306 0x5840d74787843a 0x175428487288f93 0x164424685c68e53) (w 0x23444ba818c8b8f 0x3be21580ee831b 0x2863f280a103cd 0x13f20f3c5d910ad)) (q (w 0x1f4a0ecc1d907aa 0x200444443d58ac6 0x1f4e18b836089fb 0x277a28ac5150bd9) (w 0x29744b2480191a6 0x20ce15884a29013 0x115424e83c30b39 0x167c1ea8272893b)))))) (q (q (q (q (q (w 0x1f2603187c890af 0x1e1a44ac3130be1 0x17644f747878bb2 0x226e10e81e69133) (w 0xe0e3a980c50705 0x69c0d78035031d 0x233a0c7c21302b6 0x165415e4753880a)) (q (w 0x225c22388ac857b 0x111e10e82f30ac2 0x1eda2cac78b0d9d 0x7044d346cf8bbe) (w 0x1c4419183c10942 0x1ab44c585bd1092 0x1ac435d86690eda 0xc7618e88310d7a))) (q (q (w 0x10221e0c5810c89 0x211437c4409912e 0x12922dec30b0682 0x12b40c544898912) (w 0x18420c5c56f0a12 0x1296141837d109e 0x27d2308c2b30e19 0x1bbc1df845f0b1a)) (q (w 0xb9c45684ed0ea6 0x1ccc4f6872688bf 0x117c39884d109ba 0xb9e17388ad103a) (w 0x1c0432b84090d99 0x8ec2bb82e7110e 0xb9c27686c285cf 0x1c9a204c577110e)))) (q (q (q (w 0x109c22fc73109ba 0x1c9a322c40911aa 0x255c38646c389ae 0x1ede179870c8ddf) (w 0x19a41c142e785ce 0x24921c1c5790d7a 0xacc172870d065e 0x2302424c2bf01c2)) (q (w 0x12b40fa484f8186 0x1d0c4aa824e83eb 0x10840e748978ace 0x73e179856704b2) (w 0x1c320cbc463032d 0x29a43684259860e 0xdae1b58a66860f 0x99a28fc51f144d))) (q (q (w 0x1bcc45142678a12 0x224e449891e914f 0x22ce29789eb0a51 0x14bc45983b103d9) (w 0x10b439341ed843a 0x5d43da81ea8763 0x5d619381e30a06 0x1ae40ba899b0d29)) (q (w 0x1ac43b686bd0ca2 0x7ae4de80de83c7 0x34c16d8459121d 0x22ce48682de8a07) (w 0x140e2bc87950a05 0x9ba40ac8271029 0x1c9a413c0350066 0x160412348c7884e))))) (q (q (q (q (w 0xf341798594919f 0x1e4a2cac5e104f6 0x218434a47938502 0x11ec28288b491a3) (w 0x25940e382428a0b 0x23344b741c785b2 0x7ac34348cd8af2 0x234e268873083d7)) (q (w 0x9ec19881eb0e66 0xfec33584ea91b3 0x128c4b983c38786 0x1d84356809b124e) (w 0xafc16e884b0c2a 0x159435e86b30d76 0x16fc2bc82470962 0x230c23d88d90e02))) (q (q (w 0x128a16ec5810e1a 0x249c4b981c90786 0x18543b086ad0136 0x1acc35d82bf1096) (w 0x91c25885650d7a 0x160438085bf0af2 0xbc437643c388f6 0x4c437643fb8fea)) (q (w 0xf0c10e859707f6 0x4c43fa43c38b66 0x1b8c37843fb85e2 0x1fbc0f482a08cd7) (w 0x160444e86910eca 0x19ac1fd86fe8543 0x9ec10e833103d6 0x19ae1ad82a10e1a)))) (q (q (q (w 0x1bd446484d90791 0x289447443c98e1a 0xbc41fd820d115a 0x290437846918672) (w 0x1a4638680070d22 0xd6c15083c90996 0x22b42fb86b48997 0xce4117827b07f6)) (q (w 0xfec13586e687f7 0x1a4426586430566 0xf0c150866b0792 0x8bc13d835b05ba) (w 0x1744f1426b8e1a 0x116444786ec8543 0x9ae39b870d04d6 0x9ec36e83310dc1))) (q (q (w 0x1c0f5870485bb 0x10bc38682dd0e1a 0x2602135c26b0e4e 0xafc43d816b10e2) (w 0x25c04884f904aa 0x160c01e827b0012 0x1ffc39d4097845e 0x9ec2b380970d2e)) (q (w 0x2204bc22f0b02 0x253c02e824f0122 0xbbc10b85cb02ae 0x8bc13d86c6842f) (w 0x9c40b3873a85bb 0x8bc13d8009007a 0xcc62b386c0807b 0xbbc10b82dd007a)))))))) (q (q (q (q (q (q (q (w 0xf6117827b012e 0x1cf204bc44f1301 0x15cc386870303d6 0x1c0a01ec70d007a) (w 0xbbc159865f0b3e 0xa8438141eb84f6 0x9ec2b984f90012 0x26d42b38448842f)) (q (w 0x59c39d822f04f6 0xcc40f58217106a 0x9ac3a0803d03d6 0x8bc13d8727118e) (w 0x2014477403d8e1a 0x14b2094c3770252 0x3ac0a341678816 0x213413b812302ce))) (q (q (w 0xbc413d85d90bf6 0xacc0f982e3115a 0x26cc403817b0e0e 0xbbc117827b0566) (w 0x3ac362873881d7 0x1b12075c22f04f6 0xcec2ec8a570252 0x231c01e80eb0e72)) (q (w 0x1c34117827b0e4e 0x51c2058218807b 0x21fc086816b1296 0x111c2ca86c10bf2) (w 0xbcc42d8853039e 0xf42f08561079a 0x231c386827b045e 0x165c461403d8e4e)))) (q (q (q (w 0x113c075c3390e5e 0x17844d984f50b5a 0x43619b881d118e 0x17e4091c8810e01) (w 0x1c9c08685e10f26 0xe420580788253 0x7e429682790242 0x14340c38a190a9e)) (q (w 0x22ca01cc5730ba6 0x1c0436b86ed00a2 0x102c27e82830dbe 0x14bc29485410a9e) (w 0x157427686571262 0xf411d87270246 0xbe417b810d0bc2 0x146094881d041a))) (q (q (w 0x1bac01c84ed03d9 0x83402882810d7e 0x8ec3938129103a 0xe608685e1007a) (w 0x1d6c25b81d71455 0x15ac2f1871680a3 0x436053861e80f3 0x4860fe89d110ed)) (q (w 0x281429083d504d1 0x48e25685d30512 0xc2c0c48a1d11c9 0x88c11b8a5b10ca) (w 0x4a60a480070e1a 0x1b920a3c56b1469 0x24c2cb896d083e 0x2422049c09101b2))))) (q (q (q (q (w 0x24c139830b131e 0x1f6c09481470012 0x74c01187390b02 0x15ec2f784b70e16) (w 0x13fc2ab856b0a36 0x12b446e8123130a 0x152094c0070e1a 0xefc211841b102e)) (q (w 0xf1c2c087db0126 0x1c2c0e9873910ca 0x26142b584b70a5e 0x48c28f870d0a16) (w 0x155c25688dd000e 0x288420b83be8127 0x24c27884ef0376 0x142c2e985570ad6))) (q (q (w 0x1bb2049c4ad11ba 0x139438581d30232 0x15fc22587730ff6 0x107c20d8a0f06ae) (w 0xfc13c830b0846 0x15ac049818911ca 0x48c167850b0aae 0x1c38684ad11ba)) (q (w 0x1f5c0dd40938252 0x238c2dd84f1077e 0x174c2ab856b0126 0x24e25688dd0a16) (w 0x204376812f0df1 0x1bdc01d87db0782 0x52439c83c7081e 0xebc29781d310ca)))) (q (q (q (w 0xf2c27885ef096e 0x8dc11a82650376 0x4a453680930446 0x174c4c284990ad6) (w 0x2374091851f0a16 0x1c3868557095a 0x1c7c38989d50e6e 0x232a01dc713050a)) (q (w 0x10a439740818a62 0x200201dc03b0127 0xa242b582710a9e 0xb4c31c41198306) (w 0x206040823e8247 0x280a094c3391371 0x7343d381f70122 0x2764441822f0a42))) (q (q (w 0x51e28681b88123 0x140b64167836a 0xfc1d6821311e6 0x133413484c30f7a) (w 0x1e7421a85390a7a 0xec2b582890306 0x1fa002c71304fe 0x1c9c002803b8076)) (q (w 0x5ae3f48005885a 0x1c9a0c3c4e10e01 0x1a0c15c403b8076 0xcc00480b10036) (w 0x220c4ec8091035a 0x1c342ad822f002e 0x178c2ed80930ad6 0x1c4c0c18289000a)))))) (q (q (q (q (q (w 0x4644a28008802f 0x277c37c80d901b6 0x1f6c38981830512 0xec0b58093002e) (w 0x10b400285db0e6e 0x24243bf8756802f 0x175400b87388037 0x15ac1474005800a)) (q (w 0xee0bf89f2802f 0xb6c3b140918caa 0x36e28d84b681b3 0x46610f81b71031) (w 0x225a0b5c2cf1249 0x57c06d418982be 0x22ba06dc4ad11da 0x8940c941b7862a))) (q (q (w 0x6e6246889e8327 0x1bb205bc0b70e19 0xb5422141cf88de 0x142c50787b283a7) (w 0x1bb40e9871e83d7 0xf841f241d38b02 0x1c7c16a86ec83db 0x20a4156893c83ef)) (q (w 0x7d40c4893302be 0x5c3864189895a 0x6d40c48146802f 0x156c2b5829313ee) (w 0x1c3404982ff017a 0x8c412282bc828f 0x7ac17d81bb0826 0x7d447688b10a1a)))) (q (q (q (w 0x96c2b585a5095a 0x24c386855b000a 0x5c38f41898746 0x15ac473816683f3) (w 0x24c0c4870d0526 0x59c05e89f682cf 0x62438682930ab6 0x24c2ad80da82cf)) (q (w 0x59c2b5870d0f5e 0x2f438640db8312 0x99c0a385a4817b 0x1d9c2dd41678b66) (w 0x4bc36a80e88313 0x16ec0c481170136 0x12b447d8413077e 0x1412d8355079e))) (q (q (w 0x8c400b814702ce 0xad415b82ab0e1a 0x1b4c30a85a501b6 0x13fc285835314e6) (w 0x36c0a3800504b6 0x1ce42c081f9002e 0x23b42d240db82ce 0x1cdc049814701b6)) (q (w 0x1cda06dc70d05fe 0x14544ea873903a6 0x142d288ed09fe 0x36c00b83a30126) (w 0x160418b87fa822f 0x1ce439b86ed0e3e 0x36c002899111ce 0x1c341498093002e))))) (q (q (q (q (w 0x5e1d881170ad6 0x1c041a8868d0dd9 0x89449c871f00b2 0x5c002891f0df2) (w 0x16403f40db879e 0xb34248407f8762 0x54c15f8770822f 0x10f432a804f014e)) (q (w 0x64451181db0076 0x130450a85db0532 0x8ec070825b0ad6 0x15541e78005002e) (w 0x45c376846f0762 0x1fc38f83170f9e 0x89406d80c3018e 0xf3c00b80050e62))) (q (q (w 0x288c04882988077 0x96c2b58a150bb6 0x8ec1e780e1000a 0xafc2378555002e) (w 0xc5c08b83610dda 0xf3c00280170e3e 0x18b44ac832e8123 0x24c04880590e02)) (q (w 0x19342d887a30cc2 0x1cc400282250076 0xf3c07080170476 0x11ac07883be8077) (w 0x169c394405988c2 0x1e9445d834f00b2 0x173c2aa80050dda 0x1cbc01d87390b16)))) (q (q (q (w 0x5c03f871f0852 0xf9c01b4059879e 0x7c450a89610532 0x1a1428b884103de) (w 0x16423789fd0fb2 0x1554002825b0ad6 0x5c11d83b10746 0x162c2e783cf01c2)) (q (w 0xde03f803b0e72 0xdc21489d50e5d 0xee1608628806f 0x30c053814f0879) (w 0xc5c45787fd0442 0x11643764059844a 0x186407b87c680ff 0x30c063800b0002))) (q (q (w 0x38c0848107018a 0x191c309861d01d2 0x89406982db08b2 0xf3c00b80a5000a) (w 0x604980370e6e 0x2e09885e3060d 0x2464b186f30ed1 0xc5c539877f1211)) (q (w 0x145439c40db8b02 0x23b427f80db01ef 0x1400b80370e6e 0x41e214872f085a) (w 0x5c37c889301ed 0x1cbc01b8737000a 0x3de21683cf0852 0x1e608380790e3d))))))) (q (q (q (q (q (q (w 0x254211819703d5 0x22c4001850d05ca 0x15ac07b813100f2 0x5c11d800504b6) (w 0x12b400086ed085a 0x1c7c214872f11da 0xa5c08c4079820e 0x200c38083e3081e)) (q (w 0x1412d83bb09c2 0x1cc42168727006e 0x227c284899100f2 0x1754214872f0e52) (w 0xa6448e83be812b 0x6e41a0848f1392 0x227c39485d5012a 0x1412d89910a12))) (q (q (w 0x5c11d83cf01c2 0x16204ac4290e5e 0xc5c45781e5018e 0x89416780db0f0a) (w 0x2c14b818680b3 0x224c37c80590e3e 0x5c26080950e72 0x1bb401b8737000a)) (q (w 0xf3c214872f0002 0x1e4398842d0e4e 0x1650f86328003 0x21b200bc2930e19) (w 0xc5c3fe4037862e 0xc3444a4059844a 0x256178870c80f3 0x261a06dc6c10e19)))) (q (q (q (w 0x276c1bc40f78a6e 0x258c039410786fa 0x28c37940738eae 0x42623f831c8147) (w 0xac208bc8091345 0xc541c141198876 0x53e119870c828f 0x134c33883810749)) (q (w 0x26b4518823e82a7 0x59e1b0836503be 0x26b20c3c28d0e19 0x6fc4e64189814a) (w 0xb2c52e83651196 0x55e0ab870c8373 0x1c320e9c2510e19 0x95c38641eb84aa))) (q (q (w 0x7e6127870c83df 0x1c3210bc5670e19 0x2d438640b18162 0x2fe05f870c816b) (w 0x1c3210cc55b0e19 0x159438642218ac2 0x916145870c8467 0x1c32127c2910e19)) (q (w 0x9f4386415d82ba 0x8be117870c84a3 0x1c32118c2310e19 0x57c386425585d2) (w 0x58e0b1870c82bf 0xa7212bc23b053d 0x8ec14d42658476 0x5a611d816884cf))))) (q (q (q (q (w 0xaea0b6c23b02d9 0x93438642698476 0x9ae17e870c849b 0x1c3213bc7ad0e19) (w 0x1ebc386427b8b96 0x9fe411870c84fb 0x1c32142c2fb0e19 0x1d0c386428b85d6)) (q (w 0xa3e3bd870c851b 0x1c32148c87d0e19 0x17ec38642939172 0xa6e48c870c8533) (w 0x1c3214ec23b0a75 0x2b4386429f929a 0xa864cb870c815b 0x1c32155c7910e19))) (q (q (w 0x21ec38642ad90e6 0xace46b870c8563 0x1c3215ac6870e19 0xd1c38642b7881a) (w 0xaee1c4870c8573 0x1c3215ec4bd0e19 0x16e438642d38d42 0xb8e21f870c85bb)) (q (w 0x72174c4f90e19 0x1c386401d8476 0x8ee125870c800f 0x1c3205cc0b90e19) (w 0x3bc386424b8ffe 0xbae44b870c81df 0x1c320fac1f50e19 0x22ec3c040df81be)))) (q (q (q (w 0x1cca177c7350e26 0x1bcc072418b8316 0xb7e02982de81cb 0x1c043988281023d) (w 0x135c27184dd0e66 0xbc6463811f8746 0x1e843e081f305c5 0x1c9c022809b042e)) (q (w 0x248c07380e311fa 0x22ec486821d0bca 0x4fc09d86d70dda 0x5161788713028a) (w 0x8ac1e289a50e61 0x168406f84830902 0x247c4b28759108a 0x7c439c86f90b02))) (q (q (w 0x21240ed833f067a 0x19442ff87610eda 0x15e435e86b30d62 0xc2c15f82e70e6e) (w 0x17940a2837d06fe 0x37e10e82f10e26 0x18dc21c867b0909 0x257c1ff82c9077e)) (q (w 0x11d41ef8101125a 0x23c43ab86ed03ca 0x1cdc0de80d30b02 0x1be406386450666) (w 0x246c3b4825d0e72 0x126418585bd045a 0x17fc32882250bca 0x1db435987610d7a)))))) (q (q (q (q (q (w 0x37c12285790d62 0xbc4389842b0dbe 0x1d5c280895e828b 0x1f9a0f8c58111e2) (w 0x10f40f887390916 0x1da412e86f9018e 0x1d8432882251236 0x4c358876d0d66)) (q (w 0x249404f82af0fca 0x1cdc42481db057e 0x15e435e85ff05ce 0xbc438980df048a) (w 0x5141bd842b0dbe 0x7c6380821d0bca 0x1cc418f81510e65 0x10143a986f91136))) (q (q (w 0x179447f84870916 0x5460ed8225043a 0x230439988df06d5 0x1ea44b2832109ca) (w 0x76c0f881510e72 0x4c157809f1092 0x1f9449287370292 0x5141bd82bf05ce)) (q (w 0x1944112821d0bca 0x1acc3b086bd0bfe 0x1b7c06f82450af2 0xbc438987010856) (w 0x4ec15782ee828b 0x9140a2813b827e 0x1c0421586df01be 0x4ea06fc2f10aee)))) (q (q (q (w 0xc94002413b81c2 0x22ec422831f04be 0x52c3768a6b0df2 0x4ec204873701a6) (w 0x99435e86510bfe 0x17942bb82250af2 0x37c0c882f10e26 0x138c393400581c2)) (q (w 0x4fe26d87268277 0x1c040a2c4db0761 0x439982970297 0x40a2873282a3) (w 0x259a0f8c701028b 0xabc11f41f3814e 0x1b5a115c2bf05f2 0xdf4376813705be))) (q (q (w 0xc2c2f1821d0016 0x51438081510fda 0x1be432386130e4e 0x1e2432085b1123e) (w 0x69c10a86d684bb 0x974309816f05be 0x5442f1821d0c8e 0x85639381450e02)) (q (w 0x1dc40b682bf0db1 0x193c022814903aa 0xdda12ec1ad034e 0x16c43f6830b0456) (w 0x4dc36b82df0c1a 0x1cdc12e816f147e 0x894000821501a6 0x178c10e85690a7e))))) (q (q (q (q (w 0x1c9c0a2870102a2 0x4de07082af0dda 0x1be445d83290eb9 0x1e2407082af026e) (w 0x1cdc449872e826f 0x29ac37c89110852 0xec42f183a3026e 0x4de3c4853f02a2)) (q (w 0x154a10ac5810f8d 0x7ba115c5930462 0x48a12ac23104aa 0x1d840404123858a) (w 0x4cc08040818f46 0x97610089ba8203 0x7aa12fc96311e1 0x982132c5350a8a))) (q (q (w 0x69a065c1730196 0x18aa0b9c1af1386 0x1be2130c21d0bb2 0x1c9a14bc131119a) (w 0x126407542c5885e 0x1ce414b82bf06ea 0x138c38042978b36 0x1c41fb801085bf)) (q (w 0xb2c3144011840a 0x1c62ff81b1139e 0x1cda0d8c5550ee9 0x73e16782cd039e) (w 0x168446583c509d5 0x22841ce42e3859e 0x52c26c873485cf 0x10bc09d414b8e02)))) (q (q (q (w 0x1ccc00087350e02 0x57c25c414b8296 0xb7e16f872685df 0x50425183f90dad) (w 0x41c52786008283 0x3841e741078bc2 0x1e431042f38e6a 0x21040e6852885ef)) (q (w 0xbee44c814a85f3 0x3cc16485850c61 0x5342d4899d0e6e 0x5c406480a10862) (w 0x17fc3f687690196 0x15e435e87b10ca2 0xcd40de830b0e02 0xbcc11283410df2))) (q (q (w 0x2842ec89be8143 0x3ce14c82fb0dda 0x15dc26c818b110d 0x284376414d8e02) (w 0xcfc079861105ea 0x1a3c0b940a1866a 0xd9c0eb81d10142 0xcd419f80f306d2)) (q (w 0x1ce43c380a184b6 0x62e106814c81e7 0x28412d85d906fa 0x286079873905e6) (w 0xaca079c13b05e5 0x250c5144299871a 0x1eec39382990012 0x57c056828f14a6)))))))))) (q (q (q (q (q (w 0x2b60a582f3016e 0x20520a5c1090af1 0x35a14cc2831486 0x1c9c39888570f92) (w 0x136408f84d10e02 0x1ccc14182f306da 0xcec2b884f70532 0x129208fc71f0bb2)) (q (w 0x15c427b811f1086 0x47e38f85d90676 0x79c1848937077d 0x201428485c50b22) (w 0x1c042ec84d90e66 0xa0e19f814c83cf 0x16cc050829503ce 0xefa0f3c2f30e26))) (q (q (w 0x1f142e283090b22 0x257419f820d0a22 0x221c0a684e30e66 0x1c7c2ec870109b2) (w 0x1cda106c2f30aee 0x139450480d981b2 0x176444d868f07e2 0xbca14cc0ef043a)) (q (w 0x1bb414c873311a6 0xace38f8143027a 0x139427683f101b1 0x176415985290a5a) (w 0x87409e86ed0286 0x1e5a06cc71f01de 0xcd40a48a43057e 0xa542ec818f02e6)))) (q (q (q (w 0x1c4c17980ef043a 0x79c09e86ed0532 0x1ccc06c851111a6 0x4f4376820d0532) (w 0xbcc08f81e70286 0x134439940d98e3e 0x212436f411f8a12 0x118c20989808287)) (q (w 0x1e04537809b077e 0x1bb409888bb0d86 0xdec1c7873701a6 0x19442ff85bd0286) (w 0x1c4c11286df0bb2 0x63c0dd40d39216 0x1cc406982450dde 0x14242888733023e))) (q (q (w 0x1c7c10e80d90a1e 0xcd4356896a81a7 0x13c41f8872f0d76 0x14a429680df0af2) (w 0x47e2ec821d0322 0x55c2b7828d098d 0x1ccc39381d70756 0x14a4296881904f6)) (q (w 0x47c39884d109ba 0x176410e82b7048a 0x172423a892e823f 0x1aec32886ad0b7a) (w 0x47c11285790d7a 0x87406980df0e5e 0x1c4c38f85d90322 0x14b2069c0d90dbe))))) (q (q (w 0x185452a411f8bb2 0x123425086f90d32 0x102c20186d7077e 0x24dc09d847507e2) (w 0x1cbc20284868287 0x176414185c90286 0x47c38086df0e26 0x14440a6411f8316)) (w 0x36438f80d3023e 0x1a7 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040039),(2,1013416027151048729),(3,127008962437172),(5,1121502422436667549),(6,36572404399325531196301334),(8,1863724123416187177275774809009041914606872430462441144325),(11,136901614182452),(13,4686035996357056512053),(14,92370050850869),(15,108313439240333),(22,4685909879624235917343),(27,4686035980413466746902),(28,9372085506265330950216),(29,2068966730215651793863039443591174),(30,869295341517209652),(32,140203236565127),(33,8523301086194899755143),(36,1787969185918369801),(38,1261037035473543173),(40,604183958513146043694744551572),(42,9224480056518695641235),(44,4685765761687045447700),(54,71334740861516989099909253),(55,10330721647072387473413),(56,4828250187304252110491846816121990123033346054),(57,63473212974262819592171896763876474910),(58,5152286693895557650829802397114504),(60,1751935993403334700),(61,100615985537171),(62,127008962584749),(63,85770296369245),(64,126035128867268016761905172),(65,62870636590030026458628232),(67,7563957791726800871560),(68,1033125767164584837124),(72,540419908831375817917605046727608813953028),(73,2039904),(74,106115556941876),(75,1031439776878854237),(78,19647295278696244109811718),(80,7121271962754522005559),(81,14646962508449485873173),(84,11363649242107862032389),(85,2140043014223769698320),(86,125906430664756),(88,10000425012),(90,84122639835188),(91,10268876852),(92,59243416400315122732539956),(94,10537312308),(95,10000310324),(101,11437229051169969790983),(103,87421443301508),(105,140199947345984),(107,100615582834820),(108,17114013760),(109,9002857885867223064628),(110,86871620378757),(111,123708011126824),(114,119996218021144947681460228),(117,76775054556173718197837916),(119,106114214731828),(120,1148557009912193183),(121,13423026217),(123,138003474841748),(125,56826413324834500674486412),(126,8080394567646874599564),(128,9445746397714998091933),(129,219908701577234),(130,90166799401032),(131,1139516820946157727),(132,13909417055256641544223),(134,27203708975707365537128454),(136,7748474768760792842387),(138,626464157218722868461999202452),(139,1000370404381486663090552954940),(140,7708107968795214563182758626598972),(142,8781690611767021191318),(144,14906410433261427138601),(145,1842040971433844782),(146,1026920778719617078),(147,7637848367305944457370),(148,7121271975399778410631),(149,6789122479188067024919),(155,9187591043921880719385),(156,1148541614802854033),(157,13422764073),(159,13422616617),(160,106392593294463478417555529),(162,2039849),(163,4612230989720118878233),(165,572023679639625759),(167,12013690932),(168,16711688377),(169,8539696659415601851342130753110020),(171,95119098552372),(174,92919806599220),(175,125905424130100),(177,125905692565556),(178,1062975419295572101),(179,6491133671436443305626423228014612),(180,774711505958502453),(181,11363757335096324431892),(182,1026915284114505781),(186,1052364497245899770231578312751),(187,3800358072196891090951),(195,106115288473652),(196,96725429056282854917644313),(198,591804859687790478531419766951),(201,130868618329269356340879401),(203,8080520668986331078804),(204,8707894634869595381927),(207,1396146124611698710),(216,1148557009912299708),(217,38083487868852574695555102),(219,2398346975799809400854),(220,940931155286215545140632002605),(227,114859316629765052390809620),(230,12819341489),(231,121500397445173),(233,9002857885867223318580),(234,1153061158020030629),(236,138554371768461),(240,113945944534679554819080245),(241,513166913285917305055619717895868704505900),(245,9002839868169239298100),(246,1108012517094465743),(247,9002857882567748780084),(248,2039976),(249,11363433067675876794373),(250,127008962355252),(251,105563586273341),(252,846777896022474804),(254,1441221704109383721),(256,1441187618913361937),(257,11437274089915827929119),(263,14093884489946221633567),(266,38388006895661207953580057),(267,2007092),(268,16712114228),(269,14832746653),(272,16980549684),(277,77078097897519442973646900),(278,1396149973036507155),(279,12282388532),(280,12550823988),(281,16443547700),(284,1099005318041018569),(285,609140250887782074881311670324),(290,106115288604724),(291,563017031751532604),(292,4686035995257544867895),(293,1031425481684066356),(294,103914923008052),(295,101716168220724),(296,101717107875892),(297,860288146155643045),(298,9002853371271070253108),(299,9150449853404493840437),(300,77078282130749906077515828),(302,122113313990053335180697617),(303,2576175541247648221315626848149548),(304,1148524020469522601),(305,11437553349376742924335),(306,1112490274037334068),(307,9150449853405433364533),(308,1135012671898484789),(309,139100905906228),(311,855785096552431766),(315,69219120645656842991730740),(318,1153058410314670132),(319,9002857885867558862900),(322,103915527053364),(325,139100905914420),(327,1022418281489924148),(328,140204712501300),(329,828760199649271860),(331,345758956149488296299037116382222758977597),(333,9187347846801478811700),(334,8449559153043764707381),(335,1031424931324395572),(336,8117513258868224868404),(337,1396149423549374502),(338,15237452002731642806327),(339,9445881522748867313852),(340,130870721258093759498174490),(341,10000318516),(342,9408979010358151995444),(343,85772107948053),(344,9076667382909313032244),(346,1031427681043161140),(348,1148557008703840308),(349,1031448572971753524),(350,633901773380099974109601497140),(354,1253448),(360,140202430685341),(361,1153060607593136180),(363,139103724937380),(366,125906430500916),(367,13423149177),(368,37478951172067865758367772),(369,940944446718709452740103675948),(370,106115557081245),(371,67299307009266403943104672852632518700),(372,103366442246196),(373,1031427681110229044),(374,139100905914525),(375,1062975419295539252),(376,123708011634809),(377,1253496),(379,247607655226182268162763169796),(380,77380661434359820681314493),(385,945824577910268267328631742508),(386,1441220604597764125),(391,1783461190794838047),(396,1148557008570138820),(401,1720444882952609823),(405,1139540462057037993),(406,1126021967331451037),(409,106115691282591),(417,105015642783903),(428,1153060609606852828),(430,14161068164),(431,114859759342613973703311405),(439,124809335308436),(468,9408979022451773505693),(472,2039880),(475,224306412503116),(478,1135030266232430748),(488,983064),(489,139104932520105),(491,115465919361883271307444302),(494,1720444885033164879),(501,4686017983607143129113),(515,1099008066954502340),(520,213861052080146),(539,136352864862305),(541,1711436584253612092),(550,119696643221686663911120925),(553,1585336894333083677),(558,130855843766437),(559,15302459513),(564,762601591975086493424551100422),(568,38386973868998526354579500),(569,17114800312),(572,1585320401323122719),(574,1585320400450560031),(580,9445881507354093674656),(585,58337681387912967446855837),(586,139653010940062),(587,130857387475110),(590,114860939934234693262360653),(597,224307217989731),(604,129757741613220),(605,1720444884026351671),(607,130857387319462),(610,9076667379610442653865),(615,4464566959640202780692),(635,140203236270263),(641,4612231007312170688537),(642,14093884498192760430639),(665,1860053722890649650),(680,38387490413869084560539692),(698,1148544911861473446),(711,9445872514449094181033),(715,139648580722783),(727,762647537465770515498914979876),(728,3383607),(731,17114833101),(735,1867817),(739,9445881518898898518175),(745,127008761110703),(750,9408979022453518598337),(756,3006759),(757,77078245480485829578571935),(758,1148544913942102216),(760,213858904293420),(761,222652312633348),(762,224851335888900),(766,2891897),(767,3547445),(769,3350799),(770,3547409),(771,14020088513049668362285),(772,1992383480595044417540),(773,153387912511564),(777,3514649),(778,3547417),(781,27807507699143586152136724),(785,3219749),(786,3252517),(787,4686022490505305563183),(788,30829748429675369062522886),(790,11363649242107862130708),(791,216057927548972),(793,217707194990636),(794,213861052039244),(796,224854020571180),(797,220458121805900),(804,3121529),(805,544968543817728020),(808,3547447),(809,222657145061452),(812,14093884489946423025695),(813,9408947493957323702462),(814,299601136839301779206789341206),(820,3547457),(824,3449161),(825,224306412544018),(826,4095636601008770613294),(827,217709342736460),(828,3318109),(830,1134992872366907445),(831,762589200042650530362150666244),(832,1139544860908855470),(836,77078245480464937515466886),(838,139101174227101),(841,1648378493358686257),(842,3320765255823988736044),(845,1026930678418055222),(846,4021840609816753848364),(850,1153061706232332447),(851,66524816048176),(852,4095636594410358423596),(853,4612230989720118878237),(854,3514721),(855,9408965508355497320620),(859,3449113),(865,13422764135),(870,126457259958313),(871,1139541562978214096),(872,9445602261634255151261),(881,1026906485068455964),(889,1787959290313760772),(894,1026907584580083742),(904,1720444883154198590),(930,11363649242107861958661),(932,1144039658134233161),(938,8117414157133750182035),(939,1720444885033271358),(943,14093884498192760234015),(944,3416445),(948,1396149973036736534),(949,1139548157296091293),(950,3383679),(951,4685909879623765975069),(955,210562987049040),(956,2892097),(958,14093884498192558989367),(960,66522131382292),(961,869283249036443676),(964,16712130686),(965,1153060608197492924),(966,9408965499556988379308),(967,1153061707239055532),(970,3088693),(972,544965795038658580),(973,139103053660364),(975,1441220604597739537),(977,3416373),(980,4686036011199792324653),(981,140200551833772),(986,14094708658021262041135),(987,139101174472756),(988,1144045712428294318),(989,125909249630372),(991,84122774044702),(992,869295894495019144),(993,77380587377133459179020441),(997,14020097521897922011165),(998,1040455772226904199),(999,11437553318590417354790),(1000,4686035995257544884284),(1001,1441221704109490231),(1002,1139548160517324957),(1005,4686035998006323879967),(1006,1585335794821480539),(1007,4612235510914550038588),(1008,4612235510914415722556),(1009,125909249327237),(1010,1387141674270367780),(1013,1441221704109449264),(1014,1396149973036736550),(1016,71939277558301698171330705),(1017,75566866777478066511241399),(1019,11437553318590417379366),(1020,1711437685778513980),(1022,2398355985748044693524),(1026,140203236270257),(1029,140204578291884),(1030,1153052360383717552),(1031,1099004218328064201),(1032,15385147558008749203476),(1033,153941761531912),(1037,1261030437330010129),(1038,139101174472878),(1039,130855843790957),(1040,153941761531924),(1042,9445881518900173586611),(1043,855785096552194183),(1045,1720444885033402430),(1046,14631444681),(1047,2213857015963387609108),(1048,66524816064560),(1049,63145470000283397004509128841547489340),(1051,115461787430825099138965566),(1052,9408947493956786569375),(1053,193529012559964),(1054,2398355985746165399560),(1055,9224227824150620070042),(1059,1720444884831576111),(1063,51509674068472335329081600336944357380),(1064,14020966716625669070893),(1066,14906410433261427195948),(1068,11437553313092724973609),(1070,1585320400316342301),(1071,66526963794000),(1072,14094897809210108289103),(1073,1441221708136063035),(1075,1441220604597854239),(1076,1148555359436914878),(1077,14093884496543492988990),(1079,1842001386330562566),(1082,140203236565158),(1084,1441221704109391919),(1090,4686022485558174400572),(1091,16644866216),(1092,609136019573626447386241253544),(1093,2398355985746165415956),(1094,1148539963723669676),(1096,16980353230),(1097,38388006895662307666550809),(1105,1783495277937418316),(1106,1108012515819044936),(1107,314466089934835922396606816260),(1108,1585335794821341201),(1109,1585335794821480477),(1114,1720444885033402462),(1115,8449545648294411444359),(1118,11437274089915626545177),(1119,11437445232199360462895),(1120,51509674068472335329081600336944316420),(1122,1148547662855405744),(1123,1843272),(1125,14020088513050138124341),(1126,572023679639846943),(1127,572025880273715260),(1128,63477776521383864114204568626496127020),(1130,139103590686889),(1135,129757876101284),(1136,140204444647608),(1139,139104933036216),(1141,140204712665245),(1143,1035925232349929606),(1144,572025880273862718),(1146,1585336894332993567),(1147,544969643463712790),(1150,1261037034668236822),(1152,3448953),(1153,1108012517094449353),(1154,1148544913740783817),(1155,1153061709118496990),(1156,1441220604597878837),(1157,3539065),(1163,127008962584740),(1167,11437553313092724842521),(1168,1441187618577842207),(1169,1261048029516054545),(1170,1387141674270367764),(1171,1711437685778645084),(1172,58337607600936672474431647),(1173,66522131382280),(1178,11806488200064943972400),(1180,11437553318590417379350),(1181,4685968444013859700798),(1183,193529012559952),(1184,1139548709937668268),(1187,140204712960220),(1188,1720444882952609847),(1193,1842007985816510510),(1197,8523251547150365376678),(1198,140203236565190),(1200,140203236311206),(1201,38386715538020300621275180),(1202,1711437685778645052),(1204,9445881522747994267805),(1207,1585336894333091871),(1208,66522131365896),(1209,1261030437329993745),(1212,51509674068472335439780080278497861653),(1213,1585335794821365789),(1214,1585320401322975249),(1216,1031445275041407124),(1217,13909408048607880814645),(1220,4612230989719984816164),(1221,1441221704109490207),(1222,871614968778443617394093596700),(1226,17531453733450004876681220),(1228,1387177408666705956),(1229,14093884496543895789647),(1231,1711436585125765173),(1232,1387141674538803220),(1233,1819524072808636460),(1236,1711436585125814331),(1237,55617340012335922936791142),(1238,11807303351597028188180),(1241,106115691372716),(1243,139103590449316),(1250,125907236135081),(1251,53199193144132843315757192),(1252,140200551743647),(1253,14020088505352482988085),(1257,15385147558008749203492),(1259,11363649248705133297709),(1264,77378373745326615426228381),(1266,100615985488004),(1267,115464222261428487545389103),(1272,9408915964909829283974),(1273,1108012517094187174),(1274,1139548160047980764),(1276,14093884496541143916583),(1277,125907840344228),(1279,135805055565988),(1280,940927525594490895379565289492),(1283,1153058410315161784),(1286,8523220015354763010198),(1287,125908712800453),(1288,1950091627557322772),(1289,127007486189734),(1291,1148557009107083447),(1292,1153048512093036720),(1300,15436030025),(1302,8523224525002106986646),(1303,19647295310230786880356356),(1307,7674777890300112208007),(1308,1261048029516038161),(1309,9335151509363719110844),(1310,1261029337818382343),(1315,1261021641102753799),(1316,74356280566225577106915463),(1317,15436415097),(1318,119697677108564913964982318),(1324,1585335794821341257),(1327,869295344739205256),(1328,6936696433976968110220),(1329,4612230989720119058468),(1330,113949707990238809494560788),(1336,66526963810384),(1337,14093884496544365289527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2725174,get4 s2725174 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2725174 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9439b85030dd9 0x13dc525411f903a 0x13120a1c0d30e3e 0xac408f8511104a) (w 0x15c4397814304c2 0x176406982f10676 0x34e06c86df0e3e 0x34c39a815108e5)) (q (w 0x116412340d38e3e 0x47e0e7871e81b3 0x1bb439b85030dbd 0x53648086c88287) (w 0x8e41d04173924e 0xff445b418b8772 0x10541df829d0012 0x25cc36b418f870a))) (q (q (w 0x15e435e86150e02 0x113c20989810136 0xfc4205885f0dbe 0xff420183bf085e) (w 0x5a405e86ec83af 0x113c22c89810042 0x278438f41e790be 0x29c42d985970dda)) (q (w 0x1604465852307e2 0x13944b282bf0f96 0x1c4c140871e841b 0x260404d8799041a) (w 0x52449388cb089e 0x13942c081d702be 0x24fc196420d829a 0x151c47a86ed0df2)))) (q (q (q (w 0x15e435d86ad0f96 0x83425a83bf029a 0xff420183f10ac6 0x8360eb815f070a) (w 0x25e4e9809b012d 0x34c11cc2cf1402 0x15e435e86b30bfe 0x75c0af8149070a)) (q (w 0x8e2106c20d0e72 0x25c1214239870a 0x5360a6820c812f 0x128a106c93f0b85) (w 0x9864c080bd00fe 0x986130844f0945 0x11d42cb832d0285 0x1ab410682610942))) (q (q (w 0x147429185790d76 0x1eec25c8547077e 0x10bc2cc814d13fe 0xe141fe840307e2) (w 0x15e43ca85ae829b 0x26dc17784b50292 0x1cdc1c2856309da 0x75c1f884a3089e)) (q (w 0xefa0a6c5fd029a 0x53439741d78826 0x109c20183fd03ae 0x836213872e829b) (w 0x24130c05d146d 0x1acc2ff809684f7 0x25e16785790d7a 0x17aa141c37104e1))))) (q (q (q (q (w 0x9e2146c5c70a36 0xa661d980350066 0x12e201fc03f1491 0x2f20b1c4f102c6) (w 0x75c4c0809b0f32 0x41433a814907b2 0x136414ec3a30962 0x1db445a8757064e)) (q (w 0x75a158c5790d62 0x12b40f385431206 0xe8c2588733020a 0x1cdc27884ef041a) (w 0xac424d84d909da 0x116422a84510dda 0x1cdc3808173089e 0x13b427784e5041a))) (q (q (w 0x1ea44cf81e283cf 0x114422a8581044a 0x15e4359876102e6 0x9de05e827683c7) (w 0x11ec451806f0121 0x22d4282829c8123 0x1ea40f1809100e6 0x1bb44b282bf04ee)) (q (w 0x194430a87610eda 0x113c22c845508a2 0x5cc35e86b30d62 0x1b7c39b83eb0af2) (w 0x13bc272820d085e 0x47a039c1e709da 0x2302048c7370656 0x89405387330c4e)))) (q (q (q (w 0x2664299808b0dbe 0x8f404885810f52 0x26c32885ff1302 0x15e43cc86bd0d62) (w 0x53421782ef044a 0x12d4253854d080e 0x1cc25c81490ac6 0x1cc2038a4b070a)) (q (w 0x1e6a039c3850ac6 0x17444a3852707da 0xe1427685b70632 0x78e2038a4a8117) (w 0x196a0f3c3850ac6 0x20e41df42778a82 0x12b4482856f0a12 0x13bc27889c91496))) (q (q (w 0x1cdc0a386f903ce 0x1b7c39c80d30116 0x79e039814d085e 0xa760a48a6302bd) (w 0xefc287848f04ed 0x1eec25c8547051a 0x272414e89ff13f6 0x22c39b81470df2)) (q (w 0x10bc36f873901a6 0x79c4e28073029a 0x104c0c74073870a 0x1e34134883e831f) (w 0x118c2208445111a 0x1b7a0f3c7ab0b22 0xa0414b4269885e 0x5cc12387130286)))))) (q (q (q (q (q (w 0x1ce439b821d0b02 0x34c039820d085e 0xcaa146c35b089e 0xa360a6828d09da) (w 0x52404882af0c95 0x166427689b708de 0x2460a6842f070a 0x68c10587b90765)) (q (w 0x68e2f3852f0a4e 0xa5e38d80970e1d 0x6660cc81a104e1 0x143c1df846d0285) (w 0x1eac0f381990a56 0x153c0a481a3052e 0x12d420384b90a82 0x534213842f0ac6))) (q (q (w 0xe144e2841900e6 0x10b4146820d0122 0x15fc2ce87368333 0x19f437441a1889e) (w 0x29413d83bf08c6 0x154c111823d0482 0x17fc259856300aa 0x1acc3b081a10d7a)) (q (w 0x10640a482970af2 0x1394277816100e6 0x9a4048828d0332 0x1cda0d0c385029a) (w 0x15c439c81a382e6 0x113c03982970342 0x139414680910832 0x1aba0d0c1490332)))) (q (q (q (w 0x79c1df850f1076 0x127a111c547089e 0x43c093427b8b2e 0x18c01283b30216) (w 0x9841de807b0012 0xefc2318142804b 0x88c13d8343004a 0x1ab4210844f084e)) (q (w 0x1c3a012c5790d76 0x1d84012871b1396 0x15e40d086b30f76 0x2440cc84e509de) (w 0x10bc1c289c5051a 0x113c039820d029a 0x2460698738804b 0x1acc3b081731396))) (q (q (w 0x139439b844f0af2 0x42e1c289b70972 0x23bc2f389b30505 0x14ac29385410a9e) (w 0x13940d1410f896a 0x158c1ca83e9021e 0x5a400c83b30006 0x10b4012814d070a)) (q (w 0x109c0858739089e 0x43c10d8142821f 0x1b6a087c42f041a 0x1d842ce87091036) (w 0x20c35e86b30c2a 0x139429280c101ba 0x15fc25a82730af2 0x173413b82570a96))))) (q (q (q (q (w 0xfa41f3888d0f1e 0x1eac2b881e7077e 0x641d9818b021e 0xe142b181690006) (w 0x10b4217844f029a 0x9a4012810b003a 0x170412b88888007 0x298400440198bb2)) (q (w 0x222413c83730066 0x179c1d983bd01d6 0x153c00c87b90a32 0x63425a852f0a82) (w 0x5940e5845d03a2 0xc0da807d09e2 0x53421383850ac6 0x74216842f089e))) (q (q (w 0x78a001c0250216 0xe142b1800309da 0xe0398713004a 0x292a00cc0730e25) (w 0x108400c8007053e 0x29942bc40038006 0x26c1c280d30e6e 0xa6200ec14d0116)) (q (w 0x2bc0a14025807e 0x834276842f00e7 0x242b18385096a 0x1c7a03ec7bb0042) (w 0x17fc3b0823914be 0x15e435e86b30e6e 0x5a403e818100ba 0x52401084ed09e2)))) (q (q (q (w 0xe142b187bb096a 0x20da03ec41d0032 0x1c7c012830b0672 0x1cdc05780970012) (w 0x640a6842f0286 0x842a78541083a 0x17fc2d786b10eda 0x83439c85790d7a)) (q (w 0xc1c28149003a 0x50a041c07d0966 0x20dc392408b8176 0x25e18589b30686) (w 0x25c01280730011 0x1db4045873714ca 0x12e427885790d62 0x15042a78083136e))) (q (q (w 0xe1404d801d00fa 0x64106814d085e 0x5844818a4a803b 0x203c2a181d7031e) (w 0x741b789810f76 0x7600183850ac6 0xfbc27f88f10e6d 0xecc39c84950062)) (q (w 0xe5c18587ab0686 0x75c2768009004a 0x203c15d8543082a 0x158c1b78981096a) (w 0x58c001814d084e 0x6400e822f070a 0x12d41268a3a8063 0xe142b184ed136e))))))) (q (q (q (q (q (q (w 0xe018801d0006 0x1eac1a188370e71 0x7dc4b240738616 0x15c425a873909ca) (w 0x15e435987610a82 0x1f401282aa80fb 0x15e4358876d00e6 0xe140b1814d0ac6)) (q (w 0x83401880bd045e 0x641d1801d007a 0x10b439a80030e6e 0x1acc3b081168007) (w 0x15e435e866906c2 0x70c43188d08033 0x279c353845508a2 0x160416787f91196))) (q (q (w 0x1ac43b686bd0cd2 0x762bc86bb0d5a 0xc8a012c4770fb9 0x6fc3f2403188fe) (w 0x1fb4017876880e7 0xf6c1678118805f 0x20e14a870080fb 0x1cd2002c0050dbd)) (q (w 0xbc314408b81be 0x1db44fc87ec812f 0x48206fc3270b62 0x1c02075c04d0be6) (w 0xc5c0f0410b856a 0x13244f884cc821f 0x13c379844c822f 0x1ab407480e310ba)))) (q (q (q (w 0x10842d541198c26 0x1cc426983b0824f 0x4399815f0287 0x3da0a6c1450e02) (w 0x7540b680210046 0x47c3c585ab0362 0x176c2aa8001057e 0x1cca010c14d06b6)) (q (w 0xd62011c0010286 0x176c08fc0230b1e 0x1ce20a1c1450e02 0x22f437c80f10fa6) (w 0x19043d185b10cc6 0xabc1df824301e3 0x50c237846b08c2 0x5240a682250042))) (q (q (w 0x51438083d30e26 0x862bb82f30dbe 0x1c041e980f10e25 0x15dc17986df028a) (w 0x8940e782af047e 0x15dc17983d30e26 0x118423583bf08de 0x9f2078c1450e02)) (q (w 0x1084078801704ca 0x840a287010bb6 0x51438085db023e 0x4dc3db829a8043) (w 0x239c38985450842 0xbcc36f815107a6 0x50c010871f0aee 0x83416f402183e2))))) (q (q (q (q (w 0x8439a849911aa 0x1af4334883281e3 0x1aec35686b30ec2 0x48c4238878823f) (w 0x9432983b70032 0x1af433485811152 0x1aec35686b10eda 0x3bc44340198af2)) (q (w 0x61c05682f30aee 0x3be0d78700804b 0x1c02091c09503f1 0x53c0f5413782be) (w 0x16e02d87008287 0x51616d84590b45 0x1c020a6c1ab0e01 0x2014406415f8f82))) (q (q (w 0x17644ae85090bda 0xc4c186899482c7 0xc440ff863882cb 0x7f44a9836106ca) (w 0x1374078873082d3 0x6240ef867e81e3 0xa433485ff06c2 0x25c43c086a70d7a)) (q (w 0x5b605282cd0af2 0xbc044c0130111 0x4399417391ee 0x26c4488424830f) (w 0x175c244418b8abe 0x2061678080831b 0x279a08bc56f022d 0x174417c418f8b02)))) (q (q (q (w 0x68610887008333 0x1c020d1c2130e01 0x55c380415982b2 0x6ae103870082af) (w 0x1c020d7c21d0e01 0xa0438041b18512 0x72e12287008387 0x1c020e7c21f0e01)) (q (w 0x82438041d18416 0x196032870083ab 0x1c02033c0670e01 0x17c380406180c2) (w 0x15e02b870080bf 0x1c0202ec05d0e01 0xa1c380415d82ba 0x79e128870083c7))) (q (q (w 0x1c020bdc17b0e01 0x5fc380417d82fa 0x6160c2870082ff 0x1c020c1c1830e01) (w 0x584380415b82b6 0x18e031870082c3 0x1c020cdc19b0e01 0x604380419d833a)) (q (w 0x7c612787008303 0x1c0200bc0170e01 0x69438041a7834e 0x6b60d68700834b) (w 0x95a0d4c1a90e01 0x19741b041918322 0x114423c41f79062 0x7fe2b8873883fb)))))) (q (q (q (q (q (w 0x26242bc85311305 0x8261678248840f 0x82e2bc86490039 0x2aa108c79f10a9) (w 0x10ec08f40ab908e 0x128c1ed86b30ec2 0x1d1a08fc6bb0d5a 0x237a109c00309be)) (q (w 0x70c0af421d89e2 0x7be10b81ee82bf 0x25c435e800f1421 0x294166857902da) (w 0x5b60e58376801f 0x87e0d181d10375 0x48a111c1830359 0x4c0aa4123817a))) (q (q (w 0xb241138999047e 0x2211cc6230c5e 0x902057c0bb015e 0x442120c09f0452) (w 0x61424b40ff81fe 0x5843f141118732 0x3245174161895a 0x2d40ae81f88193)) (q (w 0x9d412981ac816b 0x5ec0dd424384de 0x9260d180ee848b 0x1a72126c2c91341) (w 0x90c0a6424f878a 0x6bc04187c28487 0x5660ac81a884a3 0x3ba088c5090221)))) (q (q (q (w 0x5f401a81bb02ae 0x74c2a5812682fb 0x157c3db81cb03f2 0x6a60bf89f2824f) (w 0x8720bec17d034d 0x56c25b41f982b6 0x220adc55d09f6 0x8dc02dc05b00c2)) (q (w 0x9ac0ab827e843b 0x7da110c22103ce 0x1a7a11bc315018a 0x213a129c1550c4a) (w 0x7c40564257935a 0x7c612982e2815b 0x20203bc077077d 0x81a129c24d0d3a))) (q (q (w 0xc3c34e862502aa 0x1d842ff81b910ce 0x15e435e86690d66 0x16140f8899882ab) (w 0x94c05381550366 0x8e431f82051152 0x1ab4353836103be 0x1d842ff81b90d76)) (q (w 0x15e435e86690d66 0x55c1244155859e 0x9b40e681a48367 0xbc0e0803a834b) (w 0xc5449081dd06c2 0x664153403b8406 0x14242b785d1142e 0x16c10f82228333))))) (q (q (q (q (w 0x4744ad80d1068a 0x14240c184bf03c6 0x174031800881a3 0x7440bf81ac80bb) (w 0x67c059812a823b 0x3240c9412b82de 0x80c18a81710ed2 0x32611286510196)) (q (w 0x1672065c22b0375 0x18ca0b7c2470392 0x5cc53140e581ca 0x22fc12b80e282e3) (w 0x5c40b54173844a 0x44c07c800882e3 0x11b4035805700be 0x47a035c1cf010e))) (q (q (w 0x1ab416a88ab08b2 0xb040b9411f8d76 0x1bea0b9c06f124a 0x6e63348715046e) (w 0x67a06cc2db01b1 0x6a440541c98de6 0x6a6284886904ee 0x32a0e8c4dd05ed)) (q (w 0x21d425681f502fe 0x7c60c189608197 0x2aa0fac5e104a1 0x212101c8630032) (w 0x1de097808700ee 0x2160418135020d 0x21c03b8401077d 0x83c34a4077839e)))) (q (q (q (w 0xbc51740878aa2 0x194442c83170326 0x6f411a8244820f 0x1da09ac27304de) (w 0x199c0b34077825e 0x64e30786130f46 0x11ec1f985011275 0x33435b8a46839f)) (q (w 0xd8444582290cca 0xb40e7860b0ffa 0x31606281b6805b 0xdc00d80a7114d) (w 0x6e167831700b2 0x268a01bc2250189 0xefa062c30b026a 0x4cc0c685d70202))) (q (q (w 0x4060ea89c6819b 0x4361c883930219 0x266a00ac0150701 0x562099c3f30eee) (w 0xb64319406380c6 0x217423841358592 0x1a640c48361093e 0x184c30a87a30cce)) (q (w 0x186a0acc2cd0c1e 0x13c3048229011a 0x56407180e90052 0x13e05282cd0ede) (w 0x1a6424f807d0945 0x184c30a87610cce 0xccc1bc407d8c1e 0xbb407d81ba811b)))))))) (q (q (q (q (q (q (q (w 0x68404640e38202 0x1f4a046c6d10262 0x60c26440fb859a 0x4c42494101895a) (w 0xfc2a3868882b3 0x33201fc4c9097e 0x93a066c46705a2 0x20433389ad08d2)) (q (w 0x183c30987a31022 0x2832040c2cf01d2 0xb3c0c941898306 0x13241d3836e831b) (w 0x15c4284818312c2 0x2340d582e48327 0xbd400f408d8da2 0x10543aa84250226))) (q (q (w 0x874121401f81f2 0x78c2b9818304ea 0x1d61a480748227 0x686167825d1211) (w 0x1cda0d5c4ff1055 0x60409440218042 0x1bb2094c07b0012 0x224c10a86f90016)) (q (w 0x15b43978713044a 0x178c0a8857d0852 0x84069871f0e72 0x13a005c7350ab2) (w 0xabc376805908b2 0x38439a8021059e 0x1154104404f8e4e 0x11ec099401b8036)))) (q (q (q (w 0x63441080c480b3 0x11542288653005a 0x160402c801b059e 0xfd42ff8166805b) (w 0x1f84365866308ee 0xb43fc88110fbe 0xb62c08059059e 0xfe410881530cc9)) (q (w 0x1a407e80768267 0x4cc36b812f00be 0x21bc02480270012 0x18d41db86770cda) (w 0x1154228810d0ca6 0x1be4027807b059e 0x26c2c080590fb6 0x1c9c016809f014e))) (q (q (w 0x6c389856d0362 0x439980210016 0x204c062404f8e6a 0xfd433b86530092) (w 0x1f7c3f0807d08ee 0xb404f804f0fa2 0x4399872700b2 0x6c42b68581059e)) (q (w 0x84005801b0e26 0x24c39a842d0e6a 0x1dc03f401b8e6a 0x11402486d7149a) (w 0x1b2c2e380811472 0xc3418986130cc6 0x191c3d185ff0616 0x20bc0b587fd0186))))) (q (q (q (q (w 0x1be411281770baa 0x1ccc01082cf006e 0x52016c7350002 0x19c43f283a509a6) (w 0x68433186650f46 0x1aa00ac2cf00a6 0xefc00a86d7025e 0x4341db83d907e6)) (q (w 0xb4404d845508a2 0xdc37c80e1055e 0x29c2f98021059e 0xb4437866f013e) (w 0x1e24214872f02ee 0xec411280010e66 0x1ce447081b10e26 0x2c39a85590036))) (q (q (w 0x6843bc897c802b 0x100424787f0809f 0x1ac1cf83bf0a1e 0x1b5c03b812f00ae) (w 0xb442f98015009e 0x26c15780a7013e 0xdc0bb86f9005a 0x6c43978713044a)) (q (w 0x238421684290762 0xb3c00d87390f12 0x439980e10016 0x2e39a85590042) (w 0x136c00ac0030e4d 0x2c00087330e62 0x439984d50e6a 0x2e1e887350016)))) (q (q (q (w 0x6e31986290391 0x1fdc3f587b5012d 0x1af43288669062e 0x2c2bc86b10eda) (w 0x3d43798616805b 0xc8415484770ed2 0xfac32885891292 0x27c05287e50026)) (q (w 0x2c11285ff047e 0x1aec05281188027 0x1c7a01bc00b0af2 0x41a027c73711d6) (w 0x14e32889390186 0x17fc30a824d01c9 0x1660bd827080af 0x2a007c00f0015))) (q (q (w 0x774038405f89ba 0x1fdc3f5822d005e 0x19443348225062e 0x1c6346871e80d7) (w 0xdc37c86ed00d6 0x15e435e8651123e 0x75c3f940378016 0x174c4a0850b0376)) (q (w 0xdc38985730202 0x13b40fc84070716 0x1cdc398855f095a 0x1ccc00584dd0e5e) (w 0x2c0788736806f 0xf9c4ae4037806e 0x174439889070bda 0xe8c39b87390b16)))))) (q (q (q (q (q (w 0xdc399800b09ba 0x97a01bc00b09c6 0x21841eb850708ee 0x8e4351858114b2) (w 0x1ab43b686bd0bfe 0x1ac406f87a90d76 0x13742c0800b0af2 0x1ae01b872f0016)) (q (w 0x11441ee81e90ce9 0x23d424e88b50eae 0x1d842c0847f12de 0x1ab4358876d0d66) (w 0x1de00585790d76 0x1f616c84e912c9 0x4a2035c06b0e25 0x1be439881c302c2))) (q (q (w 0x1ccc26e86ed0e3e 0x1d843e5820b00ee 0x1cbc00585790d66 0x2c271803700d6) (w 0x2c002871e80d7 0x15e401b810f000b 0x206389806b0016 0x622002c00500d5)) (q (w 0x24e0fc816113ca 0x116c1da843b0605 0x1cc430386390d16 0x78400783110126) (w 0x262c1e287330df2 0xb3c46588cf031e 0xdc2c08081000a 0x1acc3b086bd0cd2)))) (q (q (q (w 0x2c2bc86b10eda 0x2c271806b0932 0x742035c091000b 0x19a430a890900de) (w 0x298c35386bd037e 0x206167800b0af2 0x14240f8834d007d 0x1c4c2b981830e72)) (q (w 0xfe39983a30102 0x1c4c26e81010e61 0x1ce40a3856f0a12 0x1ccc01f86f90016) (w 0x1401b806b09c6 0xb2400940058016 0xfe1128978806f 0x1600584d70009))) (q (q (w 0x1ae16580731269 0x8fa002c0050dbd 0x1fda039c227058e 0x1c4a040c317012e) (w 0x1f3201cc71f0072 0x18c3ea80090a8e 0x60c0da81a309ea 0x20b4279806c80c7)) (q (w 0xe1c0c5841303ae 0xb4160801280db 0x15e4358876d0d7a 0x76c00d40138016) (w 0x2a444880c70d02 0xabc50c807311fa 0x178434681af0dda 0xfac37c80150e62))))) (q (q (q (q (w 0x143938733044a 0x1af42ff86150ca2 0x157c38f800b0af2 0x16cc39b80050072) (w 0x1b43c0402d8016 0x18c50680c113ca 0x15cc237807b114a 0x1be438986ed0306)) (q (w 0xb40848013001e 0x1439387330af2 0x231a009c00b0e6e 0x4c016c72f000a) (w 0x1be42e889688027 0x1bb4334823700c7 0x1ce42bc800f0d7a 0x662036c00b0122))) (q (q (w 0x1c4a039c7390abe 0x1cdc009807300da 0x2bc0c940138e66 0x60c50981110436) (w 0x1e640e2892480db 0x1c437c40938016 0x412038c91f00d6 0xb2c4eb87e50292)) (q (w 0xabc0388739009e 0x19a432885ff0126 0x1400985790d7a 0x2a027c00b044a) (w 0x2ec07140718072 0x4bc03d800900d2 0x1b5c37c80670086 0x3c100898b0dda)))) (q (q (q (w 0x6f42bc86bd0cd2 0x16cc03882cb0016 0x1c4c0398713000a 0x143938013009e) (w 0xb5a009c7370e66 0x7cc02940438292 0x1282027c2250bfe 0x14cc2c385b5131a)) (q (w 0x18b40ca84ab1062 0x3ac1148241011e 0x1ac43c089710052 0x3c35d86ad0bfe) (w 0x48433c81690c2a 0x2c2bc86bd0cd2 0x1cc40a489168053 0x14e00584cf0f32))) (q (q (w 0x1c7c029868d055d 0x4c027891f0df2 0x194439980050e4e 0x13e00585790d7a) (w 0x2c00285b30071 0xc043b54039809e 0x3041c38a2d01ee 0x11bc03d80e70012)) (q (w 0x27c2f98027008e 0x48402686f90136 0x19a4399814b0052 0x1bb42bc86bd0c2a) (w 0x644106800b001e 0x13c389803906b6 0x1439380130aee 0x324031400f8016))))))) (q (q (q (q (q (q (w 0x14c35e80a7055e 0x2c39c80d30af2 0x9c0cc8712804f 0x4c00787390abe) (w 0x3e00287330e4e 0x1c9c00982130015 0x1cc2007c00f000a 0x1c9c26880138006)) (q (w 0x3e00780050016 0x22fc16582c1007d 0xc3401f4027844a 0x1a9c1b087e5037e) (w 0x18543348173004e 0x194411288bf0bfe 0x9e00585790d7a 0x56402e817b0359))) (q (q (w 0xa60e1833900f6 0x15c379802b033d 0x4d412686510036 0x412015c5ff124a) (w 0x71c002802b0e8a 0x17fc11286b30ec2 0x1ac42c080df0d7a 0x1e640a4800f0af2)) (q (w 0x70c046402b8016 0xe6376871f0e26 0x1c4c014c1af0051 0x1be4376871f008f) (w 0x1c9c00585030056 0x67a015c005001e 0x194400d80c7147a 0x1db401b87a90c2a)))) (q (q (q (w 0x1ac42c080df0d7a 0xac053800b0af2 0x11c2f3401b801e 0x1be400585770072) (w 0x1400d86ed0e4e 0x2c28184990b32 0x3c03b85b3001e 0x6e005800f0416)) (q (w 0x594073402b8122 0x1854022890900de 0x7ec0df80ef0cd2 0x99c35381490d7a) (w 0x15dc12d8a630af2 0x3c167835b0016 0x1c4c03687388073 0x1c9c376802b0072))) (q (q (w 0x3c28180050e66 0x1e0200dc01b0016 0x1af430a806f0de6 0xfc319800b0af2) (w 0x194435c822502ea 0x1ac43b680370f52 0x24400585790d7a 0xde371800a8057)) (q (w 0x49437e80290e3d 0x2c2818003006e 0x3c00d87270056 0x6bc2954029800a) (w 0x1f44b2872309ca 0x13fc001808705b2 0x7f422a88b507e2 0x233423f88f50062))))) (q (q (q (q (w 0x1ab435987610052 0x1ac43b6899b0d76 0x1c9c2c0800b0af2 0x244002800f0036) (w 0x7600e800a8053 0x9c00e84d102a9 0x1acc3b0800f0052 0x3e005801b0af2)) (q (w 0x6e397808b0e3d 0x332007c00f0059 0x137c009401d8916 0x14393800f0016) (w 0x3e21780058dbe 0x4e397842b0009 0x9e00280d10e71 0x52c37c80d50225))) (q (q (w 0xa600580050e26 0x4c01480270e25 0x3fc02881ba8053 0x45c20a80f902fe) (w 0x12b40b085630012 0xf9c4e481a88057 0x15bc4ae85ed03f2 0x5c418a86f90e72)) (q (w 0x194400280e1023e 0x4c2bc86bd0bfe 0x8f2016c00b0052 0x1af42ff82250086) (w 0x15d2018c00b0af2 0x65c0c283bf0736 0x1ce401581150752 0x1bb4059846f025a)))) (q (q (q (w 0x33c01882bf059a 0x5842b18029000a 0x12b4016873702b6 0xac02f87308057) (w 0x19a4328803b0df2 0x130439385790d7a 0x8fa015c00b0052 0x14070823d0112)) (q (w 0x2040ee8362805b 0x1f3c017802d0582 0x19442ff80fb00d6 0x15e447b86bd0cd2) (w 0xc5c00582250982 0x3e007802b0052 0x2842ee844f0281 0x1aec35680050e72))) (q (q (w 0x20c2af800b0af2 0x4c002800f0e3e 0x237c26e87308053 0x5144e984e50292) (w 0x1acc3b0845905b6 0xa439b80130af2 0x282014c00b0e4e 0xae0028083027a)) (q (w 0xac376842f0051 0xa600780050e3e 0xa439280d10e1d 0x1a6a015c005001e) (w 0x2c013871d02c6 0x1421780290056 0xa6007871e804f 0x249c28581ed103d)))))) (q (q (q (q (q (w 0x153c00f844f0436 0x3e404c85450a7a 0x1943df84150df2 0x6bc013806100b6) (w 0x6b200fc0050166 0x14041801f0256 0x1e0c3768029035e 0x19443b0876d0ebe)) (q (w 0x4c35e86b30d62 0x15e40028029004e 0x2c00980d90016 0x1cda00fc0270b02) (w 0x7c376800503ea 0x79433a402b8052 0x1fb4388845708fa 0x1ab4194865912de))) (q (q (w 0x1aec37c86510eda 0x15e404286bd0d62 0x4c00287270e6e 0x7c014802b0016) (w 0x1421784c1004e 0x44c076815e8027 0x1c7c3898183000a 0x1cca007c00f0026)) (q (w 0x10bc005800f0d86 0xb14002400f800a 0x16007800b09c6 0x10bc39384e30159) (w 0x32a005c2f3000a 0x15bc119816106ba 0x22007c0050082 0x178409340138286)))) (q (q (q (w 0x4dc16b8a28803f 0x138c00280150e6e 0x7a013c0030e4e 0xc21b401f800a) (w 0x144c367400b8016 0x163415e8a0f07fe 0x177c4fa82d30a92 0x2c39f846509da)) (q (w 0x8400280270e9e 0x1400b8a068017 0x1405686de8043 0x4a013c42f01e6) (w 0x69c07780350556 0x4dc11981af05ba 0x9c36f4013800a 0x53c05881ea804f))) (q (q (w 0xae0e581228053 0x72c091807f124d 0xb646f871f09ca 0xd7c435820306c5) (w 0x1d8435e8669062e 0x15e4358876d0d66 0x1ccc016802f8b02 0x1d8409b84d70e5e)) (q (w 0x5400585790d66 0x3c39c402d800a 0x5401684d70e66 0xae002802a801f) (w 0x8dc37c801d0e71 0x76c354401d8dda 0x7e427281bb1352 0x2f412a873311be))))) (q (q (q (q (w 0x1409b800b0466 0xd7c1ef84d70dda 0x160418b877d14e6 0x1d8435e8669003a) (w 0x15e4358876d0d66 0x1b5a00ec00b002a 0x214422787390272 0x28c51c402d8f3e)) (q (w 0x18cc31e82051246 0xc3437c802d00f2 0xc141b081df062e 0x19a400e86ab05aa) (w 0x1acc3b086bd0c2a 0x6c00580150af2 0x1cd4013800f0932 0x560028028801f))) (q (q (w 0x3e00780030275 0x1cd200dc0030d99 0x76389800f801e 0x69c0a681cd104d) (w 0x24002818103ce 0x79c08580150496 0xa61178233026e 0x1c00d802d800a)) (q (w 0x1c6200dc005003a 0x1400d800f0052 0x1d2c001872b09b6 0x6c0078719000e) (w 0x14940be4007800a 0x7ac01084b70462 0x20f404d8265051e 0x8b452c88a30092)))) (q (q (q (w 0x198433385b10d5a 0x160418b888506c2 0x2400588e10e72 0x1c00b801505ba) (w 0xafc0028233026e 0x1c4c09b801705d6 0x1c214872f0762 0xec426d8005004e)) (q (w 0x2e00380010e66 0x1c00b80130e3d 0x4fc399400f800a 0x4001800f0027) (w 0x4a005c00b000e 0x1c01680030002 0x9438f40038016 0x74a003c0050dbe))) (q (q (w 0x140f5400b800a 0x4e00280bc801f 0x53a00dc005017d 0x1410c401d800a) (w 0x9600282168043 0x8c2013c005045d 0x143db4029800a 0xc6002827e805b)) (q (w 0xa2a01ac0050509 0x1412c4037800a 0xee00282908073 0xa4a01fc00505c1) (w 0x1406d4041800a 0x11e00282a08087 0xba2024c0050559 0x1411d404d800a))))))))) (q (q (q (q (q (q (w 0x14600280b8809f 0xf2029c0050555 0x1405b403d800a 0x16e002809480af) (w 0x95202fc0050571 0x1400b4063800a 0x19600281ca802f 0x79a033c00502b9)) (q (w 0x140ab4069800a 0x1b600280b480d7 0x882037c00502d9 0x140d94071800a) (w 0x1600281ee80e7 0x1cd2014c0290375 0x52c37c4077830e 0x1e6397871f07a2))) (q (q (w 0x1c4c39a83eb0df1 0x242a03fc07900fb 0x1fc39f87210372 0x10bc22f407980f2) (w 0xf4403fc6df0006 0x81402580e88103 0x31c379863d013a 0xb0c00686330be2)) (q (w 0x1fac1b087b50382 0x19a432886150eda 0x3618b86bd0d62 0x20c418d82e71345) (w 0x181c43080190156 0x19a42c08a5910c6 0x1db435987610d7a 0x15e435d86ad0d62)))) (q (q (q (w 0x17d4008863a8097 0x19cc081863d0c06 0x4600185bf0822 0x12a40bc85e90d25) (w 0x25244308011054a 0xfc2c482a30976 0x98c38880c70382 0x1ab40fb8361045a)) (q (w 0x194430a86050eda 0x1ac435d800d0cd2 0xbc2bc88310d7a 0x1c4c39a8731062e) (w 0x1e4040811b0b7e 0x36397871f0006 0x9402680430011 0x6c033800e8023))) (q (q (w 0xdc008400f804a 0xd0c137817b0302 0x46034802700e2 0x1b5c02e812f00e9) (w 0x1bb400c807b0082 0x12c08f88610e4e 0x1ab400887370b02 0x1ac435d89e50eda)) (q (w 0x3c0a585790df2 0x1cd439885bf00d2 0xc00680270b66 0x24a2006c71f0e5e) (w 0x1ba008c05b0262 0x6601681af0bc2 0x7c00c806b0665 0x1ac0d780108033))))) (q (q (q (q (w 0x6aa008c0650056 0x1394273852b12c6 0xfc42ce816f035e 0x25ec22c886108a6) (w 0x1cdc00885810dda 0x1cbc12d807d0b7e 0x1ac43b686b30ec2 0x1cc42bc86bb0d5a)) (q (w 0xc006835b000e 0x96c03e85bf0032 0x341ad80070e5e 0x137401e40078006) (w 0x1c38980030e62 0x8a003c735001a 0x102003c0070006 0x3608e80730052))) (q (q (w 0x1a008c0030e61 0x66001845f084e 0x20c402281fb0445 0xc2c13a80c11256) (w 0x1a42b9818304e2 0x10cc393401b804e 0x1c39a807709a6 0x42003c0190022)) (q (w 0x1234024401189a2 0xec3528891077e 0x1cd200cc5b70ba2 0xe402a40118022) (w 0x13a00fc0530012 0x1b7c02b80d703fe 0x1a40138025001e 0xd2c02c4023800e)))) (q (q (q (w 0xa62b88069004e 0x7e2b88025003d 0x1eac03581a50061 0x60413a82710066) (w 0x940078041003e 0xa42b88069004e 0x7e0038738801f 0x2584509821b008d)) (q (w 0x5fc01a80048053 0x7420a80290336 0x2312002c1110026 0x18c028821f03b2) (w 0x240338387105a 0x94088800500ba 0xa2002c0030026 0x17420a8015033a))) (q (q (w 0x14012800d0222 0x1be437682d100be 0x15e435e8669046e 0x47c00c8736800b) (w 0x19a411b86f9000a 0x4439985790d7a 0x7c389807f041a 0x1639a800308be)) (q (w 0x1c257800f0e99 0x44011801b0006 0x1b2006c00506b6 0x1a406b8061034a) (w 0x2401981a4801f 0x9c01280150016 0x1ac00780dd00d2 0x26ac4ad87ab069a)))))) (q (q (w 0x343a8874b0306 0x44002802700d2 0x1d243a64005800e 0xc00380050002) (w 0x1c002842d0e5a 0x14010801711c2 0xc2df80070122 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h43 h44 h52 h58 h59 h64 h81 h106 h107 h108 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3997 u43 43) u107 107)
  have u33 := (R (R Z4083 u43 43) u107 107)
  have u97 := (R (R Z4084 u43 43) u107 107)
  have u53 := (R (R Z4127 u43 43) u107 107)
  have u117 := (R (R Z4128 u43 43) u107 107)
  have good : Claims4 f s2725174 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1196,(R u120 Z2047 120),Z3341⟩,⟨Z400,Z1425,Z2398,Z3697⟩,⟨Z657,Z1546,Z2823,(R (R Z4024 u43 43) u107 107)⟩,⟨Z970,(R (R Z1737 u33 33) u42 42),(R u57 Z3106 57),Z970⟩⟩,⟨⟨(R u65 Z69 65),Z1229,(R u108 (R u106 Z2156 106) 108),Z3488⟩,⟨Z465,(R u21 Z1449 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3816⟩,⟨Z755,Z1566,(R u120 Z2894 120),Z4070⟩,⟨Z1026,(R (R Z1817 u97 97) u107 107),(R (R Z3181 u58 58) u64 64),Z1026⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3563⟩,⟨Z512,Z1501,Z2594,Z3868⟩,⟨Z820,Z1589,(R u121 Z2936 121),Z4139⟩,⟨(R u21 Z1078 21),(R u37 Z1907 37),Z3246,(R u21 Z1078 21)⟩⟩,⟨⟨Z181,(R (R Z1365 u28 28) u59 59),(R u106 Z2361 106),Z3614⟩,⟨Z565,Z1525,(R u52 Z2663 52),Z3932⟩,⟨Z925,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u121 Z2979 121),Z925⟩,⟨(R u21 Z1133 21),(R u101 Z1985 101),(R u120 Z3305 120),(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1214,(R u120 Z2054 120),Z3427⟩,⟨(R u1 Z408 1),Z1429,Z2416,Z3747⟩,⟨(R Z697 u16 16),Z1552,(R u120 Z2837 120),Z4032⟩,⟨Z982,Z1754,(R u57 Z3118 57),Z982⟩⟩,⟨⟨(R u1 Z90 1),(R u57 Z1245 57),(R u108 (R u106 Z2261 106) 108),Z3500⟩,⟨Z476,Z1470,(R u57 Z2490 57),Z3825⟩,⟨Z775,Z1572,(R u120 (R Z2907 u116 116) 120),Z4107⟩,⟨(R Z1038 u116 116),(R u108 Z1849 108),Z3206,(R Z1038 u116 116)⟩⟩,⟨⟨Z150,Z1325,(R u101 Z2317 101),Z3570⟩,⟨Z524,Z1507,(R Z2642 u116 116),Z3876⟩,⟨Z883,Z1596,(R u121 Z2940 121),Z4147⟩,⟨(R u21 Z1085 21),(R u101 Z1933 101),Z3261,(R u21 Z1085 21)⟩⟩,⟨⟨Z284,Z1373,Z2370,Z3619⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1532,Z2771,Z3946⟩,⟨(R Z930 u81 81),Z1636,(R u121 Z3026 121),(R Z930 u81 81)⟩,⟨(R u21 Z1144 21),(R u101 Z1996 101),Z3317,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1219,(R (R (R Z2086 u33 33) u42 42) u43 43),Z3434⟩,⟨(R u65 Z434 65),Z1434,(R Z2429 u107 107),Z3758⟩,⟨Z718,Z1557,(R u120 Z2841 120),Z4053⟩,⟨Z989,Z1771,(R u121 Z3143 121),Z989⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1268 121),(R u108 (R u106 Z2265 106) 108),Z3519⟩,⟨(R u106 Z495 106),(R u85 Z1482 85),Z2541,Z3858⟩,⟨Z806,Z1580,(R u57 Z2925 57),(R (R Z4125 u43 43) u107 107)⟩,⟨(R u21 Z1046 21),(R u108 Z1862 108),Z3210,(R u21 Z1046 21)⟩⟩,⟨⟨Z158,Z1336,Z2332,Z3579⟩,⟨Z541,Z1514,(R u52 Z2649 52),Z3883⟩,⟨Z901,Z1600,(R u121 Z2944 121),Z4166⟩,⟨(R u85 Z1107 85),(R u101 Z1938 101),(R u120 Z3292 120),(R u85 Z1107 85)⟩⟩,⟨⟨(R Z326 u5 5),Z1389,Z2375,Z3654⟩,⟨Z612,Z1538,(R u120 Z2792 120),Z3954⟩,⟨Z941,Z1650,(R u121 Z3038 121),Z941⟩,⟨(R u85 Z1166 85),Z2011,Z3323,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1224 120),(R u108 (R u106 Z2144 106) 108),Z3446⟩,⟨Z455,Z1441,Z2435,Z3764⟩,⟨Z722,Z1561,(R Z2858 u117 117),Z4062⟩,⟨Z1016,Z1801,Z3158,Z1016⟩⟩,⟨⟨(R u65 Z125 65),(R u121 Z1280 121),Z2276,Z3525⟩,⟨Z502,(R u85 Z1490 85),(R Z2590 u116 116),Z3862⟩,⟨Z812,Z1585,(R u121 Z2932 121),(R (R Z4132 u43 43) u107 107)⟩,⟨(R u85 Z1066 85),(R u101 Z1889 101),(R (R Z3233 u59 59) u64 64),(R u85 Z1066 85)⟩⟩,⟨⟨Z174,Z1340,Z2345,Z3602⟩,⟨Z550,Z1518,(R u52 Z2656 52),Z3910⟩,⟨Z921,Z1604,(R u121 (R u106 Z2975 106) 121),Z921⟩,⟨(R u85 Z1112 85),Z1958,(R u120 Z3299 120),(R u85 Z1112 85)⟩⟩,⟨⟨(R Z348 u69 69),Z1393,Z2386,Z3666⟩,⟨Z645,Z1542,Z2796,(R (R Z3971 u43 43) u107 107)⟩,⟨(R Z959 u17 17),Z1655,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z959 u17 17)⟩,⟨Z1180,Z2029,Z3331,Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1199,(R u120 Z2049 120),Z3390⟩,⟨Z402,Z1426,Z2402,Z3703⟩,⟨(R Z668 u69 69),Z1547,Z2824,Z4025⟩,⟨Z971,Z1750,(R u57 Z3111 57),Z971⟩⟩,⟨⟨(R u65 Z71 65),Z1235,(R u108 (R u106 Z2158 106) 108),Z3489⟩,⟨Z470,(R u21 Z1452 21),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3820⟩,⟨Z757,Z1569,(R u120 Z2899 120),Z4071⟩,⟨Z1027,Z1818,(R (R Z3184 u58 58) u64 64),Z1027⟩⟩,⟨⟨Z139,(R (R Z1314 u28 28) u58 58),(R u101 Z2310 101),Z3564⟩,⟨Z515,Z1503,Z2636,Z3873⟩,⟨Z822,Z1591,(R u121 Z2937 121),Z4140⟩,⟨(R u21 Z1080 21),(R u37 Z1908 37),Z3258,(R u21 Z1080 21)⟩⟩,⟨⟨Z183,(R (R Z1366 u28 28) u59 59),(R u106 Z2362 106),Z3615⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1527,(R u52 Z2667 52),Z3933⟩,⟨Z927,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u121 (R u106 Z2980 106) 121),Z927⟩,⟨(R u21 Z1141 21),(R u101 Z1986 101),(R u120 Z3308 120),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u120 Z1215 120),(R u120 Z2056 120),Z3430⟩,⟨(R u1 Z415 1),Z1431,Z2418,Z3749⟩,⟨Z706,Z1553,(R u120 Z2838 120),Z4033⟩,⟨(R Z983 u81 81),(R u106 Z1755 106),(R u121 Z3132 121),(R Z983 u81 81)⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1248 57),(R u108 (R u106 Z2262 106) 108),Z3501⟩,⟨(R Z481 u42 42),(R u85 Z1475 85),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3830⟩,⟨Z776,Z1573,(R u120 (R Z2908 u116 116) 120),Z4111⟩,⟨(R Z1039 u116 116),Z1851,Z3207,(R Z1039 u116 116)⟩⟩,⟨⟨Z152,Z1328,(R u101 Z2322 101),Z3572⟩,⟨Z529,Z1511,(R Z2643 u116 116),Z3879⟩,⟨Z894,Z1597,(R u121 Z2941 121),Z4151⟩,⟨(R u85 Z1103 85),(R u101 Z1934 101),Z3262,(R u85 Z1103 85)⟩⟩,⟨⟨Z288,Z1375,(R u106 Z2372 106),Z3620⟩,⟨(R u108 Z598 108),Z1533,(R (R Z2776 u53 53) u56 56),Z3949⟩,⟨(R Z932 u81 81),Z1643,(R u121 Z3027 121),(R Z932 u81 81)⟩,⟨Z1154,(R u101 Z1997 101),Z3318,Z1154⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1221 120),(R u121 (R u106 Z2096 106) 121),Z3437⟩,⟨(R u65 Z443 65),Z1435,(R Z2430 u107 107),Z3759⟩,⟨Z719,Z1558,(R u120 Z2842 120),(R (R Z4055 u43 43) u107 107)⟩,⟨Z990,Z1775,(R u121 Z3144 121),Z990⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),(R u108 Z2266 108),Z3521⟩,⟨(R u106 Z498 106),(R u85 Z1484 85),Z2574,Z3859⟩,⟨Z807,Z1582,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4126 u43 43) u107 107)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1867 u116 116),Z3211,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z159,Z1337,Z2333,Z3593⟩,⟨Z543,Z1515,(R u52 Z2650 52),Z3886⟩,⟨Z903,Z1601,(R u121 Z2945 121),Z903⟩,⟨(R u85 Z1108 85),(R u101 Z1939 101),Z3294,(R u85 Z1108 85)⟩⟩,⟨⟨Z331,Z1390,Z2379,Z3661⟩,⟨Z621,Z1539,(R u120 Z2793 120),Z3959⟩,⟨Z944,Z1651,(R u121 Z3040 121),Z944⟩,⟨(R u85 Z1168 85),Z2016,Z3325,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1225,(R u108 (R u106 Z2145 106) 108),Z3454⟩,⟨Z459,Z1443,Z2437,Z3774⟩,⟨Z724,Z1562,(R u120 Z2887 120),Z4063⟩,⟨Z1017,Z1810,Z3178,Z1017⟩⟩,⟨⟨(R u65 Z127 65),Z1288,(R u37 Z2278 37),Z3540⟩,⟨(R u106 Z503 106),(R u85 Z1493 85),(R Z2591 u116 116),Z3863⟩,⟨Z813,Z1586,(R u121 Z2933 121),Z4133⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1891 101),(R (R Z3234 u59 59) u64 64),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z175,Z1341,(R Z2351 u42 42),Z3610⟩,⟨Z555,Z1519,(R u52 Z2657 52),Z3916⟩,⟨Z922,Z1606,(R u121 Z2976 121),Z922⟩,⟨Z1129,(R u37 Z1960 37),(R u120 Z3301 120),Z1129⟩⟩,⟨⟨Z372,Z1421,Z2390,Z3668⟩,⟨Z647,Z1543,Z2797,Z3972⟩,⟨Z967,Z1656,(R u108 Z3097 108),Z967⟩,⟨Z1182,(R Z2034 u56 56),Z3333,Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1205 u56 56),(R u120 Z2051 120),Z3399⟩,⟨Z404,Z1427,(R Z2404 u43 43),Z3706⟩,⟨Z678,Z1549,Z2826,Z4026⟩,⟨Z972,(R u106 Z1752 106),(R u57 Z3112 57),Z972⟩⟩,⟨⟨Z87,(R u57 Z1239 57),(R u106 Z2168 106),Z3491⟩,⟨Z471,(R u21 Z1456 21),Z2485,Z3821⟩,⟨Z771,Z1570,(R u120 Z2900 120),Z4078⟩,⟨Z1036,(R Z1840 u44 44),Z3200,Z1036⟩⟩,⟨⟨Z141,Z1315,(R u101 Z2311 101),Z3566⟩,⟨Z518,Z1504,Z2639,Z3874⟩,⟨Z823,Z1592,(R u121 Z2938 121),Z4141⟩,⟨(R u21 Z1081 21),(R u37 Z1913 37),Z3259,(R u21 Z1081 21)⟩⟩,⟨⟨Z184,Z1369,(R u106 Z2367 106),Z3616⟩,⟨(R (R Z589 u28 28) u44 44),Z1529,Z2753,Z3940⟩,⟨Z928,(R (R (R Z1632 u16 16) u28 28) u64 64),(R u121 Z2981 121),Z928⟩,⟨(R u21 Z1142 21),(R u101 Z1987 101),(R u120 Z3310 120),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u120 Z1217 120),(R u120 Z2057 120),Z3432⟩,⟨(R u1 Z417 1),Z1432,Z2424,Z3755⟩,⟨Z710,Z1554,(R u120 Z2839 120),(R (R Z4040 u43 43) u107 107)⟩,⟨(R Z985 u81 81),(R u106 Z1758 106),(R u121 Z3137 121),(R Z985 u81 81)⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1251 57),(R u108 (R u106 Z2263 106) 108),Z3505⟩,⟨Z488,(R u85 Z1478 85),(R u121 Z2516 121),Z3833⟩,⟨Z804,Z1574,(R u120 (R Z2910 u116 116) 120),Z4113⟩,⟨(R Z1040 u116 116),(R u108 Z1853 108),Z3208,(R Z1040 u116 116)⟩⟩,⟨⟨Z155,Z1331,Z2325,Z3574⟩,⟨(R Z538 u43 43),Z1512,(R Z2644 u116 116),Z3880⟩,⟨Z897,Z1598,(R u121 Z2942 121),Z4153⟩,⟨(R u85 Z1104 85),(R u101 Z1936 101),Z3263,(R u85 Z1104 85)⟩⟩,⟨⟨Z291,Z1384,(R u106 Z2373 106),Z3632⟩,⟨(R u108 Z600 108),Z1536,(R u120 Z2790 120),(R (R Z3951 u43 43) u107 107)⟩,⟨(R Z934 u81 81),Z1646,(R u121 Z3029 121),(R Z934 u81 81)⟩,⟨(R u85 Z1156 85),(R u101 Z1998 101),Z3321,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1222,(R u121 (R u106 Z2100 106) 121),Z3439⟩,⟨(R u65 Z446 65),Z1437,(R Z2431 u107 107),Z3762⟩,⟨Z720,Z1559,Z2849,Z4056⟩,⟨Z1001,Z1797,(R u121 Z3150 121),Z1001⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1274 121),(R u108 Z2269 108),Z3522⟩,⟨Z499,(R u85 Z1487 85),(R Z2588 u116 116),Z3860⟩,⟨Z809,Z1583,(R u121 Z2930 121),(R (R Z4130 u43 43) u107 107)⟩,⟨(R u85 Z1060 85),(R u37 Z1879 37),Z3227,(R u85 Z1060 85)⟩⟩,⟨⟨Z161,Z1338,Z2343,Z3596⟩,⟨Z544,Z1516,(R u52 Z2651 52),Z3900⟩,⟨(R Z906 u17 17),Z1602,(R u121 Z2973 121),(R Z906 u17 17)⟩,⟨(R u85 Z1109 85),(R u101 Z1941 101),(R u120 Z3295 120),(R u85 Z1109 85)⟩⟩,⟨⟨Z334,Z1391,Z2382,Z3663⟩,⟨(R Z640 u5 5),Z1540,(R u120 Z2794 120),Z3963⟩,⟨Z954,Z1653,(R Z3050 u107 107),Z954⟩,⟨(R u85 Z1170 85),Z2022,Z3327,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1226 120),(R u108 (R u106 Z2147 106) 108),Z3456⟩,⟨Z460,Z1444,(R (R Z2456 u44 44) u64 64),Z3810⟩,⟨(R Z747 u16 16),Z1563,(R u120 Z2888 120),Z4064⟩,⟨Z1018,(R (R Z1813 u97 97) u107 107),(R (R Z3179 u58 58) u64 64),Z1018⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1310 u28 28) u58 58),(R u37 Z2287 37),Z3545⟩,⟨(R u106 Z504 106),Z1496,Z2592,Z3864⟩,⟨Z815,Z1587,(R u121 Z2934 121),Z4134⟩,⟨Z1076,(R u101 Z1895 101),(R (R Z3236 u59 59) u64 64),Z1076⟩⟩,⟨⟨Z177,(R (R Z1363 u28 28) u59 59),(R Z2354 u42 42),Z3611⟩,⟨(R Z560 u107 107),Z1520,(R u52 Z2661 52),Z3922⟩,⟨Z923,(R (R Z1627 u16 16) u28 28),(R u121 Z2977 121),Z923⟩,⟨(R u21 Z1130 21),(R u37 Z1961 37),Z3303,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z375 u16 16),Z1422,Z2391,Z3670⟩,⟨Z648,Z1544,(R Z2804 u117 117),Z3973⟩,⟨Z968,Z1657,(R Z3100 u116 116),Z968⟩,⟨Z1187,(R u120 Z2043 120),Z3337,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1213,(R u120 Z2053 120),Z3412⟩,⟨Z405,Z1428,Z2411,Z3742⟩,⟨(R Z694 u16 16),Z1550,(R (R Z2829 u53 53) u56 56),Z4027⟩,⟨Z980,(R u106 Z1753 106),(R u57 Z3117 57),Z980⟩⟩,⟨⟨Z88,(R u57 Z1242 57),(R u108 (R u106 Z2260 106) 108),Z3495⟩,⟨Z473,(R u21 Z1467 21),Z2488,Z3823⟩,⟨Z774,Z1571,(R u120 (R Z2906 u116 116) 120),(R (R Z4104 u43 43) u107 107)⟩,⟨(R Z1037 u116 116),(R u108 Z1846 108),Z3205,(R Z1037 u116 116)⟩⟩,⟨⟨Z149,Z1319,(R u101 Z2313 101),Z3569⟩,⟨Z520,Z1506,(R Z2641 u116 116),Z3875⟩,⟨Z825,Z1595,(R u121 Z2939 121),Z4146⟩,⟨(R u21 Z1083 21),(R u101 Z1932 101),Z3260,(R u21 Z1083 21)⟩⟩,⟨⟨Z186,Z1372,(R u106 Z2368 106),Z3618⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1530,Z2770,Z3943⟩,⟨Z929,Z1634,(R u121 (R u106 Z2982 106) 121),Z929⟩,⟨(R u21 Z1143 21),(R u101 Z1995 101),Z3313,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1218 120),Z2059,Z3433⟩,⟨(R u1 Z421 1),Z1433,Z2428,Z3756⟩,⟨Z712,Z1556,(R u120 Z2840 120),Z4050⟩,⟨(R Z988 u81 81),(R Z1761 u97 97),(R u121 Z3138 121),(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1265 121),(R u108 (R u106 Z2264 106) 108),Z3517⟩,⟨(R u106 Z492 106),(R u85 Z1481 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3854⟩,⟨Z805,Z1579,(R u120 (R Z2911 u116 116) 120),(R (R Z4124 u43 43) u107 107)⟩,⟨(R Z1041 u116 116),(R u108 Z1855 108),Z3209,(R Z1041 u116 116)⟩⟩,⟨⟨Z156,Z1335,Z2329,Z3575⟩,⟨Z539,Z1513,(R Z2645 u116 116),Z3881⟩,⟨Z898,Z1599,(R u121 Z2943 121),Z4165⟩,⟨(R u85 Z1106 85),(R u101 Z1937 101),Z3291,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z296 u69 69),Z1388,(R u106 Z2374 106),Z3641⟩,⟨(R u108 Z609 108),Z1537,(R u120 Z2791 120),Z3953⟩,⟨Z936,Z1647,(R u121 Z3036 121),Z936⟩,⟨(R u85 Z1157 85),Z2009,Z3322,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u120 Z1223 120),(R u121 Z2109 121),Z3445⟩,⟨(R u65 Z447 65),Z1438,(R Z2433 u107 107),Z3763⟩,⟨Z721,Z1560,Z2850,Z4057⟩,⟨(R u52 Z1002 52),Z1798,(R Z3155 u117 117),(R u52 Z1002 52)⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1277 121),(R u108 (R Z2274 u107 107) 108),Z3524⟩,⟨(R u106 Z501 106),(R u85 Z1488 85),(R Z2589 u116 116),Z3861⟩,⟨Z811,Z1584,(R u121 Z2931 121),(R (R Z4131 u43 43) u107 107)⟩,⟨(R u85 Z1062 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3232 u59 59) u64 64),(R u85 Z1062 85)⟩⟩,⟨⟨Z173,Z1339,Z2344,Z3598⟩,⟨Z546,Z1517,(R u52 Z2655 52),(R (R Z3908 u43 43) u107 107)⟩,⟨Z920,Z1603,(R u121 Z2974 121),Z920⟩,⟨(R u85 Z1111 85),Z1957,(R u120 Z3298 120),(R u85 Z1111 85)⟩⟩,⟨⟨Z335,Z1392,Z2385,Z3665⟩,⟨(R Z644 u5 5),Z1541,(R u120 Z2795 120),Z3969⟩,⟨Z956,Z1654,Z3052,Z956⟩,⟨(R u85 Z1171 85),Z2026,Z3328,(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z1227 120),(R u108 (R u106 Z2154 106) 108),Z3460⟩,⟨Z462,Z1446,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3813⟩,⟨(R Z748 u16 16),Z1565,(R u120 Z2889 120),(R (R Z4069 u43 43) u107 107)⟩,⟨Z1020,(R (R Z1815 u97 97) u107 107),(R (R Z3180 u58 58) u64 64),Z1020⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1311 u28 28) u58 58),(R u37 Z2296 37),Z3546⟩,⟨(R u106 Z505 106),Z1500,(R Z2593 u116 116),Z3866⟩,⟨Z819,Z1588,(R u121 Z2935 121),Z4138⟩,⟨(R u21 Z1077 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3241,(R u21 Z1077 21)⟩⟩,⟨⟨Z179,(R (R Z1364 u28 28) u59 59),Z2358,Z3613⟩,⟨(R Z562 u107 107),Z1521,(R u52 Z2662 52),(R (R Z3930 u43 43) u107 107)⟩,⟨Z924,(R (R Z1628 u28 28) u64 64),(R u121 (R u106 Z2978 106) 121),Z924⟩,⟨(R u21 Z1131 21),(R u37 Z1972 37),(R u120 Z3304 120),(R u21 Z1131 21)⟩⟩,⟨⟨Z393,Z1424,Z2392,Z3694⟩,⟨Z650,Z1545,Z2806,Z3974⟩,⟨Z969,Z1658,Z3105,Z969⟩,⟨Z1193,(R u120 Z2045 120),Z3339,Z1193⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
