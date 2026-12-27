import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138553498501216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12148056213) (lf 123709890978005) (lf 9482761497348356702400)) (node (lf 7674638247921714299016) (lf 140200551833775) (lf 13134568226422340206660) (lf 3227973)) (node (lf 51131384602653) (lf 1794243) (lf 140203773452495) (lf 3391869)) (node (lf 1433763) (lf 1531274456545656852) (lf 8523849851) (lf 15302197348))) (node (node (node (lf 4630683653) (lf 17047683198) (lf 4630683653) (lf 4630683653)) (lf 12953493657) (lf 69825498701903) (lf 3227913)) (node (lf 46732801122323) (lf 1859779) (lf 127008828350631) (lf 3473749)) (node (lf 53328528744465) (lf 15906480269) (lf 1153054011731837136) (lf 117657408552976)) (node (lf 15906349229) (lf 9076798002144061571270) (lf 1711436586065690716) (lf 138550545711156))) (node (node (lf 9597689991) (lf 16845856923) (lf 140202699579599) (lf 3490077)) (node (lf 30238247673875) (lf 56630687883271) (lf 1941613) (lf 3473761)) (node (lf 55528894341157) (lf 62128917192781) (lf 2007219) (lf 1376284)) (node (lf 11745419407) (lf 14564368537) (lf 1720444884026638398) (lf 14362869846))) (node (node (lf 11342520453) (lf 1135012671898730668) (lf 123710025212065) (lf 3473717)) (node (lf 7896026202252887867526) (lf 14027382921) (lf 9298226494919463764140) (lf 3162479)) (node (lf 127004935774343) (lf 5704933395) (lf 16443547829) (lf 1573027)) (node (lf 3691421747) (lf 14698569883) (lf 141304358969569) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 16644882534) (lf 1597573) (lf 1597573)) (lf 1396149973036711958) (lf 139103322218709) (lf 3227907)) (node (lf 1812127763) (lf 17248559295) (lf 1062975421309026468) (lf 3227975)) (node (lf 10805797015) (lf 5436448781) (lf 8855513644349823500462) (lf 3506557)) (node (lf 1053944579064430754) (lf 9003002018649834406036) (lf 8523833403) (lf 16107503728))) (node (node (lf 11074084997) (lf 16711688361) (lf 123710025195735) (lf 3277079)) (node (lf 46730922074117) (lf 11953868503918561476612) (lf 1071983720075411622) (lf 3408215)) (node (lf 15101075617) (lf 6375989319) (lf 1153054011597390000) (lf 11275534360)) (node (lf 3288719399) (lf 9076798002144061472918) (lf 1711436585126035516) (lf 116560447045686))) (node (node (lf 13355835527) (lf 68723570860085) (lf 9371954918371161194702) (lf 3211559)) (node (lf 47832447000599) (lf 15503843527) (lf 68727060930605) (lf 3195235)) (node (lf 125905692598437) (lf 132506252353743) (lf 2056419) (lf 14227767324)) (node (lf 16040452239) (lf 1794139) (lf 141304358953199) (lf 1572971))) (node (node (lf 1155085) (lf 69823216672815) (lf 9445746397716005126304) (lf 3408183)) (node (lf 1261021641035644936) (lf 114362498449544) (lf 62129856897071) (lf 3457393)) (node (lf 11342766245) (lf 14698586323) (lf 16712130775) (lf 15436374118)) (node (lf 12550856883) (lf 68725987057755) (lf 141304224751857) (lf 16644735060)))) (node (node (node (node (lf 1335443) (lf 2031851) (lf 1335443) (lf 1335443)) (lf 12819292311) (lf 1135030266232520916) (lf 3326211)) (node (lf 14161191059) (lf 9445602264933595480224) (lf 1892455) (lf 3195211)) (node (lf 999903581619568790) (lf 7315496973) (lf 62129856946257) (lf 3408255)) (node (lf 7315234853) (lf 1761367) (lf 17114816731) (lf 100067638165556))) (node (node (lf 11074183301) (lf 1116998272919437464) (lf 140202833862871) (lf 3473689)) (node (lf 46732801122309) (lf 15369674949) (lf 893035) (lf 3539287)) (node (lf 319523) (lf 16040730831) (lf 811091) (lf 116558433779736)) (node (lf 3154436111) (lf 136903762043093) (lf 9445872513900345000124) (lf 12214689846))) (node (node (lf 1122313) (lf 68723570745373) (lf 53332689952801) (lf 3244331)) (node (lf 14429659287) (lf 15503777927) (lf 132507057823917) (lf 3457381)) (node (lf 6641602578041397330052) (lf 132506252353741) (lf 9224480056518695862450) (lf 15435874332)) (node (lf 132503030849681) (lf 6376087579) (lf 9445881521099733975230) (lf 16913006716))) (node (node (lf 11745239183) (lf 140200686117051) (lf 6913040483) (lf 3178813)) (node (lf 7969714099905612644488) (lf 745549) (lf 69826438291503) (lf 3359091)) (node (lf 97318121808009) (lf 14698569875) (lf 17114783927) (lf 12080971828)) (node (lf 11363464594523139899412) (lf 68725987057749) (lf 141304224686273) (lf 125358687682646)))) (node (node (node (node (lf 872488965) (lf 16644964464) (lf 872488965) (lf 872488965)) (lf 12282306713) (lf 53332690034775) (lf 3514795)) (node (lf 12013756563) (lf 811075) (lf 61029808136231) (lf 3342667)) (node (lf 1318945) (lf 14832738501) (lf 132507192107217) (lf 3539327)) (node (lf 15906250925) (lf 1540282755446259734) (lf 2072701) (lf 123157382692916))) (node (node (lf 1543577607) (lf 8254873627) (lf 17114603743) (lf 3244315)) (node (lf 117110136283269) (lf 125908377182341) (lf 1941739) (lf 3318163)) (node (lf 1466531) (lf 16040714383) (lf 2023669) (lf 15771828248)) (node (lf 91277957943850287122137102) (lf 16711885015) (lf 69827243532351) (lf 139650191573046))) (node (node (lf 10268778631) (lf 139101174472885) (lf 1585320401457348640) (lf 3457327)) (node (lf 118209782145171) (lf 14027382981) (lf 139104127590573) (lf 3424615)) (node (lf 56628540137479) (lf 8855446076609906966672) (lf 16712114357) (lf 1376291)) (node (lf 106114751733905) (lf 16846135515) (lf 141304359002361) (lf 15436636262))) (node (node (lf 114908697059469) (lf 140200686117039) (lf 1876069) (lf 3309887)) (node (lf 12550627475) (lf 1679555) (lf 132507192058063) (lf 3449251)) (node (lf 483373) (lf 1531274456545771588) (lf 17249018103) (lf 1597608)) (node (lf 11363464594523139899412) (lf 68725987057693) (lf 141303956119745) (lf 138552827412566))))) (node (node (node (node (node (lf 1106053) (lf 139653010145376) (lf 1106053) (lf 1106053)) (lf 9002857884217955877012) (lf 139103322218715) (lf 3162371)) (node (lf 7674638256168252850316) (lf 17114325175) (lf 13134568226422340206628) (lf 3293509)) (node (lf 85837127537679366701088780) (lf 1053962173398220994) (lf 140203773452463) (lf 3416479)) (node (lf 1532079) (lf 121510330671253) (lf 8389615707) (lf 15436415078))) (node (node (node (lf 4630814725) (lf 139654889193596) (lf 4630814725) (lf 4630814725)) (lf 16711688373) (lf 69825364451415) (lf 3178765)) (node (lf 29139004497941) (lf 1613893) (lf 131407143297191) (lf 3490133)) (node (lf 12953329817) (lf 1695823) (lf 1153054011731837104) (lf 16644177936)) (node (lf 15906218125) (lf 8191327264458147414166) (lf 1711436586065690684) (lf 139650057355316))) (node (node (lf 10134560903) (lf 9224227824150620029082) (lf 14967038159) (lf 3522845)) (node (lf 47830433718291) (lf 12027664488512300269574) (lf 68727060930661) (lf 3490145)) (node (lf 55528894275589) (lf 62128917192721) (lf 2056439) (lf 12080021532)) (node (lf 16040452263) (lf 16711950553) (lf 14093884496544365527102) (lf 15033958496))) (node (node (lf 11342585993) (lf 1135012671898681516) (lf 9445746397716005191888) (lf 3506485)) (node (lf 1253401) (lf 14564253833) (lf 1957999) (lf 3285391)) (node (lf 127005875364007) (lf 6107619411) (lf 16443416757) (lf 1597603)) (node (lf 3557187603) (lf 9224371956933029675162) (lf 141304358969537) (lf 125358553464916)))) (node (node (node (node (lf 1204359) (lf 138553901154406) (lf 1204359) (lf 1204359)) (lf 1396146124410372118) (lf 139103322218701) (lf 3252619)) (node (lf 10134659219) (lf 12953559217) (lf 1099004218327990436) (lf 3293511)) (node (lf 12819112087) (lf 6241755205) (lf 9372026984762365821102) (lf 3539325)) (node (lf 7315267629) (lf 9002984002601856041108) (lf 17114833147) (lf 2031784))) (node (node (lf 13221568645) (lf 16711688345) (lf 140202833862875) (lf 3375385)) (node (lf 46732801155093) (lf 11953940561512599404548) (lf 1108012517094375590) (lf 3424599)) (node (lf 123708011454617) (lf 7449731143) (lf 1007715) (lf 98966247473176)) (node (lf 4228259887) (lf 9076798001593970114710) (lf 141304224768221) (lf 117659958689846))) (node (node (lf 11208417415) (lf 33538661785629) (lf 1843297) (lf 3309863)) (node (lf 47832446984211) (lf 13893165191) (lf 68726792429645) (lf 3375461)) (node (lf 125906229469349) (lf 15101206733) (lf 2056403) (lf 14362001436)) (node (lf 106114751783081) (lf 6376104027) (lf 141304358887647) (lf 1925312))) (node (node (lf 9887797121270329483268) (lf 1432179320012849198) (lf 9445746397715736690848) (lf 3424567)) (node (lf 1261025489527668744) (lf 118760544960648) (lf 69826572574799) (lf 3482023)) (node (lf 11879653543) (lf 14295916691) (lf 16712130743) (lf 1925283)) (node (lf 12550824083) (lf 53332555816989) (lf 141304224751841) (lf 138552693194836)))) (node (node (node (node (lf 1597587) (lf 16912449643) (lf 1597587) (lf 1597587)) (lf 16711606453) (lf 1135030266232520908) (lf 3350935)) (node (lf 10403111059) (lf 565315) (lf 57731273482279) (lf 3244363)) (node (lf 999903581619568782) (lf 14027432133) (lf 13577312605488510992464) (lf 3441023)) (node (lf 7315365933) (lf 1540282755446358086) (lf 17114816699) (lf 12886376500))) (node (node (lf 13221666949) (lf 4228358203) (lf 15101321431) (lf 3490073)) (node (lf 117108257235091) (lf 14295801989) (lf 909419) (lf 3359067)) (node (lf 811043) (lf 14966972615) (lf 811059) (lf 117657945423896)) (node (lf 7449468967) (lf 15101272279) (lf 9445872513899808129212) (lf 131953610063926))) (node (node (lf 13745036271621) (lf 11658617006051033448476) (lf 53332555735073) (lf 3260715)) (node (lf 118207768879239) (lf 127008023109831) (lf 139104396091597) (lf 3539301)) (node (lf 8412526040113556504708) (lf 16175079633) (lf 16980582645) (lf 2031644)) (node (lf 97318390276241) (lf 8255135771) (lf 9445881521099197104318) (lf 17047224446))) (node (node (lf 13892722831) (lf 12953575607) (lf 106993846205060452603936802) (lf 3277117)) (node (lf 1269787) (lf 745551) (lf 69826438094895) (lf 3391859)) (node (lf 11342749833) (lf 8043744303020015894674) (lf 16577781975) (lf 12215189558)) (node (lf 1387141674136125476) (lf 53332555767837) (lf 141304224555201) (lf 14362173526)))) (node (node (node (node (lf 2483101701) (lf 138554572243056) (lf 2483101701) (lf 2483101701)) (lf 16711606441) (lf 69825498701915) (lf 3547567)) (node (lf 14161240211) (lf 1614019) (lf 13208364209916567371846) (lf 3375445)) (node (lf 18143888220177) (lf 15906480325) (lf 141303419363537) (lf 11275468816)) (node (lf 12684992677) (lf 119311441748119) (lf 68727732019261) (lf 125356405981236))) (node (node (lf 2617319431) (lf 12819341499) (lf 140202699612375) (lf 3277083)) (node (lf 810731505810817156) (lf 8412670172895966150788) (lf 1958123) (lf 3375457)) (node (lf 1859747) (lf 1712209) (lf 2056437) (lf 16644243480)) (node (lf 11879702695) (lf 15101272277) (lf 1720444884832075870) (lf 1572931))) (node (node (lf 11342520455) (lf 139101174472877) (lf 12986944728738600452128) (lf 3375413)) (node (lf 14429642887) (lf 14564253893) (lf 9298240007368016167116) (lf 3457383)) (node (lf 10847144907794593103878) (lf 1728595) (lf 16980549861) (lf 1376419)) (node (lf 132504104607913) (lf 14832853147) (lf 141304359002353) (lf 2031683))) (node (node (lf 114909770817677) (lf 17114341567) (lf 59930162520101) (lf 3350935)) (node (lf 14698111123) (lf 1794253) (lf 132507192058031) (lf 3187075)) (node (lf 10994736881380318609442) (lf 1531274456545771540) (lf 16712130777) (lf 14228455508)) (node (lf 1387141674136010772) (lf 68725718556749) (lf 141303419248833) (lf 139652339056726))))) (node (node (node (node (node (lf 1204357) (lf 16644866148) (lf 1204357) (lf 1204357)) (lf 1499191) (lf 139103053766869) (lf 3187075)) (node (lf 7674638256168252850312) (lf 17114325167) (lf 1099008066820260036) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 5436448837) (lf 131407143362735) (lf 3441021)) (node (lf 1925295) (lf 9003002018649834406084) (lf 8389615675) (lf 1376363))) (node (node (lf 9463472261) (lf 16711590057) (lf 69825364418639) (lf 3244301)) (node (lf 46731190542357) (lf 55531042086981) (lf 1108016365720846534) (lf 3539285)) (node (lf 15100813465) (lf 5436465223) (lf 1085498367919390896) (lf 10200776728)) (node (lf 8707709976289488437388) (lf 9076798002144061571222) (lf 1711436586065559612) (lf 12886392886))) (node (node (lf 11208302727) (lf 1548349) (lf 17114587351) (lf 3178789)) (node (lf 30238247673863) (lf 12027736546106338197510) (lf 62129722662989) (lf 3514795)) (node (lf 10773348923200854310916) (lf 15101206735) (lf 2023651) (lf 12214255644)) (node (lf 12819226767) (lf 15101272217) (lf 141304358985967) (lf 15302393956))) (node (node (lf 11342651529) (lf 1564735) (lf 8302034753247350751392) (lf 3522869)) (node (lf 10330320810210796666888) (lf 118761216065732) (lf 69826572574823) (lf 3375473)) (node (lf 6715398561535624495238) (lf 5839151123) (lf 17114800375) (lf 14228414548)) (node (lf 3691405331) (lf 1810525) (lf 141304358904001) (lf 15772319828)))) (node (node (node (node (lf 1335431) (lf 139653412798566) (lf 1335431) (lf 1335431)) (lf 1396149973036613654) (lf 139103053717709) (lf 3260675)) (node (lf 10403094675) (lf 12953559201) (lf 9003074083391570215076) (lf 3342663)) (node (lf 855771900466610318) (lf 5167947789) (lf 9372022478413690945710) (lf 3359103)) (node (lf 4094009381) (lf 9003002017000365523092) (lf 16980599003) (lf 16912810108))) (node (node (lf 10000375941) (lf 16711491737) (lf 15101321435) (lf 3408153)) (node (lf 29139004465157) (lf 14295867589) (lf 1108016365720617126) (lf 3473751)) (node (lf 123708011454609) (lf 14027448519) (lf 1007699) (lf 12886147096)) (node (lf 7449485359) (lf 123709622509781) (lf 9445872513900345131228) (lf 123157516910646))) (node (node (lf 13355901063) (lf 68723570810925) (lf 53332690051153) (lf 3162411)) (node (lf 10256777044238822162438) (lf 15503909063) (lf 139104396091621) (lf 3391845)) (node (lf 125905424130181) (lf 16174948557) (lf 1859795) (lf 15033171996)) (node (lf 132503030849705) (lf 6241869907) (lf 9445881521099734106334) (lf 16107700336))) (node (node (lf 112161729912964) (lf 1432213954964701230) (lf 9445746396616225063072) (lf 3506487)) (node (lf 84122774184073) (lf 118761216065672) (lf 69826572574767) (lf 3506545)) (node (lf 11342766217) (lf 14698602707) (lf 17114783975) (lf 2031651)) (node (lf 6863008549520194945170) (lf 68725718605909) (lf 141304224751809) (lf 139652204838996)))) (node (node (node (node (lf 873787397950718084) (lf 17046683755) (lf 873787397950718084) (lf 873787397950718084)) (lf 12953510057) (lf 1135030266232471756) (lf 3416479)) (node (lf 12013723795) (lf 581699) (lf 57731273252903) (lf 3260747)) (node (lf 999903581619536014) (lf 14832771277) (lf 13577312605488510795824) (lf 3473791)) (node (lf 11879686309) (lf 1540282755446358038) (lf 16846119099) (lf 116560312827956))) (node (node (lf 13221798021) (lf 4228341787) (lf 140202833862863) (lf 3522841)) (node (lf 117110136283283) (lf 15369543813) (lf 876643) (lf 3277149)) (node (lf 1351843) (lf 16040714439) (lf 679987) (lf 123155503644696)) (node (lf 4228243471) (lf 136904298930391) (lf 9445872510601273245884) (lf 16644489270))) (node (node (lf 1188959098322862084) (lf 11658900734477227884572) (lf 1585320401457348688) (lf 3309867)) (node (lf 12282159251) (lf 127008023044231) (lf 132507057627309) (lf 3359079)) (node (lf 1368103) (lf 15101206673) (lf 16712114405) (lf 16912449564)) (node (lf 132503030833321) (lf 104576584825608357357961242) (lf 9445881518900173848766) (lf 14228676692))) (node (node (lf 927837190414786694) (lf 140200686117047) (lf 15504023779) (lf 3211583)) (node (lf 1270046982634954770) (lf 12175328519692063703106) (lf 110620845065368920025317422) (lf 3506547)) (node (lf 11879653513) (lf 1744981) (lf 16577781943) (lf 1573032)) (node (lf 1387141674136125460) (lf 68725987057741) (lf 141303956250849) (lf 15772336214)))) (node (node (node (node (lf 4630585349) (lf 139654083887216) (lf 4630585349) (lf 4630585349)) (lf 16711606425) (lf 53332690001999) (lf 3383707)) (node (lf 1220629) (lf 1630403) (lf 13208364209916567371814) (lf 3391829)) (node (lf 53328528777241) (lf 15906611405) (lf 141303419347153) (lf 12886081552)) (node (lf 11611185293) (lf 122610110881991) (lf 68727731888189) (lf 12080472116))) (node (node (lf 4764803079) (lf 12819325107) (lf 14967070935) (lf 3375389)) (node (lf 954862087049461892) (lf 1630279) (lf 1925347) (lf 3408225)) (node (lf 1351717) (lf 62128917192783) (lf 2007267) (lf 138548666662936)) (node (lf 16040468655) (lf 136904298930389) (lf 1720444884832075838) (lf 1597632))) (node (node (lf 9731907717) (lf 864795044787683500) (lf 1585320401457250336) (lf 3391797)) (node (lf 14429905047) (lf 13356277897) (lf 8855504637150434525356) (lf 3506535)) (node (lf 127005338443943) (lf 5839167571) (lf 16980549845) (lf 12215148598)) (node (lf 132503030800529) (lf 16846151899) (lf 141304359002305) (lf 2031811))) (node (node (lf 114910844690577) (lf 140200551866551) (lf 55531981545509) (lf 3547567)) (node (lf 14698373275) (lf 1695939) (lf 140203907735759) (lf 3219847)) (node (lf 1433773) (lf 1531270608053633044) (lf 1153058410315284696) (lf 14362673238)) (node (lf 12148170917) (lf 68725718556701) (lf 9482770506747171700928) (lf 15033262176))))) (node (node (node (node (node (lf 1335429) (lf 139653278580836) (lf 1335429) (lf 1335429)) (lf 1396149973036711974) (lf 123709890928845) (lf 3195139)) (node (lf 7674638256168252833928) (lf 12953575601) (lf 1099008066820260004) (lf 3211591)) (node (lf 85837127663781805736230924) (lf 6241787981) (lf 9372026984762366017742) (lf 3473789)) (node (lf 1925307) (lf 8117540287063797563540) (lf 8523833435) (lf 1925288))) (node (node (lf 10000343173) (lf 12953395353) (lf 12913288357932669026382) (lf 3326221)) (node (lf 29138736029701) (lf 55531042021381) (lf 1108016365720846502) (lf 3359063)) (node (lf 12953329809) (lf 7449747535) (lf 1153054011731607728) (lf 10939990040)) (node (lf 1433647) (lf 9076770979996205891734) (lf 14020088513050138345532) (lf 13087719478))) (node (node (lf 13355786375) (lf 33539064504349) (lf 17114587343) (lf 3227941)) (node (lf 47830433718279) (lf 14430101703) (lf 68727060930637) (lf 3539297)) (node (lf 95119098552453) (lf 16174948559) (lf 2023635) (lf 1572892)) (node (lf 16040583343) (lf 16711884953) (lf 141304358985951) (lf 15436611686))) (node (node (lf 6198790635083801870468) (lf 69823216705591) (lf 9445746397716005191840) (lf 3359031)) (node (lf 1261025489527685140) (lf 972891882010476680) (lf 62129856897103) (lf 3408241)) (node (lf 8486322024707295297670) (lf 14430150867) (lf 16712130791) (lf 14362632278)) (node (lf 12148170899) (lf 53332555817045) (lf 141304358772929) (lf 131955623329876)))) (node (node (node (node (lf 1597575) (lf 2031723) (lf 1597575) (lf 1597575)) (lf 12819292327) (lf 1008927827197329612) (lf 3293443)) (node (lf 12013707411) (lf 17248559265) (lf 1099008066820014244) (lf 3162443)) (node (lf 999887088542466190) (lf 7315628109) (lf 1974385) (lf 3383707)) (node (lf 3020201997) (lf 9003002018649834291348) (lf 16980598971) (lf 17047027838))) (node (node (lf 11074117765) (lf 864791196094234776) (lf 123710025162959) (lf 3424537)) (node (lf 46732801187861) (lf 15369609413) (lf 62129454243941) (lf 3490135)) (node (lf 303139) (lf 14966989007) (lf 1007667) (lf 13087473688)) (node (lf 4228243495) (lf 14564384981) (lf 9445872513900345131196) (lf 125356540198966))) (node (node (lf 13356032135) (lf 68723570810909) (lf 53332690051105) (lf 3195179)) (node (lf 10268893319) (lf 14430036103) (lf 132507057823949) (lf 3424613)) (node (lf 125906229436549) (lf 14027432081) (lf 1728691) (lf 15301640220)) (node (lf 132504104607919) (lf 6376087635) (lf 9445881521099734106302) (lf 2031808))) (node (node (lf 9731956871) (lf 12953575611) (lf 1859683) (lf 3522871)) (node (lf 10805780629) (lf 118761216049288) (lf 69826438291535) (lf 3539313)) (node (lf 11879653541) (lf 14430134419) (lf 17114783959) (lf 2031779)) (node (lf 1482805) (lf 53332555767885) (lf 141304224686305) (lf 123159664394326)))) (node (node (node (node (lf 1089541) (lf 17047576702) (lf 1089541) (lf 1089541)) (lf 16711688375) (lf 1826911) (lf 3449251)) (node (lf 14161207443) (lf 680003) (lf 61029808365607) (lf 3293515)) (node (lf 999903581216882830) (lf 15906513101) (lf 13577312605488242360368) (lf 3506559)) (node (lf 11879686285) (lf 1540278906820018198) (lf 9372081034554964132026) (lf 117659824472116))) (node (node (lf 7231862348606289805445) (lf 8254906427) (lf 15101321423) (lf 3195163)) (node (lf 117108257235077) (lf 125908377247941) (lf 1007723) (lf 3211615)) (node (lf 1368227) (lf 16040845519) (lf 1666398938913718322) (lf 126454038577176)) (node (lf 7449600047) (lf 123709622509721) (lf 2089087) (lf 138550679928886))) (node (node (lf 9731907719) (lf 139101174472891) (lf 12986944728738600452128) (lf 3326251)) (node (lf 14429642899) (lf 8486466157489704943750) (lf 139104127590605) (lf 3408231)) (node (lf 56628540203047) (lf 16174948497) (lf 16712114389) (lf 17046683676)) (node (lf 132504104607917) (lf 14967087323) (lf 9408965512754617893054) (lf 14362894422))) (node (node (lf 44531361882121) (lf 12953575599) (lf 8634112179769926238370) (lf 3277119)) (node (lf 1270064576834265106) (lf 1695949) (lf 140203907735783) (lf 3252619)) (node (lf 792726454291169416) (lf 51132995510293) (lf 16577650871) (lf 1376323)) (node (lf 1387137825643986964) (lf 53332555702301) (lf 141303956250817) (lf 16644751446)))) (node (node (node (node (lf 2483134469) (lf 16913465468) (lf 2483134469) (lf 2483134469)) (lf 12953493673) (lf 69825498701911) (lf 3178761)) (node (lf 29138736029715) (lf 1728707) (lf 13208337187768711561254) (lf 3424597)) (node (lf 53328528777233) (lf 14832738445) (lf 132507057660081) (lf 116557896908816)) (node (lf 15906218149) (lf 122609976533143) (lf 68726792364093) (lf 16644472884))) (node (node (lf 4765048839) (lf 12550824091) (lf 17114587355) (lf 3440925)) (node (lf 1237015) (lf 56630687948871) (lf 2056427) (lf 3440993)) (node (lf 29140078338053) (lf 53331750412305) (lf 2007251) (lf 139648178307096)) (node (lf 12819226791) (lf 16711885013) (lf 1720444884831944766) (lf 14228652116))) (node (node (lf 10268778629) (lf 1135012671898730676) (lf 1585320401323032608) (lf 3424565)) (node (lf 118209782145159) (lf 14564335815) (lf 9298240007368015970476) (lf 3539303)) (node (lf 127005875314855) (lf 6107603027) (lf 16443547861) (lf 1572899)) (node (lf 132504104607889) (lf 14967070875) (lf 141304358969585) (lf 117661971955796))) (node (node (lf 7674566190327676371080) (lf 17114325179) (lf 57731139018789) (lf 3178821)) (node (lf 119859250946194) (lf 1794255) (lf 140203907735727) (lf 3375485)) (node (lf 1532077) (lf 12544200348022960848916) (lf 2056315) (lf 15033761888)) (node (lf 12148170901) (lf 105181121517887267174711324) (lf 9482770506746634698944) (lf 16644833376))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x209615f841d0725 0x18be31786f90d7d 0x16042df46bf88b2 0x20a61ae8394904f) (w 0x9e613882790311 0x1b32415c52d0b7d 0x20b637386cd8e06 0x18ac30e86a70731)) (q (w 0x16d429d85b2905f 0x78405581f48b67 0x15bc22083a08b6b 0x20ce38786a69063) (w 0x18ac41ac70f0ccd 0x7840738209106f 0x1c0241dc0ab1073 0x20fe35e883d8e06))) (q (q (w 0x132c1fa84590b42 0x122429e848e9083 0x181432281448913 0x39a247c0010c06) (w 0x13942de48438192 0x211e419862a908b 0x14bc1044849872a 0x1864389866d0b7e)) (q (w 0x212e35586af0c2e 0xe1a426c5350729 0x8221c3c38f0a7e 0x162c2d6438f83c2) (w 0xd741bd484f8aba 0x214e2b783a490a3 0x1bfc42ac70f0e19 0xe8c2a383a890af)))) (q (q (q (w 0x216621782c70747 0x216e05c82b30715 0x144c2d0883d0dcd 0x217e05181f490bb) (w 0x1f3c430c22d0ee9 0x17b42f587c290c7 0x20042fc87d090cb 0x9dc0c4480190ca)) (q (w 0xefc3df427784de 0xf043f448678f9e 0xefc3984869878e 0x16c2434c8690e76) (w 0x1a6a435c58b0bba 0x21be353886d8e1e 0x21c63ff81290f9d 0x21ce32f86f90c7d))) (q (q (w 0x14da0f8c1f1020e 0x218a43ac61d0de2 0x17643e848778456 0x17b43e948798bc6) (w 0x1e2a411c8791046 0x218c113c877044e 0x21ee2c585b090c7 0x1c3443ec70f0d75)) (q (w 0x15f2440c45d10ff 0x155c2be48838aa6 0x221e2ec857c910b 0x1f3a444c6f90cbd) (w 0x208c40f88210bba 0x1b6c37586ac9117 0x1b6e41a865a8d5b 0x9ce13d82730f71))))) (q (q (q (q (w 0x1af4446c7030d39 0x21f643e86a6911f 0x1a7430a86bd08bd 0x224e16684aa9123) (w 0x3da361c6c50d85 0xe9a11cc3d30472 0x8a439d43d3859a 0x225643187290e5a)) (q (w 0x1a7a44bc5810b75 0xdfc31f88998df2 0x14b42dd437f820e 0x19c637d86709137) (w 0x16f244ec2ad0709 0x162c2d7489f8b02 0x111416783a89143 0xb3c1d143a98ade))) (q (q (w 0x18de37e86369147 0x81a452c70f0dfd 0xe1a0d8c1b50362 0x7840fb41b5855a) (w 0x22a638786e4914f 0x186432048ab8daa 0x154c2ae87e88c83 0x22be0ed8522915b)) (q (w 0xbd432a86b90d2d 0x13fc0c448b182f6 0x1dc245ac4bb1167 0x2d400a48b78ab2) (w 0x5ec30986569173 0x22ee13d81148caf 0x170245ec58f0311 0xc4c17648bf89ca)))) (q (q (q (w 0x1c0c32e431385d6 0x1dbc3ee80149183 0x230e36286628fbb 0x9f40c448c58d46) (w 0x1394257885c84fb 0xe02463c5810986 0x1b1435148919122 0x232e38786d49193)) (q (w 0x16fa466c22d0f1d 0x16341f148cf8b0e 0x234e046810c91a3 0x1c3232ac65502f5) (w 0xf6c23348a99152 0x235e19a850c91ab 0xc0a46cc31b0a41 0x11b419983d70632))) (q (q (w 0x10e445d48db88d6 0x20ac1ca48bb8252 0x23761fc81069057 0x237e30e86670415) (w 0x7d4470c8890e09 0x28c1fc824f0b4a 0x239637c870491c7 0x22e2473c8e10b49)) (q (w 0x8a43e048b98172 0x23ae1fc85a491d3 0x80a476c8e90ef9 0xc5413082ef0052) (w 0x541568387081a 0x153c1b4836b0606 0x9861ec85508407 0xab400a830303ce)))))) (q (q (q (q (q (w 0x80c1c583890566 0x5940be81831172 0x79e11182250426 0x1df2101c22d0ef9) (w 0x47c22d454f82be 0xf742e385969173 0x1fb22e3c1850306 0x1dea477c7bf0bc6)) (q (w 0xf7c22448f182be 0x43608a810d0666 0x23ce2a885ab0711 0x154247ac2b10915) (w 0x17b439645958b2a 0xefc09b81e691ef 0x14d40fa41e78aae 0x23ee37c86aa91f3))) (q (q (w 0x19aa47ec58b0b99 0x23fe389866b8df2 0x137a480c6f70c11 0x240e242848b033e) (w 0xbd400089010d25 0x241641f85a49203 0x1bdc349490788be 0x242e20f83929213)) (q (w 0x81a486c4d70909 0x784103490f8a66 0x184630986109223 0x1aba309c6c308a9) (w 0x245633689138d8a 0x245e1f980af06f5 0x1e4a48cc83f08bd 0x2476112891b8452)))) (q (q (q (w 0x13c09b81bf02ca 0x24864478458923f 0x187433382651221 0x9ec3d249238d36) (w 0xd7447449239246 0x2ac1f8892306f6 0x6fc0b2891f088a 0x247e0278155026e)) (q (w 0x248e0f083930f55 0x24963d282290ee5 0xa4408c88430e95 0x4dc0b2822f0376) (w 0x1f02493c0ab03de 0x249449382290726 0x248c0fa8245049e 0x1864353862d0cc6))) (q (q (w 0x1a74351861d0c2a 0x248e055837b0d36 0xfc4491835d11d9 0x249e12282909247) (w 0x1bfc22c85a50232 0xe4c353861d0d76 0xfc4111879706ba 0x484042871c9253)) (q (w 0x187435d84590232 0x1f041ae83930d4e 0x130c3d9492b87e2 0x24a449547af8f5e) (w 0x24740b281c10376 0xe7417182df1246 0x173c29d857f0afa 0x159c15e8417123e))))) (q (q (q (q (w 0x2254251804f026e 0x18743338910923f 0xb343cb49238dfe 0x121c3e249299246) (w 0x24a42d084c10986 0xc0a494c7a507e2 0x149c291832d09aa 0x324106492d853a)) (q (w 0x1a7c1bd80ab0f22 0x1c1430e86170cce 0x1f12497c35d0dfe 0x24bc2d089318986) (w 0x1f3449482db0916 0x8a40b4816b125a 0x15f40b28189044a 0x16442c98265037e))) (q (q (w 0x175425f853b0afe 0x4dc2b3891f0b9a 0x1284251804f02aa 0x1f1248fc3f1112a) (w 0x168426084c3090a 0x24b605588509253 0x185c34f87930f82 0x24a61f889290e0a)) (q (w 0x1162497c4d50a41 0x24bc3e64905920a 0xe7416d82df1252 0x164c181857d0312) (w 0x12fc29d857f0b22 0x84c2ea85cf0666 0x4dc14e820f042e 0x149c0cc85209253)))) (q (q (q (w 0x21f643e8458925f 0x159c48f81631251 0x58e44a84a10946 0x173c1ce853b0af9) (w 0xec42be439d8baa 0x8a43df891f8aae 0xe740df820f02ca 0x15f21cec04f026e)) (q (w 0x24ce2ab8929877e 0x219a1cec39d0fbe 0xe6420b85d504f6 0x83433686190d5e) (w 0x24d6064857d02aa 0x1e5449bc2250ef5 0x1864336820b03c2 0x175420b83990d5e))) (q (q (w 0x1ea4064893504ca 0x15f41df88f102aa 0x159c251839d057a 0x244448a8398926b) (w 0x99414187a90192 0x17342e78795082e 0x24d429d85590aae 0x128c1ce8155057a)) (q (w 0x23c43d442838ace 0x148449784e0873b 0x22540b1828291e3 0xa0e2c9818882c7) (w 0x23a609b88e902c9 0x5743be454f8a9e 0x82a2a7c04f0a9e 0x7841cc8915922a))))))) (q (q (q (q (q (q (w 0x107c3b9892f8192 0x24d63b8878f057a 0x1dea49cc41f125d 0x159c2be893b877e) (w 0x1e944978792927b 0x1fb24a0c41f127f 0x8941148941077e 0xaf42a7893d02be)) (q (w 0x153e2b3857d02aa 0x18d24a0c2290f7d 0x25043bd46358c36 0x159c2a7891f1283) (w 0x153c2ab89408a9f 0x11722a7c163112a 0xb343d549438686 0x1eba4a2c37b06ba))) (q (q (w 0xb3447448af915e 0x251e052874291d3 0xe044a4c8990e09 0x122c26082a30b42) (w 0x324474494b890e 0x1bfc30e86670416 0x1f32474c04f02aa 0x168426084c30a46)) (q (w 0x16044a587c511d2 0x2ac1f884a10946 0x14b41bd48e983c2 0x1c14351894d8b4a) (w 0x197c33186170c32 0x57c47487d2929f 0x8a4112891b02ba 0x8a43d2816b02d2)))) (q (q (q (w 0xb343f948e982be 0x1824305865102f6 0x82c13480c50002 0x4bc01189451246) (w 0x7d40fb824d0492 0xa4c29a835d06c2 0x197c34f838106f6 0x1c1430e86170cce)) (q (w 0x1d2a32fc0ab0dfe 0x2ac1bd835d059a 0x182400047f387e2 0x194414b86098c16) (w 0x11ec0a1817b0a6e 0x9a406080c5025e 0x198c103820b03ee 0x187430c86670de2))) (q (q (w 0x1d3c3f9869b0d46 0x92412680ab03c2 0x168425885a5049e 0xfc40aa815f0cbe) (w 0x22bc3d242078b02 0x197c2d084c1040e 0xfc425181550b02 0x9142da420782be)) (q (w 0x182e11487d288f7 0x246c4748555040e 0x1a7c1bd4207844a 0x7d438285350c2e) (w 0x121232fc94f0b4a 0x81c3c7469f8aaa 0x1a8e2a7889502c6 0xd741bd886f1215))))) (q (q (q (q (w 0x1d3e0df81648de3 0x1bc43f9c2cd0ef9 0xfc415e80ab0d46 0x22540b1854f040e) (w 0x149c18b84e08d47 0x88c3e245238a46 0x251c378479b8f36 0xfc415e82cd0f2e)) (q (w 0x1f0420f892a915f 0x6ec16682e305be 0x84c11181650382 0x13c09b82bd115e) (w 0x81c35188b70afa 0x159c44a81630a9e 0x1684297820a85c7 0x187430c86ff0cda))) (q (q (w 0x207435386af0986 0xd740648523072e 0x1ee43fd817d0376 0x201c10982cd02ca) (w 0xaf417188170f46 0x128c0278155026e 0x81c35183f10b32 0xb8e44a81630a9e)) (q (w 0x154404b809b022d 0x5417d84490b2e 0x149c0fe814f09be 0xb6c16f84850916) (w 0x1664225829d0592 0x7040df81bb059a 0x5940be8183030a 0xb8c3c788af0426)))) (q (q (q (w 0x81c35188b70afa 0x4dc2b381630a9e 0x225425084a3009e 0x58e30d866e812f) (w 0x229a0c2c15d0311 0x186c33241bb8156 0x7f611487708383 0x14bc103c94f03e9)) (q (w 0x1e3c2f1877485bf 0x1126328817a85c7 0x1684291c94906f5 0xdec29685a08a9f) (w 0xbd22cbc69b0dfe 0x1bac374461b8d26 0x206a332c6c10ca3 0x18b2337c5d90bbe))) (q (q (w 0x251a349c65d0e06 0x2640f646a38156 0x1ba626c84868133 0x18b2403c11d0e8d) (w 0x180c0004817911a 0x57c3c646038c0a 0x185434e837a8c0b 0x206e1f9837a8d3b)) (q (w 0x1d5240ec11d0ea9 0x18ac40e80e7014a 0x3241cb86a70c3a 0x18141ae82bd0f6e) (w 0x181616687f9112a 0xe5a40ec8330cb5 0xd740648843108e 0x229e08e8458908f)))))) (q (q (q (q (q (w 0x784457c915072d 0x178c3dc48b78192 0x22dc37888e98f4a 0x248e1ae83f10156) (w 0x39a141c4bf0505 0x1e8a25fc37b102e 0x84c3c9492b8426 0x1e6a495c92b0bc6)) (q (w 0x168426084c30d3e 0xde410582a30a5e 0x186434d86ff0cda 0xe5c35386af0c3a) (w 0x177c3d287cd0192 0x1e8a3cdc35d0bc6 0x1e6c4a2c7d30446 0xfc425081551256))) (q (q (w 0x19c4370479b857a 0xc9c28884f504a6 0x64c11984b1036e 0x16942d088270b76) (w 0x1aec37f871308aa 0x1a9c355861d0c2e 0x107c378890b014a 0x124415e879b0b02)) (q (w 0x175a129c35d07e2 0x57c17144f5887e 0x94c05589230de2 0x23b41f88155057a) (w 0x181444a82cd012e 0xb8e151837884a7 0x1a6c1bd80a50e8d 0x3241cb86a70c3a)))) (q (q (q (w 0x14461ae82bd0f4a 0x1d1a302c15f0ee9 0x2254288861787e6 0x94c2f682cd0f82) (w 0x144612985ed0c0a 0x90a338c15f0f1d 0xd7425f41e983d2 0x1b862c585ce8d57)) (q (w 0x2512378c35d1215 0x19b410682650dc2 0x22dc1cb86af0c32 0x1b82106c35d0192) (w 0x1f043fd82290e9e 0x55409b8205041a 0x1f0410b87aa841b 0x1ee40df86e08c33))) (q (q (w 0x4dc114821702ca 0x1e9410786e08d5f 0x83610686af0fa6 0x84c3c989170e8d) (w 0x245c3a242138f4a 0x84c11182170f22 0x1bc4353861d0d36 0x128c106861906ba)) (q (w 0x84e15e8567009e 0x1a6c351881b0e85 0x107c49786a70c3a 0x1df40aa835d0de2) (w 0x1dd2357c2290446 0x107c49f86f1844a 0x84c10286af0f82 0xb341298511041a))))) (q (q (q (q (w 0x13c0aa8567057a 0x24f2106c8950946 0x83443342138aa6 0x94e2a985670afa) (w 0x15f41d889350ef9 0x6fc3bd86e10aa6 0x8a4111821702ca 0x55409b856704a6)) (q (w 0x83444a84a3009e 0x144616687de84a7 0x83412985ed0f7d 0x7b40c383028d5f) (w 0xc6404a8405030f 0x1d3e1c588f30712 0x103420281870aa1 0x5401983850b56))) (q (q (w 0xd9c1d2874f0116 0x159c14e82d30762 0x154c250804f026e 0x61e20f841711da) (w 0x107c0c3815f0fe5 0x94c2f68604830f 0x23b415e893e8b57 0x17b40c38155059a)) (q (w 0x225412985ab0d5e 0x1e4c49c87c0830f 0xb343fd45ab8f4a 0x16640c388228c0b) (w 0xb240f3418784a6 0x12840278567053a 0x61c0f3c2250f0e 0x1aec22c41878d5e)))) (q (q (q (w 0xe5c29a820a84a7 0x1d3e15c848a8d5f 0x199e33386a70d5d 0x79e10681e7126d) (w 0xaf41ce893911dd 0x79c3ca889502aa 0x61c10687eb012e 0x1eda04bc20d0a22)) (q (w 0x1d2a106c7f91272 0x16040f0893911c6 0x22540c382cd041a 0x168a1cec2bd02aa) (w 0x1a7c3a284c1049e 0x25c25086ff0562 0x14d447187448943 0x160415e86a71216))) (q (q (w 0x93c3a245118f56 0x1bfc25087af0b46 0x160428785110c3a 0x55444a8187041a) (w 0x836166839d057a 0x8343d985f70b55 0x55415e82cd073a 0x1692106c1e7112a)) (q (w 0x1c041cec1f50a5e 0x23a2250c6150cba 0x230c0fa4511841a 0x1d1a2d5c0e70c66) (w 0xaf445b852d11c6 0x1f440f0889502aa 0xb343e04615830e 0x181230ac5110c2a)))))))) (q (q (q (q (q (q (q (w 0xaf4471852d116e 0x22540aa875703c2 0x144430a85e31046 0x238c3a0420d841a) (w 0x1dd410b820c8a23 0x1e3a302c20d02be 0x1e4a30ac77d083e 0x116420f87a30bc6)) (q (w 0x1c3c08e83f90d76 0x1e8406486670e86 0x55410687910f2e 0x79c0c38895057a) (w 0x25c2b382cd1266 0x86c0f38770830f 0x198c1ce4187830e 0x181449941e78e12))) (q (q (w 0x25e0c380970ace 0x81a0c3c3c70af9 0x43a103c24f015e 0x130c2d0420d811a) (w 0x18161b383a4878f 0x906120823f0aa1 0x1876264824d0b45 0x5922e3c5c70aa1)) (q (w 0x1d1a10ec22d043a 0x5fc131465d849e 0x14ec0c3417f84be 0x21dc04b41878b9e) (w 0x61c0df821c812f 0x61e0278137119a 0x15f410ec3c30efd 0x98e2e7853b04bf)))) (q (q (q (w 0x13c09b8165037e 0x199e1e187c2837f 0x7d2353c53b0afa 0x10e42e646af8db6) (w 0x25c0df82290d4e 0x1e6236dc4a30ace 0x1cd43d687ef125e 0x1a9c2e684170db6)) (q (w 0x8a411282bd02aa 0x159c2518097037e 0x15f41da87c28d4f 0x1a9c22285cd0a76) (w 0x128c2b381bf0452 0x83c13141bf812e 0x128c2b381bf02be 0x22dc3d141bf812e))) (q (q (w 0x15f43f6855906ba 0xb341e187fb1266 0x200c3dc82bd0ace 0x61c0df81550e7e) (w 0x19c42b384a3012e 0x128c2b38187037e 0x200c2fc87d2830f 0x121a0dfc187012e)) (q (w 0xa4177420f8636 0x25c2f187c284c7 0x61e0c381bf0bc2 0x1d320dfc3fd040d) (w 0xff432f420787fa 0x1c40424559849e 0x1a9e27285ba8ce3 0xbaa36dc3fd06f5))))) (q (q (q (q (w 0x1be438947018766 0x159c23a84aa8e7f 0x1d1647286ce8e87 0xe823abc42f0741) (w 0x1f723c8c36d0852 0x21bc1bd479981b2 0x10e42e8479b9052 0x1b5645286d48f43)) (q (w 0x142a291c5230b49 0x13c445847a3866a 0x14ac24d47ab89de 0x1ebe1a5846c8a57) (w 0x1be436747b38816 0x1cfe39f86d88d9f 0x11aa386c86d0e19 0x130c2d147b98866))) (q (q (w 0x1b4637586d08fdb 0x16ba302c3ad0c09 0x11c25547f3899a 0x1fee2b684aa8ff3) (w 0x240dc3530a4d 0x10a41d146118c22 0x21be2b984aa90db 0x169213ec28104f9)) (q (w 0xd4c294428187fa 0x22de238849c914b 0x214a461c2d105d9 0xd4c17648cd8862) (w 0x1b6637c86d891cb 0x121237cc4090711 0x622474c4cf055e 0x1b6a477c25b04ae)))) (q (q (q (w 0x11d425248f3815e 0x1e6e1ae879a9247 0x17542e884ff0505 0xbd448486809257) (w 0x9fc2e846818556 0x175213fc2830312 0x7b2141c5d30a86 0x12ec28641ed8272)) (q (w 0x141e25d85068a1b 0x142216bc29d05ad 0xa8423b45098976 0xdce14f837288ef) (w 0x216215dc29b0575 0x4dc0b245d38766 0x59e09b816682cb 0x136a285c4bb0a15))) (q (q (w 0x12e426e44db8972 0x137e25c84de89bb 0x54225cc4b909c1 0x4d40a94151826a) (w 0x138625d88d682a7 0x2622eac569123d 0x12ec3d14099847e 0x4c6098815a847f)) (q (w 0xb0a0adc2930555 0xa5416242ab852a 0xaa614982a88587 0x512162c4b508e5) (w 0x36c1d44145825e 0x11ce2af88f48753 0x1d3a25dc55b0dd1 0xa6c46d46e98abe)))))) (q (q (q (q (q (w 0x156605785588e9f 0x123a3d1c4b30f55 0x183c000412f825e 0x181e3038000891f) (w 0x5ea000c60d0001 0x193c0bd460d8c9a 0x5ee329817a8c1f 0xbd20dcc6590371)) (q (w 0x1a4417a464d8d1e 0x194e34a82f48c9f 0xbd232cc69705e9 0x1acc1ea42f58d32) (w 0xb1636482c487ab 0x14da347c6f30a6d 0x1c3c1ea45378dea 0x1a3e381868e87ab))) (q (q (w 0x18ca0dcc6eb0371 0x19f432146338d8a 0x183637d860c8c87 0x181a326c6fb0c99) (w 0x1bf430746078dfa 0x193e37e864e8c1f 0x1882162c6fd0589 0x1bdc32346218dee)) (q (w 0x19f637b86888c8f 0x5ea000c6e30001 0x1b8c329417b8dc6 0x1a0e35c86828ca7) (w 0x123a344c6b90d15 0x1ae432c448f8d72 0x189e33d86268cb3 0x5217ec2fd0029)))) (q (q (q (w 0xa6c00a429f853e 0xa7614e80148537 0x52150c2a10029 0xc0400a42f985f2) (w 0x19ee3bc80148603 0x52345c7d50029 0x1f5c00a46918f7a 0x1a5e3d380148d2b)) (q (w 0x5234cc7d90029 0x4c18140158e5e 0x1ace3b183028027 0xc0a004c0090605) (w 0x1dac359400f801e 0x11de09d84768607 0xa8204cc1390131 0x4cc16241398276))) (q (q (w 0xa863ad867a8267 0x1a42162c7650d15 0x1d9c34a467b8ec2 0x1a463ae86968d17) (w 0x5234ac7690d31 0xac417740158e4e 0x4c3ee469786a6 0x1a664088009001e)) (q (w 0x1c64359c1630411 0x13740d085b08d73 0x19fc15444dd8b5a 0xd841af89008d8b) (w 0xfcc05288908d93 0x1bae40b83808dc7 0x16cc2d881991179 0xb7e16f865e8333))))) (q (q (q (q (w 0x18222d9c58b0ba1 0x106c467465f8182 0xcf41a082f48de7 0x131626285128deb) (w 0x33606680010c51 0x106c379887f08b1 0x794104462987ce 0x16ca37bc0c10de7)) (q (w 0x10ec34c46fb8ade 0x111413d86fa8dfb 0xb1c41847038bba 0x1cbe206889c8e1f) (w 0x1d6e221843d0d31 0x1d8e23884e50935 0x2400780130cf5 0x1dae2ee85b28ecb))) (q (q (w 0x228a32fc0c50cbd 0x16043f6477981b6 0x9b40bd86768f4f 0x99414846778466) (w 0x1ef62c285a48f57 0x1f723eac56310b5 0x1e623ebc0d701b6 0xa4c1bc40df81be)) (q (w 0x6b42e04379852e 0x184434247998356 0x8614980210552 0x1a161b383af0749) (w 0x1b223ecc4450fa5 0xde41bd8381054a 0xaa618282a886f3 0x1202418c2cd10dd)))) (q (q (q (w 0x12cc2dd485988e2 0xddc010485b896e 0xdde16684a48043 0x108422e83270b75) (w 0xd9c1d783d2864f 0x1d963e5876490df 0xa72448c5890b79 0x3c34548a38026)) (q (w 0x1a2e3fa80130012 0xe8a3fac3f90ea5 0x24aa3ebc7d70eb6 0xa0a45ec5e504f2) (w 0x1d1424048cf84f6 0x132e26583050b42 0xbb23a2c4e30b75 0xd3434c48d7859a))) (q (q (w 0xbfc20948db868e 0x24062c0890491eb 0x24aa484c1630dbd 0x106c30d491f850a) (w 0xec41c449358842 0x110c3b2493786ce 0x18cc0724939887a 0x75c0e78188927f)) (q (w 0x3ac317845c83af 0xb1c16788a2928b 0x251e05a829c9147 0xe824a8c3670fa9) (w 0xbaa4a9c2c70886 0x117a4aac3130576 0x70c0b249578d8e 0xbb24acc4ab094a))))))) (q (q (q (q (q (q (w 0xe024adc05706ae 0xc4c1ac495d911e 0x12f423b495f85da 0xbb401582e488ef) (w 0x12f615d82e48057 0xdea4b0c0b50715 0x1422447c459111e 0x1bec47e8963838e)) (q (w 0x259602182e68df7 0x16ea4b3c36f053d 0x213a43fc45910fe 0x173a4b4c4d3081a) (w 0x15f2142c4ff050a 0x142a27fc5650bbe 0x29436d496b8662 0xaae01f82aa92db))) (q (q (w 0x123c32f81590415 0x20a4b7c6550892 0xe82012c085004a 0x2a41c049718876) (w 0x61c2534973854e 0x61e2b285b7094a 0x104620a82fb0821 0x10dc20ac34508d5)) (q (w 0x43c0e2807492eb 0x1d617f842d0222 0x65c016831f00d9 0xb5a016c07f010a) (w 0x155c1c541c58666 0x25de2f785ac863f 0x16b24bcc409070d 0x1143fc497b899a)))) (q (q (q (w 0x25f626785288ff3 0x25fe35d88330729 0x11624c0c83f08b5 0x14b4482497f92fe) (w 0x1af444688f3049e 0x1b824c1c3f108b2 0x20cc41449858bba 0x189e31386f4930f)) (q (w 0x25fa4c4c059053d 0x19fc0ad498b8a5a 0x24642d4415b8c06 0x129404b84a68cff) (w 0x246623a869e812f 0xd9c1d3498d8982 0x159c23a8096931f 0x264e055837a9323))) (q (q (w 0x26561cc86ad0935 0xb92356c6ad093d 0x144a4cbc3b9059a 0x22a627286a71152) (w 0x16ca4ccc3670709 0x3cc082499b8aca 0x26762f185d081e7 0xeec4cfc2b10709)) (q (w 0x261e4c3862a9343 0x120a4d1c73f0b79 0x25fa4d2c471095e 0x25fe1f4841906c6) (w 0x11aa41fc83f0b51 0x26a61d989a786a6 0xf3e1e583cf06f5 0x15424d5c0c9072d))))) (q (q (q (q (w 0x7840fa49ad88ea 0xe140198388935f 0x1dda4d9c5571363 0x39a3bbc7bb0452) (w 0x4741f986eb8dd6 0x28c07349b5814a 0x2941f98380936f 0x26ee46281f49373)) (q (w 0x12923bbc7770fb5 0x15b428089bd8592 0x270621a8282937f 0xe9a4e1c2b10715) (w 0x67c0a849c58ae6 0xf4e2b983d2938f 0xbaa4e4c4390505 0x111c14149cb859a))) (q (q (w 0xac25e444789fa 0x162c12d85ae897b 0x5122d7c4d90ab6 0x1acc35846478c8e) (w 0x273623a84728d67 0x1be24e7c2b10911 0xccc1d346f98aba 0xec41d249d1874a)) (q (w 0x159444349d38ad2 0x266e2ec899a910f 0xe2a4eac5670af9 0xc4a4ebc3890632) (w 0x101c1c349d9859a 0xe8402683a493b7 0x15a41b383b113bb 0xcbc1b6800e93bf)))) (q (q (q (w 0xbb418983a70746 0x11402585690772 0xed42fa857c93c3 0x133424349e38ad2) (w 0x279e02583a693cb 0x1206240882d0a25 0x2552416c5550af9 0x14f42ab85550ff2)) (q (w 0x159c00182d10afa 0x27ae21b846293d3 0x17424f6c57f0d1d 0x270a4b1c5cd12c6) (w 0x157439749c38abe 0x27be1b383af0e5f 0x7d24a1c1211285 0xf6c1c449f1849e))) (q (q (w 0x156c4bd49f387c2 0x11d40b087fa92f7 0x78434747fb85a2 0x10cc1d9877893eb) (w 0x27c60f089f093ef 0x2f21efc3df11a9 0x137a05ec0f10442 0xdac4e140f18346)) (q (w 0x88623a848a8347 0x1fca468c42911a1 0x26ec1be47f38ab6 0xcbc198828291ab) (w 0x27ee2a585ac93f3 0x15a44ac89e10955 0x22042e049e1859a 0x220623a89e08b83)))))) (q (q (q (q (q (w 0x149a4fec81701d1 0xac417249ff868e 0x280e16383471403 0x2662502c32f05cd) (w 0xdb41d249998562 0x28262a68484940f 0x153424589c70909 0xd4c1774a0b8a7e)) (q (w 0x283e05981a2941b 0x162c26685db0b59 0x15741c24a118ab6 0x6740a84a138812) (w 0x3e607c8242942b 0x285e3d280c91129 0xb94015831b0575 0x286e05588429433))) (q (q (w 0xb1250ec84d0415 0x1f9400780090026 0xe9416a8966858b 0xb5a3f2c5730746) (w 0xb941778335008e 0x21be2b9886e92cf 0x287e13382691161 0x542442c3bd1109)) (q (w 0x160443f4035806a 0x3c00980149443 0x83200ac7390012 0xdb4468420d8116) (w 0xd2c00747398806 0x213410448d1868a 0x288e41988350192 0x16b40d0823b0311)))) (q (q (q (w 0x7fc0f641a18b62 0x58c35241ff811e 0x26662af8998944b 0x25c62b7836d12e1) (w 0x23ae2c0824f11d5 0x142244ec4071139 0x1e6a513c1c90672 0xaf41cc4a2987ca)) (q (w 0x25461d789509457 0xe5244dc89b0729 0xebc4e14915922a 0x15342394a2d86ce) (w 0xdde23a8376945f 0x1a9a2dec8ff0b79 0x1aa44d54a31882e 0x160420f85ba9467))) (q (q (w 0x21461f88850946b 0xe3251bc11b01d5 0x27fa51cc55f0562 0x178c2be49ff89fa) (w 0x155c1df8a3b8aca 0x1d661148758947b 0x61a51fc31705dd 0xf0c2be44f789ee)) (q (w 0xb8e1f282e29483 0x1d663b687590ebd 0x11b23afc30707fd 0x242a3b6c3530776) (w 0x242e19383250a5a 0x290e2b882751309 0x14a2522c3f105bd 0x1a9a523c4d306a2))))) (q (q (q (q (w 0xa64099473f8e7e 0x3c619080f08267 0x274a14cc557126d 0x17742d7493786ce) (w 0x26661d789988b5f 0x1a5a4e9c3c1141d 0x159c04b46978776 0x26862af89a0812f)) (q (w 0x26724ecc3b913b1 0xebc501499d8aca 0x1d8e25787629407 0x1bea265c3070995) (w 0x47437146fb8ade 0x23d617b88f48dc7 0x12a625485450959 0x12b63c580630e45))) (q (q (w 0x283e3c5805b0fb9 0x56a524c14303ed 0x20cc50e415b8eb2 0x261c0734a1d906a) (w 0x16944a486da930f 0x127236dc52f0a6a 0x6ae0d681ab121e 0x6b61a983bb08c5)) (q (w 0x109a487c0c30729 0x251a213c64f0d6e 0xb6c1c446b78172 0x154216dc6b7071a) (w 0x145a2e4c5c90b8a 0x1e820d4c1a90366 0x11c1d146b784f6 0x35c3f247a18086)))) (q (q (q (w 0x1f9600880050866 0x251e2b982cd0f21 0x25262c384230b75 0x22c2346c68d0585) (w 0x292e3ac8423084a 0x293626e84d90b59 0x293e29e854d0719 0x29462b485e91105)) (q (w 0x180a3d1c7590f45 0x1d6400046038eb2 0x181e3ac86068003 0x1842364c7590d91) (w 0x1d6430446118eb2 0x123e3ac848e8c13 0x195a32ac7590ca9 0x1d6422446578eb2))) (q (q (w 0x18363ac860c8893 0x5ea307c7590c1d 0x1d641bc417b8eb2 0x3363ac80cc86f3) (w 0x82458c7591161 0x1d6433b40218eb2 0x197e3ac865e8cef 0x287a4b7c75912dd)) (q (w 0xacc17547598eb2 0x123c3258130943f 0x194e32986b494a7 0x123c32a46b58ebe) (w 0x67c0ca85248ebf 0x261e064898694ab 0x13c413485bd1221 0x3641d245bd82ae))))))))) (q (q (q (q (q (q (q (q (w 0x14a206cc36f0aee 0x28c3a44a57899a 0x61609b818494b3 0x60e0be818304b9) (w 0x106620e84190c35 0x23041fe80af0739 0x9f42eb439d907a 0x2dc1e083868baf)) (q (w 0x9c1734a5b8566 0x82252ec2b3070e 0xb0a52fc1e10192 0x2112530c61b0cfa) (w 0x18d407448458b02 0x299626488b094c7 0x2872309c6130dd9 0x3241cc46ed8192))) (q (q (w 0x1a36308868c94cf 0xd624380350909 0x2612534c3650d1d 0x23414e49858ada) (w 0xd9c4d840338066 0x120a535c4090aba 0x16820c9c18d0326 0xaa6154858307da)) (q (w 0x2392241c04f13cd 0x13a445849e78776 0x1f2c114878694db 0x212c42686b88f0f) (w 0x1f2e20f8a668d73 0x212e2bb80dd0d09 0x13be21084ef0b75 0x1842426c42505e9)))) (q (q (q (w 0x168a533c0c3018e 0x1a9a537c5850492 0x62c2894a718b02 0x1884224418b8a2e) (w 0xfe4453451780aa 0x1a603480868c43 0x11a2043c4171095 0x183c324484b86aa)) (q (w 0x29ce06e8604914f 0x29ca453c8a70261 0x19240984a738aee 0x29de29f83a494eb) (w 0xe5a3c3c7871021 0x204653386110582 0x10941c9832b112d 0x29ee052874094f3))) (q (q (w 0x16ea136c67504d9 0x7434045bb8afe 0xf3c1cb80e90652 0xdec1be830b1052) (w 0x5ec339468186ba 0x12d443a417b84aa 0xcac2894255896e 0x8cc2df4325864a)) (q (w 0xfb430d432b8b12 0x1334244467387f6 0x23f411d88b294fb 0x4d40cd85451256) (w 0x13342ad8a7d090a 0x66e3c3858b0fe6 0x1daa017c02f1429 0x174211dc57104ea))))) (q (q (q (q (w 0x1482459c57104ea 0x1524242492b866a 0x29fe2dc8874942b 0x79453f80cb0de5) (w 0x79623a84848197 0x62213cc78704f1 0x1e1c3a741898f0e 0x9de3c382768de7)) (q (w 0x23c23a7c7871205 0x1e1c13e48f18f0e 0x23be3c388ee84fb 0x2213fc78704fd) (w 0x1e1c0cc40098f0e 0x3e3c3800e8333 0x22f2009c7870025 0x1e1c0eb48bd8f0e))) (q (q (w 0x228e3c388a283af 0x27820d0c7870341 0x1e1c44049038f0e 0x23463c388d09103) (w 0x6122ebc7870bad 0x4a439a41858f0e 0x4c34841238246 0x2bc39246918012)) (q (w 0x121a392c6a30e56 0xa82395c14909a2 0x7ca39ac0090026 0x19417547878a5e) (w 0x176c0cd4065878a 0xfc41fd84268337 0x7540c443cb8796 0xcd42e649e1839a)))) (q (q (q (w 0x1cd253fc2d70666 0x3c3484735801e 0x4c60d781308d23 0x2a060ed89671035) (w 0x28520c8c19103e5 0x28564bd84cd0ab6 0x9aa346c3250d19 0x512541c60f0cea)) (q (w 0x8fc2534a85831a 0x2a265138112950f 0x12ea43dc5d910f5 0x13ec25344bb8292) (w 0xdf440b884289f7 0x1ab44d5481786ba 0x2a2e21b86988d5b 0x1a02546c3f30ea5))) (q (q (w 0x19b444686331226 0xff43a94a8f8cd2 0x4ce0998a749523 0x25b2295c4e50a55) (w 0x298c358496d911a 0x29d602880e894c7 0x2a4e3e385e31019 0x13a627481570939)) (q (w 0x2672532c4c714c9 0x6c4fe499d84f6 0x13f434c49fd86fa 0x87c11287ce89fb) (w 0x15942f0857c952b 0x9fe48f827e952f 0x2a5448dc91b0f3d 0x133c1578488923f)))))) (q (q (q (q (q (w 0x2a6608d84be952b 0x13ee0c4818509f5 0xe5c212803d14c1 0x18b435480e91052) (w 0x15643a94a9b86ba 0x1a3254ec8210b02 0x11c401f80a10162 0x194410581f5072e)) (q (w 0x58c0e0883310ea 0x1fb438586ff0e0e 0x2860f084c306ba 0x2a6c41488111099) (w 0xcb416b40b186ba 0x12a2346c2eb05de 0xafc4ca44a989c6 0xad42444811884a))) (q (q (w 0x2324340484d829a 0x196c33188330c66 0x1d3a4cac5b50d03 0x6fc3a94a9f8a9a) (w 0x2652550c7b503c2 0x122a4cac0ab0192 0x2a82551c5390a8a 0x268c45b42198432)) (q (w 0xf2e19483ca916f 0x2ac2da80a10d01 0x1f3c2f38a9c8143 0xfb445849a3923e) (w 0x11c42a7881107f6 0x13942c0835d0986 0x16042ac87469023 0x268c2fc85e10fa6)))) (q (q (q (w 0x16f440849a3923e 0x15643a648118b02 0x1f0c2f188030b02 0x156648f89a30ffe) (w 0x1a3c0dd847d06f9 0xfb454d88c1111a 0x130c408854f07f6 0x9240f080ab06ba)) (q (w 0x160406480a1049a 0x51401189fc8143 0x207a0a2c60d0c8a 0x1d4a2acc5591002) (w 0x200640f874d849e 0x82c401c1af0ced 0x200416f481194be 0x9340d4867685bf))) (q (q (w 0x286c2da820b08a2 0xb7a0d4c1e114be 0x225440f83f10156 0x1cb216fc91f0ab2) (w 0x86c3d24451845a 0x2ac3cd80c91003 0x247c3e9841f08a2 0x15643e883f105be)) (q (w 0x6a60d487a49347 0x20a24fec21b05bd 0x27f43d280c90352 0x18d40e088330ca2) (w 0x1a9434d86a102c6 0x1f3444a80ab06f6 0xfc44d185b70bbe 0x156448f835d0fa2))))) (q (q (q (q (w 0xa8c4c641a985be 0xb7c11481a88ab3 0x4841a1845e8353 0xfcc08e892085bf) (w 0x86440f46a1922e 0x2a2210cc73b123e 0xd4423649218ada 0x105c45987b486a3)) (q (w 0x268e1a68528931b 0x1ada4fec2150f69 0x1a642c883df1242 0x119c235831513f2) (w 0x9ec21c82830252 0x7042da89fc8507 0x1d4c479824f0d4a 0x1f3c40f891f06ba))) (q (q (w 0xf7e10d82198432 0x11ac23684171451 0x1e941e183530192 0x6a448f872d0156) (w 0x6a61ef8219045a 0xdea490c3c3134d 0x23244d588290796 0xf2e32d86631066)) (q (w 0x20024d3c4510431 0x23cc35286351436 0x86448f835d0e8e 0x6a64d381a90232) (w 0x16d24fcca191149 0x6a43e84a198d26 0x1cf6116873c8353 0xf2e064835d0795)))) (q (q (q (w 0x2841e5865d0b69 0x1e943e687770156 0x247c1ef81a9112a 0x82c0d781448143) (w 0x92412681bb14be 0x2844ca8681151e 0x1ddc3d281e10192 0x2254055835d07be)) (q (w 0x200a050c7d1123e 0x297c1058145849a 0x232420f816303ce 0x3241bd879b0d4a) (w 0x7841f889a70156 0xd741ef87a50f86 0x8a43e880a1123e 0xaf425440a18432))) (q (q (w 0x86635988288353 0x1ffa1e5c1430ebd 0x1f3c44585f3083e 0x12a605083df8b32) (w 0x2843ff85f30f9d 0x1a0635087528cbb 0x1a0432e46b386ba 0x247c1ae88950952)) (q (w 0x197610a87ce8953 0x109c3ac824b0b69 0x18b418583291182 0x205c423883b097e) (w 0xf243a9811b1436 0x1c8c1a583450d32 0x1f6c1ae884b08d2 0x4a420b80c90156))))))) (q (q (q (q (q (q (w 0x99449343c98ffe 0x1c8c52f85b503b2 0x1a9408d81630382 0xf9425f837b0ea6) (w 0x2ac1ae81290792 0x5ea1e4c0c90ffe 0x4040bdc233031a 0x82c2da81bb035e)) (q (w 0x86435881630382 0xf244c388290f36 0x19743da81e10192 0x2ac25480a10b32) (w 0x4063e7891f112a 0x8ce1f9811d097d 0x1ed406484278ea6 0x2ac3e78101042a))) (q (q (w 0x40648f835d112a 0x208a234c0a110ca 0x284234841f0b32 0x17b422844a98202) (w 0x19a2340c0a10202 0x1a843a3469d8d3a 0x12a4340835d0ebf 0x2842f6891f08d2)) (q (w 0x291c15d40a18202 0xb940b9817513ca 0x11a61a988e50056 0x39a254c3c313a9) (w 0x199422e46818c56 0x1e8c2dd46658a26 0x6ec122818d0b62 0x244c0e087170b6a)))) (q (q (q (w 0xf941f383ef0d62 0x8643cd839504ce 0x784055835d083e 0x16c40e0847a831b) (w 0x1e6c1ca83e50d62 0x1a721f3c0ab06ba 0x99441d8a5f089e 0x15941f384170ba2)) (q (w 0x2ac2a9835d0b16 0x1c5c3a2809687df 0x1f1c48985490afe 0x107c0c6839507ce) (w 0x285c3d283ef0fa6 0xd7410d87770452 0x32c058447b8aa6 0xa9415388351066))) (q (q (w 0x16d446a865b1182 0x108c0f080ab06ba 0x1d9408c89748163 0xf942058403097e) (w 0x91450c88428197 0x32c23385b10232 0x15f42a183e7082e 0x2ac2a9835d0786)) (q (w 0x225423d87c30197 0x86c3d28a170142 0x9e2050c91f0452 0xcdc2d942a78b5e) (w 0x1e0223dc58b0b9e 0x22340dd837d08fa 0x1aa448985370382 0xf9c414857f0d62))))) (q (q (q (q (w 0x2ac1ae80c903c2 0x8cc0c6875088fb 0x2ac1ae80c90eee 0x107c35087408467) (w 0x16ee44a80a106ba 0x16ec34ec2230ee1 0x298c41445bb8142 0x9a409985368e8b)) (q (w 0x11e42bf89130076 0x20a43a289150432 0x2ac1ae847d07ce 0x97a099c1e10192) (w 0x1cd223cc5ed0aa6 0x9140fd447d8806 0x2842dd84788a6f 0x15fe119877288f3))) (q (q (w 0x1ecc4ba847d0b61 0x11c405882450786 0x2c62a980c907ce 0x100c2bd89750e69) (w 0x265412285b10816 0x1dcc3c181290162 0x225405085530efe 0x1ddc2b385430bda)) (q (w 0x1a742dd84790ad6 0x3241f740b18142 0xfbc10b877287df 0x225405084798f1e) (w 0x28434e80b10bda 0x162c2b286b68af7 0x15ec3c785ed0efe 0x25a058c0a10162)))) (q (q (q (w 0x2c43ba457b89c6 0x8a43c240a18142 0x28605080b18f92 0x8ac2ddc2290e51) (w 0x8a409987728d3b 0x17b434e841f042e 0x12442bf41338aa6 0x85c114869d0266)) (q (w 0x88c3b885530bda 0x11e439441338452 0x17b4114822b0266 0x4ce11182290ee2) (w 0x4cc23cc8610e59 0x6ec23f837c8aff 0x1ac435481c1111a 0x2ac1ae80c91052))) (q (q (w 0xd7420f875e88ff 0x1dd23a2c57f0266 0x1bc43c9475f9002 0x1d1609987450f47) (w 0x1f4c3d183ef0ebd 0x4cc2bf87451046 0xf0c3d641338b32 0x2194114825e87df)) (q (w 0x15f433385530266 0x4ce2a9813310ca 0x1e0a12fc1410795 0x4cc1e5c5670452) (w 0x1dfc09489208aff 0x1e2423f8233082e 0x8a43c787730ee2 0x159c2b285530446)))))) (q (q (q (q (q (w 0x15fc25785ed0ad6 0x8ce44a81330142 0x125424989f51465 0x2a3c52f820b0b72) (w 0x32405581e107ce 0x8a43c787730ee2 0x150c2a9835d0446 0x17b42b587770aca)) (q (w 0x28444a82330796 0x6343e140a18266 0x1dd411287930196 0x15943e987770aa6) (w 0x225406485670f8e 0x15e42b580a10f4a 0x1a62050c0b10266 0x2284435831d07ae))) (q (q (w 0x261423d850311de 0x1dbc2d782790b66 0x72408640b18ab6 0x2c62b680b08197) (w 0x4ce15a814f0915 0x662025c04b0955 0x5bc0e5822105c6 0x26120b7c55b0522)) (q (w 0x534110418d8a06 0x2a1c2554199856a 0x203c20f83c88397 0x994446816e8467) (w 0x86440281190d52 0x8cc23f89871052 0x8543da80c903c2 0x404055876f06ba)))) (q (q (q (w 0x5be44a80a1101e 0x32410cc4270791 0x85440287b508fe 0x4040b788210162) (w 0x22541ae80ab0f16 0x2c60508809101e 0x5be3cf821f0f15 0x632058c0a10162)) (q (w 0x636477825b04f2 0x1ed4119847f1329 0x203c08087db042a 0x634410878b04b7) (w 0x2c412282590f3e 0x284404876f112a 0x87c359879e8163 0x22543c585f30ffe))) (q (q (w 0x2c4050829187be 0xb8e2ad88048163 0x124c2ad89ed0b61 0x245440283e50d52) (w 0x78423f879b1052 0x27f4055835d0192 0x2254050880f0202 0xf2411989fc8793)) (q (w 0x1e7a119c0a1112a 0x1e2c11983c9843e 0x11fc17142338142 0x8641e5c0c907ce) (w 0x203c080835d0156 0x1ed41e482198192 0x8cc410858b042a 0xa4405088950f16))))) (q (q (q (q (w 0x96a058c0a10162 0x9643cf8895048a 0xf2c4fe42338142 0x2632080c80f0202) (w 0x20842c581010432 0x9643cf88950466 0x284058878b0142 0xf7c35087fe8203)) (q (w 0x1d4c3cf81010be6 0x2841ae80b104b2 0x4643d540b1912a 0x6ec54285b48203) (w 0x8ce4fa879c8433 0x1f3a12cc2af1219 0x19c2050c0a10162 0x13e44de40b183a2))) (q (q (w 0x96e001815083a3 0x11f20d4c1550351 0x142437042918f66 0xf2e1a289ea8793) (w 0xf221efc31709b9 0xf7c2d643c988f6 0xf9e2738a6c87bf 0x26e04d83e106e5)) (q (w 0xdda1b9c3b3128d 0xeb453543778ae6 0x109e2aa89d487c3 0x1ada010c30b0041) (w 0x1554520447d8bce 0x124e2fa892088ff 0x1b22099c5610265 0xa4c0ad4297852e)))) (q (q (q (w 0x12562b885d682b7 0x1b6a16dc56305b5 0xa5453044f987fa 0x12c62588a64852b) (w 0xf9a141c5e70505 0x55c0d543e78966 0x11a62f784688357 0xb921cec24f0739)) (q (w 0x100c23144b3857a 0x4944ba4503885a 0x158654b878e824b 0x222bcc42d1515) (w 0x127a2bfc34b068a 0x14cc457449f9212 0xbaa299c0c90d5a 0x29ec39445ad856a))) (q (q (w 0x16ce2f489d48b5f 0x119a2dcc553110d 0x4e22ebc403085a 0x17be00780130012) (w 0xd94061884901cd 0x19c641780e68ccf 0x1372350c5eb1109 0x9d423d46ad8b1a)) (q (w 0x18be31780e68d67 0x1ade3b982170ee9 0x21aa139c2731335 0xc41c3418d831a) (w 0x119a364c2b90dd2 0x17cc43887b30af2 0x10241dd87cf0ffe 0x1e2a370c7ff0db7)))))))) (q (q (q (q (q (q (q (w 0x4743a046b78d6e 0x1d16485845c8dd3 0x102e201840b0589 0x1e7635b821b0f9d) (w 0x1e8e202840d0d31 0x1a823cec79d0f49 0x8a43da46a18ace 0x1adc3ce82150f57)) (q (w 0x91c12586548d6f 0x20061b28a528f3b 0x1f2c50e81a91135 0x1f3c35087be8353) (w 0xe5413488008d43 0x1ddc4198a23143a 0x21540d448018192 0x6a620f80c91066))) (q (q (w 0x6a4315880701cd 0x219c3e189d51116 0x3242cc87cf0d42 0x1a8635b80a1115a) (w 0x112c11486db0fd1 0x4743a946db8142 0x208e06480e7102f 0x18aa414c6db0ffe)) (q (w 0x1b6c3ff88290352 0x39c41b8a5e8db7 0x1ffc23d811d04ca 0x6343a984090f46) (w 0x1b6c44588210ada 0x1a84114876f0fd2 0x28445680c90b32 0x8ba0c6c91b0d6e)))) (q (q (q (w 0x1a860c686b7040a 0x24a235bc18d0f15 0x28410946db8ace 0x1a8435b85ed031a) (w 0x563d98014831b 0x1cea109c03f0731 0x63439646a1831a 0x6360c686a10b76)) (q (w 0x1a860c680a30ea5 0xa6a35bc0a30e81 0xadc181800f0026 0x8543c542b98572) (w 0x1e7a417c7b51053 0x84c40046a18d42 0x84e41980c9143a 0x1d1a129c41f04a5))) (q (q (w 0x24f2400c0a30452 0x28440087470bda 0x63405186a10aa6 0x2006114877a831b) (w 0x154c49485ed0f25 0x1a8405087950ace 0xd8c1ca418d831a 0x63439d46a18846)) (q (w 0x157447b86da8f2b 0x63405087310f2a 0x1e561fb88b08e63 0x270a359c5710d65) (w 0x157426682b11412 0x2b60568a48906f 0x157420283690709 0x82c1258802908f))))) (q (q (q (q (w 0x39c34989ae9093 0x47405185aa8d27 0xe32425c1e10192 0x24007829f0176) (w 0x135c15c83030026 0x2874340438d8aba 0x82c298849e89af 0x127e2998535115e)) (q (w 0x111a299c54b0709 0x324349444784f6 0x10241dd83ca8a97 0x127e064849e8797) (w 0x1a061dd834508c5 0x118a430c08b0175 0x297a443c3bb0696 0xd244f546af8d5e))) (q (q (w 0xe344fd8a128693 0x2286204855d0572 0x20a46ac303053d 0x4744214083824e) (w 0x1a9c11b826a9087 0xf041c24237917e 0x14cc2d848ef8562 0x194c1ff45338aba)) (q (w 0x2154419874487ff 0x1d1642d88148ca7 0x123240ac79d03e9 0xfac37a448d8a9a) (w 0x252247bc45d08b2 0xf04177490989ca 0x1774467490b8562 0x243606489b6919f)))) (q (q (q (w 0x246e053809f0c21 0xba2325c6890c95 0x2414f42e98562 0x4d409d84728d13) (w 0x24860948774923f 0x249e177804705c9 0x223b6c1290ed9 0xe62494c347069a)) (q (w 0x243a49ec0c70582 0x28bc4d0436586ca 0x251e0b982ee921f 0x1f3a4c2c20102ed) (w 0x16fa4c3c5e90be2 0x17422c4c58904ce 0xed454b42118422 0xd9c1d683a0931b))) (q (q (w 0x269e29f83a0932b 0x39a4dbc8f906f5 0x93c48249bd8156 0x279608e890587f2) (w 0xbdc1a6850d14a9 0xac448c49eb82fa 0x9a40ab88b693db 0x12940278164916f)) (q (w 0x23842d344a7894e 0x93c05783fd03ea 0x2bc4dd88f293eb 0xf7c09987dc91e7) (w 0xf7a4ddc35313ee 0x100c2c683531342 0x29344dd825c93f7 0x281c29c85450b62)))))) (q (q (q (q (q (w 0x1ce408480fb01fa 0x119c094858d05f6 0x3f6201846306a6 0x1fa4456836913f5) (w 0x28407e87f684bb 0x3f6201846304ba 0xf7c23f85690f81 0x1634201855306a6)) (q (w 0x151c4fd87be84bb 0x2841a983df08fe 0x163407e855304ba 0x100c233812908c6) (w 0x97621588b281fb 0xe82201c2171051 0x2ec37c4739858e 0xeb61b383ad07c2))) (q (q (w 0x1ce21f0c0a10ef9 0x105237cc42f0766 0x1cd420ac3b3085e 0xf843bd47398f66) (w 0x26ee2a683a09053 0x269a4fdc42901f9 0x27ec39c49a78a72 0x19409585f3076e)) (q (w 0x4c181829b1146 0x27ec3d98009001e 0x17cc0958415076e 0xede3d5877280cb) (w 0x2a4075801d0701 0x1af444686c70c6a 0x1ce6127884a8153 0x127a3d5c84b1129)))) (q (q (q (w 0xde224fc1590582 0x25cc07380eb0072 0x248e2b3892293fb 0x3e62c7825701f1) (w 0xdec01c801d052d 0x95e07380eb0702 0xa822c7c2290541 0xd0426242a1845a)) (q (w 0x28261f38512898b 0x1aaa357c1e10d5d 0x4ec25546ab87fa 0x17d44ea4137826e) (w 0x122c4e3869e8277 0xa843b749c78aaa 0x1c9c0088007001a 0x1c9e47088ea8543))) (q (q (w 0x11523d7c4070f5d 0x99c448495d92ba 0x1274155849a9123 0x1c00887dc8557) (w 0x15a42be449d801a 0x1c008858e9433 0x1e24e8761001a 0x1ee2006c81d1355)) (q (w 0x1004233449d8252 0xfb61f685a48ec3 0x1ee614e829b05d5 0x12ac25281c30a15) (w 0x286e33e82aa903b 0xc0417e858f0ec9 0xe122c7c00705f2 0x163c3ee4a298ac6))))) (q (q (q (q (w 0x9340a087868b1f 0x159c4ac47878c3a 0x28ce1df8384945f 0x2772520c42f13b9) (w 0x13ac44b4a478852 0x2de05b838a949b 0x163a529c09f0c0d 0x23440098a618012)) (q (w 0x342da4a638696 0xb2425e400d86ba 0x14bc29a852294cb 0x23ca0fcc94f03f2) (w 0xac45054523849e 0x182c3c748f39386 0x1fb2535c821129f 0x70438381f30a5e))) (q (q (w 0x130c4d286d30da2 0x1b4650283a283e7 0x15cc25283370741 0xcd419b83a28da7) (w 0x12e02589588e0f 0x1d5e2b982d30ead 0xd424b0c56312c1 0x93c0fd4351880e)) (q (w 0xdac4b04a058146 0xa56194829492c3 0x94612884c90b51 0x2da110c5550441) (w 0x147417740b78566 0xdac05a838894db 0xee452840b58ac6 0xb8e2a982e28ac7)))) (q (q (q (w 0x29ee018808f0539 0x240226ac4d51345 0x262c43f4901883e 0x228c16380089317) (w 0xbdc1988a649147 0x276a532c4a5103a 0x161c35342b7856e 0x1a1c33e864f126a)) (q (w 0x19f650d84488c9f 0x2ea4edc5eb0af9 0x14f427b4a1b8006 0xb344b144f793aa) (w 0x26344d3853b058e 0x15a41d985e10862 0x14840e7850c950b 0x1aec42a86a6839f))) (q (q (w 0x2a2620f879a950f 0x130c42cc4af10b1 0x7f60fe879e9517 0x14a236dc5570db5) (w 0x193c15541cf839e 0x193e46588550557 0x107c06486b9104d 0x1e7e1a6897c8d73)) (q (w 0x23c1d283dd0aa1 0x133c0f243dd8116 0x133e317845e83cb 0xe82317c5711179) (w 0x25f62b483b106ce 0x11ea45cc3431171 0x2072547c56f054e 0x2a6e2b982cd08ea))))))) (q (q (q (q (q (q (w 0x126a547c5dd151d 0xd6c29883a1057a 0x11d40e184aa8937 0x141c2858573059a) (w 0x17e02f89888a0f 0x2712298c2b305cd 0xb2c17442d585aa 0x22ac289498980b6)) (q (w 0x24dc045829c9157 0xb524e2c97d13be 0xcac13540db81b6 0x16042df8897036e) (w 0xd4216ac6590cf2 0x2c50d432b8bf6 0xe1401983e28b7f 0x277e29d83e28067))) (q (q (w 0x28ca50dc59112c5 0x176c4b44a338aae 0x6840e388fc92d3 0xa620d0c58b0ba2) (w 0xd9c1d889b3138a 0x125645a8494838f 0x245a45ac5811209 0x70405788f991f2)) (q (w 0x241635e888d0d8e 0x1e3225dc4750975 0xb74110473d8e7a 0x11d40b681730956) (w 0x29c52942dd8ace 0x17342c989e094a7 0x107c32949e18a4e 0x1ccc051874a8ca7)))) (q (q (q (w 0xdc413047338f2e 0x16561b885948f2f 0x13e60df80af09f1 0x1d0215cc2b90909) (w 0x6fe3bd878d037e 0xae254ec35d0a45 0x2843fb42b98abe 0x16fc1c54aa18fd2)) (q (w 0x2cc3ee4aa586d2 0xb0c3258130954f 0x28de0518a368c97 0x82a4d6c55f1359) (w 0x225a098c2090262 0x1a620dbc827036e 0x16ca554c401080e 0x177435945b38aa6))) (q (q (w 0x111e2f284468d67 0x13da205c4090815 0x10cc53944f78bbe 0x4d609a8a7a94e7) (w 0x962092c3c50249 0x101c44342598ab6 0x23be2af88ee910f 0x97244ec3bb1139)) (q (w 0x159c252425d8b22 0x3e613780f8894b 0x2802137c36d148d 0xb4c369436d877e) (w 0x13e612784f88da7 0x135a325c03f0c95 0xc1c35a44d78192 0x1aae05286aa860f))))) (q (q (q (q (w 0xb5235ac56714c9 0x6643dc42d590b6 0x13e43a047fb8ff6 0x291e29187409403) (w 0x12dc25a82330f61 0x12d650087708467 0x23c20f2c2af03c9 0x16041e344b791b2)) (q (w 0x1ec6127885e8ee3 0x224a245c2b50915 0xe5242fc57308ea 0xa5606489ab052a) (w 0x14323b0c42d0ec1 0x229419b84b902fa 0x279c1b6817511e2 0x22741a983bd13aa))) (q (q (w 0x224e44285470aae 0x233246cc93f0cc5 0x8a43e8410b8216 0x12f249fc78d119b) (w 0x2682500c2e50632 0x226a532c3690802 0x1b1c3294a7b8932 0x1742329c62b0c6a)) (q (w 0x207a555c591087e 0x1b12466c78d119a 0x1a0c154464d8c9a 0xaa618286551162) (w 0xc7450681751149 0x15544f143058632 0x7f60fe87928d07 0xb940b983170911)))) (q (q (q (w 0x11ca362c2af0626 0x1e4e2a68a0b0052 0x26e04d80990aa1 0x9723b6c5fb0ed9) (w 0xc743a7425d8bce 0x11143424aad890a 0x28e2557c57101ba 0xbfc50d4ab186d6)) (q (w 0xc0e18188a29437 0x7f2057c0af13e1 0xd4c540421f843e 0x9bc520800e93e3) (w 0x15b42c885d084df 0xfce1f987ea9483 0x1a9a37ec4410df9 0x14b4483452b8a56))) (q (q (w 0x1af4446824f122e 0x1e223f5c3f108be 0x88c0fe49078452 0x126624c87ca9503) (w 0xb3429e821712b1 0x17e411489e90952 0xdea254c5690786 0x2ac5224ab387e2)) (q (w 0x82c12a8802948b 0x32452f824d1512 0xd741f881e1135e 0x1a6c35281c102c6) (w 0x1dcc12ac0ab10a2 0x200e10b82290efa 0x8a440188291199 0x271a401c2290ef6)))))) (q (q (q (q (q (w 0xac44e184730062 0x29ec1cc49c7877e 0x7da544c6b10e32 0x15235bc1e10d6e) (w 0x27c33380e90242 0x50c306896f0c3e 0x18d40e086b70282 0x82c13482671512)) (q (w 0x7843c2841f14be 0x97c35b40558192 0xd94415858904d2 0x58c46089130e32) (w 0x107c02a86690cda 0x24ba02ac0c90f0a 0x1e0c02a82c102b2 0x1ddc20f87730f02))) (q (q (w 0x85c36d8a3d0f1e 0x24cc2a28547138e 0x241c11488030bee 0x8a43be8a8103de) (w 0x1dcc0f081be80ab 0x1542b185d502b3 0x17dc5408229042e 0x17543be4055920e)) (q (w 0x1542dd41bf8ef6 0xc740e740558456 0x7140238a0c84bf 0x1582306c3530de6) (w 0x13dc3c745618aaa 0x158450084930c1a 0x1e3a2b0c35308da 0x1dfc24985610862)))) (q (q (q (w 0x8a410e82290bee 0x8a451e878e843b 0x8764838055043a 0x1a441c983190965) (w 0xdec34d89751066 0x12ce23683e506ba 0x1054254825f0d21 0x124c1eb83530bee)) (q (w 0x1ea439284b284bf 0x12ce23681ef080e 0x186425989750d21 0x11b420b83d704be) (w 0x1eb41f783530926 0x85c10e85b70bee 0x2a0448380550456 0x12dc19b873484bf))) (q (q (w 0x102430682e506da 0xd4c23683d70db6 0x1e6a1b6c4930786 0x25d416244b38156) (w 0xf5c1f284170966 0xf0c2fb835308da 0x17dc1b680c90926 0x23643d842c58452)) (q (w 0x1c7c3a480a30236 0x14a402881df0966 0xc6418e893f141a 0x32416287b3080e) (w 0xf94249841703c2 0xf0c2fb835308da 0x46c0798242858b 0x1c8429d85410c82))))) (q (q (q (q (w 0xa2c0eb89d50cc6 0x93c3d8828703be 0x1d2c3998529039e 0xbdc3d9831d127e) (w 0xd4c23683e503de 0x3ce3b383c30bee 0xb1407989750d15 0x11b41eb81e10b6e)) (q (w 0x124c1e185f706a6 0x73c18e830281e7 0x1a0c25485d51402 0x11b41eb80f3082a) (w 0x17dc1e183530926 0x8a412f877f0b6e 0x2a0448380550b76 0xf8202ac21d0456))) (q (q (w 0x1afc48640f38ac6 0x6fc30a87730e82 0x16c41f284090efe 0x24cc51e828d0a86) (w 0x17dc08c80f30ef6 0x3ce10b85530ac6 0x1df43b982550ef5 0xd7452341bf8efe)) (q (w 0x1dcc0f0877b0efa 0x1540798158839f 0x210c3bf4159842e 0x1ec433186331242) (w 0x1df40f087410146 0x175410b878d0ee6 0x17dc02a80f302b2 0x2a0411585bb0452)))) (q (q (q (w 0x2812079c90700ab 0x27dc2c741598e4e 0x55c0d581b883af 0x6ae13481b109e2) (w 0x281a0d8c0f31031 0x6d20dcc56f0876 0x35c2e941b5880e 0x87616582e483bf)) (q (w 0xbba0f1c1e314d1 0x1a8c52c4243804e 0xeec0da425f83fa 0xfc41fc8748836b) (w 0xa2e01382fc850f 0xa362fb85e30a15 0xd2162c5950025 0xee44e542cb89be))) (q (q (w 0x85c10d87748607 0x29021b6c9250633 0x21f41cc43e18856 0xee416686b48733) (w 0x47e08f88b489e3 0x28d2285c54d07a5 0x1f4c3e088510e1a 0x95446645418156)) (q (w 0x146c4b545618142 0x28bc0e1804505da 0x11d41b682050e86 0xab418a82e4808b) (w 0x16ee31981e68b2b 0x25f230cc5f713a9 0xe1230fc2d30886 0x199e2ab83670762)))))))))) (q (q (q (q (q (w 0x1aaa01ec03d0529 0x2844668747100e 0xa561b680c910ce 0x28c12785bb1219) (w 0x16ee3a3880707f2 0x297c105814503e9 0x784064866d0cc6 0x1f442dd81fc828b)) (q (w 0xdb414a85b9044a 0x1a2e1148295929e 0x112348ca2b0e85 0x8142b384a7047e) (w 0x116213847506da 0x15ea253c5011381 0x14f44ea450188de 0xdb410283b91206))) (q (q (w 0x83e10782208d47 0x240a355c7f91185 0xdb410283b90a16 0x1ade2dc873c8a17) (w 0x1bc20d0c5d90341 0xaa2ecc1fd0446 0xd143b2457f8afe 0x234434446bf8696)) (q (w 0xbaa344c34b068a 0x2352378c2d10ff2 0x6a412946f38012 0x1fc0cb806c8353) (w 0x3c530406d810a 0x12c1d141978026 0x186c27585c08097 0x26ec0254253926a)))) (q (q (q (w 0x83e23a820e8097 0x13ae3df80a10f81 0x17063e183b50f81 0x1df2379c00f0de5) (w 0x7bc0c6870d8772 0x1c7e44a80e30bb2 0x1f02390c3d7032d 0x38c2ec81ef031a)) (q (w 0x1c7c11483b9112a 0x7bc0c688ec8e3f 0x1c9644a80e30bb2 0x1d0c0b4825b02c9) (w 0xdb410283350a0a 0xdf20b2c5d903de 0x17b44ea425b944a 0x65a1bec71f0aa6))) (q (q (w 0x24e2282c405081a 0x187c28281c70e5e 0x6341be87c106ce 0x1c44a80e303de) (w 0x20041bec5d90e3e 0x96a1bec37d0f7e 0x8840aa820b0546 0x5943a1835b017e)) (q (w 0x78416986d30e0e 0x12ec23a837d0156 0x81421385ed045e 0x1c7c2ec81ef06da) (w 0x2644283889501c6 0x1f0438f85b30b72 0x7bc0c684270bda 0x22542ec871f01c6))))) (q (q (q (q (w 0x24e4030831282cb 0x36c1d080d70b1e 0x17b42a6822f074e 0x159c4ea84f1059a) (w 0x7bc071836d040a 0x1c7c2d985530bb2 0x59444a837d06ea 0x36e38f85b90e4a)) (q (w 0x1c7c2a9886513a9 0x25c40cb40db81b6 0xbb428d833112d6 0x217c36282dd02ba) (w 0x814166888106ee 0xf8a0b2c42706da 0xac41b8809b0822 0x36c2b3874f032e))) (q (q (w 0x172c2e289bf02ca 0xb743fd8475030e 0x109c2f1822f0aaa 0x17640f7836d040a) (w 0x26e003889501c6 0x26c1578a3f1231 0x8142f1822f05ba 0x7bc44a80e306da)) (q (w 0x54204dc4270bb2 0xabc107831704c6 0x1140be82cb006a 0x7bc04d85ff0452) (w 0x11d42aa80db0bb2 0x29b448c4035884e 0x186411782dd084e 0x7bc1b682050aaa)))) (q (q (w 0x11644a80e30bb2 0x26e16c851b1245 0x13ec107c1eb0589 0x26c355867b0022) (w 0x8bc0cc872b008a 0xd430c81e503a2 0x159c2aa8475084e 0x17640f780e3040a)) (w 0x1ac89506da 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(3,163),(4,119860593524869),(6,26297272838395678129823769),(7,119860593524871),(9,119860593524883),(10,5192923324204827137579403676155928),(16,418872699906048006),(18,7674638256168252850309),(21,118761216065669),(22,66800826099900788803485832),(23,98967322140813),(25,2787925302296982284059550938786404027631575174),(26,1121523316178026712),(30,465523892287816603229916375061190051831817),(37,609136322985817104542550376616),(42,136905372475504),(47,950348592085876873),(50,1139534415212847257),(52,7674638256168252801037),(54,62871669612198455084646532),(58,68010157747887788702957702),(65,7674714826158011170956),(67,118211795673183),(75,1121527164602957921),(76,100067639189659),(80,16979255381),(84,13023815693936053395461),(86,11363649242107862032389),(87,11363757346091440709661),(88,8892267488468502978696),(90,990910679572979859),(91,9002984002601855688837),(94,4381525419301992256451824401318020),(101,5152323842374044700657576276394134),(102,25994340335139282386731012),(108,999917878961954963),(109,16980582631),(111,1117010917370028164),(120,138554573168781),(121,16711688304),(124,1139516821147631763),(126,9445872500154973249752),(128,9445602263833277620257),(133,77077323008161510292185249),(134,628941247698974383220416757902),(143,38388006895683748143276049),(145,106113677393944),(146,140752589545625),(151,30225580658762184805892100),(152,93702598165046504173256710),(153,125909249466501),(154,896314743211597958),(155,135255433986211),(156,124804368744580),(157,9187577559523090243800),(162,8681183309035657821822893972201492),(168,810742502202318980),(169,1026919682631049348),(172,38388006895661207014055961),(173,3689691126247949647876),(177,3547447),(178,1121523316177961175),(179,1035927981531652230),(183,16644579380),(189,37480611401557445557133340),(191,138551351550132),(193,105565801316527),(194,1040433780048076967),(195,1148554810150936802),(196,102266259734690),(197,13577312605488242360365),(198,9335092931777203462169),(200,11363685274753373192237),(201,13134550210374361653293),(203,14631420108),(205,9408979020804116955332),(208,631425893781221133864861925538),(209,1031443076219043987),(212,571966685123701180777510469657),(213,8620910540316525224013882622099503),(214,9445818456959444811989),(216,16107708528),(218,123709353992340),(219,1720444885033271343),(220,1148538315999994006),(221,11363577185613537116185),(223,554661822953438980568051523609),(224,3547445),(226,1035950524204638342),(227,9187478468785342161058),(229,76775866424604137023193254),(231,7896161326735524077621),(232,1108018014988288207),(235,123709487726724),(239,123709488226451),(241,15385134050510213914643),(242,1099010815733571789),(243,15790975927630359339028),(244,9224227824150620070042),(246,837769598330101906),(248,1866130252360779871084523250941964),(249,37783101291044111051563044),(252,37782326446705681499455508),(254,1474612),(255,102266796662933),(257,136903560208470),(259,1008875042450939989),(262,999887088206897294),(263,74357940935334443680751763),(264,77380661420849020725026967),(265,1022576859608056048777141886980),(268,762659319474357768217977626628),(270,972891882614456455),(271,12953395252),(275,1581209),(281,1878101112252096594),(283,945882304302671851153596530734),(284,155039394127890),(285,1148557008100139191),(287,1144046262788087982),(288,9076897086833086128283),(289,972891881875873925),(296,14020088508101261893661),(297,539028372989374369486206884551102074175520),(298,37782510923167361879416857),(299,56497869158019043824780075127055523860),(300,139103590695117),(302,1148541614736023735),(303,116560312344597),(304,74357940935342691024781490),(310,1765480327390117934),(311,74357239914028594649202823),(313,77078356174452272879616054),(315,106115691282594),(316,1148524020670759074),(318,1148522920622260386),(319,77380661402831873436385442),(320,14020088513048594579485),(321,9408956502255955804353),(322,9445881521099734130863),(323,116556621946973),(325,7637681711578803675270),(326,9482747981599390310574),(328,633901772974235573491680477344),(330,75262716581912583361716249),(331,32039670540121858879045636),(332,1121517267924459668),(333,887298196832829572),(334,896305396087570564),(335,950348591616016516),(336,1335320),(339,9408979014204631015586),(340,4237311746851006945207732484035279731477020676),(341,285879038751113741322322270426359037289875089757143106),(347,8449622214436684669076),(348,8707894651365021622478),(349,1026937276964839556),(353,1468229558850871302),(362,63473212974262819592171896764212158518),(363,1035945575865442438),(365,66498779337645340180627590),(367,12987016787981905371153),(369,16980549732),(372,1031441426616467592),(378,15053020595190753755202),(380,923326993851793540),(382,932334193106534532),(384,986377388634980484),(385,1121523315238273160),(386,77380144799411221875499177),(387,2515281262251981731508037960089628),(396,2039991),(399,9187451443338951557268),(402,13577312604388730724423),(403,115465402853049207104331808),(405,72846082639509208333557920),(420,9445818456959310561487),(424,77380144799408472895103136),(434,1540282755445891091),(438,2039862),(441,127008694296791),(443,130857387729111),(444,6896281739058667973788143892611076),(447,1866192158128120523177374324523020),(451,990910679573102740),(454,5132036482521614609740739795910808),(455,1396149973036736534),(460,29319919527919614054105110),(462,1878069769794920477),(465,999917878962077846),(468,140202229817479),(470,76472860093849494552248466),(475,12953501750),(483,14020088513050473963612),(484,633902378470275652120437309614),(485,1153060607929000143),(487,1531276106215890964),(489,1040450275608510614),(490,124826092304153396034289690),(494,4990076945549871644891738849583251),(495,633901773896676373164203933905),(496,9445881510652964200638),(499,279808000370424893023302664236),(502,14020088513048997437500),(503,1121515616441466934),(505,9298113844446847803421),(511,2515281262251981731506388558430236),(513,1581239),(517,1139534415615606868),(520,138553499295956),(522,1153045214095073440),(524,119687567288493311217205314),(547,140203907473601),(548,1783483730447679532),(552,136902083944472),(564,5132053817309163456364207484223657),(569,125909249728676),(571,15436906723),(572,16711680024),(573,9445881522749001294014),(574,1148555360443572417),(575,1153058410315161825),(576,279807698323500494243930701892),(577,9076770979996205637767),(580,129757741613220),(581,1099004218327728261),(582,9003074083390563582116),(583,1823994134176776196),(585,1121528813467713696),(586,631424986791600399434116333730),(588,6936898554770341732061924385153049),(589,7261711771709979369254528056352851),(590,9445746394417134698689),(591,3837386685925652897799),(592,15385147558008749203476),(594,1121527164602958022),(595,9445881510652964102334),(596,1121523315909517505),(598,16644120592),(600,309519165997544756919495245870),(601,28413151353713248545480726),(602,98967321813077),(603,77380550699847784177729733),(604,1135037413527748780),(606,8412688191693260423366),(607,27808430166941764950343700),(610,111225344864159682825822285),(613,37783433336941040001228877),(615,29319845686869884097708052),(618,1153054009516753069),(619,28412966742131483441569812),(621,1135039063399366860),(622,633901773896676373164203933900),(623,1135039063399170220),(624,1144045712428294318),(628,108203030288100962167349295),(629,139102583947456),(631,14093884496543895789647),(634,9408965512754617868478),(635,1148554810352263384),(636,68725181423645),(638,9408956502806651158732),(639,1148554810553671896),(640,1121523308258156641),(641,9445872500154771898576),(642,139103053717710),(644,1080995317645164718),(645,1121523315238043798),(646,1144045712428351662),(648,50779496659325337135890457),(651,262460819450183652363227676676),(657,4612068869479248314397),(661,945894393560867997995703713862),(664,7969952820925654171781),(665,77380587498748243787415740),(667,1387212592636002324),(672,5152261935697389953410177455005721),(677,26296350433634148407255060),(679,37783433354950489835978772),(684,1121523316177084485),(688,3579060210200169848857),(689,139104932995287),(700,136354543165644),(701,1121523315975774305),(703,1013429777422925957),(708,1720444882952609847),(711,9798992004),(714,995414279200547014),(715,15200680126069894455316),(725,18135842874288826065534996),(726,1031443075212312709),(727,92369177976853),(730,11363577188362450542617),(732,140204713124056),(733,58033051464417624075968537),(734,4686022490505305563183),(735,98966248267911),(736,1121515617112555606),(739,5213203264276220065956782671282351),(740,77682892848727232232439986),(745,123709488226454),(746,140754200223957),(747,9445872500154771898528),(748,2039860),(759,124809201172684),(769,1751936540138848260),(770,9076811516241478590614),(771,1769950938648330244),(772,1787965337157812228),(773,139654688219262),(774,5192893615155299848918823073276064),(775,1769972931565568044),(776,1842008532686258180),(777,1661881595122647120),(778,1144031964371361887),(779,105559626588245),(780,9187577559523090170049),(781,14610298737421724516418),(782,14020088513050473570349),(784,12987070831177568067609),(787,81304430810679363213336642),(788,4685909893919564873760),(791,77077913330981370322059426),(793,3514649),(794,3547417),(795,3219739),(800,3514653),(801,3547421),(803,1787984030600568836),(805,459410047710519335),(806,262470492258846274375257702404),(807,37726427264749947154101270990001396369246539841602),(808,3481969),(809,10367642179909597126688),(810,1819512527466643500),(811,1842030525603495980),(812,14942340130748496445506),(814,16644497577),(815,14647012062339038109700),(818,279807698323500492044639010848),(819,1121517267924459716),(821,3449143),(823,1157565308677881968),(824,28412966809682178847457300),(825,119688268305299409180672066),(827,4649056922774018572332),(829,105562915258500),(830,487302628465918862921509093492559708536876),(831,37782916796576829731733536),(832,9445746397716005167311),(833,1121528813736173783),(834,1108007568553975958),(836,8302016733900568805522),(837,9187239726320125141017),(838,8486475169086804394118),(839,1878068121400131634),(840,846826251026898296331381170198),(841,18135916674775919785852948),(842,1035908187637710950),(843,1085493419378909320),(844,136354073264332),(846,16711688216),(847,1121526064957112516),(848,1540300897656692758),(849,1153058409308414120),(851,14093884496544566927454),(853,9076838540038333137031),(854,633901773675297423283573186764),(855,26296424243129542303227924),(857,1148557007093506231),(858,5152348606011161006644280237392070),(859,1148554808673665048),(860,38388006895679900456771609),(863,123709689569472),(865,3514721),(868,8449626720235536687237),(870,3416421),(871,3449189),(872,65289927291495658212737160),(874,3121511),(876,3449191),(877,140754200355029),(880,139104865656928),(881,3579051200253008257049),(884,92365486563353),(885,27808430103891370167156756),(886,15237433991081509568537),(888,9076838540038333038727),(889,981900731069595794),(890,123314603042287727034376258),(891,1396149973036507155),(892,1108009217821393103),(893,633902378470248625024578281678),(894,1148554259388358860),(896,1013428126947508360),(897,140204712845505),(902,136903761657942),(903,1148536666665402575),(912,122610379243724),(919,1139529467276443853),(920,1139537711398584407),(922,119860593524904),(924,37782510923150869070585881),(927,13245334269153927553118),(930,210023767433310),(934,136347830951989),(939,8523409190731657134287),(940,2576128490155799620174094440783916),(941,136354408882380),(943,16711680054),(944,9445746396066469290144),(945,13208440776058035019846),(946,119860593524928),(949,9408979023552426025150),(950,1085491220020109505),(952,14020097521898996146268),(955,67),(956,122060287959175),(963,114859316620751259287593005),(968,9076811514592278274246),(969,69218862436280206116585609),(970,17614238568165740544017971682778382365),(971,74357940935342691024519315),(972,1720444882952527919),(974,14905446626656480772125),(975,1153054011127603376),(976,999917878961578119),(977,1139547059999383758),(979,14020097521898996146236),(981,3579060196456274501661),(983,9445746394417000456352),(984,11363757328498918924313),(988,7969723103255637049476),(990,1711436584052031547),(997,103367843486942513972305945),(1002,972894631594729605),(1003,9150557956290641444996),(1004,122609976475774),(1006,136349240836228),(1010,1040455223477985427),(1013,37782510914157413711216669),(1014,14020088513050473963580),(1017,9445872513900143747260),(1018,136347831246941),(1027,105559626096665),(1032,421971072473048145111643598972307040837654),(1034,1000348642941646050462498267156),(1035,136345951674393),(1037,1153054011731746992),(1038,76775866424604137023455430),(1041,84633957394981598468972564),(1042,12618036870511105556559),(1043,1720444885033271358),(1044,139102583947432),(1046,1153058410315161816),(1047,16644579382),(1048,127008761372838),(1049,3383639),(1050,3383607),(1051,9335137994715808047252),(1052,18740379584583234373206036),(1053,25691961310803128658108438),(1054,3416445),(1055,1589839395187032124),(1056,37783433323428041827393568),(1057,84628386433217747979804692),(1058,14093884498193834369086),(1059,1139531116745236676),(1060,51510140682737881346405993740125839382),(1061,29319661129369800717606937),(1062,129757741392005),(1063,9445881522748330311893),(1065,9408839395470833500310),(1066,3383679),(1067,3137917),(1068,13134590746619634556996),(1069,210015244607582),(1070,309521886228302930912586989648),(1071,127008962699430),(1072,810731505945059460),(1073,153),(1075,14564196436),(1076,14563311640),(1077,9408979022452780179644),(1078,8302021240249378193558),(1079,127008023158934),(1080,16644317280),(1081,2531613),(1082,1860053722890649650),(1083,2039961),(1084,141304358969468),(1085,9408979025203170083004),(1087,38387896273767753061204000),(1089,1153060609539883224),(1090,1153058410315129045),(1091,1153045214564884685),(1092,3449141),(1093,17248010364),(1094,3416405),(1095,29319919527918515347783700),(1096,1720444884026351671),(1097,42540448221153679781656253800086290601),(1098,24),(1099,1720444885033402462),(1100,3449173),(1101,115465033918161135642271766),(1102,1099002018432434381),(1103,1720444885033402430),(1104,42540427881791579919349884147113296024),(1105,981902929958592674),(1106,1153054011597529264),(1107,32040297616812779986280454),(1108,314473646385435442613838397520),(1109,13245271212161739063376),(1110,16980549716),(1111,26297162157928486757777430),(1112,262470492037476332793191841836),(1113,9445881521098123124919),(1115,314473646274736963223181254703),(1116,106389641527148872808505361),(1117,1148541612990840974),(1118,77078097884006443927306402),(1119,14093884491596093440062),(1120,3416373),(1122,2793781),(1123,38388006967746293205270608),(1124,3514709),(1125,3383655),(1126,2064508),(1127,1148557009174118593),(1129,7010483406423381401742),(1131,1040450275608494216),(1133,136355616866513),(1134,703187724824897537175839735820),(1135,1860016886029533206),(1136,3121461),(1137,37783433305389451108917273),(1138,1085491219751551112),(1139,1391681012522254396),(1140,1099010815599329485),(1141,14020097521897922011165),(1142,16711860310),(1143,1031445275242807449),(1144,77380550699847784177729740),(1145,69218973125743050730143876),(1146,138553499295951),(1147,8276094662233603991441753449431069),(1148,841892317581220102634742194196),(1149,3449175),(1150,9445881522749001547998),(1151,3137847),(1152,38388006895682650913603616),(1153,9187519004480523124904),(1154,13023838211936069525533),(1156,14093884491596093415511),(1157,1031441426616098952),(1158,84628017354219986402648089),(1159,1031448024491663524),(1160,1396149973036736550),(1161,3514711),(1162,28412966863738020437475350),(1163,12544222866021097578525),(1165,15089733919008555704326),(1166,16711491636),(1167,15369674915),(1168,15100870817),(1170,16711598134),(1171,118761216049287),(1172,132505782591621),(1173,9445818463005819134151),(1174,12544200349122673680409),(1176,1026926276546273389),(1177,140754200477909),(1178,119688342092277903713206338),(1179,1121518367436087446),(1180,122609976574144),(1181,136903761657940),(1182,12618036868861837647879),(1183,16913473660),(1184,16711843924),(1185,12987016787982039588881),(1186,29319919473846178935898120),(1187,972891881876037797),(1188,1720444884026613847),(1189,4949474988139360190908788021829652),(1190,114860497212360430753120276),(1191,17047691390),(1192,118211795656837),(1193,1108004270019068111),(1194,8412688191692588777604),(1195,1945608371512672288),(1196,74357461319984127709347974),(1197,1085486270740832391),(1198,29319919527918515213860884),(1199,72543814291113554859917448),(1200,972894630655205523),(1201,633902378359595187678180262094),(1202,7969930297429825085575),(1203,8818579613909079687364),(1204,1148557009375371469),(1206,15385147554161934704665),(1207,3456759802610970293228846808983953707041439748),(1208,1148538315999994054),(1209,12544240884268098854917),(1210,1153045214162182304),(1211,76473782561672966145056988),(1212,9335065929974743072916),(1213,9445872513900143747292),(1214,1121518367436087494),(1215,4612122917624860639254),(1216,14056855885013754445856),(1217,37782510954692559136620573),(1218,6678514081137148731528),(1219,17249050865),(1220,8449568166842706763911),(1221,314470019017617731374681423894),(1222,1148554810553540823),(1223,9076770979996407218326),(1224,1121527164602982497),(1225,12544200348022960726041),(1226,9076811516241478590662),(1227,1121523315238371524),(1228,125908847091925),(1229,1148557009912316094),(1230,1148555360644874433),(1231,9003042553245705347282),(1232,1031448024491663570),(1233,1153054011597365424),(1234,13134590746619634556964),(1235,1103503968993730758),(1236,9445818456959444770976),(1237,12617964804669589348377),(1238,75566940564456010818404530),(1239,1387141674270367764),(1240,9003002018649834406021),(1241,9187469459386929922181),(1242,3579051193653321211926),(1243,102770058275970783923052564),(1244,12544222866020157857817),(1246,10330559516384881221654),(1247,140203236540623),(1249,1031443076219551892),(1250,75263823593770421912248452),(1252,1153061708313141438),(1254,127008962683044),(1255,129757741752484),(1256,9076770979996205965462),(1257,125908376821907),(1258,1153058410180960472),(1259,9002984002601856114836),(1260,1121523315238346888),(1261,9335174032860554993880),(1262,9076798002144061571207),(1263,9039904516195934159002),(1264,5192928282312693481392688195772578),(1265,1121530463808921815),(1266,37783433305411991298613273),(1267,1085491219550224520),(1268,1153058409308422279),(1269,9372031483412244439205),(1270,1121526065091354837),(1271,139102651064525),(1272,5192893615155299817392524962046121),(1273,9002997515050206584980),(1274,37783433354946639397535773),(1275,15101255815),(1276,5192893614550836907584111668412592),(1277,9445872500154771898583),(1278,56497869158021764166160151371535556628),(1279,1153061708514320560),(1280,8412710711890688999622),(1281,1085493418707820751),(1282,11363757328497979400217),(1283,9076798003793396162710),(1284,500914421643819640010504582637496452988972),(1285,8449559153044570308740),(1286,1085491219751534728),(1287,136349240860804),(1288,1148557009375502556),(1289,9335065929974743187652),(1290,9445872508951536042180),(1291,105565330792471),(1292,1153058410180837591),(1293,77380661402831324217852123),(1294,15237433991081509568534),(1295,972894630789054597),(1296,38388006954232195318513696),(1297,15237433991081979469849),(1299,131957436235919),(1300,8117540287063797563573),(1302,125908511531156),(1304,14094316844858177626215),(1305,1121517267790217412),(1306,14093884498193632993367),(1307,10330415388002196004872),(1308,1031445275242807444),(1309,1148554810553467073),(1310,140204444393665),(1313,1148557009173881015),(1314,4612122914324513988633),(1316,11363649242107861958661),(1317,2576128491667288936085707345477676),(1318,14093884498193834295375),(1319,1022438075987951764),(1320,1139547611097399511),(1321,14499438108649850052614),(1322,1085498366040055973),(1323,9445872508951535943856),(1325,120960574496901),(1326,8117540287063663362181),(1327,11437373172956055117849),(1329,123709689569486),(1330,125909182669013),(1331,15089828501747556081668),(1333,2080894),(1335,1711436585125765173),(1336,14093884498193834369118),(1337,123709488275639),(1338,1261083213888143380),(1339,9076901588234093125782),(1340,115465033918169381509677135),(1341,7748727257969004527485739950465046),(1342,1139543212245418148),(1343,633902378359595182179548192902),(1344,16711688244),(1345,3910993502292410744876),(1346,1148554810285105367),(1347,13023973340269412933726),(1349,13134644792563942072388),(1350,136345952165973),(1351,77078356084376432981581986),(1352,136347831214165),(1353,1157562008867946598),(1354,132506520756388),(1355,1148554810553540824),(1356,227806659927573427674333478929),(1357,9372026980363983839438),(1358,4612077878327770497053),(1359,76171329727819427079618756),(1360,139104865665236),(1361,135805055565988),(1362,604180935829842289425464361095),(1363,9150544411403207360644),(1364,1117016417478811854),(1365,1153061708849963198),(1366,76171329727819428086390980),(1367,140202162692279),(1368,1031445275242299539),(1369,12544348973407935283220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c3e088070351 0x22541b6838907ca 0x11627b894f0c32 0x201c064841f0ce1) (w 0x2743e1809b8f82 0xdb415e82cd008a 0x253c30c8371112a 0x146c176404589ee)) (q (w 0x11425284ab02da 0xdb41028619045e 0x17640f7889501c6 0x43a022c56713aa) (w 0x5fc0d2807b00f2 0xbb44af8099012a 0x5ac0c285e30b92 0x25642e5816902da))) (q (q (w 0x81425284ab103a 0x36c1b685d903de 0xdc400589d50ace 0x1a2c3e14079808a) (w 0x17fc2db807b8f82 0x7bc0718205045e 0x36c44a836d0bb2 0x5ae04588d282d3)) (q (w 0xe244f983d70225 0x25c11f81c902d6 0x178c144828f0efe 0x1e416681690452) (w 0x36c15d804509b6 0x83c00289d5006a 0x1600983710ace 0x28cc1c581ff0f2d)))) (q (q (q (w 0xdc42b3836d040a 0x22542a087be808b 0x1e62ec80db119a 0x5a62db82950f81) (w 0xc0a03cc89500f2 0x1e20b5c83102da 0x5ac0c2c7c30af6 0x38c1b68205045e)) (q (w 0x5ae2ec81ef112a 0x43408980950b8d 0x25c14681c901f6 0x36c2f183710ace) (w 0xa3c35a89030efe 0x186411485e30512 0x83c002804502d6 0xd41b682050026))) (q (q (w 0x26ca002c9d50ace 0xa32022c36904c2 0x3843bf80970196 0xa3c40e890305a2) (w 0x186411485e30512 0x2254071836d040a 0x32e00289d50ace 0x25c203cc0790f85)) (q (w 0x61c2718079059a 0x129428d84bc81f7 0x4341668184821b 0xaec00480fb0bfe) (w 0x275401a80db02d6 0xdb410280cb045e 0x225407185d903de 0x5dc03e811081f7))))) (q (q (q (q (w 0x1f628d84a306b2 0xc403e80970f85 0x2640f6823d07ae 0xbbc1b48a330716) (w 0x18400482b3008a 0xb3416880e10cf6 0x32c117800513aa 0x17640f7836d040a)) (q (w 0x3ec44a80e30ace 0x5b450f87b8808b 0x11409b84ab02c2 0x14065822f01f6) (w 0x2254071836d040a 0x162b385d903de 0x8a419886ab12b1 0x26fc16485ff094a))) (q (q (w 0x159c4ea800503a2 0x1606d836d040a 0xa3411489e912b1 0x12ac0e1836d040a) (w 0x1bc2022c4a50ace 0x12aa03ec0030576 0x1f44ac809982da 0x81401a80050aae)) (q (w 0xe82065c56706da 0x25540048079087a 0xcc402289590196 0x81425284bd09c6) (w 0x155c03e853f06da 0xd62b38035000a 0x3a40d7803b114d 0x1ac40b18635071e)))) (q (q (q (w 0xe5c457824d0492 0x324055835d001a 0x7843f787fd0fc2 0xee11481be801b) (w 0x3410282550f7e 0xaf416680db119a 0x12441b688950bb2 0x1e601d87c0808b)) (q (w 0xd416688cd008a 0x176410280050aae 0x1606d889506da 0xdb42ec820500f1) (w 0xd606d88cd112a 0x22541b682050075 0x11606d88cd0bb2 0x1143e182550f7d))) (q (q (w 0x233444a836d0bb2 0xbaa01ac03501b6 0x1b1c151863514ea 0x254a022c45512ba) (w 0x10f42f740798ace 0x159c16683a100f2 0x1ec44a407d8a9a 0x253c2f1822f00f7)) (q (w 0x2254071836d040a 0x1f02065c5d903de 0x22541b687c30b76 0x78428840e18bb2) (w 0x160444a836d0bb2 0x8a4065877f01f7 0x14f44ea807d01c2 0x1606d893f000a)))))) (q (q (q (q (q (w 0x276203ec0db1199 0x614065c83102da 0x265a070c53d0aae 0x4361568667062a) (w 0x38611480e10009 0x23c04d85c9129d 0xaf41b589d7013a 0x5b403084ab0cf6)) (q (w 0x3844ea889506da 0x61415686f1012e 0x159c00282290196 0xd340b485fe811f) (w 0x614156808f05de 0x1406d88950196 0x23e07089d50452 0x165415e809b00f5))) (q (q (w 0x4344eb8a33013a 0x1444a836d055a 0x4e203dc0e10452 0xf4c030805b01ae) (w 0x153403d803513b2 0x8a43e1808f000a 0x23e11487c280f7 0x253a04bc07b0efd)) (q (w 0x1ec01a8a3d01f6 0x11201ac07d012e 0xcec12f8749050e 0x35c47182f90056) (w 0x10c20b894f0b02 0x12c08685e3017e 0xb34351850b13b2 0x8142b38007006a)))) (q (q (q (w 0xdb42ec81e103de 0x1ec03e8005112a 0xdb4102822f012e 0x38c03d85d903de) (w 0x148c3a34005912a 0x1efc3e0803586ba 0xdb42ec804583c2 0x27b2025c0db127e)) (q (w 0x1fb42d187c50982 0x1ec412781c10e16 0x4ec0f087cd0e8e 0x160444a85d906da) (w 0x24fc2ab8a97129e 0x12e02580db000a 0x4341b38079032d 0x4e203cc00506e6))) (q (q (w 0x8bc35a805b0fca 0xdb4102813b152e 0x17640f7889501c6 0x15fc0b2807912aa) (w 0x12c166800506e6 0x14f404c890280f7 0x15fc03c895500f6 0x12c166816506e6)) (q (w 0x141b682050ace 0x24fc0e785d88097 0x81436d84a901b6 0x12c2fc822906da) (w 0xec4334005800a 0x1abc2cd859d0b2e 0x19a441a8a530d1e 0xb0c23782090d0e))))) (q (q (q (q (w 0xaf419484ab0c96 0x159c2488397072a 0xf0c0f082050eee 0x1446683b9077e) (w 0x3240aa85d901b6 0x229a01dc36d112a 0x7dc4d781410492 0x4c40d7864914a6)) (q (w 0x1ac40b181c114be 0x7843bb84910076 0x3242ec80db119a 0x1a3a025c36d112a) (w 0x1a2c2c08a350a02 0x1aa4489877b0e2e 0x124400689ab04aa 0xefc1e1889503c2))) (q (q (w 0x36c00288cd0772 0x1aa2006c36d0bb2 0xfc01d804b0466 0x7bc1b68205001a) (w 0xee4476403b8bb2 0xfec01e403f800a 0xdec1e7823301d2 0x3240f782050156)) (q (w 0x107c345403d911a 0x244c01e87e10ef6 0x2454334866d0c66 0x324006803b0416) (w 0x17640f08491007e 0xefc1e1889506da 0x3606d8005119a 0xd743bd822910cd)))) (q (q (q (w 0x141df800d007e 0x82c0aa8690801b 0x1c64389816311f6 0x1a2c271841f146a) (w 0x1f843f1877b1322 0xefc1e185d903c2 0x3406d8005119a 0xee1b688950192)) (q (w 0x95401ec08f0efd 0xf0c44a836d0076 0x176406d8005119a 0x141dc874b0077) (w 0xe042ac85a0807f 0x198c0e088c90e16 0x7844a5813d03ee 0x155405583f106da))) (q (q (w 0x1f7c00687f108ea 0x1fbc2ec8895077e 0x1446683b90786 0x14b4559400d81b6) (w 0xec3f787df001a 0x28c3d886631192 0xefc1dc88cd007e 0x17640f080050786)) (q (w 0x1606d889506da 0x362d188e1135d 0x1aba01dc0a3049e 0x168a01fc0a3049e) (w 0x1aba025c24d0322 0x22143df407984ca 0x143c07985e10aca 0x28401a88cc80f7))))))) (q (q (q (q (q (q (w 0x78428780f300f6 0x174203dc22503fa 0x14ec29f807d8216 0x1704218898d1352) (w 0x17842b2844b0f82 0x1ee03d850f01e6 0x14ec218807d1351 0xc53f407d8a7e)) (q (w 0x259c50083050576 0x10e41a989e108c6 0x11fc27f853b00fa 0x1403d83ef0eba) (w 0x17842b288850896 0x2214022407b8436 0x1594114822503fa 0x24fc2f0807b150a))) (q (q (w 0x86c3d283c30b72 0x1afc4a340458452 0x1efc53282b1121e 0x16943e283e507fa) (w 0x93c388883d0f4e 0x7f43e3874714e2 0x16041e18229000a 0x105c112807b927e)) (q (w 0x1f3411480450fa6 0x50c154407d8452 0x22a442c8a6f064a 0x130c3b189a5116e) (w 0x1b6436684e50eee 0x187438a86510e26 0x29c4388883d0b02 0x1cbc26e408f895e)))) (q (q (q (w 0x2843df84091342 0x150c2a385690f82 0x17ac11483c30afa 0x143203ec07d0aa6) (w 0x279c0ba881b086e 0x16c42df8183038a 0xaea04bc4090712 0x25dc4bd8a0d09a6)) (q (w 0xb5c230800300b6 0x25c23483330c1a 0x15f42a185450a8e 0x8b4002855314a2) (w 0x25e2fa83c3044a 0x138204cc42d001d 0xc6c25b8529037a 0x28344728099055e))) (q (q (w 0xf0c2fa800500b6 0x143c079809706a6 0x4a04cc04500fa 0xc6c0c0829b085a) (w 0x5d440d88a50a1a 0x71447282e50056 0xd4c02280050132 0xf0c03e85f513c6)) (q (w 0x23940ba881a8133 0x26404dc333066e 0x26603e85f50786 0x6f40be84b91149) (w 0x12f447884e10197 0x10cc4b340db86a6 0x13840de88a50636 0x25c04c855501b6))))) (q (q (q (q (w 0x1142fa850f01e6 0x1f41a983c3000a 0x12dc0ba8a0c81c3 0x27e207dc3530a4e) (w 0x3ec28681bd01c2 0x1404d80990aaa 0x25c1a983c30bea 0x11403e850f01e6)) (q (w 0x3ec065850c8133 0xccc44e805b0d2e 0x17544498547038a 0x25c04c85571266) (w 0x17d402280050786 0x1f603e850f01e6 0x3f204bc22908a1 0x100445140998bd6))) (q (q (w 0x114305409b838e 0xdbc06b83a4808b 0x17ac50c84ea8197 0x24c401d40e18aa6) (w 0x93c47387b081f7 0x1e940f0874707fa 0x38449f85810436 0x11404b82290786)) (q (w 0x154c4ed40e1923a 0x8a407087be81fb 0x2274003809a81c3 0x26e2ab836712fa) (w 0x1abc26484c70eb1 0x93c051803b0846 0x1e943e6874700f6 0x25c0fe87c90f82)))) (q (q (q (w 0x1f404d821b0eee 0x8a402285810b32 0x101c20081970646 0x1d1a03dc22501c2) (w 0x3ee3d287cd01f6 0x2d41b581fd1342 0x1604030805b0b1e 0xbbc1b586888217)) (q (w 0x4361588a651342 0x42c08680fb1239 0x1c2c083c30436 0x11404b807b0452) (w 0x24ac472407b81c2 0x3942d380510982 0x198c0e086330e16 0x78412780a30f62))) (q (q (w 0x1e943a38a170eca 0xf9420081fd0f82 0x6b411288870232 0x1ec2fa849306a6) (w 0x11404b82290b02 0x38404d83c30436 0x1a040cb404580fa 0x17ac2048099110e)) (q (w 0x1f40708045127e 0x251c54a40458786 0x193a03dc34d055e 0xf1c42e86ff0682) (w 0x11c427284c3095e 0x232c3b1407d8b02 0x113445582aa8133 0x29c4277807d07ea)))))) (q (q (q (q (q (w 0x130c2c084af08e2 0x15a43c8407d89ca 0x157401983888137 0x152070c58d080a) (w 0x29dc2be40e58a1e 0x78447140fb8ad2 0x1b5c3b1410b83fa 0x7f415e8781073a)) (q (w 0x15a4111809b08fe 0xf0c2fc80050f06 0x1ca204dc0e50f12 0x211405e871112da) (w 0x44408782650082 0x3943c480050f06 0x2c3bd835d0e82 0x16bc54c40bd8006))) (q (q (w 0x2f405f80cf0e52 0x2f63bd835d0e82 0x22541ae80a51531 0x1df405e8075017e) (w 0xf644ce878f0136 0x1e343a0871b07b6 0xc5414883550e6a 0x25d4233846b07ca)) (q (w 0x1dec2fc81290786 0x1d041ce8a8080eb 0x20a43c68a710e22 0x105c21c84330f1e) (w 0x143c1877b00ea 0x1cd203ac0e50f12 0x25d403a87610f5e 0x1d62fc81290786)))) (q (q (q (w 0x286a04dc2fb0d59 0x2f600285650856 0x1e34067c2230969 0x436386893b0142) (w 0x1a7403a86e90efd 0x1dec2ab8a3a8223 0x42a098c10d019e 0x1dcc394858f12a2)) (q (w 0x277406e80d101ae 0x185449b856906ce 0x1d041fc887f082e 0x143c184e50efe) (w 0x4c4088878f0b02 0x1dec072878900ea 0x1dc2067c10d019e 0x286203ec07d10ae))) (q (q (w 0x1e342f68553021a 0x101404d40d1819e 0x211c158809a81af 0x1eac3a0409b8aa6) (w 0x1cd41568533048a 0x1dfc07285050136 0x7f410b877300ea 0x1df408685ed0446)) (q (w 0x33c3c680d11052 0x42e441878c8137 0x151c088c99f09b9 0x1e342a9810b0a86) (w 0x4c6296887e8217 0x107c064811d1315 0x4e62628758826f 0x1d0409b88770e51))))) (q (q (q (q (w 0x1e24272810b07ca 0x17b403a877f01ca 0x1e0c08682170ee6 0x3443be8829000a) (w 0x26c17b80cf0f1a 0x28c08e88388217 0x22543a082650192 0x42c3c7856508f6)) (q (w 0x7f4068877d0136 0x17b410b82230ee6 0x1d43bf80cf0f1a 0x142204dc78b00eb) (w 0x136c0be819f139a 0x1d6416a40cf89be 0x2ac12b40d1904e 0x436222827e8217))) (q (q (w 0x182209bc0750ee9 0x31c06184190032 0x39c075862111ba 0x79c31686bd0c82) (w 0x4ee1fc80a30942 0x5861a084c70cfd 0x2532092c1250815 0x41a0b2c6a50e16)) (q (w 0x5a61fe81650c86 0x2ea0b5c1ef03d9 0x2e40fe40bb83de 0x5b610081fc8173) (w 0x7f20a5c14b03f9 0x7bc118414f829e 0x5460f7815082eb 0x5fa0a9c1ef02a5)))) (q (q (q (w 0x1f540fe417d83de 0x6060f78a0a82ff 0x7f20c1c95103f9 0x4cc0fe418585b6) (w 0x61e0f7818c8267 0x22820c6c1ef0719 0x7bc398419183de 0x6960f788608333)) (q (w 0x7f20d4c1ef0759 0x28a40fe40b5816a 0x6fe4b081fc835b 0x2a92017c1ef005d) (w 0x7bc2df41c383de 0x73e0f787928393 0x7f20e8c1ef11e5 0x160447141ed930a))) (q (q (w 0x7f654f89c283df 0x7fe1dd82830f9d 0xd1423580451241 0x2f40cb84350776) (w 0x2f60ff85e1036a 0x1fa20ffc34514c5 0x20141f283fd1332 0x8062c087a70b4a)) (q (w 0xe2c078c0f10919 0x1f740a780b9006e 0x5040f94037837e 0x7840f740b9849a) (w 0xf5c18a86988283 0xfe44c088ea829f 0x130c41f88b883e7 0x236c1a788190e46)))))))) (q (q (q (q (q (q (q (w 0x7cc41081b90dfa 0x105c19d83f9023a 0x10a40ff41b9849e 0x1cec52d8aa683e7) (w 0x1d4c0f987ff0372 0xe1440288ad103e 0x53c0c28999070e 0xd9c1ba876f073e)) (q (w 0xebc17582c7059e 0x29743c881fe830b 0x1b543b141b98766 0xb3440482bd0402) (w 0x1da40e3880883e7 0x1a52100c3730852 0x14e41c4808b13ee 0x1d5c37c82c714ba))) (q (q (w 0xd9c1d985d3068a 0x83c1008196841f 0xab451988088403 0x163a107c3670402) (w 0x6e404582e70086 0x14e4107886f059a 0xd2c15681b5113a 0x6e61b383b30402)) (q (w 0x8061678965131d 0x207c410808f0f69 0xa72047c80f100a 0x38c52d80b30542) (w 0x2cc15082f8841f 0x69210bc0e314b6 0x6b421986050486 0x227429c8201042e)))) (q (q (q (w 0xecc1a582ad06ce 0x277c00441b5836a 0x18140d281091362 0x6d41b383b30df2) (w 0x4401980128013 0x69405d85d30746 0xecc29c85431362 0x2082008c1b506ce)) (q (w 0x93c0f987cf0506 0x201440f88190ea6 0x11f40ba40338766 0x26cc1a980328213) (w 0x22c0d284650352 0x444ca86050012 0x105c4cc83670766 0x2d42c7403393ee))) (q (q (w 0xecc4fb80330306 0x174c436800e8067 0x281a0bac2cf0766 0x174c00984290022) (w 0xecc00580b50116 0x26c43ee400b836a 0xd9c1d985390ad2 0x163a008c00b13ee)) (q (w 0x17f205ac9f70306 0xd4c084808f0362 0x26c423284670a76 0x2ec0d480091366) (w 0x2c2198011016a 0x26641b383b30066 0x1c02004c1b914e6 0x83c14d898f01da))))) (q (q (q (q (w 0x6d41b383b304de 0x38c15080b314b6 0xa6c06981748017 0xa840058539070a) (w 0xecc0718a5b0166 0x2600481b506ce 0xe1c15982990fb9 0x241c4853904de)) (q (w 0x2e1d981b506ce 0x10a4503809307c5 0x14ec37c800b0026 0x6d400483890a72) (w 0x4a004c3670766 0x24203840103be 0xb9c3d0828a8017 0x6c43e640118706))) (q (q (w 0xe2c15981d68027 0x228c21789a70022 0xecc003819703fe 0x24203840106ce) (w 0x10ec2e640098016 0x2332005c56f0b22 0x93c14040118142 0x230444689b68067)) (q (w 0x24e2a9887a811f 0xc7c018819f02a1 0x15142a38aa30d3e 0x2d60a584888167) (w 0x1fda069c92905dd 0x17c48540ed8406 0x104a084c9d3123e 0xfe4250414b862a)))) (q (q (q (w 0xfac3ca4175849e 0xc5c19686f28307 0xac42af848505d6 0x17c1b4854d0782) (w 0x17e08489d3123e 0xf5c1ed80ef021d 0xcb40268049032e 0x2dc4e9858f1386)) (q (w 0x23bc18a855f0782 0x163c02c82eb00be 0x157c1e080b713a6 0x16417782b100be) (w 0x2dc15889d30b1e 0x13602f83c10abe 0x104c2f784cd0571 0x17e0b9847280b3))) (q (q (w 0x1d4c391841f023d 0x17344998821103e 0x2de1ab85190a3a 0x2de05b8173139d) (w 0x1f0a077c8ed0fed 0x3bc05b87ff00aa 0x17c2a283530a1e 0x9c03381a50746)) (q (w 0xf5c20283d91386 0xd5c1a3805906d2 0xbac172831506a6 0x16202ac04d0562) (w 0x280c15889ef108e 0x2de2fd89f080bf 0x4b44e1802700cd 0x71405b846b039e)))))) (q (q (q (q (q (w 0x1a5c1a9804d0562 0x5c40a840678bf6 0xec06e87b4816f 0x207c3a988210b02) (w 0x14742ea800b0e76 0x122434284c10a32 0xc406982ef1546 0x28b402682b1004e)) (q (w 0x1ed40a088208017 0x1cec40f87ff0ea6 0x6944e280d910a6 0x13448f800b053a) (w 0x2e1b38009145a 0x34e54a813d02b1 0x104c069844514d5 0x34e004805f07ae))) (q (q (w 0x13fc4f5807b02a1 0x34c3ff407b952a 0x1ec39d881f0ea6 0x52c54a82ef0052) (w 0x17c00583d70826 0xac42af8009059a 0xb5a005c055009a 0x1f3a014c2f703ca)) (q (w 0x17e16b88f500ce 0x26b2033c00b00aa 0x240409a8a6b0ada 0xda41ec811d1386) (w 0xb2455480590ffe 0xf9440f824f00ce 0x1cec2af80550052 0x2c3fb8753009a)))) (q (q (q (w 0x295405b85248053 0x236c01883350d1a 0x20dc26687a3030e 0x1541588029108e) (w 0x2c3fb804d0e76 0x273453e805e8053 0x2c02a82b10052 0x17d405989328053)) (q (w 0x1482018c2b1008a 0xc447a84cd0bd2 0x1a3416b82e1066a 0x1540058029000a) (w 0x1a5c209400b8562 0x7442a6805b11d2 0x7240e189c3106e 0xac42af800b0006))) (q (q (w 0x1b2405d400b809a 0xe141c3854d06d6 0x134158855f0016 0xa7c1a389888017) (w 0x247c1b586f30302 0xd1c10e40298562 0xd4c02c400f801e 0xbf414f82e5035a)) (q (w 0x6fc48f829d05f2 0x249a018c2b10016 0x5fa007c00f069a 0xc202ac1330a9a) (w 0x2c02a82b1001e 0x14740b68488801f 0x147c0f640318afa 0x11c027878b016a))))) (q (q (q (q (w 0xc0449385450062 0x270c0df891f00aa 0xac4005800f06d2 0x107c4a240318abe) (w 0x17e08c810e808f 0x3ac31a89570efd 0x10419d872900be 0xbac028805b0086)) (q (w 0x274532804d0062 0xf6c1eb83e51386 0xc044938369035a 0x6fc48f8055001e) (w 0x11ca018c2b10016 0xda44e1803102da 0x162005c00b001e 0x17943cf400f880a))) (q (q (w 0x29ec109403183b6 0x107c06486ed0f96 0x3a020c8551066 0x176c5088521066e) (w 0xac426689690336 0xa2007c00b0776 0x5f40f4402986d2 0xf5c1ed862f092a)) (q (w 0x5ba021c27d0b22 0xdd4433800b077e 0xdd443340558016 0x5bc3e740598016) (w 0x14dc4c387f280bf 0x107c22c86c70382 0x3c08e80a31042 0x4f41a387530a92)))) (q (q (q (w 0x133453e87a3090a 0xdd443482b10abe 0xefc3fb83bb0ffe 0xf9402a800b075e) (w 0x173c1eb84fc801f 0x19e13c85e5117a 0x160420f89e50ea5 0x1f3c033807b9042)) (q (w 0x11cc244854909a2 0xac448f8aa3152a 0xeec3ff837510d2 0x3c40f83af0fee) (w 0x19e02a800b077e 0x1d4c132803f0f69 0x15240a785d11166 0x121429489ff0a8a))) (q (q (w 0xac42af84d1032a 0x207c033807b0bca 0xebc3fb8055001e 0xdd443483bb0ffe) (w 0x1ed201fc00b077e 0x207c02187530e72 0x104c018878a8087 0x247c03d803f0086)) (q (w 0xeec3ff837510d2 0x207c02a83af0fee 0x219c00583bf001e 0x2852007c00b06ea) (w 0x18cc41140318be2 0xfe04e81fb0cc6 0x18cc52f810101cd 0x91432d8663106a))))))) (q (q (q (q (q (q (w 0x3240f0803f03ee 0x28e404e82150f6a 0xdd4434879f0052 0xebc3fb83bb0ffe) (w 0x2c1df800f027a 0x1640ed814d00aa 0xa42f2807a8053 0xeec3ff837510d2)) (q (w 0x207c02a83af0fee 0xac400780590062 0xefc3c5800b077e 0x205c43440298016) (w 0xeec1df87ff06ea 0xefc3c540318016 0x152a01fc2150016 0xfc3da80438e9a))) (q (q (w 0x1541ba886900b2 0x29f440f83af0fee 0x293c04e800b077e 0x3c158802908e6) (w 0x2ec0b7400b8062 0x15341b586c9009a 0xac42af8385070e 0x3e3e787ff0776)) (q (w 0x7644e1802f01e1 0x9401b802d00fe 0xac42af800300ba 0xeec3e786e10232) (w 0x1cc0058a6503fe 0x1c8c3ff800f1552 0x13439d87530236 0x163c10681a2804b)))) (q (q (q (w 0x1cc012806d00ae 0x3c2038aa90af2 0x7fc3a9811b0e46 0x1cec3ff83bb14ca) (w 0x226a007c119009a 0x3a012c83310aa 0x3e026873b102e 0x233c1538a27022d)) (q (w 0x250c02384171042 0x69404684ad0686 0x1b1c48f80270176 0x5d440f81870c6a) (w 0x14400780eb0c5a 0x2c40c87530146 0x2ac2014c04d0e76 0x18416f858f07ca))) (q (q (w 0x1cec04d84ad00b6 0xa40058819009a 0x3c07586350d8e 0x1cec3a980a300a2) (w 0x26a014c7cf009a 0xa402f402d843e 0x1a144e887208053 0xac44e78aa3063a)) (q (w 0x5cc1d783671332 0x9c3c58a0f0116 0xa601487f7145a 0x7f2013c027141d) (w 0x157c01382b712f2 0x1ffc00583bb0562 0x18cc51b40278052 0x14412780a303ce))))) (q (q (q (q (w 0xe141f2804d0e76 0xdac509881f0abe 0xac401381bf0ea6 0x12b401487ff0776) (w 0x202423a8aac804f 0x107c2728a208053 0x29940ff82ee805f 0x9c15887ff0776)) (q (w 0xb9c4b8814a8063 0x33c14484f4806f 0x286c0d28601109a 0xc540a5868507b2) (w 0x15bc16682ef030a 0x1341588a2d075e 0x23d402f80270016 0x4ea01fc0310896))) (q (q (w 0xfc01b404782c2 0x1e2c02387f7075e 0x1f6c00588190562 0x3c407804d0e76) (w 0xc4225805f004e 0x1d343a983e5103e 0xbaa01bc05f103e 0x21c3fb403f858e)) (q (w 0x1ed4014802f14e2 0x1bfc0e08855135e 0x28c12788eb0e16 0xf9401b88210ea6) (w 0x2c40c82b10abe 0x17c007804d0e76 0x11a014c81f0062 0x1cec3ed8753049e)))) (q (q (q (w 0x1fd440f8819101e 0x17c40f800b001e 0xc401489990fee 0x195c47b4029809a) (w 0x9144358820805f 0x14b40fa86a70f9e 0xba415e83930a6a 0x116422e83e50676)) (q (w 0x230441988550d8e 0x157c316862b0c6a 0x20640188027001e 0x17c0c388090016) (w 0xde026873b0052 0xdc486865d0f69 0x1cec3a9878b014e 0xde026800f00be))) (q (q (w 0x230441a884903f5 0x2a8c316862b027a 0x78406488431072 0x177413d87b50ba2) (w 0x20842c5880f0476 0x29c00782b10f9e 0x105c026873b00be 0xa40188037083e)) (q (w 0x69436840378ea6 0x26641d787a3058e 0x5c01b87f7145a 0x17c013804d0562) (w 0xfc3d140378052 0x9c1588999075e 0x233c3e7403f8052 0xcd41cc841f1042)))))) (q (q (q (q (q (w 0x9c1744047857a 0x1fdc1f287a3008e 0x3c0188029007e 0x9c19d84ce804f) (w 0x3c1f287530146 0x13439d805f0062 0x20cc20f889a804f 0x299c073404790aa)) (q (w 0x208420f805591ee 0x28c48687b50476 0x17c007880f0fb6 0x13439d80370052) (w 0x2064018803f0fee 0x1f3c35d862b0016 0xc4408140578ea6 0x194430d851507ee))) (q (q (w 0x1b043cc88250c86 0x1bd429682390d8e 0x252435388f7046e 0x8ec410841f09ca) (w 0x18243da86790c76 0x324533848f0002 0x203c3ed80c70186 0x107c272802480b3)) (q (w 0x91442587b480b7 0x16c410886b0476 0x1d4c0518059004e 0xc401b800f0abe) (w 0x61c404800b1032 0x13439d802900be 0x2154419803f0fee 0x213a013c7cf00ae)))) (q (q (q (w 0x1acc21f8505031a 0x32441740578bba 0x1fdc41084e5004a 0x1ed2012c4171032) (w 0x1b1c31a890d00ae 0x1f3c012875311ee 0x20cc49e83650c22 0xdc007880f0fb6)) (q (w 0x202400588190062 0x1cec014805f030e 0x105c01f87f7009a 0x28c02a4025804e) (w 0x17c40787db0ea6 0x9435d862b006e 0xfc3fb800b1032 0x9c20b804d0e76))) (q (q (w 0x1e2a007c00f0062 0x15940d04025826e 0x14b4518849a804f 0x7fc24e403189ca) (w 0xfe0228074806f 0x17cc1d989fb006d 0x11605080ec806f 0x17cc23685d703fd)) (q (w 0x17cc092812b078a 0xfc39d4045808a 0x105400a4045808a 0x19409183b313f6) (w 0x562f9844b008a 0xde01b803f1541 0x642022c5f30796 0x11b2026c3bb14ca))))) (q (q (q (q (w 0x17cc06b81ff0252 0x1db41dd855d0812 0x38c2f98045009a 0xb401b8409002a) (w 0xde1148024802b 0x432022c73f0ec5 0x524012404d8ade 0x15e2c183ec80ab)) (q (w 0x180a02cc15f0049 0x1d5202ec0c1018a 0x103a02fc28707e6 0x223a032c2f705fe) (w 0x131445840678262 0x1ce05585aa80db 0x201203ac15d0049 0x25c012407b801e))) (q (q (w 0xce2c0803280ff 0x21e12783f90b51 0xd9c4f780e11145 0x5dc012408b859e) (w 0x25e0028a92811b 0x53a04dc1eb01f1 0xeec3d740b3865e 0x9e2a98026816b)) (q (w 0x1932048c09107b9 0x74c01240b78526 0x33e0ea80248187 0x92069c1470049) (w 0x76c01240d783b2 0x3760ee802481b3 0x92070c1cd0049 0x534012406380c6)))) (q (q (q (w 0x96030802481c7 0x7da030c85b01a1 0x34605380e90036 0x3dc179837902b5) (w 0x22401c80010c76 0x115c19f806a8003 0xa5c000893502f2 0x23244dc8917061a)) (q (w 0x18242da86230cc6 0x3ac01c80cd0c06 0x2ac482808f0c5a 0x21cc2da40018112) (w 0xe400080cd020e 0x2ac047862d01d6 0x14d41bf40018112 0x6c00e801903e2))) (q (q (w 0x226444488f88033 0x6400081050c7e 0x2ac047862d01d6 0x27f421085c28003) (w 0x222448882190366 0x18fc41a88551132 0x6613480ab0c7a 0x244406c81550119)) (q (w 0x1e74134866b0037 0x7609e87cf091e 0x42c49a84f30b85 0x6a01cc9b9061a) (w 0x1c4c01c86a502c6 0x3ac028813d003a 0x1e7413486090156 0xe200dc7cf091e))))))))) (q (q (q (q (q (q (q (q (w 0x196c33188551192 0x1b8c1868252803b 0x184400d88190dea 0x1e74134801d03ee) (w 0x6e0558609091e 0x58c44687190071 0xdc3e3401d8cd2 0x18a400d4039800a)) (q (w 0x7448881570072 0x92c224826903c2 0x6cc2e1401b848e 0x1a6c0b188551222) (w 0xbc41e8810b0d4a 0x6c08180f705e6 0x9a431c80ab0032 0x66123824b0892))) (q (q (w 0x24d4035807708ad 0xc2422f401b8c4a 0x190c35e81030036 0x8e41bd86a5111a) (w 0x2ac07580190a5a 0x170a00cc6390496 0xa9429681b3126a 0x26e448b8911025e)) (q (w 0x223441a885503ee 0x64316862b1182 0x174224864504d2 0x30406281e10cbe) (w 0x6612582470156 0x6e40780f30f91 0x3cc3e885630f81 0x23144b9401d8026)))) (q (q (q (w 0x201cc1e1015a 0xc9a000c11d0032 0x1d6429688550d8e 0xa9431586350496) (w 0x26f4039883b097e 0x78401c80010dd6 0x1f1a00cc11d014a 0x17600287370456)) (q (w 0x1ce38b86dd0a55 0x69203bc48302cd 0xc443a40899362 0x54a018c8cb10aa) (w 0x13c0468081033a 0xd5c4ad80dd0092 0x183c13640038006 0x130c3c38a6f0093))) (q (q (w 0x20620f893c809f 0x1432047c0d30119 0x2964d1852101c2 0x65a056c0150f7d) (w 0x65a060c4a707c2 0xd44062c761086e 0x119c20081fe819b 0x65a069c3bb08d6)) (q (w 0x2d406984350856 0xcac062846a816b 0x136402a8486818b 0x167c50440d38ab6) (w 0x16a2070c3e907ea 0x19cc02b861b098e 0x3ae37b896e80af 0x1ef2076c47504b1))))) (q (q (q (q (w 0x194407040ef8492 0x3c62ee86fa81c3 0x15441d5809502d5 0x23f423b8271066a) (w 0x2a3c2ae85dd0ed6 0x1c1b3856f0b16 0x5ec0fb409581e2 0x22c3eb40f183ea)) (q (w 0xebc4f789b10eb6 0x22b400380f786ce 0x12bc03d40f98fd2 0x11dc04841019012) (w 0x27bc4cc8091832e 0xd9c0d280bb13a2 0x41e3fa881e8207 0x14ec29f870f12c5))) (q (q (w 0xee42b480050afa 0x15a410880fa8213 0xa644d9810281f7 0x15a400283670762) (w 0x38c24541038aa6 0xab4048410b8aaa 0x69405d89d11332 0xec414c89b30aae)) (q (w 0x15a400283670cce 0x2ee07e893e8123 0x4361fe80090fd1 0x1f82044c0890711) (w 0x29441f2809100be 0x1f0c1f887d0821f 0x29440878037022f 0x45e08b87be821f)))) (q (q (q (w 0x17c3f08207127d 0x17e08783b10ac6 0x1f0a081c3e50205 0x40c01b87bf0c2e) (w 0x45c2ff85d48207 0x17c08180370b6e 0x1f4c3ec802680bf 0x9e1f28037000e)) (q (w 0xf9408b87d9038d 0x3843184103800e 0x38634980e70492 0x17c01380370205) (w 0x1c2ae80f6804f 0x3de01383e500bf 0x1ffc07b8a8d0fd1 0x1c0c41040f7804e))) (q (q (w 0x1ffc07b81068207 0x4343a94027804e 0x9c3e78015103e 0x41e54887e881ef) (w 0x2ea086c03701ed 0x2443a387bf07fa 0x4341f283b50ad2 0x89c013c02701ee)) (q (w 0x9e01388770f9e 0x14c1d780010fd1 0x1b1c31a8a3701ce 0xe44093872305be) (w 0x4743ed880f004e 0x2241e940538146 0x2263f488ad06ce 0x2a431a800101cd)))))) (q (q (q (q (q (w 0x1c8c16f80918d8e 0xe440298089024e 0x20643ed880f004e 0x1cec3a980a3023a) (w 0x1fa41d7808880a7 0x44c1cd82408113 0xce413b8189022a 0x34c40e875b00ea)) (q (w 0x11d4076885f06ee 0xb342b9880505c6 0xd7c25f4075800e 0x47401c80190002) (w 0x47404840018146 0x18c46b40198146 0xb7c22f87230676 0x22400080750032))) (q (q (w 0xe4408185b700a6 0x20643ed880f004e 0x1cec3ff8753023a 0x14e4cc88048073) (w 0x1fa438580870986 0x1ec403aca450382 0x78401c881f049e 0x1cec3a987ff1032)) (q (w 0x26c2c74039905e 0x23402a80e30312 0x214038806f02ce 0x12b419d812701ae) (w 0xb7c22f88050e46 0x9c1c880190002 0x81408e87db101e 0x8c0dd4055800e)))) (q (q (q (w 0x92c460883512de 0x154081406f86c2 0x20bc40c80f900ab 0xe43a987ff0e76) (w 0x28c03a89ae80e3 0x1f40294075849e 0x1f6c40780270722 0x14c557882080a7)) (q (w 0x1d43da88090fd2 0xf4431340539032 0x63c00f810500d6 0x7e432183410686) (w 0x5943f581691306 0x1c440f824f00a6 0x1f6c40780270072 0x28c3ff811d1032))) (q (q (w 0x25201cc73b0ea6 0x62c03640538882 0x215432884e91122 0x139432d86611196) (w 0x13a433e406b88e2 0x1b9409c838e80db 0x1b436f88cb02c6 0x1ac0fa824b048e)) (q (w 0x11c427281e10146 0x161c543845a80d7 0xb9c19d806b0836 0xe8c01282b3017e) (w 0x3c45187d7100a 0x14c4108443075e 0x203c0138391040a 0x404404811d0fb6))))) (q (q (q (q (w 0x14e00383231032 0x37c05980250a61 0xebc45189d10742 0x103402987b50aee) (w 0x1d4c1b384050a0a 0x1544174053800e 0x1ffc39d80530fd2 0x14e01c87531032)) (q (w 0xd9c2b983af12a5 0x2a6c40240558a0a 0x9c1c885b70002 0x20bc08187db101e) (w 0x14c02a87e900ca 0xe439d87530ffe 0x21c261807a80a7 0x28c4d781c10e16))) (q (q (w 0x207c4178055849e 0x1d4c01c80530822 0xe640c87ff0e76 0x2052029c8df0b2d) (w 0x230441a88cb0356 0x784316862b0c62 0x236c01587d680cb 0x17c3ad84050116)) (q (w 0xae00383af13de 0x117c402833b14ad 0x1f6c00c811d0002 0x61c88027101e) (w 0x18ac133826900dd 0x20e42d584bf0c5a 0x28c08e89b501ce 0x43f4401983c2)))) (q (q (q (w 0x261c3a980d90056 0x135434c40018206 0x9ec223804d1556 0x7bc410856f0bca) (w 0x1d4c06c8001103e 0x1ffc417800703c2 0x26ba000c0390e76 0x94047402b91ce)) (q (w 0x600087ce8073 0x243f484f90ea5 0x43e78015103e 0x17e00381c68003) (w 0x2003c0070099 0x1f6449b400190c6 0x141402f404d817e 0xd9c39789531272))) (q (q (w 0x1f1202fc3b90ad2 0xdec085869b0132 0xe8c1ad854d057a 0x1f1c1dc8569074a) (w 0x643a3406b800a 0x32c2c7806b017e 0x2ac3e487770ef2 0x143e3805f0f7e)) (q (w 0x662b483b9006e 0x6420b880700cd 0x139402f87bf0156 0x1cb43e987c70f86) (w 0x1d4200cc005006e 0x174406880b03de 0x2ba02ec1e1000a 0x3aa019c03311c2))))))) (q (q (q (q (q (q (w 0x20d446584e90cee 0xc437f405f8b2e 0x160425784710ee2 0xc441687c48063) (w 0x24fc01b87d30bfe 0x7841dc856900ba 0x661b6803d0032 0x243df80330e8d)) (q (w 0xee42b480fd127e 0xdc3e9875f006e 0x4c00080270032 0x9440d780488033) (w 0x19a438582090416 0x238c0ba81c10b0a 0x28b404e87470f62 0xc602687c903c2))) (q (q (w 0xce3d888e1010d 0xc43e284c30e8e 0xdc44a87c30fa2 0x16e454285b7004e) (w 0x78400083b90032 0x55406180388063 0x2fc029835909be 0x122442984c1062e)) (q (w 0xad417782c70a9a 0x942d6810b01c6 0x11141d480cb0b1e 0xee42dc8a850ad2) (w 0xee42b4882d10f2 0x24fa012c0ab03c2 0x17a024c3b90b72 0x1f1425784710986)))) (q (q (q (w 0x178c04b80170f92 0xea406581090b1e 0x16dc1dc8569088a 0x94124824d0eee) (w 0x1cb43e180ab148a 0x9c01889410092 0x400c8037150a 0x1f34000836d03c2)) (q (w 0x443b8001006e 0x7840f78746802f 0xe4400e83190f4a 0x5c28780f30fa6) (w 0x27d43a340198002 0x2943d284c103c2 0xe4400e85810632 0x17d406d83530fa6))) (q (q (w 0x141dc86830ac6 0x143c07980090f7e 0x15a44f1853f0df2 0x143c07980190f86) (w 0x1cb2004c001002e 0x5c004850f01e6 0x33c01c40098002 0x3ec06580770b1e)) (q (w 0x1c22283a9050a 0x14ec2ef8569000a 0x241dc84ff0a7e 0x443b80170002) (w 0x28c032890c8003 0xfdc1f58659105e 0x1fdc40787db023a 0xc2c24040078002))))) (q (q (q (q (w 0x261ff8307061e 0x1c4434781e1105d 0x20842c383cd1212 0x5e23880010fee) (w 0x203c3ed80070011 0x1ffc00087f70022 0x11c4272881f002a 0x14b44898824800f)) (q (w 0x107c15f804500e6 0x2400b80068013 0x208440f80150ffe 0x3c40280010fee) (w 0x404000881f1542 0x207c0cc8aa11012 0x1f3c00087f70e76 0x16640148106800f))) (q (q (w 0x160401d882e802f 0x227a00cc8050986 0x1d4a00eca5f11fe 0x208400b80198032) (w 0x1cec40c80070f9e 0x246c32d80f0800f 0x127c425826900b6 0x22fc297882f0192)) (q (w 0x107c40787db0d4e 0x207c3e780150ffe 0x7ea00bc0010fee 0xd9448d86090286) (w 0x1c4c0e088fb0102 0x1f6c00b841f0e32 0x207c3e780150ffe 0x64a00bc0010fee)))) (q (q (q (w 0x3243ac805b0d96 0x107c45f882f08e2 0x1ffc004880f0fb6 0x9640f87cf002a) (w 0x1c5c361881708b1 0x543ff841f004a 0xbd400b881f0f9e 0x2440787db0c36)) (q (w 0x1ffc550800f100a 0x1fdc40f87cf002a 0x184c26240098002 0x205c43f40178682) (w 0x107c40c84e50b0e 0x5c00480150ffe 0x1ffc20f800f100a 0x1c39d87cf002a))) (q (q (w 0x20242728aa10202 0x43fb881f0332 0x1fa2004c8211032 0x13b400e4017925a) (w 0x9242128a4b0eb2 0x6439d401d849a 0x20842cc80290033 0x745268060804b)) (q (w 0x1640e5401d849a 0x740d387b50aea 0x29e407785a51162 0x20cc42a870908ea) (w 0x132434d88c9100a 0xd742a7837b0986 0x1f6c01287e90156 0x43fb873b101e)))))) (q (q (q (q (q (w 0x242c08819000e 0x208200ec8091042 0x166401488190032 0x153a00cc7cf0012) (w 0x643f480ab06ba 0x43fb801d098e 0x160440c80070e76 0x663e788210012)) (q (w 0x181c07a813f1409 0x9ac54186750c6e 0x6dc11a80c9018e 0xf543508365104e) (w 0x1bfc0e0883310aa 0x160440787db0e16 0x43fb83630846 0x209c0db8a82803b))) (q (q (w 0x1692012c42310aa 0x20842c0873b003a 0x201400e83c6804f 0x762c085990052) (w 0xdec06480250d35 0x743f480ab0966 0xd8c0138249049a 0x1cec40780190846)) (q (w 0x2400380010fee 0x2da00cc8191042 0x2a2c4d284cb0046 0x20142618471118e) (w 0x203c1ba80290202 0x5c24885810b32 0x22643678a71084a 0x1fdc37f870510aa)))) (q (q (q (w 0x1d342d240178002 0x642c0873b002e 0x206441080070012 0xa44c987e8802f) (w 0x223441e8771100a 0x5c1b189090e22 0x43fb873b0032 0x20840048599000e)) (q (w 0x78440840079032 0x35407f40098192 0x112c43888bb0226 0x9d42e8859304ba) (w 0x5e3e785e70ae2 0x1bb451181af009d 0x1b9c37281c1107a 0xcc3a940198dde))) (q (q (w 0x1fa401488050986 0x78440f881904aa 0x7600087f70f6a 0x1d4c060824f00f1) (w 0x1cec05e8887013a 0x43fb8199103e 0x8e3e780070bce 0x961ae85230ea5)) (q (w 0x207c01180278fd2 0x78400087f70332 0x1ed400e87ff0872 0x20240cc80070e76) (w 0x1a200ec0010fee 0x237409380d700c6 0xcec1a186430e46 0x474043867f0e16))))) (q (q (q (q (w 0x1f3a011c0a3049e 0x7600e80318806 0x18ac12588350011 0x28c08e88430b56) (w 0x207c00a87530ffe 0x7843e785b7101e 0x2600087f70192 0x113417a891b01c1)) (q (w 0xfa4064841d089e 0xf9a019c49f07ea 0x14b4289800d0492 0x244c073839508a6) (w 0x32400c81450c66 0xcc1fa83e90986 0x139c240400d8172 0x246c01086f505ea))) (q (q (w 0xfd424f800d013e 0x3623884c307d2 0x1ffc2f388710169 0x404402800d0033) (w 0x206440787db0052 0x166424887cf0b6e 0x43fb801d0012 0x784013873b000e)) (q (w 0x1c00087f70012 0x1543a9400d8e76 0x27402140218012 0x179c05a80bd0232) (w 0x1f3c40c80210ffe 0x1c00087f70012 0x23240a240218e76 0x1fa4055835d06f6)))) (q (q (q (w 0x203c004800d0042 0x1fdc00385b70e76 0x20c391400d8002 0xc8408e86650686) (w 0x138c51381bd0982 0xf7c3a987ff082e 0x213c007810109ba 0x5411d8a430792)) (q (w 0x222c55088ad0b16 0x20643fb881f0022 0x15c43e782750b6e 0x1ed41f287f50043) (w 0x1c00e8491001a 0x1f3c00c80010e76 0xf940108107000e 0x400e84910e76))) (q (q (w 0x9e003800d0f6a 0x207c01086b30f45 0x8c3a940218f9e 0x8426180270f9e) (w 0x74248800d0f6a 0x1cec0078805000e 0x1f3c00c88190002 0x130c323400f800e)) (q (w 0x9440fc8057003e 0x93c08e88dd010e 0x1c2435286430022 0xd74055837b1192) (w 0x203c3ed88250ea6 0x1a6c419801d1032 0x9c39d80ab06f6 0x1fdc00787e906ba)))))))) (q (q (q (q (w 0x289c00b400f8002 0x179c13a84391392 0x3c3ff84910f9e 0x1c00e800d0f6a) (w 0x125c0f1896e800f 0x82c2c4804b01a2 0x225c41e858103c2 0x23045248040801b)) (q (w 0x24316862b1042 0x78405187391086 0x2600087f70f6a 0x210412686531161) (w 0x3242a580e712fe 0x99c134841f0b02 0x244c49e400f8d72 0x19544b7848f0cda))) (q (q (w 0x10437f865b0096 0x16040f080a7013e 0x1ae41338269083e 0x20140048752802f) (w 0x1fa4003873b0016 0x1fdc39d87b50ac2 0xeec06240098002 0x9200cc5fb06a6)) (q (w 0x1c00c87e903c2 0x5440f80010fee 0x243ff88710f6a 0x1e43180310f9e) (w 0x26003800111d9 0x253a00ac319000d 0x1d140174019883e 0x18d40d788550d8e)))) (q (q (q (w 0x92c26b88390c56 0x212c064890d048e 0xedc3d2401d8146 0x151c3978110803f) (w 0x862a989330a86 0x22543bb801d003d 0x4c00480070032 0x6408e88948033)) (q (w 0x9944cd893e8033 0x28c00380c91072 0x1edc13987a4803b 0x16dc0038417003a) (w 0x24c4098182803b 0x116422e83e5067a 0x20e431a81af0d8e 0x914123824b09ae))) (q (q (w 0x28c42580c9121a 0x1c3bb801d124a 0x19bc49987e6803b 0x1c2b28011003a) (w 0x7e43486b6803b 0x760088007003a 0x6400e811d003d 0x540048011000e)) (w 0x33 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1761333),(1,72846193319936262564536373),(2,2040039),(3,2031669),(4,704565),(5,16175112405),(6,171563034824164040804667458654726058591083395172888051938576506902),(7,1416267478904474746426018125463485424181911572),(8,8322211925),(9,1966192),(10,1499189),(11,172884213733461341704739432227091469508629),(12,1080932086799835165),(13,917611),(16,77380587629365827590619349),(21,37783433282875301598502932),(22,1581108),(26,7084112722092349628466),(27,2040001),(30,16711942240),(31,16711950529),(35,15237582622516415488022),(37,114859316620756203868667949),(63,2039832),(70,96768164659336),(80,16979255381),(86,139103322144852),(88,8892267488468502978696),(102,77380144799412321387192480),(110,16174686353),(114,16712081601),(121,16711688304),(177,3547447),(179,1035927981531652230),(203,14631420108),(224,3547445),(396,2039991),(420,9445818456959310561487),(572,16711680024),(588,6936898554770341732061924385153049),(600,309519165997544756919495245870),(641,9445872500154771898576),(651,262460819450183652363227676676),(732,140204713124056),(734,4686022490505305563183),(748,2039860),(841,18135916674775919785852948),(860,38388006895679900456771609),(919,1139529467276443853),(924,37782510923150869070585881),(955,67),(997,103367843486942513972305945),(1049,3383639),(1057,84628386433217747979804692),(1066,3383679),(1075,14564196436),(1090,1153058410315129045),(1096,1720444884026351671),(1098,24),(1142,16711860310),(1156,14093884491596093415511),(1161,3514711),(1170,16711598134),(1177,140754200477909),(1183,16913473660),(1291,105565330792471),(1294,15237433991081509568534),(1316,11363649242107861958661),(1336,14093884498193834369118),(1355,1148554810553540824),(1358,4612077878327770497053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1c44a87391249 0x6600a80090032 0x6400380370e8d 0x12c200cc007007a) (w 0x242444885a3084a 0x70442a870b14e2 0x7842de81f50cb6 0x8200ec58109ca)) (q (w 0x2841e180ad0812 0x24fc2f5800111da 0x7200fc019000e 0x1fc3bb824f0146) (w 0x1f1c2ab8a970fa6 0x1efa00ec7a5000a 0x1e940f0801d153a 0xf0c000803f0f82))) (q (q (w 0x6400a8013000e 0xfc0034001803e 0x400c87470027 0x17a42fb87d08003) (w 0x11c24c8a1c802b 0x1d1a00cc41f1066 0x28c3a3401d9086 0x1f4c00c862b003a)) (q (w 0xc642dc87a5142e 0x219c3e187d10f8e 0x24287800501e6 0x65a00ec0070002) (w 0x1cbc1a983490a06 0xef444284090a8e 0x5400e893f015a 0x3200ac0070002)))) (q (q (q (w 0x18ac32d81630e2e 0x6435886a91226 0x362de80c90f96 0xc04680b102cd) (w 0x14409e835701ba 0x48407481f70e3a 0x3c315865b0232 0x285c0f080170032)) (q (w 0x2c18c87c50f4a 0x1f0c3dd87bf0f8e 0x1407988670036 0x1c00080090a1e) (w 0x15944994003802a 0xc07987bf0fa6 0xe000850f000e 0x362c0841f0019))) (q (q (w 0x12c0748a490a2d 0x1bfc315865b0242 0x64133800f0582 0x1ae400b800d0b7a) (w 0x1f143d281e10192 0x1f4c2c0800b0632 0x1eec3df87c70f92 0xc2ef85f70f86)) (q (w 0x240008007000a 0x3342334003802a 0x1a4c015811907ca 0x1d1c0518581049e) (w 0x15ac3e98a170f4a 0x155c1de8885152e 0xc2fa80130f7e 0x1c0008009002a))))) (q (w 0x1c07280008007 0x1e940f08034800b 0xc00280090022 0x3cc23c80070632) (w 0x600380010a1e 0x401640038bb2 0x30f9e 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h116 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u92 Z1328 92),Z2356,Z3316⟩,⟨Z402,Z1597,(R Z2562 u58 58),Z3635⟩,⟨Z687,(R u101 Z1898 101),Z2849,Z3874⟩,⟨(R u85 Z1065 85),(R (R Z2143 u44 44) u58 58),(R u57 Z3106 57),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4166 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1432 92),Z2390,Z3353⟩,⟨Z469,(R u101 (R u65 Z1704 65) 101),Z2636,Z3712⟩,⟨Z795,(R u101 Z1941 101),(R Z2906 u116 116),Z3908⟩,⟨(R u85 Z1111 85),Z2217,(R (R Z3179 u58 58) u64 64),Z4048⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1493 85),Z2425,Z3456⟩,⟨Z515,Z1785,Z2753,Z3761⟩,⟨Z901,Z2025,(R u121 Z2934 121),(R (R Z3943 u20 20) u78 78)⟩,⟨(R u85 Z1167 85),(R u100 Z2264 100),(R (R Z3236 u59 59) u64 64),(R Z4069 u32 32)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1550 u78 78),Z2465,Z3568⟩,⟨Z562,(R u100 Z1851 100),Z2804,Z3818⟩,⟨Z972,(R u57 Z2074 57),(R u121 Z2981 121),(R Z3988 u32 32)⟩,⟨(R u57 Z1239 57),(R u101 Z2320 101),Z3296,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4151 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1364 u28 28) u59 59),Z2367,Z3321⟩,⟨(R u1 Z417 1),(R u92 Z1639 92),(R Z2590 u116 116),Z3645⟩,⟨(R u79 Z751 79),(R u37 Z1909 37),Z2855,Z3878⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2166,(R u57 Z3118 57),(R Z4030 u20 20)⟩⟩,⟨⟨(R u65 Z64 65),(R u92 Z1438 92),Z2409,Z3427⟩,⟨Z474,(R Z1734 u36 36),(R Z2643 u116 116),Z3718⟩,⟨(R u79 Z813 79),(R u37 Z1969 37),(R Z2911 u116 116),(R Z3922 u20 20)⟩,⟨(R u21 Z1130 21),Z2221,(R (R Z3184 u58 58) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z127 65),Z1507,Z2429,Z3500⟩,⟨Z522,(R u100 Z1797 100),Z2768,Z3767⟩,⟨Z922,Z2045,(R u121 Z2939 121),(R Z3950 u78 78)⟩,⟨(R u85 Z1171 85),Z2276,Z3242,(R Z4073 u32 32)⟩⟩,⟨⟨Z247,Z1571,Z2485,Z3574⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u100 Z1867 100) u116 116),Z2813,Z3829⟩,⟨(R u92 Z1017 92),(R u121 Z2096 121),(R u121 Z3028 121),Z4004⟩,⟨(R u121 Z1274 121),Z2332,Z3301,(R Z4121 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4157 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u92 Z1373 92),(R Z2378 u78 78),Z3327⟩,⟨(R u65 Z441 65),Z1656,Z2594,Z3663⟩,⟨(R u79 Z773 79),(R u37 Z1915 37),Z2862,Z3882⟩,⟨(R u21 Z1083 21),Z2170,(R u121 Z3143 121),Z4034⟩⟩,⟨⟨(R u65 Z69 65),(R u92 Z1443 92),Z2414,Z3436⟩,⟨Z479,(R u100 Z1752 100),(R u37 (R u21 Z2710 21) 37),Z3724⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),(R u57 Z2926 57),Z3929⟩,⟨(R u21 Z1141 21),Z2252,Z3207,Z4059⟩⟩,⟨⟨Z141,Z1520,Z2444,Z3521⟩,⟨(R u79 Z545 79),(R u100 Z1801 100),Z2792,Z3780⟩,⟨Z930,Z2051,(R u121 Z2945 121),(R Z3954 u78 78)⟩,⟨Z1218,(R u37 Z2291 37),Z3260,(R Z4077 u32 32)⟩⟩,⟨⟨(R u79 Z334 79),Z1583,(R u57 Z2490 57),Z3598⟩,⟨Z613,(R u37 Z1875 37),Z2824,Z3833⟩,⟨Z1027,(R u121 Z2109 121),(R u121 Z3038 121),(R Z4017 u20 20)⟩,⟨(R Z1309 u28 28),Z2341,Z3305,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4162 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u92 Z1428 92),Z2383,Z3337⟩,⟨(R u65 Z449 65),(R u37 (R u1 Z1678 1) 37),Z2613,Z3670⟩,⟨Z777,(R u101 Z1936 101),Z2888,Z3886⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3158,Z4041⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1467 21),(R u79 Z2418 79),Z3445⟩,⟨Z505,Z1758,(R u101 (R u85 Z2736 85) 101),Z3756⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2000 101),(R u121 Z2930 121),Z3935⟩,⟨Z1154,(R u100 Z2257 100),Z3227,Z4064⟩⟩,⟨⟨(R u100 Z176 100),Z1539,(R (R Z2458 u44 44) u64 64),Z3540⟩,⟨Z554,(R u100 Z1845 100),Z2797,Z3787⟩,⟨Z956,Z2061,(R u121 Z2976 121),(R Z3981 u20 20)⟩,⟨Z1225,(R u101 Z2310 101),Z3291,Z4090⟩⟩,⟨⟨Z383,Z1588,Z2541,Z3611⟩,⟨(R u79 Z656 79),(R u101 Z1890 101),Z2838,Z3861⟩,⟨(R u21 Z1046 21),(R (R Z2138 u44 44) u58 58),(R u92 Z3085 92),(R Z4021 u20 20)⟩,⟨(R Z1313 u58 58),Z2345,Z3309,Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4140,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1339,Z2358,Z3317⟩,⟨Z403,(R u79 Z1598 79),(R Z2563 u58 58),Z3639⟩,⟨Z693,(R u101 (R Z1904 u69 69) 101),Z2850,Z3875⟩,⟨(R u85 Z1066 85),Z2161,(R u57 Z3111 57),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4167,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1433 92),Z2394,Z3372⟩,⟨Z471,Z1712,Z2639,Z3713⟩,⟨(R u79 Z809 79),Z1958,(R Z2907 u116 116),(R Z3915 u60 60)⟩,⟨(R u85 Z1112 85),Z2218,(R (R Z3180 u58 58) u64 64),Z4049⟩⟩,⟨⟨(R u65 Z116 65),Z1496,(R u79 Z2426 79),Z3458⟩,⟨Z516,(R Z1787 u36 36),Z2764,Z3762⟩,⟨Z903,Z2031,(R u121 Z2935 121),(R Z3944 u78 78)⟩,⟨(R u85 Z1168 85),(R u100 Z2266 100),(R Z3237 u59 59),(R Z4070 u32 32)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1552 u78 78),Z2482,Z3569⟩,⟨Z565,(R u100 Z1853 100),Z2806,Z3823⟩,⟨Z980,(R u57 Z2076 57),(R u121 Z2982 121),Z3992⟩,⟨(R u57 Z1245 57),Z2325,Z3297,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4152,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1365 u28 28) u59 59),Z2369,Z3322⟩,⟨(R u65 Z434 65),(R u92 Z1643 92),(R Z2591 u116 116),Z3649⟩,⟨(R u79 Z756 79),(R u37 Z1910 37),Z2856,Z3879⟩,⟨(R u21 Z1080 21),Z2167,(R u121 Z3132 121),(R (R Z4031 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z65 65),(R u92 Z1439 92),Z2411,Z3432⟩,⟨Z475,(R Z1735 u36 36),(R Z2644 u116 116),Z3719⟩,⟨Z822,(R u37 Z1970 37),(R u57 Z2923 57),Z3923⟩,⟨(R u21 Z1131 21),Z2222,Z3187,Z4055⟩⟩,⟨⟨(R u65 Z128 65),Z1517,Z2435,Z3505⟩,⟨Z528,(R u100 Z1798 100),Z2770,Z3775⟩,⟨Z924,(R u100 Z2048 100),(R u121 Z2940 121),(R Z3951 u78 78)⟩,⟨Z1213,(R u37 Z2278 37),Z3245,(R Z4074 u32 32)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z1574 u15 15) u32 32),Z2486,Z3575⟩,⟨(R (R Z591 u28 28) u44 44),(R (R u100 Z1868 100) u116 116),Z2814,Z3830⟩,⟨(R u92 Z1020 92),(R u121 Z2100 121),(R u121 Z3029 121),Z4008⟩,⟨(R u121 Z1280 121),Z2333,Z3302,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 Z1424 92),(R Z2379 u78 78),Z3328⟩,⟨(R u65 Z443 65),(R u37 (R u1 Z1666 1) 37),Z2598,Z3665⟩,⟨(R u79 Z774 79),(R u101 Z1932 101),(R Z2880 u64 64),Z3883⟩,⟨(R u21 Z1085 21),(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121),(R Z4035 u32 32)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1449 21),(R u79 Z2415 79),Z3437⟩,⟨Z489,(R u100 Z1753 100),(R u37 (R u21 Z2716 21) 37),Z3733⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1995 101),(R u57 Z2927 57),Z3930⟩,⟨(R u21 Z1142 21),(R u100 Z2254 100),Z3208,Z4061⟩⟩,⟨⟨Z152,(R Z1521 u32 32),Z2450,Z3522⟩,⟨Z547,Z1808,Z2793,Z3783⟩,⟨Z934,(R u100 Z2054 100),(R u121 Z2973 121),(R (R Z3958 u60 60) u78 78)⟩,⟨Z1220,(R u37 Z2296 37),Z3261,(R Z4078 u32 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1585 79),Z2511,Z3602⟩,⟨Z618,(R u37 Z1879 37),Z2826,Z3835⟩,⟨(R u92 Z1029 92),Z2112,(R u121 Z3039 121),(R Z4018 u20 20)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2342,Z3306,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4163,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1429 92),Z2385,Z3339⟩,⟨(R u65 Z450 65),(R u101 (R u65 Z1692 65) 101),(R Z2615 u59 59),Z3707⟩,⟨Z788,(R u101 Z1937 101),Z2893,(R Z3900 u20 20)⟩,⟨(R u85 Z1107 85),Z2200,Z3167,Z4042⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),Z2420,Z3446⟩,⟨(R Z506 u78 78),Z1763,(R u101 (R u85 Z2742 85) 101),Z3758⟩,⟨(R u85 (R u65 Z875 65) 85),Z2011,(R u121 Z2931 121),(R Z3937 u60 60)⟩,⟨(R u85 Z1156 85),(R u100 Z2260 100),(R (R Z3232 u59 59) u64 64),(R Z4065 u32 32)⟩⟩,⟨⟨(R u100 Z177 100),Z1541,(R Z2459 u64 64),Z3563⟩,⟨(R u79 Z556 79),(R u100 Z1846 100),Z2800,Z3789⟩,⟨(R Z959 u20 20),Z2064,(R u121 Z2977 121),(R Z3982 u20 20)⟩,⟨Z1226,(R u101 Z2311 101),Z3292,(R Z4097 u60 60)⟩⟩,⟨⟨Z394,(R u79 Z1589 79),Z2548,Z3613⟩,⟨(R u79 Z657 79),(R u101 Z1891 101),Z2839,Z3866⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2140 u44 44) u58 58),(R u92 Z3088 92),(R Z4023 u20 20)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2346,Z3310,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4145 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1341,Z2361,Z3318⟩,⟨Z404,(R u79 Z1599 79),(R Z2588 u116 116),Z3641⟩,⟨Z694,(R u37 Z1906 37),Z2851,Z3876⟩,⟨(R u85 Z1068 85),Z2164,(R u57 Z3112 57),(R Z4028 u20 20)⟩⟩,⟨⟨(R u65 Z62 65),(R u92 Z1435 92),Z2399,Z3375⟩,⟨Z472,Z1729,(R Z2641 u116 116),Z3715⟩,⟨(R u79 Z810 79),(R u37 Z1959 37),(R Z2908 u116 116),(R Z3918 u78 78)⟩,⟨Z1128,Z2219,(R (R Z3181 u58 58) u64 64),(R Z4050 u32 32)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R u79 Z2427 79),Z3488⟩,⟨Z520,(R Z1788 u36 36),Z2765,Z3763⟩,⟨(R Z906 u20 20),(R u100 Z2042 100),(R u121 Z2936 121),(R Z3945 u78 78)⟩,⟨(R u85 Z1169 85),(R u100 Z2267 100),Z3239,(R Z4071 u32 32)⟩⟩,⟨⟨(R u100 Z187 100),Z1553,Z2483,Z3570⟩,⟨(R Z586 u28 28),(R (R u100 Z1865 100) u116 116),Z2811,Z3826⟩,⟨Z983,(R u57 Z2080 57),(R u121 Z3026 121),Z3996⟩,⟨(R u57 Z1251 57),Z2329,Z3299,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1366 u28 28) u59 59),Z2372,Z3323⟩,⟨(R u65 Z437 65),(R u92 Z1644 92),Z2592,Z3651⟩,⟨(R u79 Z771 79),(R u37 Z1912 37),Z2858,Z3880⟩,⟨(R u21 Z1081 21),Z2168,(R u121 Z3137 121),(R Z4032 u20 20)⟩⟩,⟨⟨(R u65 Z66 65),(R u92 Z1440 92),(R u79 Z2412 79),Z3433⟩,⟨Z476,(R u100 Z1749 100),(R Z2645 u116 116),Z3721⟩,⟨Z823,(R u101 Z1985 101),(R u57 Z2924 57),(R Z3925 u32 32)⟩,⟨(R u21 Z1133 21),Z2250,Z3205,Z4056⟩⟩,⟨⟨(R u65 Z129 65),Z1518,Z2437,Z3517⟩,⟨(R Z538 u15 15),(R u100 Z1799 100),Z2790,Z3776⟩,⟨Z925,(R u100 Z2049 100),(R u121 Z2942 121),(R Z3952 u78 78)⟩,⟨Z1215,(R u37 Z2281 37),Z3258,(R Z4075 u32 32)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R (R Z1577 u15 15) u32 32),Z2487,Z3578⟩,⟨Z593,(R (R u100 Z1869 100) u116 116),Z2815,Z3831⟩,⟨(R u92 Z1023 92),(R u121 Z2102 121),(R u121 Z3036 121),(R Z4011 u60 60)⟩,⟨Z1282,Z2335,Z3303,Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4160,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u92 Z1425 92),(R Z2381 u78 78),Z3331⟩,⟨(R u65 Z446 65),(R u37 (R u1 Z1672 1) 37),Z2604,Z3666⟩,⟨(R u79 Z775 79),(R u101 Z1933 101),(R Z2883 u64 64),Z3884⟩,⟨(R u85 Z1103 85),(R (R Z2193 u44 44) u59 59),(R u121 Z3150 121),Z4039⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1461 21),Z2416,Z3439⟩,⟨Z495,(R u100 Z1754 100),(R u37 (R u21 Z2719 21) 37),Z3746⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1996 101),(R u57 Z2928 57),Z3931⟩,⟨(R u21 Z1143 21),Z2255,Z3210,(R Z4062 u60 60)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z1524 u32 32),(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨(R u79 Z550 79),Z1811,Z2795,Z3784⟩,⟨Z936,(R u100 Z2055 100),(R u121 Z2974 121),(R Z3959 u78 78)⟩,⟨Z1221,Z2299,Z3262,Z4082⟩⟩,⟨⟨(R Z349 u69 69),Z1586,(R u121 Z2516 121),Z3608⟩,⟨(R (R Z639 u5 5) u15 15),(R u37 (R Z1888 u5 5) 37),Z2829,Z3840⟩,⟨(R u92 Z1032 92),Z2117,(R u121 Z3040 121),(R (R Z4019 u20 20) u32 32)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2343,Z3307,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4164,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1430 92),Z2387,Z3341⟩,⟨Z459,(R u101 (R u65 Z1698 65) 101),(R Z2616 u59 59),Z3708⟩,⟨Z790,(R u101 Z1939 101),Z2899,(R Z3903 u32 32)⟩,⟨(R u85 Z1108 85),Z2201,Z3168,Z4044⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1484 85),(R u79 Z2421 79),Z3451⟩,⟨(R Z510 u78 78),Z1765,(R u101 (R u85 Z2745 85) 101),Z3759⟩,⟨Z883,Z2019,(R u121 Z2932 121),Z3938⟩,⟨(R u85 Z1159 85),Z2261,(R (R Z3233 u59 59) u64 64),(R Z4066 u32 32)⟩⟩,⟨⟨(R u100 Z180 100),(R Z1547 u78 78),(R (R Z2460 u44 44) u64 64),Z3564⟩,⟨(R u79 Z557 79),(R u100 Z1848 100),Z2802,Z3791⟩,⟨Z969,(R u57 Z2067 57),(R u121 Z2978 121),Z3986⟩,⟨Z1227,(R u101 Z2316 101),Z3294,(R Z4098 u60 60)⟩⟩,⟨⟨Z399,Z1592,Z2551,Z3620⟩,⟨(R u79 Z660 79),(R u101 Z1894 101),Z2840,Z3868⟩,⟨(R u85 Z1060 85),(R (R Z2141 u44 44) u58 58),(R Z3099 u116 116),(R Z4024 u20 20)⟩,⟨(R u92 Z1316 92),Z2348,Z3312,Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4147,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1363 u28 28) u59 59),Z2366,Z3319⟩,⟨Z405,(R u92 Z1637 92),(R Z2589 u116 116),Z3644⟩,⟨Z697,(R u37 Z1907 37),Z2853,Z3877⟩,⟨(R u85 Z1073 85),Z2165,(R u57 Z3117 57),(R Z4029 u20 20)⟩⟩,⟨⟨(R u65 Z63 65),(R u92 Z1437 92),(R Z2406 u15 15),Z3380⟩,⟨Z473,Z1732,(R Z2642 u116 116),Z3716⟩,⟨(R u79 Z811 79),(R u37 Z1961 37),(R Z2910 u116 116),Z3921⟩,⟨Z1129,Z2220,(R Z3183 u58 58),Z4052⟩⟩,⟨⟨(R u65 Z118 65),Z1506,(R u79 Z2428 79),Z3491⟩,⟨Z521,(R u100 Z1796 100),Z2767,Z3764⟩,⟨Z921,(R u100 Z2043 100),(R u121 Z2937 121),(R (R Z3946 u32 32) u78 78)⟩,⟨(R u85 Z1170 85),(R u100 Z2269 100),Z3240,(R Z4072 u32 32)⟩⟩,⟨⟨Z188,Z1566,Z2484,Z3572⟩,⟨(R (R Z588 u28 28) u44 44),(R u100 Z1866 100),Z2812,Z3827⟩,⟨Z988,(R u121 Z2093 121),(R u121 Z3027 121),Z3998⟩,⟨(R u121 Z1271 121),Z2330,Z3300,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4156 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u92 Z1372 92),(R Z2377 u78 78),Z3325⟩,⟨(R u65 Z440 65),(R u92 Z1651 92),(R Z2593 u116 116),Z3661⟩,⟨(R u79 Z772 79),(R u37 Z1913 37),Z2859,Z3881⟩,⟨(R u21 Z1082 21),Z2169,(R u121 Z3138 121),(R Z4033 u20 20)⟩⟩,⟨⟨(R u65 Z67 65),(R u92 Z1441 92),Z2413,Z3434⟩,⟨Z478,(R u100 Z1750 100),Z2648,Z3722⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),(R u57 Z2925 57),Z3927⟩,⟨(R u21 Z1140 21),(R u100 Z2251 100),Z3206,Z4057⟩⟩,⟨⟨(R u65 Z130 65),Z1519,Z2439,Z3519⟩,⟨(R u79 Z543 79),(R u100 Z1800 100),Z2791,Z3778⟩,⟨Z929,(R u100 Z2050 100),(R u121 Z2944 121),(R Z3953 u78 78)⟩,⟨Z1217,(R u37 Z2287 37),Z3259,(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1582 79),Z2488,Z3579⟩,⟨(R u92 Z603 92),(R (R u100 Z1870 100) u116 116),Z2823,Z3832⟩,⟨(R u92 Z1026 92),(R u121 Z2106 121),(R u121 Z3037 121),(R Z4012 u60 60)⟩,⟨Z1288,Z2340,Z3304,Z4124⟩⟩⟩,⟨⟨⟨⟨Z35,Z4161,Z35,Z35⟩,(R u92 Z1427 92),Z2382,Z3333⟩,⟨(R u65 Z447 65),(R u37 (R u1 Z1677 1) 37),Z2607,Z3668⟩,⟨(R u79 Z776 79),(R u101 Z1934 101),(R Z2884 u64 64),Z3885⟩,⟨(R u85 Z1105 85),(R (R Z2194 u44 44) u59 59),Z3155,Z4040⟩⟩,⟨⟨Z87,(R u21 Z1462 21),(R u79 Z2417 79),Z3443⟩,⟨Z500,Z1755,(R u37 (R u21 Z2720 21) 37),Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3933⟩,⟨(R u21 Z1144 21),Z2256,Z3211,Z4063⟩⟩,⟨⟨(R u100 Z174 100),Z1530,(R Z2457 u44 44),Z3525⟩,⟨(R u79 Z551 79),Z1817,Z2796,Z3786⟩,⟨Z954,(R u100 Z2056 100),(R u121 Z2975 121),(R Z3960 u78 78)⟩,⟨Z1223,(R u101 Z2304 101),Z3263,Z4084⟩⟩,⟨⟨Z366,(R u79 Z1587 79),Z2537,Z3610⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1889 101),Z2837,Z3854⟩,⟨(R Z1038 u116 116),Z2135,(R u121 Z3041 121),(R Z4020 u20 20)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2344,Z3308,(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4165 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u92 Z1431 92),Z2388,Z3351⟩,⟨Z462,(R u101 (R u65 Z1703 65) 101),(R Z2618 u59 59),Z3710⟩,⟨Z792,(R u101 Z1940 101),Z2901,Z3907⟩,⟨(R u85 Z1109 85),Z2214,Z3178,(R Z4047 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1490 85),(R u79 Z2424 79),Z3454⟩,⟨Z512,Z1782,(R u101 (R u85 Z2746 85) 101),Z3760⟩,⟨Z900,Z2020,(R u121 Z2933 121),Z3939⟩,⟨(R u85 Z1166 85),(R u100 Z2263 100),(R (R Z3234 u59 59) u64 64),(R Z4068 u32 32)⟩⟩,⟨⟨(R u100 Z182 100),(R Z1549 u78 78),(R (R Z2461 u44 44) u64 64),Z3566⟩,⟨Z558,(R u100 Z1849 100),Z2803,Z3792⟩,⟨Z971,(R u57 Z2070 57),(R u121 Z2980 121),(R Z3987 u32 32)⟩,⟨Z1228,(R u101 Z2317 101),Z3295,Z4114⟩⟩,⟨⟨Z401,(R u79 Z1595 79),Z2557,Z3632⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1895 101),Z2841,Z3873⟩,⟨(R u85 Z1062 85),(R Z2142 u58 58),Z3105,(R Z4025 u20 20)⟩,⟨(R u92 Z1317 92),Z2354,Z3314,(R Z4138 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
