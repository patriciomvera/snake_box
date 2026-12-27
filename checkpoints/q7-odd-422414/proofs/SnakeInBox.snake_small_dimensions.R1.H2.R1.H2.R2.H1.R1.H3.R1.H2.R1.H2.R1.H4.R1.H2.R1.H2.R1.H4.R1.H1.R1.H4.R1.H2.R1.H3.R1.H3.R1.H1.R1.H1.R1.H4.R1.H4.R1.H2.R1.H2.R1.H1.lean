import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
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
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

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
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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
private def s2400002 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 136350046027806) (lf 155655) (lf 155655)) (lf 100616656707719) (lf 7583965263) (lf 139104933028053)) (node (node (lf 2080497671) (lf 138552827412566) (lf 2080497671) (lf 2080497671)) (lf 1089971177462849698) (lf 14430150809) (lf 3309861)) (node (lf 47832447049751) (lf 499741) (lf 1876195) (lf 3244381)) (node (lf 18144022421519) (lf 13490512009) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 11208302727) (lf 15704809578) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 941365585509941392) (lf 136905574121656)) (node (node (lf 10035389081661512728588) (lf 16242221170) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 16443187381) (lf 12765570287955624935450) (lf 3424567)) (node (lf 100615985488007) (lf 21475328056) (lf 127558852821190) (lf 3424615)) (node (lf 2214846489) (lf 120410416455883) (lf 9298240007367613317292) (lf 133050571571216))) (node (node (node (lf 2885804043) (lf 128655075131446) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 133605361361107) (lf 3162371)) (node (node (lf 3422773267) (lf 138554572243056) (lf 3422773267) (lf 3422773267)) (lf 1515577) (lf 8389369885) (lf 3178821)) (node (lf 2080595987) (lf 1876173) (lf 136905372803303) (lf 3342701)) (node (lf 88521223381137) (lf 6241755211) (lf 64329148555347) (lf 131951596797976))) (node (node (node (lf 86321394720907) (lf 13825253454) (lf 86321394720907) (lf 86321394720907)) (lf 97318323159184) (lf 14295916693) (lf 3293455)) (node (lf 117108525670547) (lf 136901614297241) (lf 1585318752055590944) (lf 3178833)) (node (lf 981871590655615114) (lf 127008023060679) (lf 1630361895557480490) (lf 3252619)) (node (lf 1482915) (lf 43435743043599) (lf 133605831098546) (lf 133051376877596)))) (node (node (node (node (lf 1335431) (lf 1335363) (lf 1335431) (lf 1335431)) (lf 819747502366670982) (lf 7583965257) (lf 9150688575524852891828)) (node (node (lf 81605370651179753903570950) (lf 128657491050586) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3825639475) (lf 16711852185) (lf 3309863)) (node (lf 84023517546404981246148614) (lf 8389107741) (lf 1892455) (lf 3375457)) (node (lf 10551960966121102950414) (lf 1908937) (lf 139104396091627) (lf 86871082516496))) (node (node (node (lf 13355835527) (lf 16241680498) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 63227757764691) (lf 1711436585663037532)) (node (node (lf 114910844559501) (lf 16913309820) (lf 114910844559501) (lf 114910844559501)) (lf 1499191) (lf 120410617757850) (lf 3391803)) (node (lf 7896026202252887867526) (lf 581699) (lf 127008761233574) (lf 3211625)) (node (lf 270367) (lf 120410282221707) (lf 202317723697256) (lf 86871619387416))) (node (node (node (lf 9597722763) (lf 138550679928886) (lf 9597722763) (lf 9597722763)) (lf 12685025453) (lf 120410953375891) (lf 3260675)) (node (lf 12013707411) (lf 8120639543) (lf 778319) (lf 3342661)) (node (lf 6107160603) (lf 47834058006599) (lf 136904835915945) (lf 3457393)) (node (lf 319523) (lf 7315628109) (lf 1666395641519816786) (lf 86871887822876))) (node (node (node (lf 112711552868493) (lf 131955220676686) (lf 112711552868493) (lf 112711552868493)) (lf 1466419) (lf 1761367) (lf 3277079)) (node (lf 954862087519248530) (lf 1116994424628740264) (lf 63229100089443) (lf 3162451)) (node (lf 86322065875085) (lf 127007486173319) (lf 129758144512170) (lf 3539321)) (node (lf 1482925) (lf 12322848423038629232654) (lf 68727329415253) (lf 10940039198)))) (node (node (node (node (lf 89070240874630) (lf 14362632278) (lf 89070240874630) (lf 89070240874630)) (lf 7046766631) (lf 132505178595533) (lf 66528306077753)) (node (node (lf 113809185431687) (lf 138553095848026) (lf 113809185431687) (lf 113809185431687)) (lf 7852204085) (lf 136353670561944) (lf 3457327)) (node (lf 87421443301511) (lf 8389107741) (lf 56631493189671) (lf 3490145)) (node (lf 10805829775) (lf 58829174317131) (lf 139104127639725) (lf 113259361976336))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 876587) (lf 63227757748243) (lf 139104664527037)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1396146674501828630) (lf 6241869909) (lf 3350935)) (node (lf 10805780631) (lf 630857) (lf 62129454243881) (lf 3391851)) (node (lf 270365) (lf 129206509461643) (lf 132507057856689) (lf 10201096216))) (node (node (node (lf 10403045515) (lf 15435874371) (lf 10403045515) (lf 10403045515)) (lf 15906218125) (lf 1089988771796639890) (lf 3449251)) (node (lf 14161207443) (lf 8120639541) (lf 6376087583) (lf 3162443)) (node (lf 87421711769739) (lf 56630151012359) (lf 136904835670185) (lf 3359091)) (node (lf 1368227) (lf 15906513101) (lf 134706483716307) (lf 10469531676))) (node (node (node (lf 1171471) (lf 119861129461846) (lf 1171471) (lf 1171471)) (lf 7717969971) (lf 1540282755446259734) (lf 3440927)) (node (lf 30238650343447) (lf 3422904347) (lf 133606435250403) (lf 3408215)) (node (lf 6936696433977169445004) (lf 1035945575462789254) (lf 129207784521898) (lf 3391869)) (node (lf 1368103) (lf 936862535504150670) (lf 112434676543674628493180980) (lf 117658348077086)))) (node (node (node (node (lf 4764852231) (lf 1876131) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 132505178595473) (lf 206716307046456)) (node (node (lf 711647915559436422) (lf 15705350250) (lf 711647915559436422) (lf 711647915559436422)) (lf 12148170901) (lf 51133398212635) (lf 3309875)) (node (lf 118207768879239) (lf 138551150149804) (lf 1612345298024710182) (lf 3309923)) (node (lf 720663361889681550) (lf 58829979607051) (lf 132507057627309) (lf 15369109520))) (node (node (node (lf 110511187435657) (lf 119858981978166) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 102158438020455122562727954) (lf 16980476092)) (node (node (lf 1204243) (lf 136355146301546) (lf 1204243) (lf 1204243)) (lf 12416639143) (lf 68725718605909) (lf 3473729)) (node (lf 6789122479188201341064) (lf 1679561) (lf 66528037642281) (lf 3539307)) (node (lf 270353) (lf 1053962173263995018) (lf 132506990543024) (lf 10201374744))) (node (node (node (lf 13624369291) (lf 16643981379) (lf 13624369291) (lf 13624369291)) (lf 20267188238) (lf 7852433491) (lf 3383707)) (node (lf 7748434236364146507923) (lf 101717107974297) (lf 6376005665) (lf 3359055)) (node (lf 120407194820755) (lf 98531217821732469624815622) (lf 1925227) (lf 3228021)) (node (lf 434217) (lf 1695823) (lf 134156727894226) (lf 10469810204))) (node (node (node (lf 5301739535) (lf 128657222615126) (lf 5301739535) (lf 5301739535)) (lf 133602945179827) (lf 14430036119) (lf 3178789)) (node (lf 47830836371475) (lf 172626681348122) (lf 827491) (lf 3391835)) (node (lf 846763051944411276) (lf 7047094345) (lf 62129722712109) (lf 3383707)) (node (lf 3691307015) (lf 1712209) (lf 136905641320629) (lf 126454441230366))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138549069316126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 5436465169) (lf 139104933028021)) (node (node (lf 43432789794823) (lf 14630559834) (lf 43432789794823) (lf 43432789794823)) (lf 1089970077883973778) (lf 16711868617) (lf 3326245)) (node (lf 47832446984199) (lf 1024061) (lf 1908965) (lf 3277149)) (node (lf 17044242358287) (lf 1712329) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 13355786375) (lf 16107044899) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 1080978823225868432) (lf 2072701)) (node (node (lf 79724190736521) (lf 16643981413) (lf 79724190736521) (lf 79724190736521)) (lf 12685058197) (lf 12765570287405265141786) (lf 3473719)) (node (lf 118208171532423) (lf 175925887434784) (lf 127558852821158) (lf 3457383)) (node (lf 2214846489) (lf 129206509478091) (lf 1974385) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 131953610063926) (lf 5033287691) (lf 5033287691)) (lf 12684992683) (lf 120410819158163) (lf 3187075)) (node (node (lf 5570256915) (lf 136355683172466) (lf 5570256915) (lf 5570256915)) (lf 3825655861) (lf 105181121517887267174711324) (lf 3195205)) (node (lf 50029859659795) (lf 1876181) (lf 132506789404873) (lf 3285391)) (node (lf 88521290514584) (lf 7315497035) (lf 64329148555315) (lf 133051108442136))) (node (node (node (lf 112709673787531) (lf 15369617486) (lf 112709673787531) (lf 112709673787531)) (lf 131953275011240) (lf 2007253) (lf 3490065)) (node (lf 99516339658901) (lf 136901614280857) (lf 193520355377184) (lf 3211601)) (node (lf 981870491076804746) (lf 127007083520135) (lf 130307900334283) (lf 3375481)) (node (lf 1417385) (lf 12322848423588720623686) (lf 2007157) (lf 136349911810076)))) (node (node (node (node (lf 1204363) (lf 13825064995) (lf 1204363) (lf 1204363)) (lf 1035920284480454790) (lf 5436416017) (lf 9298262528114529304756)) (node (node (lf 87420906365067) (lf 131956025983066) (lf 87420906365067) (lf 87420906365067)) (lf 4094074931) (lf 16711753881) (lf 3359023)) (node (lf 87421443301523) (lf 8389107765) (lf 57731273482311) (lf 3408225)) (node (lf 10551960965571011592206) (lf 15638012041) (lf 132507057873101) (lf 10939924496))) (node (node (node (lf 11208417415) (lf 16643981347) (lf 11208417415) (lf 11208417415)) (lf 368683) (lf 63228026200147) (lf 1711436585663037500)) (node (node (lf 114910844690577) (lf 128658296356966) (lf 114910844690577) (lf 114910844690577)) (lf 31339772796967) (lf 14698561690) (lf 3473723)) (node (lf 1253401) (lf 614467) (lf 1908841) (lf 3309929)) (node (lf 2214830105) (lf 129206375243915) (lf 202317723697232) (lf 10200834072))) (node (node (node (lf 10403029131) (lf 13825065027) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 133605092909203) (lf 3293443)) (node (lf 14161191059) (lf 66524279136297) (lf 778271) (lf 3162439)) (node (lf 6107127827) (lf 56630687899719) (lf 136905372803273) (lf 3482023)) (node (lf 352291) (lf 14027432139) (lf 1666395641519816754) (lf 10469269532))) (node (node (node (lf 112711552966797) (lf 133054732320846) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 47834326425623) (lf 3293463)) (node (lf 1237015) (lf 4094058539) (lf 106993846205060452603936802) (lf 3293523)) (node (lf 103914386186389) (lf 127008023044231) (lf 1062978719843958954) (lf 3187075)) (node (lf 1876141) (lf 114912858300615) (lf 68727597867093) (lf 100066161770526)))) (node (node (node (node (lf 1105927) (lf 14630469667) (lf 1105927) (lf 1105927)) (lf 7046897705) (lf 114912858316945) (lf 206716307144808)) (node (node (lf 113810124972175) (lf 15435874405) (lf 113810124972175) (lf 113810124972175)) (lf 7852236853) (lf 1794139) (lf 3506479)) (node (lf 100615985504407) (lf 139100905971869) (lf 1612345848116297798) (lf 3514795)) (node (lf 10671579287) (lf 58829979639883) (lf 130307900154029) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 12214362166) (lf 84122371432583) (lf 84122371432583)) (lf 7181000715) (lf 63228026183699) (lf 16980541676)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1396146674501730326) (lf 6241869901) (lf 3375425)) (node (lf 10268893321) (lf 696393) (lf 66527500755017) (lf 3441003)) (node (lf 2214797329) (lf 129207314768011) (lf 132507057660081) (lf 113259898847256))) (node (node (node (lf 11476787339) (lf 15704342595) (lf 11476787339) (lf 11476787339)) (lf 2886000655) (lf 1089990970819895442) (lf 3482023)) (node (lf 12013756563) (lf 3825541145) (lf 6376054863) (lf 3244363)) (node (lf 120407194837147) (lf 56630687883271) (lf 8855486620552901755048) (lf 3391859)) (node (lf 1400995) (lf 14027432077) (lf 134706483716275) (lf 113260167282716))) (node (node (node (lf 17043571204107) (lf 14362124374) (lf 17043571204107) (lf 17043571204107)) (lf 7717937171) (lf 12617996332616565440534) (lf 3473695)) (node (lf 47830836387863) (lf 172627352502314) (lf 1053968771944571042) (lf 3424599)) (node (lf 720662262378037388) (lf 1646665) (lf 1941613) (lf 3416479)) (node (lf 3691323431) (lf 114363102478478) (lf 112434676557187076642734132) (lf 119857371365406)))) (node (node (node (node (lf 2617434119) (lf 15435874339) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 132505178579089) (lf 16712114409)) (node (node (lf 927820697673220230) (lf 16107044965) (lf 927820697673220230) (lf 927820697673220230)) (lf 16443154611) (lf 50033349713947) (lf 3326259)) (node (lf 118209782161559) (lf 1499295) (lf 128108608643271) (lf 3342691)) (node (lf 1318945) (lf 99739700883462732043010058) (lf 139104127393965) (lf 126453501706256))) (node (node (node (lf 900812294652502150) (lf 12214640694) (lf 900812294652502150) (lf 900812294652502150)) (lf 4094009387) (lf 120410953392339) (lf 139104597409980)) (node (node (lf 1812127763) (lf 138554169589866) (lf 1812127763) (lf 1812127763)) (lf 12282388631) (lf 68725718605853) (lf 3506497)) (node (lf 1269787) (lf 1745097) (lf 108807456308923179341512744) (lf 3178861)) (node (lf 88521357631641) (lf 1053962173398212746) (lf 132506722107568) (lf 15369175064))) (node (node (node (lf 13624500363) (lf 16912449603) (lf 13624500363) (lf 13624500363)) (lf 166029074677774) (lf 7852499029) (lf 3162383)) (node (lf 86321931657363) (lf 136901614297269) (lf 6241787937) (lf 3457359)) (node (lf 120407194820747) (lf 118211393167559) (lf 1630362445917470794) (lf 3277173)) (node (lf 10773348927599370633250) (lf 44535523139655) (lf 134156727894194) (lf 126454307012636))) (node (node (node (lf 2080497675) (lf 131955757547606) (lf 2080497675) (lf 2080497675)) (lf 133602810945683) (lf 118211661586583) (lf 3195173)) (node (lf 47832446984211) (lf 1548349) (lf 860261) (lf 3490139)) (node (lf 846764701413179532) (lf 14027399367) (lf 68726792478797) (lf 3408255)) (node (lf 6912663591) (lf 5436465229) (lf 139104664576213) (lf 128653464518686))))) (node (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 127004935774343) (lf 62127843434513) (lf 139104664330421)) (node (node (lf 5301723143) (lf 15369715802) (lf 5301723143) (lf 5301723143)) (lf 1089971177395601554) (lf 14430052505) (lf 3162407)) (node (lf 84022336846697872777953286) (lf 8389107765) (lf 1941733) (lf 3342685)) (node (lf 10551960966121102983190) (lf 15638077641) (lf 110016824868412175078228012) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 16107462768) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 1728595) (lf 68727329366077)) (node (node (lf 97316511015053) (lf 16644874360) (lf 97316511015053) (lf 97316511015053)) (lf 16443220149) (lf 120410684874907) (lf 3522871)) (node (lf 118209782210711) (lf 21475328032) (lf 1044962122311188646) (lf 3539303)) (node (lf 2214846481) (lf 113813212455051) (lf 62129722695761) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 133053121708086) (lf 2885902347) (lf 2885902347)) (lf 11611234445) (lf 133604958691475) (lf 3195139)) (node (node (lf 5570453523) (lf 138554706460786) (lf 5570453523) (lf 5570453523)) (lf 3825655849) (lf 778331) (lf 3227973)) (node (lf 2080595979) (lf 125358554317000) (lf 132506789404841) (lf 3375473)) (node (lf 88521290481808) (lf 6241787981) (lf 64329148424243) (lf 136349643374616))) (node (node (node (lf 95118293082253) (lf 126457662455886) (lf 95118293082253) (lf 95118293082253)) (lf 131953275011216) (lf 1745045) (lf 3162391)) (node (lf 117108525703317) (lf 136901614182553) (lf 193520221159456) (lf 3244369)) (node (lf 981871590588432522) (lf 127008023109831) (lf 130307900137643) (lf 3424633)) (node (lf 1482921) (lf 12322848423588720623630) (lf 68727597867123) (lf 138548935098396)))) (node (node (node (node (lf 1335435) (lf 13825761358) (lf 1335435) (lf 1335435)) (lf 1384489) (lf 7583965201) (lf 9298276040562678857908)) (node (node (lf 113809185431691) (lf 133055537627226) (lf 113809185431691) (lf 113809185431691)) (lf 7852171315) (lf 136353804878024) (lf 3408175)) (node (lf 100615582834835) (lf 4094009373) (lf 57731273482279) (lf 3440993)) (node (lf 10805829787) (lf 1663051) (lf 132507057873069) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 16644333688) (lf 13355901063) (lf 13355901063)) (lf 7181017131) (lf 63228026216531) (lf 1711436585662906428)) (node (node (lf 6493974569610265067656) (lf 131956831289446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 31339772796951) (lf 14698496154) (lf 3506491)) (node (lf 84122774184073) (lf 680003) (lf 66528037642343) (lf 3342697)) (node (lf 2214830105) (lf 129207314800843) (lf 202317723664464) (lf 10939990040))) (node (node (node (lf 11476770955) (lf 14362001475) (lf 11476770955) (lf 11476770955)) (lf 12684992653) (lf 133605361344659) (lf 3326211)) (node (lf 10403111059) (lf 66524279136281) (lf 6376087639) (lf 3211591)) (node (lf 6107127819) (lf 56630687948871) (lf 136905372803241) (lf 3506545)) (node (lf 417827) (lf 15906480331) (lf 1666395641519685682) (lf 10940022812))) (node (node (node (lf 918828891648401546) (lf 136353267253326) (lf 918828891648401546) (lf 918828891648401546)) (lf 7717953587) (lf 1540282755446358086) (lf 3359007)) (node (lf 17044108140563) (lf 4094058523) (lf 106994141352965631956762658) (lf 3342675)) (node (lf 103914386186381) (lf 963883583378350214) (lf 129758144315562) (lf 3219847)) (node (lf 1876149) (lf 113813078204559) (lf 68727597867061) (lf 10603749406)))) (node (node (node (node (lf 1543626759) (lf 14631067738) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 132505178595529) (lf 1693419988130267192)) (node (node (lf 113810124955787) (lf 15436914790) (lf 113810124955787) (lf 113810124955787)) (lf 12416622771) (lf 51133398278219) (lf 3522863)) (node (lf 118208171548823) (lf 139100905906333) (lf 1612345848116297766) (lf 3539297)) (node (lf 10671579279) (lf 50033081278475) (lf 139104396091597) (lf 119856431841296))) (node (node (node (lf 92919001325703) (lf 113261912113206) (lf 92919001325703) (lf 92919001325703)) (lf 129204227498123) (lf 102157552558725185994768402) (lf 139104597409980)) (node (node (lf 7674638256168252850312) (lf 131957099724906) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146124410372118) (lf 8389369947) (lf 3408193)) (node (lf 101715094446217) (lf 696397) (lf 66527500754985) (lf 3457387)) (node (lf 2214797329) (lf 981897982156300426) (lf 132506990739664) (lf 117657945423896))) (node (node (node (lf 13624270987) (lf 16107044931) (lf 13624270987) (lf 13624270987)) (lf 20267221030) (lf 1744981) (lf 3514795)) (node (lf 14161240211) (lf 8120639529) (lf 6376054815) (lf 3293515)) (node (lf 120407060603027) (lf 98530627489893313900199942) (lf 9150634525732254580904) (lf 3424627)) (node (lf 1466531) (lf 15906480269) (lf 134706483585203) (lf 117658213859356))) (node (node (node (lf 2080514063) (lf 15369683030) (lf 2080514063) (lf 2080514063)) (lf 92487031301390908245950482) (lf 14430134471) (lf 3490079)) (node (lf 47832447000599) (lf 172627352502298) (lf 1089997568963535010) (lf 3490135)) (node (lf 846764701413228692) (lf 5436416071) (lf 68727060930667) (lf 3539325)) (node (lf 6912548903) (lf 114363102445710) (lf 139104933028083) (lf 10604027934)))) (node (node (node (node (lf 4764917767) (lf 15436374118) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 132505178546321) (lf 16712114361)) (node (node (lf 927828394254614662) (lf 16108003440) (lf 927828394254614662) (lf 927828394254614662)) (lf 12685090997) (lf 12765570287955625001034) (lf 3359031)) (node (lf 118208171532435) (lf 1491102) (lf 128108608643239) (lf 3359079)) (node (lf 2214846493) (lf 99740291179273090748661770) (lf 8855504637150434525356) (lf 128652524994576))) (node (node (node (lf 1138699) (lf 15369420854) (lf 1138699) (lf 1138699)) (lf 7315234859) (lf 133605092925651) (lf 139104597409980)) (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 12282290327) (lf 8389369941) (lf 3522881)) (node (lf 2080612379) (lf 1876169) (lf 108807751456828358694338600) (lf 3244397)) (node (lf 88521357631633) (lf 1679437) (lf 1085497268139327664) (lf 126454038577176))) (node (node (node (lf 7453250302387237781643) (lf 117661569302606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030833297) (lf 1745107) (lf 3211535)) (node (lf 99516071190675) (lf 101717107875993) (lf 193520355475536) (lf 3490127)) (node (lf 711654513434574986) (lf 127007486189767) (lf 1630362445917470762) (lf 3309941)) (node (lf 1384611) (lf 44535523139599) (lf 134156727763122) (lf 128653330300956))) (node (node (node (lf 43432789794827) (lf 133055269191766) (lf 43432789794827) (lf 43432789794827)) (lf 133602945163411) (lf 118211594469526) (lf 3227941)) (node (lf 30238650327047) (lf 499765) (lf 893029) (lf 3178845)) (node (lf 1302559) (lf 1646791) (lf 68726792478765) (lf 3441023)) (node (lf 6912532487) (lf 5436465225) (lf 139104664576181) (lf 131951999451166))))) (node (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 127005875298439) (lf 7583965261) (lf 9298276040563618513076)) (node (node (lf 5301854223) (lf 126458467762266) (lf 5301854223) (lf 5301854223)) (lf 1482805) (lf 16711868569) (lf 3211559)) (node (lf 84023517438318590189256710) (lf 8389107757) (lf 2007269) (lf 3318163)) (node (lf 10551960966121102983182) (lf 14027399305) (lf 110016824881924623227781164) (lf 85771570872336))) (node (node (node (lf 11208351879) (lf 16241279011) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 50033618231379) (lf 68727329235005)) (node (node (lf 114908697059469) (lf 16912449637) (lf 114908697059469) (lf 114908697059469)) (lf 16443154581) (lf 14698561738) (lf 3359035)) (node (lf 118209782145159) (lf 21475295264) (lf 127558852591782) (lf 3178857)) (node (lf 2214846481) (lf 129207314784459) (lf 1657386792527921232) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 136351656640566) (lf 5033385995) (lf 5033385995)) (lf 15906218155) (lf 133605361377491) (lf 3227907)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 3825655833) (lf 778327) (lf 3293509)) (node (lf 50029859659787) (lf 1630279) (lf 136904835915977) (lf 3408241)) (node (lf 1335331) (lf 7315529805) (lf 63228563054643) (lf 138548666662936))) (node (node (node (lf 112710479126669) (lf 128656685744206) (lf 112710479126669) (lf 112710479126669)) (lf 131953274978448) (lf 16443416725) (lf 3211543)) (node (lf 954862087250813074) (lf 833265998702641304) (lf 1859683) (lf 3342673)) (node (lf 1286173) (lf 118211393151111) (lf 129758144512202) (lf 3449251)) (node (lf 1876137) (lf 12322848423588720590862) (lf 66528306159701) (lf 10603487262)))) (node (node (node (node (lf 1335443) (lf 14362001443) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 101553901283135817486237712) (lf 2039929)) (node (node (lf 87420906365063) (lf 136354072559706) (lf 87420906365063) (lf 87420906365063)) (lf 4094107701) (lf 117661972889752) (lf 3440943)) (node (lf 118207768879251) (lf 8389107757) (lf 57731273252903) (lf 3473761)) (node (lf 10805829783) (lf 50033081294923) (lf 139104127639757) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 352267) (lf 50033618214931) (lf 1711436585126035516)) (node (node (lf 7674566190327676371080) (lf 133056342933606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396146674501828646) (lf 120410617757850) (lf 3522875)) (node (lf 10268893333) (lf 811075) (lf 62129454243913) (lf 3359083)) (node (lf 2214830097) (lf 120410416439435) (lf 132507057856721) (lf 100065759117336))) (node (node (node (lf 13624254603) (lf 14630469699) (lf 13624254603) (lf 13624254603)) (lf 15906349229) (lf 981902380739747986) (lf 3350935)) (node (lf 12013723795) (lf 3825639449) (lf 6376087631) (lf 3342663)) (node (lf 87421711769747) (lf 47834057990151) (lf 132506789159081) (lf 3539313)) (node (lf 811043) (lf 13758980237) (lf 1666395090623021106) (lf 100066027552796))) (node (node (node (lf 918828892453707914) (lf 138552290541646) (lf 918828892453707914) (lf 918828892453707914)) (lf 3691405331) (lf 1540282755446358038) (lf 3408159)) (node (lf 17044108140551) (lf 4093992987) (lf 106994141370980030466244642) (lf 3359063)) (node (lf 103914654638221) (lf 1035941177416278150) (lf 1062978719843958954) (lf 3375485)) (node (lf 1026919682631073954) (lf 114363102478534) (lf 112434528969722038816768052) (lf 113260301500446)))) (node (node (node (node (lf 2617368583) (lf 1335397) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 114912858284177) (lf 206716307144760)) (node (node (lf 113810124955783) (lf 15704342629) (lf 113810124955783) (lf 113810124955783)) (lf 12685058227) (lf 51133398278171) (lf 3162419)) (node (lf 100615582834823) (lf 103915929829532) (lf 1612345848116068390) (lf 3162467)) (node (lf 10671546511) (lf 58829174300683) (lf 139104396091565) (lf 9664503824))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 94569476931722) (lf 102158438002440724053245970) (lf 16980541628)) (node (node (lf 7674638256168252833928) (lf 133056611369066) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416639155) (lf 6241869853) (lf 3440961)) (node (lf 10268876937) (lf 11953940565911115726914) (lf 66528037642313) (lf 3506539)) (node (lf 270361) (lf 1053955576194228362) (lf 132506990739632) (lf 119856968712216))) (node (node (node (lf 11476885643) (lf 16241279043) (lf 11476885643) (lf 11476885643)) (lf 20267221006) (lf 6241820755) (lf 3547567)) (node (lf 14161436819) (lf 8120639513) (lf 6375989279) (lf 3342667)) (node (lf 120407060603019) (lf 98531217785703672605851654) (lf 9150666052578913616040) (lf 3539315)) (node (lf 1859747) (lf 1062963875027697804) (lf 133605898215603) (lf 119857237147676))) (node (node (node (lf 43432789811215) (lf 126458199326806) (lf 43432789811215) (lf 43432789811215)) (lf 100617462112403) (lf 14430134423) (lf 3522847)) (node (lf 30238650327059) (lf 172627352436762) (lf 1089999767986790562) (lf 3359067)) (node (lf 846764701413228684) (lf 7047028807) (lf 62129722712141) (lf 3359103)) (node (lf 56628540153895) (lf 113813011087502) (lf 136905641320661) (lf 15369224222)))) (node (node (node (node (lf 9597689991) (lf 15704342563) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 1080978823360118984) (lf 16712016057)) (node (node (lf 1187857) (lf 16241279077) (lf 1187857) (lf 1187857)) (lf 12416622741) (lf 12765570287955625000986) (lf 3408183)) (node (lf 118209782145171) (lf 4094107681) (lf 127008828350631) (lf 3408231)) (node (lf 2214846493) (lf 99740291233316286277107722) (lf 9298226494919463764140) (lf 131951059927056))) (node (node (node (lf 1812062219) (lf 126456051843126) (lf 1812062219) (lf 1812062219)) (lf 7315365933) (lf 118211795902611) (lf 3129438)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 828762948696850582) (lf 8389369933) (lf 3547567)) (node (lf 6107144219) (lf 1745101) (lf 108807751488355205353373736) (lf 3309933)) (node (lf 88521357598865) (lf 5436448843) (lf 1990771) (lf 128653061865496))) (node (node (node (lf 1155085) (lf 119860592590926) (lf 1155085) (lf 1155085)) (lf 132503030800529) (lf 16443416787) (lf 3244303)) (node (lf 99516339626131) (lf 136901614297257) (lf 193520355475488) (lf 3539279)) (node (lf 981871590655615122) (lf 113812943986823) (lf 1630362445917274154) (lf 3342709)) (node (lf 1417379) (lf 44535523106831) (lf 1099011914909499570) (lf 131951865233436))) (node (node (node (lf 5301723147) (lf 136353804124246) (lf 5301723147) (lf 5301723147)) (lf 819754100241744018) (lf 16711868629) (lf 3260709)) (node (lf 47830836371463) (lf 499757) (lf 958565) (lf 3195229)) (node (lf 18144022454287) (lf 15638012103) (lf 68727060930637) (lf 3473791)) (node (lf 88859811120682653817520134) (lf 62127843434569) (lf 134706483601589) (lf 133051511095326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf8a464c4fd0b09 0x233620088cb8992 0x233e194832f0a25 0x23460e481cf0a29) (w 0xfca469c3830689 0x1c7246ac3f706f6 0x1de433648d78ef2 0x61446cc6b30cdb)) (q (w 0x1a3e3b3868e91b7 0xc9246ec7790d65 0x5240c248d991b2 0x200426281a911bf) (w 0x14c04c48e1911e 0x239620983f291c7 0xc9c35ec6570d79 0xc9c32a86ba91cf))) (q (q (w 0x1d9c3b248e98cea 0x1482476c6b711d7 0x12141a248ef89e2 0x23ce3bc868a91e3) (w 0x1c363b287670e19 0x1d960d484cb09c5 0x1c2247ac52d0c25 0x1e0431f48f78cda)) (q (w 0x23ee33a865511f3 0x1ddc31f48fd8312 0x24063b188ff8cb2 0x1dda481c7790ec5) (w 0x241631f87090ef2 0x235c3b1490789c6 0x242629688f50a26 0x1e6a353c7790d4d)))) (q (q (q (w 0x1e22485c8ad081a 0x1a02486c7fd081a 0xcdc0ed86c70e0e 0x24464808616921f) (w 0x1464391c6530e45 0x245648088f49227 0xc9c345c8dd0d15 0x240e481869c922f)) (q (w 0x155a48cc3ad094d 0xf2c469491b8436 0x1d1248ec3f511a7 0x16b43bb891f8ef2) (w 0xd12490c52d0c7e 0x19da491c413082e 0x8a42b446778cae 0x249e3b0873c924b))) (q (q (w 0x24a60ed85850cfa 0xcdc2c289270d89 0x198e38986628b0b 0x1d12493c1fb04a9) (w 0x12dc3ef492b91e6 0x195c3c1492d9116 0x1d2c339492f8c7e 0xd1c1fb49318d22)) (q (w 0x245e48b82549267 0x21c249ac3010fbd 0x61a49bc4c5098e 0x24ee0d489398292) (w 0x1fca48ec91d07ed 0x95a49ec4c50996 0x1c24271493f8462 0x19e43b586969283))))) (q (q (q (q (w 0xaba34bc1db04ea 0xc0c19049438592 0x251e150860c928b 0xd1238ec91f0e39) (w 0x25261bd836f0822 0x9fa4a5c931030d 0x91c31a4295852a 0x1a9c359494d8486)) (q (w 0x25462c485b4929f 0x17724a9c45d11a5 0x1dcc38549558bea 0x204400849578ee2) (w 0x256e16e813892b3 0x1aec4aec7130e21 0x1b6a4b0c4e112bf 0x1c4c36e46db8e96))) (q (q (w 0x1a824b1c6930dbb 0x1dcc35a46518ca2 0x13343f949658ee2 0x25a63bc86f692cf) (w 0x1954356496b8e12 0x25b63b986a88d5b 0x42356c6ad0df5 0x25a43b74815902a)) (q (w 0x25c6418801092df 0x18fa4b9c36507dd 0x24bc352477d8efa 0x25d61d084ac925f) (w 0xc92478c48111e1 0x25442f495f92be 0x194c3484977902a 0x25ee35c825912f3)))) (q (q (q (w 0x204442e80950021 0x57a4bec4c9098e 0x21720afc1610016 0x1fc20b0c7ef09aa) (w 0x5860b084d709a6 0xd1440cc8190021 0x2606262888492ff 0x1a724c1c4c51121)) (q (w 0x261e35989858ef2 0x9a417a49898566 0x141428386329317 0x1bce3b386f2931b) (w 0x2646238898f8ce2 0x19c2377c7790ddd 0x201c00849938ca2 0x1a443a5877e900f))) (q (q (w 0x265612c86918c7e 0x21fa34ac6570d29 0x1dc24cbc8370592 0x195433a49998ee6) (w 0x21d440881ee8cab 0x204636083368ceb 0x266e28285070c69 0x20c6454883103dd)) (q (w 0x193e0ed864f0d05 0x1a0e28085070bb5 0x176a272c95709c9 0x13c42b4499d8bea) (w 0x1c243bc86d8933f 0x268e3b986f89343 0x150446049a58de2 0xd6c1fa49a79166)))))) (q (q (q (q (q (w 0x26ae36d86729353 0x1a824d6c5950b71 0x15404c468f8d1e 0x1fc2350c3f507de) (w 0x1344438496792ce 0x129a4b3c96709aa 0xc043f249af875e 0x23743bb49b18606)) (q (w 0xc443bbc63f064a 0x26ce18087da91bb 0x1fc2406c80d0021 0x1fe24dac4c70996) (w 0x13a43fd49b78996 0x132c4ddc7ff1373 0x26fe26587f6937b 0x17624e0c4cb0fd1))) (q (q (w 0x5e24e1c5010a0e 0x74410549c5862a 0x85410d85ba8417 0x16dc1c28554938f) (w 0x1c4c3c049c98b72 0x140c28386208f03 0xe0c1c485ba9397 0xe0c1e58422939b)) (q (w 0x1d224e7c3f507ee 0x15b427b49d18ca6 0x93c2b649d380b2 0xf442d049d58486) (w 0x1de439749d78a0a 0xfd24ecc7630e5f 0x25ec19349db86d2 0x277621284ae92f7)))) (q (q (q (w 0x1d524efc92b0b51 0x1de43a847558ece 0x1de610e82608ea3 0x25ea4f0c3670061) (w 0x7ec44349e383f6 0x1d443a249e59072 0x1d4c3b9869e93cf 0x27ae3b1861893d3)) (q (w 0xbd22cfc5050b3d 0x25ea4f6c323129e 0x1dac320497b8372 0x76c001867913df) (w 0x1856295861493e3 0x20024f9c5e70c2d 0x1dcc3a949f58bca 0x172c4f482b08ea7))) (q (q (w 0x27de118825a93d3 0x200a4fcc2c91171 0x1a2c19249f593ea 0x27f618189fb84ae) (w 0x190632186410005 0xac2321c37b06e1 0x1d8c13486590d3a 0x1d1e4cc87468d3b)) (q (w 0x17324ffc02d07e9 0x190c1f94a018bca 0x253c192464387ee 0x28163b9868c9407) (w 0xb243e24a078d52 0x253c17b4a09858e 0x282e264886a929f 0x21b2506c4c91069))))) (q (q (q (q (w 0x132442f4a0f8992 0x10541a24a11898a 0x195e32b86ae9427 0x1ed2357c5e50c59) (w 0xb3430b4a15858e 0x28660fd8518942f 0x13d60eb850109e9 0x15c250dc6a70edd)) (q (w 0xfda50ec05700b2 0x1542b84a1f875a 0x131c42e4a2180a6 0x132449b83ad1447) (w 0x289e1648326944b 0x16b24f5c52d13d5 0xb244bd4a29881a 0x28b62c485689457))) (q (q (w 0x1b662d6891f0db1 0x1fba329c6530d71 0xeb448fc4c90996 0x178c3194a2f927a) (w 0x27b618089ec9463 0x18da329c6530e91 0x28d62f18a3385f6 0x27b251bc5890c65)) (q (w 0x132c3d44a3984e2 0x28f626587ea9477 0x288a51fc2710b9d 0x277c12b4a238992) (w 0x27064e080109483 0xac2521c4630c11 0x28c2522c323130e 0x18da523c5c90ae6)))) (q (q (q (w 0x132c3fd4a498bc6 0x1cd63a587349497 0xa9431946ab8d56 0x9c417a4a4d8c72) (w 0x2946118855e949f 0x8c42af86ab05ed 0x29563b9873094a7 0x203234fc5610d3e)) (q (w 0x1aac2ae4a578992 0x117c22846ab85ee 0x296e20a83f494b3 0x158252ec5b30b39) (w 0x15cc31c4a5f89d2 0xbca531c2fb14c3 0x150c2da4a658cae 0x24ae495825694cf))) (q (q (w 0x28143984a699452 0x25c26289768e63 0xaba4bbca1107b2 0x13144434a0583f6) (w 0x29b6262888894d7 0x1ba2537c4c910c9 0x14ac28946e98ed6 0x1b463b586d094e3)) (q (w 0x1862539c3ad095d 0x180431b4a758a56 0x29e62ba862e94ef 0xfd253dc6ef0e89) (w 0xdf41b74a7d86ba 0x11741a24a7f88fa 0x2a0e22384ae9503 0x1c82542c5750b55))))))) (q (q (q (q (q (q (w 0x277c12c47218ece 0x277e1b283f68ecf 0x11f2543c05107e5 0xfba544c02b005e) (w 0x8842aa4a8b86b6 0xd12546c5b50b72 0xd9c23e4a8f88c6 0xacc34782549523)) (q (w 0x2a4e1be83448d1f 0x99613381e304c9 0x145a133ca470ab5 0x157a38ec5ad0e3a) (w 0x24ac2d54a958e6a 0x1eb63d680109257 0x196632c876f0c5d 0xcdc00189ef0d81))) (q (q (w 0x9ac13789f08d83 0x7760ee801093df 0x188254bc2310d55 0xbec31c4a998a56) (w 0x2a7623186329537 0x219a279c50109e5 0xdf41b64a9f8992 0x2a8e4af84de9543)) (q (w 0x1d32552c40d09c5 0xe9c256474d8e26 0x2aa622084aa954f 0x11f2555c3ad07dd) (w 0x261c1934aad86fa 0x1d43c649878562 0x13540798184955f 0x147e28f84f49563)))) (q (q (q (w 0x2442559c7730cdd 0x241426f4ab58bca 0x2ae64d1877a956f 0x12d455dc63f093a) (w 0xe543604abd898a 0xdec2934abf871e 0x13c42ec4ac1870a 0x129c02c83b69587)) (q (w 0x17543044ac58956 0xbc42e74ac78536 0x196437b4ac98ac2 0x178c3094659893a) (w 0x15d42ad46f78a56 0x8c1c0803a9597 0x2b3e2a085ba959b 0x1b0237ccab30df1))) (q (q (w 0x18fa559c42f084e 0x1d2e3a5877f8efe 0x138a568c2d7064d 0x100c0c388f791ee) (w 0x3cc4c8407780ee 0x10ec1da4ad39562 0x7c01d4ad5868a 0x11f200fc0b70166)) (q (w 0x12d42504ad786ca 0xfd401386a095b3 0x2a1e02c8a8695b7 0x137a3bdc77b0c7d) (w 0x1b5a56ec49f12d6 0xc1ce864d0d62 0x2b862c7856695bf 0x1d343884ae38746))))) (q (q (q (q (w 0x14bc20485a68e23 0x24be49782b08e9b 0x2b9627189a107c5 0xac2573c8fb0309) (w 0x23dc0c24ae99326 0x2bae20085a691ef 0x148a4c8c9910309 0x2bbe1018aed8a8a)) (q (w 0x82a578c3fd09c5 0x1e0437a4af3842a 0x23ec46f47818c7e 0x2bd63b9877a91f7) (w 0x12d455b4af78ee2 0x1b26364833695f3 0x2bb257dc0330271 0x2bb60f785a1040a))) (q (q (w 0xfda4b2c9650c5d 0x1d2c3a44afd812a 0x1bd638986f48e93 0x18fc17c86570f05) (w 0x1a9635f86a48e97 0x1afe1f9802907dd 0xfda57fc90509b9 0x2c065488367004a)) (q (w 0x2c0e1f786bf06e1 0x11b2582c4010b55 0x61253dc5a714f6 0x1e042364b078202) (w 0x1b1c383875c9613 0x144a585c3370be2 0x80c2914b0d8a5a 0x9e42ed4b0f8a92)))) (q (q (q (w 0x11d42904b118bf2 0x2c5622e844e9627 0x2bfa362c6c5066d 0xbc1b64aff8802) (w 0x14a258bc5210a46 0x246c2944b1986d2 0x2bd4354491b8a42 0x11b257ac2f70d53)) (q (w 0x1dc63b887730de2 0xbe23b9c5f50c65 0xe8c5814b1b8292 0x2c7e10d8552963b) (w 0x2c862fc82790bb9 0x1282591c2e1091d 0x46c2484b258292 0x1b1c19b4b2788fa))) (q (q (w 0x178414d860c8d8f 0x1c343094b298bb2 0x1464108853e8e1b 0x10445464b2b8a26) (w 0x1bee38986fa965b 0x5e2389c1010561 0x1aa417a4b2f80da 0x159c02d83b48d53)) (q (w 0x24142704b318ad2 0x18fc55c849e920b 0x2cce1a688cc9573 0xc9a59ac5410b69) (w 0x75c2794b37858e 0xa0e0ea828289e7 0x1822104c1d10411 0x141c30546098a0e)))))) (q (q (q (q (q (w 0x13de0eb84f68c17 0xa1211bc1d3046d 0x141c303428583aa 0xa060ea82808c0f) (w 0x251a13fc1d504fd 0x141c30649478a0e 0x1676282859c8c1b 0x155a2a9c5030aa5)) (q (w 0x14142d045578a06 0x155628185548b43 0x24f214ac1d50529 0x141c521497792ee) (w 0x2b1e2838ac69487 0x17c229dc4fb0a75 0xca41ac45f189fe 0xe7e195839e86b3))) (q (q (w 0xe6a1cec32b0739 0x13ec29e439b8656 0x14fe27d853e8a7b 0x17ba2f9c4ff0be5) (w 0x73413a45ef89fe 0x161e27e858684eb 0x10e22c1c4fd0b05 0xcb421a4439865a)) (q (w 0x10de1968436886b 0xd5a0ffc1c903fd 0xca41aa43578652 0x13b60e784ec86ab) (w 0x13ba275c1cf09d5 0x25f44da44ef839e 0x1ae03589c492fb 0x237a4e2c50514b9)))) (q (q (q (w 0x131456c48df89a2 0x24ee265893a94bb 0x2b7a34bc1cd0d2d 0x75c4e94ad98656) (w 0x2afe1958abe93a7 0x1da56fc4c915c9 0x131457c407789ae 0x2b4e2658ad295cb)) (q (w 0x23da559c32d1565 0x131456e48f78996 0x2bb60048aec95bb 0xa325c64b0005) (w 0x1914001464d8c9a 0x191e32380028c8b 0x76a001c6490005 0x19ec0ed46498cf2))) (q (q (w 0x19ee33e81da8cf3 0x76a33ec67f03b5 0x1b0c19b41db8d02 0x18fe3c1863e866f) (w 0x1b2a33fc76b0e2d 0x1dac32d46818ed6 0x19963b586648cb7 0x1bfa342c76b0d09)) (q (w 0x1db432246c38eda 0x19e63b686788c8b 0x1d6219bc76d066d 0x1d8432346cb8ec2) (w 0x19ee3b0867a8c8f 0xa362c7610d89 0x1d0c33e40038e86 0x198638386608cfb))))) (q (q (q (q (w 0x1b52335c7070cd5 0x1c1c37546d58e0e 0x192e383864a8dd7 0x1a6a363c7070d8d) (w 0x1ac4326469b8d62 0x7460e880108c9b 0x420f0c1e10021 0x71c00841d783ae)) (q (w 0x74e0e98010838f 0x420eac1d50021 0x202400841df83be 0x1bfe40b80108d63) (w 0x42383c7e90021 0x20a40084717903a 0x1d6641280108e87 0x423b0c7cd0021))) (q (q (w 0x2084008476b905a 0x463c580108edb 0x7ba004c00903dd 0x3c0f7400d801a) (w 0x7be19784ec801f 0x13ba275c32f09d5 0x13e40f744ed865e 0x13ae27c84ea83df)) (q (w 0x13da276c4f909d9 0x117c56344ef8a02 0x1e0e1e889c489ef 0x274a3c5c4d5160d) (w 0x69c03b47cd80ae 0x1fa60d18ad280ef 0xfba404c50515d9 0x81c13f4817868e)))) (q (q (q (w 0x7541b5844e903b 0x15542dd482181ae 0x15562cf824b03c6 0x752412c0210415) (w 0xc8a414c00d0012 0x35c2ed482d8602 0x165454649c5889e 0x14cc29a890e93a7)) (q (w 0x2b4e47f86b2958f 0xbd23a4c7490b55 0x4f417a4aed8606 0xe845814b078602) (w 0x2cee35282b09673 0x2cf62ed845f0bc1 0x26ae1f489ab030d 0xfbc59fc0550771))) (q (q (w 0x92c2cf4b4187ea 0x16725a1c5b50b76 0x19322cec637049e 0x2d160c480ff01f2) (w 0x1282187c30f0c9d 0x12ec09f862f12de 0x194c192496f8612 0x2b4c1934b478606)) (q (w 0x2d2e4b283249693 0x18625a6c64d0e35 0x14ac476c32711da 0x10942ee4b4f8b6a) (w 0x2d4e16a869696a3 0xbda5aac22d121d 0x15cc5a54a1b9436 0x1d225abc5410b6a)))))))) (q (q (q (q (q (q (q (w 0x92413047498aea 0x16d42dc86390a8a 0xdac23e4b598b2a 0x10ce2198abe96b7) (w 0x19625aecaf70c59 0xc8a32cc5750726 0x17143164b5f95a6 0x2d8e17d877696c3)) (q (w 0x2d962b882470b41 0x178c2e44b678ace 0x2dae363872a96d3 0x1cfa5b6c5891661) (w 0x8fc5b7c5830d8e 0x2dce5a684ea96e3 0x13a447a89d91595 0x15fc48749d98bca))) (q (q (w 0x15d42d34acb8b02 0x16762ce863296eb 0x4ec2564b778c02 0x18ca5bdc38d16f3) (w 0xeb45b34b7d8c02 0x2dfe2a08b1696cf 0x16b25c0c3030eed 0x18e25c1c3270ca6)) (q (w 0xa943044b85854a 0x5dc06380e6970f 0xa423e4b8982f6 0x2aee1c98aba9717) (w 0x2e1e3198b870c71 0x2e362ad823d0b0d 0x14ea5c7c1b11545 0x193c3a04b918426)))) (q (q (q (w 0x2e5654e8b869727 0x160a5cbc1b70645 0x150c29045838e7a 0x2e1a5cdc3611733) (w 0xdec2da4b9d8676 0xe142db4b9f86fe 0x1bac38c4ba18b72 0x2ca221bc1ef086e)) (q (w 0x13c42b34ba389e2 0x186414885f0974b 0x2ea621e85d8974f 0x2ea25d5c2030a4d) (w 0x2e9c3094ba98bf6 0x2eb62fe85da974f 0x2ebe2c485951589 0x2ec61e283c107c5))) (q (q (w 0x14825d9c2d503b5 0x2fc21c4bb5868e 0x12b221cc46d08e2 0x2e4430b4bb782a6) (w 0x1c042614b918c26 0xe9c2b347018d8a 0x46423e4bb98b16 0xf8c021839e9777)) (q (w 0xf3c057439f87ce 0x2d6e0938b5a977b 0x137a5dfc64f0e59 0xaf42934bc192ae) (w 0x2f0e1b08543155a 0x89a5e2c3b30959 0xdfc2914bc7806e 0xc045c74bc98a52))))) (q (q (q (q (w 0x2f2e152860c971f 0xe0c5e6c38912a1 0x2f4606d80d8979f 0x2f4e25680d508a1) (w 0x262a5eac3891685 0x2f5e25585dd0276 0x113a5ecc37d11dd 0x11b25edc3b50016)) (q (w 0x10942364bdd869a 0xce42a18b4297bf 0x2f8e1c684ac97c3 0x3545f2c3b70959) (w 0x2f9e56284510016 0x2fa64888a350645 0x2fae31f86bd05ae 0x138a5f6c4890689))) (q (q (w 0x10044834bef92ba 0x2fce160832297e3 0x18b416085e30c41 0x1c2c35e89990646) (w 0x2d5c1fc84e10e2a 0x9cc2e64b578a82 0x2dae5b5853c97eb 0x18ca5fbc02f0411)) (q (w 0xe341334bf98b2a 0x99e25584ad084a 0x2fde2918bf70a41 0x2fee2c5841b0b69) (w 0x2ff621880f908e5 0xd125ffc58b0acd 0x11fc1a24c018a96 0x15c11b4c038906)))) (q (q (q (w 0x30162b385710b26 0x1372603c5470a41 0xdf458b4c09897a 0x122c5f64c0b8a42) (w 0x303607988f697db 0x18e25e9cbd3094d 0xd12607c59113aa 0x257c2714c118b1e)) (q (w 0x304e181832292bf 0xc9260ac1550955 0x9a415f4c178606 0x180c16d86209833) (w 0x2b861d38ae09837 0x30763be87550b91 0x164460fc3150c71 0x308e12082609843))) (q (q (w 0x15ba5a3cb470b59 0x10ac219456f871a 0x2f762168bdc8867 0x11342f047818f02) (w 0x2d5e1818b56984b 0x18da613c38317c1 0xf342534c29849e 0x30b62238c031857)) (q (w 0x1dca5bac40116e9 0xf2c2da4c2d985a 0x30c603280ac985f 0x1dca619c5970c69) (w 0x176261ac3450b2a 0x2ec32549c5938a 0x12741c68816986f 0x205e377896908da)))))) (q (q (q (q (q (w 0x148261cc58b0689 0xdf45814c3b86ca 0x117448c4c3d87de 0x31061d08bd2987f) (w 0x122c24483a30689 0x1b3c19883569887 0x11c05d864d15b2 0x11b424e849f003a)) (q (w 0x91c11b4c4588de 0x312614e8316988f 0x312e40886d10739 0x17242e7828d0be5) (w 0x313e22f8918989b 0xd12499c0711265 0xcfc6204c5196ee 0x2df65be83449883))) (q (q (w 0x11bc236801d06ad 0x31162168c4498a7 0x15c4029c05307e5 0x2a742464c558762) (w 0x2ffa62bc589179e 0xfac2534bff8746 0x316e1d088f098b3 0x7de29a81f70a29)) (q (w 0x205a62ec1010311 0x11141a24817885a 0x3186013820898bf 0x318e363875d0bdd) (w 0x12aa632c3891235 0x11042ee8c6781a6 0x31ae1d883f298d3 0x2392636c5f70bb1)))) (q (q (q (w 0xf342da48e58746 0x10442a0897318df 0x31ce1d183ee98e3 0x2d0a509c4111425) (w 0x31d61a284150a96 0x2c72545c4151515 0x11042ec4b1d8672 0x31e654e834498ef)) (q (w 0x1c5263dc589179e 0x2fcc3104c7d91ce 0x2cfc1fa4bf38d7a 0x123259fc36512e6) (w 0x2d0263fc339067e 0xf342aa4c8186b6 0x320e14b827e8aab 0x2a32637cc6f1685))) (q (q (w 0x178c2ee45558aaa 0x24064808618990b 0x1c2437789691889 0x9a42e746ef89be) (w 0x3116363875c92d3 0x2d0a643c71109c5 0xd1c1d085130a56 0x12aa644c3f507e6)) (q (w 0x1c245524c8b8886 0x8cc2b04c8d91fe 0x2c661038b18991f 0x3052648c2070a4d) (w 0xda42934c93889a 0x11742294c95840e 0x326610a8526992f 0x326e06a80cd15ad))))) (q (q (q (q (w 0x148264ec3b1046d 0x1d8c3094c6598ca 0x1c3638684e2993f 0x2e1a650c2fb0649) (w 0x301a651c33f0b2a 0xc0417b4c0786ba 0x329e15f831c994b 0xd12654cc451899)) (q (w 0xb7c3104cab87a2 0x1c442d64cad8a92 0x11ba388c40d154a 0x53c0cc4caf885a) (w 0x32ce216846c9963 0xbda4f5c8ff13d5 0x2f3c5a046ad8d5a 0x188265ac33906fa))) (q (q (w 0x1b7439b4cb78c06 0x32e635282b28e6f 0x16542da861b0c65 0x182e231860a9977) (w 0x8842ab4cbd8c42 0x17ac5654cbf8712 0x13c448d4cc18bda 0xac06881d09987)) (q (w 0x331e0a78806998b 0x12ba664c3010eed 0x332e224847d07da 0x305a666c2d7108d) (w 0x15c24b0c4b512c2 0x2b4c4a24ccf89e2 0xfdc20983b899a3 0xd9c25283f699a7)))) (q (q (q (w 0x117448e4cd59522 0x3366548836719af 0x2b2e29b85391595 0x2a12663c151198d) (w 0x10641f946538ca6 0x5143264cdb811a 0x253c60b4cdd8282 0x51c3254cdf8606)) (q (w 0x12dc5c74ce18286 0xbf41678322971f 0x26b620d89ac99c7 0x20f4007800d100d) (w 0x339e16a864e99cb 0x31a65a0846318d1 0x1234087844b15ad 0xcfc6344ce98922))) (q (q (w 0x3392674cce918d3 0x11742ec4ce58012 0x33b62788ceb88c6 0x16d2677c2970c6d) (w 0x10c56c4cf18a36 0x147e2df851e99e7 0x33d625680d5094d 0x33de26f896b0939)) (q (w 0x269625189a508d9 0x33e62b483cd0769 0x2e9a67dc9a107c9 0x20f46724c45988a) (w 0x2cc10f8acc99cb 0x14b44764acd815e 0x5dc063817a91db 0x8941c5801e99fb))))))) (q (q (q (q (q (q (w 0x92c31c4cff816e 0x2344034d018492 0x13c45b24d038122 0xe241a24b65974a) (w 0x13c46768c0b1a0b 0x342612485b89a0f 0x5cc0ba824d00d9 0x34361ae83449a17)) (q (w 0x6b451c4d0f92ea 0x15cc54e4d118276 0x27d439a855b123a 0x9415889e90d46) (w 0x27041b38a9101d6 0x9c468887c902aa 0xb3425283af071a 0x23c451d8c031002))) (q (q (w 0x26d449e891f0742 0x292c27484cb137e 0x3ac59d46a3945e 0x270450b8a910ed2) (w 0x176413480d30bc6 0x13cc35187ff0bc2 0x12941d78a2f0a12 0x28ec6018801059a)) (q (w 0x24f448f83a111e2 0x1a8e26589bf136a 0x118c30c869d0bb9 0x149c48e84ef0a56) (w 0x270454480250a52 0x2b5c64d836501d6 0x28ec16686a30ff2 0x129460188f11002)))) (q (q (q (w 0x26fc51783a1075e 0x132c49e891f136a 0x1ff41148a68859b 0x14ac20883d10ada) (w 0x149c3c4834509de 0x111c21d83830a52 0x270458080270122 0xd941fb807100a2)) (q (w 0x26d44df8c9b12e6 0x1a76265893d123e 0x2aac2b383831955 0xfdc038893e8d47) (w 0x111c27a86a31496 0xd9c548843b0d3a 0x26fc4da891f127a 0x172451888028ed3))) (q (q (w 0x27a63a78757150a 0x1a543518a4b137a 0x1da43fe89b709ea 0x12b420883d10d3a) (w 0x1afc1fc8383068a 0x1094223843b0ffe 0x26d44df83671522 0xbda3b4c93d123e)) (q (w 0x27a431c865705f6 0x285e62c847c93d3 0xd14534c43b094d 0x2a264df89b5127a) (w 0xb344e081271479 0x2a241d784ab019a 0xd1421d891f142e 0x105c49e89b5137e))))) (q (q (q (q (w 0x270250bc91f0826 0x2422544c4a9019a 0x242640084e913ea 0x24f259dc3090f91) (w 0xc2454b4c59894e 0x18dc3aa8b68952f 0x157440182fb0e66 0x15cc1188a970d56)) (q (w 0x4ec0ab83d70f92 0x2341f94733884a 0xfc254bca17123e 0x129a1f8c3670122) (w 0x34464da893d0892 0xfc46888a971381 0x2a5e50b891f136a 0x34461b3809107e9))) (q (q (w 0x93c03781c31599 0x118c2aa8637151a 0x28bc1b281551806 0xfd41ad83450902) (w 0x34444e089bf0742 0x2a5c1d789b5142e 0x1124255891f127a 0xebc50b8d111382)) (q (w 0x24f44da891f152e 0x17740f2860c80df 0x148429384ef0412 0x11f408f831c9a27) (w 0x2704224806f07da 0xebc50b89b51a22 0x1be48f893d152e 0x2a5c1f6c2cd0955)))) (q (q (q (w 0x49c4e04d15927a 0x28f268bc9b5023e 0xebc23e8d171a2a 0x247c1ad893d152e) (w 0x1d4c1334d15936a 0x345c51e4d1994aa 0x347668889c09a37 0x285c4da8d150892)) (q (w 0x2a5c48f893d075e 0x11f41668d1a9a2b 0x247c49e83af136a 0x29541188560859b) (w 0x26f429685130e3e 0x292c28484f31752 0xd943fc471f936a 0xd1c23f88010e3e))) (q (q (w 0xd1421d84ab059a 0xe344da89bf1a2a 0x24f454b83a1145e 0x345603787fd123e) (w 0x178460189090ffd 0x12ac484c44901a6 0x26dc27989c10892 0x26fc1a3836506ce)) (q (w 0x24f41d783a1136a 0x1bc3fe8d15123e 0x346e54b8a2f1496 0x20044ec85e10ffd) (w 0x112423e8c03019e 0x26fc28484f31a3a 0xe841c68a17136a 0x292c48f893d075e)))))) (q (q (q (q (q (w 0x1bc3fe8a97145e 0x276668d8d151006 0x31a467483891a25 0x345c0678c6509de) (w 0x2704224847d1806 0x247c4da89bf1a22 0x27644db4c69927a 0x1bc68a8d1b18d2)) (q (w 0x2a5c51783a1075e 0x1be49e891f142e 0x2a224dbcbd50aa9 0x24f448f89b51602) (w 0x276416684aa93b3 0x27664da847d127a 0xebc1fb80510951 0x24f448f89d9142f))) (q (q (w 0x10342728a7893b3 0x1ff4601855489cb 0x13cc52584ab1212 0xe841f583470a12) (w 0xebc4e089bf06b6 0x27641b3893d18b2 0x169a484c91f136a 0x27d429685c913ce)) (q (w 0x10541f745a79002 0x279e34a893e93b3 0xd141d28a870959 0xd9c1ad89c11292) (w 0x10ec2248509137e 0x247c4da893d1212 0xe8463a89b69513 0x247c49e89bf07de)))) (q (q (q (w 0x247c4df8a891426 0x24f4484843b0a12 0x943b449b7936a 0xc2426084e49513) (w 0x27040da81570f92 0x11dc24387691476 0x26fc60183a1095a 0x200c0378789123e)) (q (w 0x1ff44da893d0892 0x1bc3c4840d0b4e 0x1ff452588030aea 0x111c3ff89bd136e) (w 0x242421289b5127a 0xd141e88c5489cb 0x26fc1b3835b1382 0x28bc48f8567136a))) (q (q (w 0x275c54583448b4f 0x91c2d38aab07a2 0x10ec27a85670ae2 0x26d44df8449088e) (w 0x2464517893d123e 0x142449e891f09ca 0x13d42d386a289cb 0x246422484470876)) (q (w 0x247c4da89bf145e 0x14425645a7927a 0x247c1fb8a891382 0x1a8e4da893d0892) (w 0x1ff23b4c67b0da5 0xfe44a483d113d2 0x12c09d84250e66 0x1ffc52584ad0462))))) (q (q (q (q (w 0x14242d38447137a 0x139422483671382 0x247c351835b068a 0x26fc49e89b50876) (w 0x120c56888008d47 0x28ec0da8d190d6a 0xe84252834511e2 0x10ec3ff89bd0d46)) (q (w 0x247c4da89bf088e 0x292c49e806f0f12 0x1a8e28484e50b4e 0xfb649e83ed094d) (w 0x2ab41fa80250d41 0x1aaa399c35b082a 0x8c43e485730602 0x27044de8155153a))) (q (q (w 0xb341a283671752 0x12ac1d083af0276 0x26d44df8733094e 0x292c49e806f123e) (w 0x142427285a709e6 0x1c7c400406f8d46 0xd1c1ad8c51068a 0x12ac1c683a1059a)) (q (w 0x247c4da89bf094e 0x142427285a7127a 0x1be03787fd0d46 0x285c68b83ed1479) (w 0x1bc3fc836515ae 0xb3649e89b5123e 0x300c1a28b9b18c9 0x26fc51783a109de)))) (q (q (q (w 0x247c03787f906ca 0x24f44da843b088e 0xfb434e84ac87db 0xb3449e806f0ff2) (w 0x1a5412b406f8996 0xfb64a78324859b 0x261a272c2c71489 0x33c0ea45a7858e)) (q (w 0x176414d827e8d3b 0x254c1fa46a38bc2 0x1c7e2be862a8d57 0xc0416389890645) (w 0x24262248a7e8e67 0x178248fc4470bc1 0x24f622385d90536 0x17824a7c23b13e1))) (q (q (w 0x261e223893d04fe 0x1bc0ad815914ad 0x194c60b49899422 0x48c08e88148ca7) (w 0x14a410d8208936b 0x7e44f849b78a42 0xa3c16282ff045e 0xc9c192825704b2)) (q (w 0x173c3ab86bd0d2a 0x6e413889b709ce 0x2e42258795111a 0x1c44bb8093012e) (w 0x2b5c212845d123a 0x204c441898100de 0x24dc5088365109e 0x239c39c49779072))))))))) (q (q (q (q (q (q (q (q (w 0xec444482310ac2 0x139c0db82c7071a 0x65c4db87b707ee 0x25dc0918115136a) (w 0x1bc1b2831b1072 0x11f2473c9371422 0x261415980eb19ae 0x6dc16383270d66)) (q (w 0xfd41e588f10f6e 0x121c3db497787ee 0x278c51582c7111e 0x1c404987950372) (w 0xc6c41c81fb12ee 0x24c515879492ef 0xf341f949bd80e2 0x1c724dfc949151a))) (q (q (w 0x222c29688ed09b2 0x223c16489bd137e 0x7ec4788481090e 0x13661ad8367068e) (w 0x9c427385e11119 0x235c157851904d2 0xb1c19386b3130a 0x11d426c87b7036e)) (q (w 0xd1c18d883903f6 0x2d3427644d992ee 0x8bc00a80bd04e2 0xacc15785190462) (w 0x261446b825504b2 0x7ec19386b311e6 0x260426c806e8e3b 0x239c53589371422)))) (q (q (q (w 0x239e0db87b689b3 0xbda4bbc23104a9 0x6bc19249bd940e 0x117454849c18602) (w 0xb1c0d9871c93d3 0x136626284d88367 0x1392503c4e70ac1 0x25c4ed44e584e2)) (q (w 0x28ae22484aa942f 0x1c94517c6bd0641 0x14a2392c1fb0a32 0x311c2b34a3b86d6) (w 0xc044fd4a3d8ae2 0x6540374a458462 0x295e1c485269497 0x282429389e314dd))) (q (q (w 0x23c456a8c030712 0x8c454f84ad074e 0x1d4c52485cc9513 0x27ec346886f05f6) (w 0x9c4544825713fa 0x6e421284471416 0x9c014879108fa 0x1c426c8005011e)) (q (w 0x2834263885d10c6 0x13240378a4b0636 0x2a5e02a84ac9513 0x217426c8449101a) (w 0x2a242648a4b098e 0x283c24387b29513 0x136454484aa941f 0x292e03781971496))))) (q (q (q (q (w 0x2a263da811d0f59 0x1c5c580c3650a51 0x25f40eb81d113c6 0x1bc04b809500e2) (w 0x65e0cb806e969b 0xb245eac4870ed5 0x24c00881b9169a 0x1bc04a809712fa)) (q (w 0x292c04b8095100e 0x2543d6831b00de 0x25f60378a4b012e 0x342c43c8a450fa9) (w 0x25d40658cf5075a 0x332c3c981b90956 0x131c26c897d02b2 0x292c049809500e2))) (q (q (w 0x2dca4bec19700de 0x95c2e78231045e 0x21f4479875104e2 0x109422681f90d66) (w 0x12ac4bd89e3064e 0x1e4c41b81b5142a 0xc6c665880f109a 0x131c26c80b902b2)) (q (w 0x1bc525809300e2 0x65e4be812b032e 0xc6c40382c71699 0x6d40378097012a) (w 0x25c4be81970022 0x1bc52580950126 0x6d65ea87ac832f 0x28e24bdc2c70592)))) (q (q (q (w 0x261c3a1897b0362 0x25ee403876103ae 0xd1c1b5872514dd 0x111c4c3847d09ce) (w 0xc045068a391416 0xb1c1648a0e8e4b 0x1f4c0d8872512fb 0x13244bd8cd5141a)) (q (w 0x56c0a9813b0636 0x1bc0cb84d90332 0x10442a986208e4b 0x3a459c81e5054e) (w 0xd7c09c848917da 0x2fb2074c3690046 0x3a41fa83f70796 0x54c1608997142a))) (q (q (w 0x56c4ac88751446 0x131c41b84d90332 0x1462074c06f0636 0x139c43b81f3068e) (w 0x15c427881db07ee 0x8bc43c864b075a 0xbdc11482310456 0x9bc35986a711ae)) (q (w 0x27b4191887d04d6 0x6c418080e91472 0x256441b87d50026 0x288c407884d10e6) (w 0x4ec0a9815b0e4a 0x136403781990636 0x281a074c197098e 0x21dc35985290e5e)))))) (q (q (q (q (q (w 0x1ccc18081fb0646 0x21e41c681ad0462 0x288c26c83f7075a 0x28520d6c197098e) (w 0x7ec3474725898e 0x1392347cac110ee 0x11040ba887d05f6 0x1a3c1a284ab08c2)) (q (w 0xeb40db88790462 0x54c1fa83f712ea 0x1ed439281ad0faa 0x1bc088802b005a) (w 0x288c075819709b2 0x12b20d6c4c710ea 0x20da272c3af02b6 0x13944ac8121035a))) (q (q (w 0x131c26c806f1446 0x13a434f412181d2 0xb1c11887430566 0x201c0fd81d7130e) (w 0xe341d687170eda 0x7440eb83f70a52 0x64c25541ad89ca 0x3ac0d6847b0327)) (q (w 0x49426381151512 0x12aa0d6c12309ca 0x9c4505847b888e 0x28343d981b70b4e) (w 0x45409181ad1312 0x3a40758121024a 0x65c26484d900de 0x66406884aa81d3)))) (q (q (q (w 0x1bc0cb80e902b2 0xd944db40e989b2 0x7f40fa89f08243 0x3a40c6806e832f) (w 0xa0c14d8620835b 0x139613885cc89b3 0xe342d3c5730ad9 0x1bc0c780e88d1f)) (q (w 0x1464197871c8d3f 0x72c46b89cf068e 0x1acc47981fb04aa 0x168c074819b064e) (w 0xca419785188e3b 0x54044865f0c8e 0xabc0e58041017a 0x7ec12a82590566))) (q (q (w 0x1acc479898511ae 0x1c7404f83d9064e 0x1bc074819b02fa 0x1c761d784ac8cbf) (w 0x12ac2248cd90f5a 0x12b2392c7b70f76 0x272c452473398b6 0x1ccc243888e92f7)) (q (w 0xb1c164872512f6 0x1bc0c7865f0582 0x197e26281ad01d2 0x12b422483af100d) (w 0x20e434f84ab19b2 0xc6c262865f107a 0x173232fc06f035a 0x1a5412a47258ea6))))) (q (q (q (q (w 0x25ee26287b68e67 0x2f224c4c271055d 0x13bc1a2871703a2 0x11241d683a1075e) (w 0x12ac25684470876 0x30ec44a49e399b2 0x278a4f6c5010a06 0x6b407489ed031e)) (q (w 0x20e24f1c65f00de 0x254c56b4a07898a 0xd944ef83f50d3e 0x197c4f689e314d6) (w 0x277c3558ad68cbf 0x11d448e46ab86ca 0x1314445495388ba 0x1a2e345825493c7))) (q (q (w 0x29b41638231122d 0xfcc24383a312f6 0x66c1a28949137e 0x336432f89e301d2) (w 0x281c3558a6b03f6 0x254c556847d0636 0x223248bc06f1302 0x9c427385df098a)) (q (w 0x235c157851904d2 0x260a2efc1fb130a 0xc8c17d83030c6e 0x118c50485df0d66) (w 0xd1c48b848108fe 0x3a40cd895308fa 0x1aac535831b140e 0x27c22efc98100de)))) (q (q (q (w 0x158246bc32f09f2 0x63c2ef4917871a 0x12aa0c7c06f01d2 0x16da2efc81912a6) (w 0x141444e841904c2 0xfd40f381eb0a06 0x177a40cc36719b2 0x206425584490e3a)) (q (w 0x6b432f818f0d3e 0x6b62648862831f 0x1bc074818d0959 0x20322efc18f1422) (w 0x2e6c1b583450752 0x7c40fd8a6f0a52 0xaba32fc1ad1422 0x173c273865f12fa))) (q (q (w 0x1f4a32fc9850ea2 0xb1c18087b30376 0x1acc34fc327064a 0x132443482710cbe) (w 0xc6c506819b0bbe 0x111c505843b084a 0x1bc074818d0956 0x1a7a2efc18f1422)) (q (w 0x15a454f465f8336 0x16ac11482310ae6 0x1e44180840d05e6 0x1bc0dd81bf0fa6) (w 0x12b234fc4c901d2 0xd1440688198752 0x29bc2948bc906d6 0xb1c15781f103f6))))))) (q (q (q (q (q (q (w 0x173c273869f0f66 0x2614353875113a2 0x9c432f86b30d72 0x109418d8a0d0992) (w 0x12ac2238a0b0876 0x2844074818d035a 0x6b60c7806f0bbe 0x6b42efc1591455)) (q (w 0x63e0c78a1100de 0x6b601380290a51 0x197e19c83831901 0x3a40378191031d) (w 0x169e2d385aa831f 0x8a443c89d1144a 0x305c4fe86530d72 0x131c0c780e90336))) (q (q (w 0xa9c0734653881a 0x18ec0bc845f0196 0x6ec2b9805f0956 0x1f542af80a102a6) (w 0xbec1808a550cc6 0x95c4fd868d0d26 0xe341d688790462 0x169c43c405f8336)) (q (w 0x1ae4114823113a2 0x1f5418089c113f6 0x194c440805f176e 0x288c074819b00de) (w 0x1034263818f126e 0x15cc1fc85aa80bf 0x28942b683f30143 0x8a411889d110f2)))) (q (q (q (w 0xc0419289fb0d72 0x63c51180e90336 0x1e4c04981bd0faa 0x288c074806f00be) (w 0x4a202fc4c7031e 0x1afa094c0050016 0x21e4512856d0142 0x274417b82290462)) (q (w 0xc9435986b90d4e 0x5643ea89590602 0x66c09d815302b6 0x3a426389371446) (w 0x12b22d3c18f00de 0x194e0c78937144a 0x1434295852510ed 0x15842d681f109ce))) (q (q (w 0x23cc39789d104aa 0x273a331c6b30d72 0xc9418087d5037a 0x66c1fc83eb0cc6) (w 0x194c43c82310b46 0x131c02f80710b4e 0x288c1c6806f01d2 0x110c4ac4663831e)) (q (w 0x6cc43b89db1a1e 0x6f43da87930956 0x21d418087d50376 0x20dc1a3884d101e) (w 0x15e446b41b38636 0x7cc01f80c104d6 0xbcc2af8561002e 0x1a9c397825505ee))))) (q (q (q (q (w 0x6cc19286b311e6 0x198c1fa831b106e 0x66c256838d075e 0x8c440789371446) (w 0x1c42d3865310f2 0x1bc07484c700be 0x29842af405f831e 0x63c263887a8367)) (q (w 0x280c179405f80be 0x2cba2d3c2710336 0x18e452c85970196 0x1f540de86370956) (w 0xbec18183011102 0x2cba2d3c87d0b4e 0x117c2fe859701ce 0x18dc25586391926))) (q (q (w 0xc043ea81bb037a 0x66c192466385f6 0xd7c52d468d81d2 0x11341a289590d27) (w 0x9a427385e11552 0x1a9c39782f30ac2 0x8c42d3868d0d66 0xe841d7865310f2)) (q (w 0x64443a84ad071a 0x288c0c6831b106e 0x3a40c7893700be 0x198c440419180de) (w 0x8c42d381910606 0x194c1d083af10f2 0x288c02f8837095a 0x1bc074818d0636)))) (q (q (q (w 0x17e263818f126e 0x952037c5410a45 0xc1417940e983e2 0x273461c418d84d6) (w 0x191434381fe831f 0x9ae1be83708323 0x18822d3c54b0b69 0x9fc14a81ed1a0a)) (q (w 0x194e2ed85d901ae 0x320c31a46638bea 0x33ac331468d8b1e 0x176c2ec80d70d1a) (w 0x33ac32946638bea 0x15a41e685708ca7 0x26dc23a836c8d1b 0x8da34fc00518aa))) (q (q (w 0x35c13f875183d2 0xf442c585530d3e 0x1a3413f81e50672 0xeac11b469f81ae) (w 0x7a4310869f0ace 0x194c346827f052a 0x194e2ed85d901ae 0x1a7e03c80870f11)) (q (w 0x1a7c3f780750f21 0x25661a683e6926f 0x23f24bdc69104b5 0x33ec271497d810e) (w 0x40423749818802 0x1ff409e87de9307 0x26fe2c68568930b 0xfa24e0c40107c9)))))) (q (q (q (q (q (w 0x278e43488ad069a 0x12b42d0833f1389 0x280e02d80570ace 0xc0c503ca650c7d) (w 0x3400487429417 0x343834a0d9142 0x1fdc00787f70012 0x284633f84ec941f)) (q (w 0x251e2ed8b3d128d 0x16dc2dd83d10b3d 0x28565e4836c8b3f 0x148a511c4f10a51) (w 0x30a43194a2589e2 0x181a522c4f71473 0x103443446078c72 0x12dc3f24a4b8806))) (q (q (w 0x16242db4a5b896a 0x29ae1c983e294cb 0x29fa536c39307c9 0x13044484a6f8896) (w 0x18d252dca5b0fae 0xd3441a4a9f8bea 0x2d36274883e965f 0xe3e1ca838f1565)) (q (w 0x1fea5a8c5e316a1 0x91c5074b738aea 0x18841c48b1e97ab 0x12b2614c60b163f) (w 0x31661d98c3982ae 0x108262dc3150c69 0x2443834c69867e 0x10042704c81811a)))) (q (q (q (w 0x332e29685a89907 0x335612e825f141d 0x16ec2cb8215141d 0x1a043244cd78b6a) (w 0x16245c28a3699d3 0x33ee2a085b6970b 0x18e2685c05f1209 0x9245d04d0f8b2e)) (q (w 0x241a689c5971a1e 0x345e1fc8d1580be 0xc543e48789035e 0x2ada0d7c5970c72) (w 0x1640ae4d19896e 0x16dc295870c9a37 0x2df431985e31002 0x6bc20d805f0362))) (q (q (w 0x18e418a82490f92 0x165c3fb83f91a26 0x344e3aa85ce835f 0x347616381b71691) (w 0xc94569c05f15a5 0x34862c486349a3f 0x8b4169834b121d 0x1c8c2ae83230a26)) (q (w 0x2adc1e28a550d66 0x241c3bd88ff0efe 0xc4c4dd87c90356 0x115431b8ceb05f6) (w 0x2fb41a287f10f52 0x18cc2b985951806 0x1fd43f687e70fee 0x152c02f82870a56))))) (q (q (q (q (w 0x186c51b87fb09e6 0x153450785410ff2 0xb040db8b5e8357 0x2fb43d4805f0c42) (w 0x18dc31982fb0b2a 0x29542ae4d238fee 0x26ec1188d258ef6 0x148c2b987f900be)) (q (w 0x17d427785b519ae 0x335e4a887fb1a46 0xbec02f81b912bd 0x16cc3c483f90c72) (w 0x1c522d9ccd719aa 0xbec0db84e317e6 0x1ea402f86010c6e 0x16dc2ca8bed068a))) (q (q (w 0xe0c1fc87f70b66 0x18822d9c1ab19ae 0x16cc3018637053a 0xe4c25041ab8356) (w 0x257e20e83448b67 0x2c525f9c3130c6d 0xf342ed80d71806 0xe242ab4cd78ac6)) (q (w 0x9d2691c61f0446 0x1a2434c81ff03b2 0xbdc00b80c10c96 0x1a9c12a825705e6) (w 0x8c419086b311e6 0x95c01f82f683b3 0x76435988f30d4e 0x15720ecc2310642)))) (q (q (q (w 0x12d43f94d278462 0x2f661c48bd89a53 0x80c13f800b1479 0x17842fc8a0f1a57) (w 0x1c1a696c4f10bb2 0x280e06b85d51406 0x1094697c05f1611 0x2e942c987f11a5a)) (q (w 0x1fdc67683450746 0x176450185da9a63 0x186c69885229407 0xe8c5d2858f1406) (w 0x1fdc676834517fe 0xda41b2834709e2 0xe8c62f4a0386ba 0x91c11a8ba50e0e))) (q (q (w 0xd741b487f71406 0xd1422287069407 0x280c2b8868d0762 0xd741b484f10fee) (w 0x283c2a485229407 0xe8c5d285931a5a 0x17642fb85f9068a 0xd7427887f71406)) (q (w 0x12ec3b886289407 0x1fcc4b381790f92 0x10943f8844d01aa 0x259e62a87068ee3) (w 0x178c30682a50ee1 0x259c22680cb138a 0xf442c788031652 0xe8c5d2857307aa)))))))) (q (q (q (q (q (q (q (w 0x1dc627887f7067e 0x259e3e482fb02f1 0x283c2a28d2b0a45 0x2e942b88b65048e) (w 0x5e43e44c5f89e2 0x16844b78251049e 0x2fda4b7c8030ae6 0xd12695c1e30aae)) (q (w 0xd74501877119da 0xd1c3fb836506d2 0x280e02d82368ee3 0xed431c833f1651) (w 0x34c50182430956 0x1dc427887f701ae 0x283a696c05b0aca 0x151431c85b90492))) (q (q (w 0x34ce0f182369a63 0x27142fe8d310aae 0xcfc1e588211652 0x2c5c2b287f7076a) (w 0x34b4383836306d6 0x2086278877100b6 0x4ec17981791675 0x90c3bd874b12da)) (q (w 0x200c6998a0f048a 0x17642ff84670bf6 0x20841d383450882 0x1c1c1b5836302c2) (w 0x1dc427887f71a5a 0x2086134805b0452 0x2cee1b68007089d 0x34b61b5844b0e0d)))) (q (q (q (w 0x34c61a283a71675 0xd8c598844d0e0d 0x2cf46968d310672 0x159402d88210bc2) (w 0x15963b884f10fee 0x2f6c22683b30e0d 0x2f6e4b182589043 0x13c058869f07d2)) (q (w 0x1c1a699c38d1442 0x85469983b518ce 0x2ca414d8591141e 0x7c441085d90bc2) (w 0xd8c1c08bc902c2 0x1fdc19d837b06c2 0x15a43b887ef068e 0x34ce27885650d1a))) (q (q (w 0x2c5c0f189bf0aad 0x319c383836b1012 0x11042ec85ff0bf6 0x2cf42b487710766) (w 0x15943468d33068a 0x259a4dfc4f10fee 0x1dbc314862b0976 0x200c2f1846711fe)) (q (w 0xdb421e8ba90bb2 0x133c002804f00b2 0xd144df87f3076a 0x15a434685731a66) (w 0x1fbc27887f70aca 0x17fc62f44678ee2 0x2cf421e8ba90bb2 0x2ca22b2c4f1067e))))) (q (q (q (q (w 0x15941a2858f08ea 0x1dc43fb800506da 0x259e2788467174a 0x34b42b28c111651) (w 0x119c5d284f10fee 0x2cec2c78b288acb 0x159467684f1068a 0x2e943b887f712ce)) (q (w 0x17ec404496788ce 0xcfc22085d90bfe 0x1e242028a7a8bff 0x2ca411084250162) (w 0xf442c787fd0aae 0x17fc1a28bb907aa 0xdb429581ad0046 0x1fdc3f88161162e))) (q (q (w 0x15cc3b887ef068e 0x119c2b88ba5048e 0x15920b0c96709e2 0x259c0b08a8300ae) (w 0x58627884670ae2 0xf9c20285bb0ff9 0x101605887890d3e 0x2f520b0c37d02c1)) (q (w 0x2c5c3468ba50a92 0x34b41be83451a62 0x17dc3b884f10fee 0x1c1a233c1610bf2) (w 0x148c5fb802f04fa 0x1a3411b81e30c36 0x5842fb87f7068a 0x119c1be84f10bc2)))) (q (q (q (w 0x176c13c865288cf 0x28f46768d308acb 0x1c1c1b184f10bb2 0x17642ed8d2d01ae) (w 0x1dc427887f708ce 0x16444a6899e86c7 0x176c13c8b0f141e 0x119e27885f50cc6)) (q (w 0xecc3fb8cd70bb1 0xd8c11a85690ae2 0x2a4a2ffc4f102c2 0x8d434685ff0bee) (w 0x1fdc13c8b0f141e 0x17fe278816106c6 0xd8c00585f904fd 0x17fc32985ff02c2))) (q (q (w 0x9522ffc16109e2 0x85410c840512c6 0x91c0268a0f13ae 0x10160f887ef0452) (w 0x1a341a283611041 0x143b887f70ae2 0x17fc59e85e106c6 0x17c202469f89e2)) (q (w 0x2e945108771068e 0x283c2a4852300b6 0x119c1b1869f046a 0x5842ff85db0bf2) (w 0x148c10a818f09e2 0x8d45d28a0f0a92 0x2cf42fc869f00b6 0x5841b185ff0bb6)))))) (q (q (q (q (q (w 0xd120b0c4f10fee 0x2d920c7c58b0a86 0x17f40c785570672 0x9e42ed8b3d0bf2) (w 0x8d45d289b7141e 0x86c3fb800500b6 0x58447784f10a52 0x1d42202cc4706c7)) (q (w 0x207438345ff86c6 0x18323a8c0d70d3f 0x1d442ed8b3d0c36 0x14a42ff862306c6) (w 0x1d460b088ef09e2 0x1a7c003827d136d 0x101431c469f8a52 0x17843a888030486))) (q (q (w 0x17fc50783630d3e 0x23bc27885290436 0x1624632436382c2 0x15a40b087f708ce) (w 0x1d9a202c4f106c6 0x28841d880b1126e 0x7c4477852b0d3e 0x15cc2b881610a52)) (q (w 0x176c27883630ad2 0xcec1c2838b0c1a 0x23bc294821b0aae 0x92c0f487fd02c2) (w 0x101434685a104a2 0xe1627883630ad2 0x1fcc34f805912dd 0x1764220846100be)))) (q (q (q (w 0x151c1a285f7167a 0x1fdc2d081e9070a 0x1a342b4816111de 0x13c41b18571071a) (w 0x33b40c74385880a 0x58447787f7070a 0x58627883630ad2 0xfca0c7c05902c9)) (q (w 0x244c3bf4363875a 0x35c141438589d2 0x17821c5c29b0baa 0xe4c45d4405884a) (w 0x175608d87f088cf 0x23522ffc1610ffd 0x167a34fc3390772 0xd0c247459f8a9a))) (q (q (w 0xd245b54751867a 0x1e223b3c4fb0652 0x18e23b8c1a90372 0x100441a48098b1e) (w 0xf442b6481d9086 0x18141a248218796 0x18dc1e88a8e8c0b 0x201a489c3830c72)) (q (w 0x18e24a6c10b0222 0x259e1ea8067062e 0x25be19c833f091d 0x32023c1c24b0f05) (w 0x44c4a649bf8126 0x275e2fd8632929b 0x20a253dc4d11649 0x10542d34829801e))))) (q (q (q (q (w 0x260e26a8982951f 0x1f32592c4cd195d 0x131c60447cd8a02 0x24e62688938898f) (w 0x2ff25b2c4cf17b9 0xe0c65a4b6b89aa 0x2f7626a8c5c97ab 0x235a265c4cb11f1)) (q (w 0x270c59448d7839e 0x2ff627f8c629653 0x1e02604c32b1895 0x272c58f4781899e) (w 0x167e0f1859e963f 0x2ce23b3c34d0ecd 0x13144b04b398672 0x269626689a492c3))) (q (q (w 0x3302565c4fb1595 0x7240cb4c1189fa 0x2b1e27d8ac6832f 0x259a26ac4d51689) (w 0x1314377406980d2 0x259e2668cb28ddf 0x320a4e0c4c91381 0x13145c74b458992)) (q (w 0x26062648980971f 0x2aea57fc4c915fd 0x133440b4abb899e 0x2cf430685da899b) (w 0x2e2e0128b8a902f 0x311e002800702b9 0x243a625c2d30c91 0x13a428a4c5d847e)))) (q (q (q (w 0x318e1d684ac98bf 0x319e43784030f49 0xed2640c34d0a2d 0x14142db4c838796) (w 0xd344594caf8a06 0xe344d24cb390de 0x155a4d2c3f3068e 0x144a65ac5231792)) (q (w 0x14b44634cc18b82 0x280c2b34cd79166 0x2efc29e4a038ad2 0x2efe04b86928a7b) (w 0x1882696c34b1565 0x1a342d04d31854a 0x14b44614d338ad2 0x14b445c4d35915e))) (q (q (w 0xc5c31b4d379156 0x34007876a9a73 0x14a269dc8a50012 0xec43214a15942a) (w 0xe4c2b04d3d800a 0x16d41ea8b429a7f 0x17562ea87a89a83 0x30ca6a1c42d0b91)) (q (w 0x75a303c5970c0e 0x1404004800d001e 0x351600781d09867 0x351e46085e51179) (w 0x4126a4c5e5108d 0x2a126a5c6450cce 0x12aa3a3ca790e8e 0x2bdc3574a85884a))))))) (q (q (q (q (q (q (w 0x127c5a8862c95ef 0x137c4ab86ae96a3 0x35361a687ee8d5f 0x5863ff81610ff5) (w 0xac2565cacb0c25 0xb7c6194d4f84e2 0x16c5414d5185b6 0x48c5444a8380ae)) (q (w 0x3c3d64d5388d2 0x1eec00487bb001a 0x34004876c9aab 0x74a6abc899001e) (w 0x20326acc00f0012 0x218c007800d0012 0x21940fd88349ab7 0x357e09e87d69abb))) (q (q (w 0x2fda6b0c1871272 0x17d43104d638a82 0x359e27488869acb 0x21026afc1491abd) (w 0x17c55b4d698462 0x1d8425b88149ad7 0x5d4025806c9adb 0x29b441a406d82f6)) (q (w 0x24c449c4a6d9082 0x3c5064d6f84ae 0x95c4b183e4941b 0x35be03a8d6e92c7) (w 0x22c2399c7330c7d 0x16ea6b8c84703f6 0x135c4d54d738832 0xd3404383e89357)))) (q (q (q (w 0x954020894e9aeb 0x23242d44d7784b2 0xb1c0d083229af3 0x35f613782b49af7) (w 0xf542d04d7f8176 0x83c14881da87ab 0x10b4272429189fe 0x17bc34d875e89cb)) (q (w 0x22022f7c28d04ea 0x7ec455469b8c6e 0x360612c893f1082 0x98a4b2c9651289) (w 0x15d46934d83843a 0x361e005827e9b0b 0x2cc057821f04c5 0x36261648b48843f))) (q (q (w 0x2ca356c6ad0941 0x61a6c5c2510496 0x35ba6c6c14900ea 0x12f43634d6f8462) (w 0x364616b8b969b1f 0x1b22185c30b061d 0x34ca187c4bf097a 0x12fc6c74d938452)) (q (w 0x95c00b81fe9b1f 0xbf46734d9584aa 0x339e192832705fe 0x36526cbcbc90689) (w 0x23d26ccc6490d0a 0x1a1455b8d9508b6 0x18fc36486490d2a 0xc941188ce705fe))))) (q (q (q (q (w 0x1a1619382d505a2 0xfe42008aab10b9 0x2fbe5f786ba9b37 0x16126cec09113b5) (w 0x1cd42ae45858792 0x36861d68cf49b3f 0x15826d1c3ad0d7d 0x1a9c39782f716f6)) (q (w 0x2341d783f29b4b 0x36a60a286409b4f 0x160a6d5c5410c41 0x15d469245838cf6) (w 0x36b61d1856c9a4b 0xfe43b24daf8b16 0x178459e844e9b63 0x26644d18b509b67))) (q (q (w 0x36d607e864096a3 0x17ca30ac5e30c29 0x178c51b4db788b2 0x36ee0a6874a9b73) (w 0x18da6dec46502f5 0x9c43544dbf8bea 0x370e25b89049b83 0x19026e2c3f91669)) (q (w 0x139c6934dc7845e 0x22044cb8cd09b93 0xeb45db4dcb80be 0x130443887d51b9b) (w 0x310c2b64dcf896a 0x6dc3da82550452 0x373c3178573156e 0x18fc34a830310ea)))) (q (q (q (w 0x14fa621c8ff0ede 0x14fe28a851906ee 0x1a941378d7f0d51 0x2144f84d7f8c7e) (w 0xb14161822f0456 0x1a54668825504b2 0xc0c0fd8d7f0c7e 0x21cc4268c4310ba)) (q (w 0x310e43b81fb101e 0x310c6e7c97710f1 0x21dc0fd863f0d2a 0x37465c088809887) (w 0x21d404988e517d9 0x6e43c981b70f6a 0x162c20d8b349ba7 0x375643a887b17da))) (q (q (w 0xddc26e84b5073d 0x15fc327853d0dae 0x10042d685ab0b02 0x334416282c31baa) (w 0x1424307880f10e6 0x1d1447c895d0dba 0x374c42e855911fe 0x6e43c981b70f6a)) (q (w 0xe7e4408c431ba2 0x1a5466882ab04a9 0x21e41188a0b0c7e 0x17c6e58881073e) (w 0x341a1cfc31d106e 0xaba2c0c4f11772 0xad2165c2cb03e6 0x36a2621c25b0306)))))) (q (q (q (q (q (w 0x341e3248cd18282 0x27ba6d4c0f71b69 0x8ac11781f903e6 0x281e1188a069b6b) (w 0x372e324867f09d5 0x265c517ca2f0c7d 0x9a45034dd180be 0x374e331899d10f2)) (q (w 0x1884295851509ce 0x1df439081fb0bea 0x5412c4dd5906e 0x8bc11581db0c96) (w 0x21f413882f3056a 0xb0416282c31baa 0x1af434a86a50642 0x1dec31f8d7f12da))) (q (q (w 0x17c4078873109a 0xe7c6e8883703f6 0x28be02f8a2e9aff 0x373a6eac1a90fe1) (w 0x18fc34a8dd309e2 0x374e2ca83449b9f 0x267a6e7cdcf10ed 0x8a45f688790b1e)) (q (w 0xaac17987b5140e 0x1dec517896d058e 0x21dc6e7883710ea 0x284a6e7c39f00be) (w 0x36dc2e74dd78c02 0x1d7c2758db78b96 0x3766324864f0cfe 0x37761628ddb8586)))) (q (q (q (w 0x1af4179822b0642 0x1dec31f896d0ea6 0x373c43e8271140e 0x188c41b880f10e6) (w 0x373e307805f073e 0x37426efc4f10cc5 0x9526bfcd7f1b9e 0x1a946e7c94305d6)) (q (w 0x37460fd863f0d2a 0x13c42ed86150a45 0x1584021893e8c2b 0xbac4f7861510f2) (w 0xbfc439884d04d2 0x29d42914615901e 0x29d64cb887f09e2 0x15843a58047186d))) (q (q (w 0x24bc53a88790462 0x192433f81ef0c2a 0x7c40fc81f303b6 0x1a5435288eb1b9e) (w 0x1dec31f877d14aa 0x21dc17e82ff0b7e 0x35fc43f89971ba2 0x21cc407883700be)) (q (w 0x8bc6dd4615909a 0x179c05f84350c96 0x1dec3a985cb0b9e 0x6dc59b46eb8dd6) (w 0x1d2c66880bb020e 0x19fc37584eb0462 0x7e40ed86490cd6 0x1af435289890596))))) (q (q (q (q (w 0x21f4138863f125e 0x21cc4268dd10c2a 0xbfc02f8837101e 0x265c43f8d7f05fa) (w 0x17342f1869a8c2b 0x5432580bf0cd7 0x76c12a8259045e 0x9c44c482b5058a)) (q (w 0x1a543528dbf10fa 0x7ec3bd863f0ea6 0x188c4078873109a 0xbf417f82fb00be) (w 0xabc4bb8ddc8d37 0x6ca375c27105fe 0x30c3354977808e 0x8c43a589770c96))) (q (q (w 0x19fc3af8db709d6 0x7cc0ed86490c9e 0x1a5435286eb03f2 0x1dec31f8a550ea6) (w 0x1a6c6df887d04e2 0x188c4078873109a 0xbf417f82fb00be 0x20dc6bf86150c1e)) (q (w 0x2b04533439f873e 0x20403d864a8c2b 0x1a6e11582548cd7 0x18da375c0d704fd) (w 0x16242dc48378bf6 0x265e5ec834492ef 0x29d627885fb1b2d 0x2d42560c66b03b5)))) (q (q (q (w 0x12b25a8c4b50292 0x2e0261bc57100ae 0x6a44408d7f80be 0x6a46bf48818fe2) (w 0xe7c18d88809b2f 0x36ee18d87f09103 0x262e0a4898b16a1 0x2d4616d82df0ce9)) (q (w 0x31da6e7c19704a9 0x1acc60b4c778bee 0x904125856c9ba3 0x16ec2cc8c009bbb) (w 0x106c4af45998b72 0xbca2ccc59912bf 0x97433a4c018462 0x27ec03c879304be))) (q (q (w 0x378e03280b29bc3 0x1ed26f2c1a91b75 0x23fc359887f15a2 0xbec31e4de780be) (w 0x37ae16a89289bd3 0xbf41938ccb080e 0x1acc3a2894105fe 0x21cc43b88ff0eee)) (q (w 0x1e41f24ded901e 0x37c602f8b629bdf 0x13c45d6c2791759 0x37d620e8a669be7) (w 0x37b26fbcc571101 0x156443f862300be 0x37b66fb887b1102 0x21744cf8c9d1749)))))))))) (q (q (w 0x2fbc2d484010ae6 0x29d25f7c6b913a2 0xbec31c86370b1e 0x148c2958bef064a) (w 0x13c443a86750406 0x18e253ac39f1be6 0x16444cf8bef8486 0x137a53ac87b14ea)) (q (w 0x13ac2f38c1d08ae 0x101c204871b0d92 0x1acc384894119ce 0x142453a887d11fe) (w 0x15646fb887b1bda 0x17c4078873109a 0x53ac87f1102 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(15,515043509127709532471063355532),(41,936862535503929483),(47,95),(52,1139523417747366029),(53,9334975834338937225364),(54,61662153550824910076674192),(55,1121528813870399654),(59,43432789884945),(80,202326046023793),(116,20268245034),(144,8523413693780991590534),(148,963870386017198219),(175,119857371906203),(176,1040418382992457758),(198,1414199006162493482),(199,981896329801457810),(200,2068969203979630533421375311396870),(201,120410617405591),(203,255045873673483131460744527882),(213,9335174030106943537182),(214,127008760782983),(215,9335137983717805637662),(217,13356582223432714371114),(218,7932757553115999174680),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,282282671486174455608686067746),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,194621209362531),(251,13208413748962376736809),(255,10847144912192706764806),(260,100066833784966),(261,126455112851590),(271,72543223797119520225738892),(283,11544125578),(306,16107577488),(307,916185046192895401651203825762),(309,126458200121478),(314,11289920813158069854226),(319,100067639189650),(320,133053122248883),(321,133052988022930),(322,133053122240658),(328,14905496164052754554914),(330,101717040849042),(357,1396182408629731369),(358,29058482190),(389,15089999657227509891106),(391,15053106169082238533698),(411,14499591248083033849922),(426,12027664488512367419398),(427,12027736546106405347334),(428,12027736550504451858438),(433,1058466322915647630),(450,4243233078744483151910),(453,16443400371),(455,2028466291749516073564784185065478),(461,12175256455500821782538),(462,12175328513094859710474),(463,14362787926),(490,1135039063398908045),(502,32988167667738),(504,7933036814230610911367),(514,133605830836307),(537,2332724719933924086383570313297926),(538,12470404365078758055954),(539,34458149440711615975153682),(540,846853145309238580850876645446),(563,9298212923638247186507),(573,133605361377434),(611,1585335794150318160),(613,3506207),(614,124829265653053476420935767),(618,8296213655892576140887563882840074),(620,9187568547372878684306),(626,13651113095329869389879),(629,194620672491619),(630,194621209395299),(631,16242262243),(633,15705358563),(634,16242229475),(635,136355885244595),(655,124807925784691),(669,13282160193960348811304),(670,2434149150677748454006948261855266),(671,891425031574052344718489354278),(681,1080992019110232232),(682,5111781311226121239412233716981960),(683,1117024664621220008),(690,9187577560622870315189),(695,1062978719843696715),(704,601711705544336766525186425038),(705,2271899778577775211286597128749090),(706,2515288693821595332952751874785324),(707,13429788193594314162220),(716,75264524628591469214933137),(718,1139544862251368652),(719,9298280541963685331113),(720,1135039063399170220),(723,1121528814205796553),(729,104576031423286146071388186),(746,6752219982737719935000),(751,120410952949907),(759,36272091640008663909163026),(760,13724936101522781667380),(761,13724936103172250435636),(767,1058472916629209118),(770,9335156008563756302517),(771,76473708765689468830515373),(772,1117027414004367540),(773,138554908754100),(774,1135043461982617780),(778,1085497268072161446),(799,3539038),(800,14351864145614343323654),(801,8486466158039661658246),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,3449143),(809,9187577560622870315190),(810,3514655),(811,3547451),(812,2535581007247571375893920432644156),(813,3186959),(815,1053962174002225353),(816,3318031),(817,9335174031210683580598),(818,3186967),(821,14942159955973921456143),(822,3383583),(826,963869287847886934),(827,3547423),(828,14499591230488700059682),(829,14647165183078376472610),(830,14794739135668052885538),(831,3187043),(832,3187015),(833,16309330098),(834,34348856761223426583129361547881152727243494277152),(837,21542289446),(838,129207784546474),(839,129204025663563),(840,2482270),(841,1085481323139809415),(842,3547439),(843,282280554095039643588122443794),(845,20267245606),(846,98416425255046),(847,8634058125027780444298),(848,7674777888648294695046),(849,1094498968359321746),(850,3547447),(851,3383611),(852,51681073446938),(853,8523422700980246069390),(854,28413151371721600210911258),(855,37783396492988639789678624),(856,80273610948675),(862,3547457),(863,114363102478471),(864,2028448957264014187361744988487686),(865,3219805),(866,14647165200672710262850),(867,14942313105852063088706),(868,15052993570294320398402),(869,3252597),(872,3187019),(874,3318091),(876,184175781806160),(877,3481935),(878,3514703),(884,3187027),(885,116010692018355),(887,19109802627393729415825154918708428832),(889,3449175),(890,3514711),(891,206724629602425),(892,2842911),(893,3514715),(895,80273610948709),(896,2515266406971510306941989988876316),(899,711649014735487006),(902,4464634540575400001568),(904,508963938806005777),(905,11437373169657520209951),(907,1035908187906162790),(910,120410416038027),(911,14020088509751536091181),(912,3449191),(913,3481959),(914,1878064824006098994),(919,3383659),(920,2973999),(921,6308577318),(922,3481963),(923,2974031),(929,1089951383434608754),(931,4612194984015327526972),(932,563012083009699920),(933,51680402292762),(934,1657386792527913033),(936,15369683096),(937,3416435),(938,3449203),(940,1080944184179867760),(944,702641815480746012),(946,23622975519),(947,297137346941367964621597106216),(948,12212194965348715659298),(949,1116972981198831736),(950,1053922586415644778),(952,10604380193),(953,139104933011692),(955,6308724768),(956,101716705247376),(957,3407966),(958,3440734),(959,3473502),(960,517970588104056911),(961,130307833077937),(965,10551929453568162258970),(982,684627416971264024),(998,1090000867430719627),(1012,391851652568793113),(1027,819735405792378934),(1028,139103993176252),(1030,927821796849270862),(1032,14315123807345938333762),(1034,981864992377716826),(1035,9298276039463032750258),(1036,120410281820299),(1038,1080977172481056822),(1040,129206643695786),(1042,126455112851593),(1044,1026919683100868776),(1046,175925618802717),(1048,1135006073687965820),(1051,139104530112700),(1088,16913186902),(1124,13429788191944845393964),(1125,1504246261309063238),(1126,1504264403250921542),(1127,196819561537603),(1128,196819561537571),(1129,125358554357963),(1130,113813011112078),(1131,29922832695026112912244742),(1132,19260735520),(1133,11843233051280771596310),(1134,68725785231389),(1135,1288079523354763286),(1136,10552654622726823018518),(1137,770202407363797126),(1138,1058459725644046478),(1139,119856968712225),(1140,19260702752),(1141,3449209),(1142,544997684231471136),(1143,1094503917638443206),(1144,125358755643545),(1145,3383599),(1146,1693419988130340967),(1147,360305564456271894),(1148,3506270),(1149,423388394899628054),(1150,423355959239426062),(1151,3383390),(1152,66527433572408),(1153,3088695),(1154,51683221176352),(1155,6308888608),(1156,69521315270132641979064454),(1157,1080990364070625361),(1158,1080950781651853342),(1159,2028448957264014187371642338213922),(1160,66528238878776),(1161,139103523446972),(1162,544999334170386526),(1163,1630414672719790122),(1164,129207314825423),(1165,74962256293719262832951494),(1166,1026937277166174350),(1167,1094498968963571890),(1168,544997684231782480),(1169,1026937277300465809),(1170,129758144512043),(1171,166033168457770),(1172,2515288693821595256373964144181282),(1173,508966136889819150),(1174,1080983767806247005),(1175,423369154989801494),(1176,2482463),(1177,113813010046991),(1178,131951865233469),(1179,113260302041103),(1180,1288079523354763278),(1181,157236269932558),(1182,1094498968963571893),(1183,20267753486),(1184,226505704210464),(1185,1396182408629731366),(1186,21475860536),(1187,9298276039463032791218),(1188,72846267160992591470190726),(1189,11179150264627227738126),(1190,716156463526002742),(1191,16616688737389691836617105506075492358),(1192,1139543212648366288),(1193,1026938926702125198),(1194,1139547611231568050),(1195,3121505),(1196,100949106390486919353589774),(1197,55314591967526261657600136),(1198,3514721),(1199,1085492868750647441),(1200,68725584298016),(1201,3468348217263261040654),(1202,563009333223718968),(1203,1540294300586926150),(1204,1666430276136091730),(1205,2892123),(1206,3416379),(1207,14362976408),(1208,1134987379708313724),(1209,1040449725382910154),(1210,120410416455834),(1211,1139543212648169648),(1212,3481903),(1213,51679865389070),(1214,423381797829861398),(1215,7822338331537795268742),(1216,508950193568481294),(1217,1540278906819895327),(1218,1080950782457413659),(1219,8966135553749580955794),(1220,1396179110161997862),(1221,1032536902406527519115501338655),(1222,2072805),(1223,2810143),(1224,28412966809682179250143254),(1225,2547999),(1226,6308544526),(1227,8966176092744169717964),(1228,3416445),(1229,16980418748),(1230,1139547611231699122),(1231,1094504467595583658),(1232,2892111),(1233,3416411),(1234,515045625596326953934933082138),(1235,9298280537558256320614),(1236,968388282987126926),(1237,23879015370781403396653070),(1238,1139543210634641553),(1239,120410617798795),(1240,16912711741),(1241,126454307012669),(1242,8043748777478558138458),(1243,1040455772025569414),(1244,8633787858466026315806),(1245,8929278060856559296542),(1246,166580038483994),(1247,932325396946477086),(1248,1504264403250921486),(1249,16309330130),(1250,9003105606939157643476),(1251,132505111175335),(1252,74962293209726508034556072),(1253,16711983288),(1254,16174882992),(1255,1080977723311128718),(1256,3481969),(1257,626472622171585122908373622984),(1258,129206173802669),(1259,139104530301141),(1260,1085481323207401670),(1261,1040445877024571527),(1262,120410080493651),(1263,1040449725315760270),(1264,64987400504012844940984455),(1265,6774919088359350094984720541106190),(1266,1035947773277192231),(1267,29059014670),(1268,968391031765778567),(1269,544997684231782456),(1270,125908511481958),(1271,2028404385074964498368057458114566),(1272,2028404384168011861222355525255174),(1273,1693419988063002680),(1274,9298275992726473170974),(1275,166033436753934),(1276,1117021357562339383),(1277,32988167667726),(1278,68722295570446),(1279,936862532081139847),(1280,13651153631026661179442),(1281,129758144512172),(1282,1396172513092231218),(1283,58830180810802),(1284,136349642858551),(1285,68725785378858),(1286,8929251051358054056050),(1287,810742502202261534),(1288,213862662881379),(1289,1085492868750647503),(1290,8523413693231168536710),(1291,1040445877024710791),(1292,1612345298024710199),(1293,209460991967258),(1294,129207784136843),(1295,1058466322848465038),(1296,129207784038539),(1297,1094503917571063974),(1298,1094503917638443174),(1299,175929981067296),(1300,202317723664401),(1301,120410952908947),(1302,1139543212648317098),(1303,491576),(1304,16980476021),(1305,16980541501),(1306,16979501117),(1307,139104597450987),(1308,16980541613),(1309,1040455773166289031),(1310,129207784521866),(1311,1666395090623021111),(1312,508966138500431886),(1313,136355885498548),(1314,1139547059328016557),(1315,13651730088480027197522),(1316,16980082805),(1317,131955220422673),(1318,16980476085),(1319,1414193508939915290),(1320,199018853261386),(1321,486447588594647066),(1322,3416427),(1323,127007083511974),(1324,1103514963975757970),(1325,138553096110173),(1326,1558314196654440474),(1327,13355960682153647882282),(1328,16980082797),(1329,16979435581),(1330,1139543212648366256),(1331,1085497268072218825),(1332,120410953392330),(1333,100949253964441708053258310),(1334,6774904225824438227951665614864398),(1335,73450730012249808406995078),(1336,1612416766616289350),(1337,1058466323049865370),(1338,1117021914566148128),(1339,139104932765884),(1340,14020088508102268911676),(1341,1558296054712582175),(1342,1040445877025054862),(1343,8486470663288824971398),(1344,125358487208136),(1345,1094495120404078731),(1346,14698102867),(1347,114363102093451),(1348,48060409819999336426815512),(1349,1085485721589465289),(1350,74962293209726508034818248),(1351,1121528814205788361),(1352,968389382498336903),(1353,125358554316999),(1354,1914089222441615402),(1355,120406859178123),(1356,136905573728361),(1357,16980475965),(1358,16980476117),(1359,1139547611231781052),(1360,117661570228358),(1361,51683221012512),(1362,1585329197549879313),(1363,129207314784410),(1364,133605361361050),(1365,1058466322915647686),(1366,118211594494102),(1367,819734300642762767),(1368,10551929440923711389721),(1369,2028466291749516060052333485178886),(1370,563016481593081912),(1371,6308986912),(1372,423388948615282714),(1373,481935743771099215),(1374,68725584314442),(1375,2028466290842674116885172300431366),(1376,2028404384168011861222356397735951),(1377,1099011915513651410),(1378,1053962723422486732),(1379,2454431560583041301546289728946210),(1380,916185041101089603360561643547),(1381,62476251402708055010567875212901515298),(1382,62871485144761566481203340),(1383,1121528813870252208),(1384,175929980878873),(1385,321),(1386,564565645462391544464620978314),(1387,1040449725517127830),(1388,262466865186225991416331452422),(1389,7674777888648898789520),(1390,414381199000338458),(1391,360331405865566240),(1392,1139539913509396685),(1393,1139539913509298381),(1394,8389353504),(1395,423355959239458838),(1396,1292563883072307222),(1397,1657386792527921231),(1398,172631714578458),(1399,1085494518957400233),(1400,1585318751183118368),(1401,126455716831366),(1402,51681073381402),(1403,4612231017210527318076),(1404,68725785714720),(1405,55616491349509745386070151),(1406,932356186828955787),(1407,7584055375),(1408,1040455773166624934),(1409,8486466158589753508040),(1410,202317723697231),(1411,172626681258013),(1412,51682885648454),(1413,2515308503280075497729613917339700),(1414,13208413754460270772294),(1415,1121523315976364201),(1416,1121529913046130869),(1417,1044962122311327955),(1418,119861130453138),(1419,8560329705974331457736),(1420,1040455772629557383),(1421,1414180314129186847),(1422,8671005660219488985293),(1423,9187577558973266985127),(1424,1121529911972389045),(1425,9187442435589269823671),(1426,1540294300586926102),(1427,74961333870937287085834423),(1428,9298276039463033012434),(1429,7302553858654636807934968194465862),(1430,614091105974079553821164019912),(1431,7600878270131204579382),(1432,8707921672962785788108),(1433,12322934004626561294410),(1434,1121528814205984976),(1435,175925551693849),(1436,8486488679886492393677),(1437,65894353330339971014918343),(1438,133605831123122),(1439,70730683825120790760251596),(1440,8634058125577939419334),(1441,9298244509318241714380),(1442,1585329197416046624),(1443,563012082808258592),(1444,6308692000),(1445,563009333223718944),(1446,8486321992267675230262),(1447,8892393607397393236000),(1448,9187442420744721891414),(1449,2454453842596057850413397265711122),(1450,17780452892580513814275791073520713762),(1451,75264524642054433837645856),(1452,9335137995814782738576),(1453,1040449725516931207),(1454,563013731404709948),(1455,51681073496096),(1456,114852565067372739238002739),(1457,12684345376),(1458,12618090917005437362255),(1459,76171182131347190535807180),(1460,1666466560019808338),(1461,12618090908207934595091),(1462,76473450479738995181469900),(1463,2271899778577775247328590166507564),(1464,2271899778577775247328590166507581),(1465,8633787863964255625246),(1466,13577366650333239771215),(1467,9335174029561348923596),(1468,14698496027),(1469,14697455643),(1470,9335174027361922941128),(1471,75264524642109967228846280),(1472,8389378080),(1473,508963937866678304),(1474,139104396075189),(1475,1139547061408858324),(1476,64080005226082965445083276),(1477,118211594018951),(1478,7383693401798483610300883088785451),(1479,745501),(1480,113652309244507547402813512),(1481,13466573562360965169186),(1482,139104865894636),(1483,175925887434777),(1484,1085494518957547718),(1485,1085494518957662409),(1486,1139547061408858313),(1487,132506990485703),(1488,132506990485680),(1489,623996742166823858302160109778),(1490,1094504467595583690),(1491,113652751979878864227467348),(1492,1139544311555875029),(1493,1044962120432017577),(1494,1139544311555612853),(1495,9335137999114055860430),(1496,12322848430735546228806),(1497,122105972343534686665277474),(1498,127558852821063),(1499,120410080534685),(1500,1085496717980950733),(1501,968389381894381703),(1502,62871706699349633019265160),(1503,1085481323139948679),(1504,209463274078240),(1505,8892371093253520957623),(1506,129207314366603),(1507,70124486732194071539032209),(1508,127008761258150),(1509,1135043461982617789),(1510,1139543212648169673),(1511,139104396075209),(1512,63475173277808086433841299),(1513,1089991520709935306),(1514,1139543211507310793),(1515,11585654290204038152252),(1516,133606435250377),(1517,22481780750),(1518,10551929453568162258958),(1519,1540347077346385990),(1520,9298244509318174605513),(1521,14698102859),(1522,8634062628077853425802),(1523,73148646149317541506957516),(1524,11807055684406599942176),(1525,1139477232486711321),(1526,136904500150425),(1527,139104060022955),(1528,62128715849760),(1529,139104596959389),(1530,1666395641519685651),(1531,1044962122311057576),(1532,139104597450957),(1533,1085496718383489169),(1534,297140974714950986839901093940),(1535,1085496717980852429),(1536,172630506700850),(1537,136904500240588),(1538,1058470171004977307),(1539,1121523315976560841),(1540,262473514573395310948597170186),(1541,1044962122311319758),(1542,3210093774389918253081),(1543,139103993151661),(1544,2535600817311215543840439949131810),(1545,175930249510944),(1546,120410617389203),(1547,21475860512),(1548,828762947891413043),(1549,1139547610493149365),(1550,522480785271013458),(1551,139104060022941),(1552,139103992914077),(1553,97318256050320),(1554,1094498968963268755),(1555,1135039612953878729),(1556,5111783787408652626005323712725159),(1557,130306826453197),(1558,9335174031210213761239),(1559,1085497268139303115),(1560,53199119357155448965939336),(1561,124806650757288),(1562,76473745663681218561605832),(1563,1058470171944501387),(1564,120410080518283),(1565,1044962122311327951),(1566,1035945575999725770),(1567,129207314849999),(1568,1089991520709894349),(1569,767614100285683726121861111835),(1570,62476231120297846563905718228315865154),(1571,86871888846983),(1572,103916265373852),(1573,117269494108167540872331289),(1574,921139219441970303187357958226),(1575,1103511116020621519),(1576,76473745650166571388731592),(1577,846849518089057877544720253000),(1578,1058470171206344843),(1579,1139547061341741270),(1580,129207314391179),(1581,1139544861982433437),(1582,18112759891526742782501747786997104674),(1583,13208386729564038815782),(1584,100066833784975),(1585,129207314800794),(1586,9150666051479402201286),(1587,1135020365459718225),(1588,959381633421082768),(1589,1058460275534053515),(1590,1121529913046376658),(1591,9298244509318241714379),(1592,9187564043225576104141),(1593,1058460275534569670),(1594,623997044324487280414646984908),(1595,1121529913046425813),(1596,1139540463399305416),(1597,1139543212648333516),(1598,23689887776),(1599,16644751565),(1600,13208337187767973437478),(1601,981899631557959818),(1602,133604757094517),(1603,202866204213280),(1604,59488064575352934710003715779228131426),(1605,120410818691219),(1606,62128715464721),(1607,1630361895557480459),(1608,1044962120432017543),(1609,133605360902291),(1610,1044962121035997319),(1611,133055538421906),(1612,1044962120431968425),(1613,1040449725315375251),(1615,226507516444776),(1616,21476384800),(1617,1139547061408899277),(1618,172626144370714),(1619,828760199112409238),(1620,503638508511097500995821946896978467684418),(1621,1067478470241165512),(1622,1121530463137489065),(1623,16175112368),(1624,5903674262249538740366),(1625,9298194954321929101383),(1626,9150666051479267508390),(1627,1139547610493157557),(1628,1950089428668301334),(1629,1139547611097333965),(1630,9298280542513306992820),(1631,136355549880497),(1632,108203177911593697836425286),(1633,614091710584585833374241325254),(1634,116009685147786),(1635,6715331001493094449206),(1636,6308495389),(1637,1657391190910009447),(1638,1116992766971658265),(1639,1094503917571096746),(1640,14351864145615215878150),(1641,579421832554398342737652990090),(1642,8892141388778314014750),(1643,9298276032309361516649),(1644,8412683685340961161351),(1645,1085481323206942859),(1646,15089733908563597942790),(1647,68722295570458),(1648,122407096840658888262115334),(1649,175925417476121),(1650,819754099772031030),(1652,12064621012759039246370),(1653,16309305557),(1654,133606435250389),(1655,139104596959411),(1656,8892393620048891740359),(1657,262466865186225991416331493382),(1658,14698496147),(1659,3468402267056396386336),(1660,71032730812578762820239498),(1661,1121528814205984944),(1662,846764701413171340),(1663,70427603630808318149271692),(1664,16979992749),(1665,7637771781922016583734),(1666,128108407193804),(1667,2028404384168011861222356397809670),(1668,1085497266528559277),(1669,6174670880),(1670,8523422699330979070151),(1671,139104395690157),(1672,968388282986668167),(1673,1896078671618916402),(1674,655392),(1675,1712160),(1676,51683153674269),(1677,914317596245057682),(1678,6308683801),(1679,491552),(1680,1139544862318485692),(1681,16108036281),(1682,4612194984015730294826),(1683,199018853261410),(1684,981871588574732318),(1685,74962256293718161576345773),(1686,17115838912022541379696567684838801414),(1687,5839142982),(1688,1121523863249158325),(1689,9298240006267967209642),(1690,9150675058121249792105),(1691,9150639029324163661929),(1692,1139544858224328860),(1693,1116991675178483832),(1694,8671005660219421343883),(1695,13355924648408021327914),(1696,9298244509318241714317),(1697,13651113095330339184727),(1698,68915413320611904489603206),(1699,9298249016208954138736),(1700,9150404784419448447030),(1701,1338772741642229448518014897045510),(1702,7600770183740147687454),(1703,1396179110161997846),(1704,1121521114201645228),(1705,7932816107608877383704),(1706,810742502202212376),(1707,1053941280395296874),(1708,8412526040113959207050),(1709,927840490828922958),(1710,1035941176207327271),(1711,119857236664347),(1712,86446239585475344420036622),(1713,9187564043226314096808),(1714,1139547611231748280),(1715,8486484121854260568154),(1716,128655074705451),(1717,753696),(1718,8043483057952845250653),(1719,481935190055444497),(1720,1117019163639873575),(1721,1085495067438088337),(1722,100949106390486919286439967),(1723,50180385245267462592221979176201240582),(1724,911233885738926308899611574316),(1725,1441184869798633497),(1726,1396146123604934675),(1727,1024032),(1728,1360215745762869262),(1729,131953811923116),(1730,1630371792169033826),(1731,100067639189643),(1732,66526762164256),(1733,8744693534779314937998),(1734,10551960998556763152401),(1735,14942425704639981224002),(1736,175929981108249),(1737,9298240006267967209515),(1738,11143157534889733341224),(1739,1024031),(1740,6125540270295956658545212006924322),(1741,71032472540142928290037841),(1742,1040445877024596103),(1743,1914089222441812010),(1744,129207314800787),(1745,1058466322915647623),(1746,15237996952032933019690),(1747,986402681496150155),(1748,117570471175457090184601610),(1749,1121530463808970936),(1750,1062978718568915114),(1751,1085496716705767594),(1752,23624032287),(1753,8966135553199758000274),(1754,30225580708309478966353954),(1755,921139219441970303187357696050),(1756,139104396075125),(1757,117660025798686),(1758,959370085461631116),(1759,139104933011644),(1760,517965638221094938),(1761,423388398120861725),(1762,1121528814205984849),(1763,14351864150563219456006),(1764,199026839224427),(1765,262474119626695491017844785186),(1766,1058466322848145565),(1767,6125542746176477951163530834231306),(1768,27649876000),(1769,9335137999114659856584),(1770,117658348077089),(1771,76473745672688417816322255),(1772,4125806661722910743014263376384913609589063714),(1773,33798608172834084806772845579529702251787645681698),(1774,129206173704365),(1775,9335174031210683621558),(1776,4888590607225059132342353118183456),(1777,62870636653085369849487502),(1778,117660025798689),(1779,1117010365533306912),(1780,139104597409853),(1781,20605488376131206670254114306051637282),(1783,12322848423588720623633),(1784,1548320),(1786,1085497268072161425)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d264ec0751b75 0x70401b82270b5e 0x18e464e879304be 0x1f5417d807103e2) (w 0x33243bb893f04aa 0xb7431f86950462 0x1e4a113c675073e 0x272412e893f193a)) (q (w 0xe7c43a81e30b2e 0x89a2d7c63f0d2a 0x161a113c39f175a 0xbf416a87939726) (w 0x1acc3bb832705fe 0x349c2b083c311fe 0x16bc113887d09d2 0x203c43985a31bce))) (q (q (w 0x21dc118887f0c46 0x89e02f877b14aa 0x250420384090d09 0x1acc3b1822710f6) (w 0x21cc42684f311fe 0x17c1cf82a9101e 0x161a113c87910fe 0xb546cc45af8786)) (q (w 0x1a5417f82fd064e 0x23fc31f87770d66 0xe7c154880f10e6 0x1424118887f00be) (w 0x150c20e85ba8d0b 0x89c3428878883b 0x1dca113c88114ea 0x343c11b46858b12)))) (q (q (q (w 0x159c3bb805b05f6 0x162434284f5145a 0xf0c0fa87928d0b 0x25e4693856104aa) (w 0x13a43bd877f14aa 0xbfc17e8dbf10fa 0x203c439877705f6 0x21e411885a30c46)) (q (w 0x15b2342c8770d0a 0xbec6f0822911a6 0x18e443a8a1310ba 0x254453286330c02) (w 0x1a142a08c1b0b12 0x375c62d485d873e 0x165c59a8b9f162e 0x13bc58785210cea))) (q (q (w 0xbec18087d51b7e 0x150460d885d0eee 0xe7c02f88750d0a 0xdf46cd88708d0b) (w 0x1b242478ab70962 0x1884327860117da 0x16ac2958531080e 0x15cc2c785a90e9a)) (q (w 0x13d447f87451406 0x1ddc17f82fd1b7e 0x21d4439884d16a2 0x21dc1cf805f101e) (w 0x21762c886388fab 0x1a16342887b0faa 0x80c247837d0a4d 0x188433a860117da))))) (q (q (q (q (w 0x1f565a888751836 0x151c4e4ca770689 0x21d431c858f0faa 0x37c4342885d073e) (w 0x36da342c881044e 0x193c3eac2730ebe 0x9541078043032e 0x25e41938561127e)) (q (w 0x1dfc3598a550ea6 0x21f427488ff0ef6 0x8c44078873109a 0x1ddc17f82fd1b7e) (w 0x21e4307862310ee 0x21763018636901f 0x36fc2778b0f0cea 0x17c1cf8b63101e))) (q (q (w 0x7c45e489c88ceb 0x18e42cd869104aa 0x203c33a8dbf09de 0x1a1443c823116c6) (w 0x220402f8875044e 0x1dec52a8560844f 0x3794113467589d2 0x21c49c4227873e)) (q (w 0x1a461c98a508d0b 0x24fa407cc0718a1 0x95a43ac231137a 0xb243e7487780f2) (w 0x231c25a888e90f3 0x26f61a385269103 0x210a4e4c5451ae5 0x132a528cce50a9a)))) (q (q (q (w 0xb3431f4a658caa 0x404574878a859b 0x2ba6026817894eb 0x15b25a8c4b50c59) (w 0xd3450c45938b26 0x2f2616186489727 0x3276127824919f5 0x292c3c884010f3d)) (q (w 0x2d7625a8b5c9497 0x10642a6825f0b75 0x282466687ae99cf 0x26f60f889bc999b) (w 0x2712687c00d1ab1 0x163c6d64d598bea 0x36b61e08ad89b37 0x2fda4cac1fb1329))) (q (q (w 0x97c4144dbb842a 0x125c2374de184ba 0x23e455b8ae70dea 0x28364508a0c9bcb) (w 0x379e3d284b50f29 0x2302694cd291005 0x1cea188c7df0622 0x30c3204ded8c82)) (q (w 0x1fc1ee84a1093a 0x2f6c4ac4df3810a 0xbbc1664bdb83f6 0x184a166ca65030e) (w 0x76a6fbc4ff09f6 0x1b1c16882d505fe 0x299653286849bf3 0x20e26fdc2ef04ad)))))) (q (q (q (q (q (w 0x1b02438c8710202 0xf1c5b84dfd8286 0x378a316c6290c5a 0xefc2504b7184ba) (w 0x1dec48289a31bc7 0x1940bb49058966 0x3944e6848c9bff 0x380e185830e9c03)) (q (w 0x3816002800702c9 0x2302703c41916e1 0x2b944244cdf99be 0x382e03381729c13) (w 0x63a6ffc3151bfd 0x5ca706c3d719fa 0x38c09c4e0f81ca 0x38c18981749c23))) (q (q (w 0x55c0aa880c9c27 0x223c57c88c69c2b 0x385e11888b895f3 0xb3270cc0f915cd) (w 0x199c08442cd8352 0x164418a8a9e8ccf 0xb3604382cc9c37 0x27225fec37917f9)) (q (w 0x338470c49c984be 0x35ca670c0810cd6 0x2ba2a7c25f0a9e 0x8ac12b4d7380c2) (w 0x383670681769c33 0x387604486450cb9 0x1e1e0d881b90f0d 0x1c1a70fc4e70a31)))) (q (q (q (w 0xff426e4e21821a 0x1284219849e9c47 0x32060fd8c808867 0x1462712c2c90c31) (w 0x15d44344e27869a 0x21e43f14e2990ce 0x20d4164886c90f3 0x33941648d3a9c57)) (q (w 0xb942a486209c5b 0x38c60d88cc89c5f 0x1d62719c3fd120d 0x38d60068009001e) (w 0x173a71bc1b10fa5 0x243a71cc271085a 0x38ee4418813109e 0x209271ec4b10d91))) (q (q (w 0x12d444448258432 0x9340b94e3f9176 0x18c0564e418632 0x192a721c13317da) (w 0x2aca722c14b029a 0x1b02723c3fb07fa 0x24143644e498852 0x2040c081830c9a)) (q (w 0x2fc6a54e4b80f6 0x11c26a5c47108da 0x2e9a696c46f1a5a 0x12c43ae86c90a66) (w 0x2b9455b8ce10c9a 0x1ec696818101f2 0x1bcc47f87630102 0x5fc6f141818efa))))) (q (q (q (q (w 0x6042598ab709ba 0x23fc3bd87091346 0x6061188b1a82ff 0x128a58dc5951669) (w 0x343a670c1470732 0x22aa120c2210482 0x173a696c86716ca 0x36343ce4de38936)) (q (w 0x82465a4e4d8ff6 0x39464148db29c9f 0x200a729c2311169 0x14145014e559272) (w 0x8a42b9892a9caf 0x393672688889257 0x1ea272cc1b70f81 0x1ea272dc1a9036e))) (q (q (w 0x39763d987b70d0a 0x39426f2c0f31bc9 0x2052728c00f1866 0x397e007800d0012) (w 0x22b271ac89d1c69 0x7240c84e61869a 0x6462d682590a72 0x397a731c6851115)) (q (w 0x91c5d24e5f910a 0x13044374e65999e 0x1e43ca44c18fa6 0xeb451e4e6790be) (w 0x39ae414899c9cd3 0x35946758551091d 0x311622d8c448aa3 0x34f2736c5891405)))) (q (q (q (w 0x33ac5944e6f9442 0x395672a88909ce3 0x379a739c1491121 0xcfc2484e7580ea) (w 0x47c09381d69cef 0x39ee0ab84a89cf3 0x39f64608ab51179 0x31924c0c0871301)) (q (w 0x22ea73fc36513da 0x142473f4e818462 0x96c02281869cff 0x23e431f86550d2a) (w 0x140c2904e8380f6 0x39f673e88be9d0b 0x351600680091a89 0x217a5cecb9d1519))) (q (q (w 0x6140438e878292 0xdf42484e898312 0x17d458f449188fa 0x3a2e1b2891c963f) (w 0x3112746c347164d 0x24543b184070812 0x14b447f8907156e 0xb423c8aa0988b)) (q (w 0x3a4620087b29d1f 0x28a20c8c01b0321 0x5040c84a298a5a 0x23f40c38259028a) (w 0x19540d38075081a 0x1d1434a8a2911f2 0x1a620c8c8ff0c7e 0x65c39941a78cd6))))))) (q (q (q (q (q (q (w 0x99e27482669453 0x3a4e10182210a45 0x95a74ac1d30ae1 0xe9c5e9494b9296) (w 0x179448a4e97867e 0x3a6e0ad847a9d33 0x2b405983870075 0xe1e12883d48077)) (q (w 0xa421eac1151aa5 0x134c4ac42918392 0x29ae2678a6a92b3 0x35d2670c4d119c1) (w 0x132457844d389a6 0x14f627d853c95e3 0x2dba303c1e90c0d 0x13f42c14b6f89fa))) (q (q (w 0x161627e85848b07 0x1e4a6a9c1cd1b69 0x7344f7479389fa 0x16660f5859893df) (w 0x30a226bc4d712f9 0x133c6f9497d9396 0x32261b18c889853 0x34624c5c4c51315)) (q (w 0x13247114d19898a 0x16ce26785b28993 0x36324b2c30312c9 0x9742cc44d189a2) (w 0x13162628b5c8b33 0x10ca098c1311c85 0x67c68c4433899e 0x133e19d8c68833f)))) (q (q (q (w 0x12ac228833f17c9 0x215c4b3884c96bb 0x325c5c54be58652 0x3466665888a98d3) (w 0x1812123c2471a1d 0x35d60f686371946 0x2b1a285c50b0c25 0x15ec2be842904da)) (q (w 0x13a46938c1d0b96 0x1d543bf87350bca 0x35343fc457b8efa 0x36362e385609a9b) (w 0x36d64808ab519ad 0x34d26f9c24f1a65 0x34d673e89011b6a 0xe6a6dacc451165))) (q (q (w 0x14bc48746d78dae 0x1434399452f8a62 0x243e22384a68a1b 0x7fa43ac08710e9) (w 0x19e434b86870002 0x25e449f4e23839a 0x34644474e438ce6 0x24543fc4d19910e)) (q (w 0x1d2a73ec7fd1002 0x24fc3fd4e9d8462 0x21c72186849d3f 0x34ce0e98d329d43) (w 0x47c2ee84630921 0x2562751c44b04fa 0x8641054ea58802 0x2d40b780b08433))))) (q (q (q (q (w 0x36d642d8db482df 0x1fe43ff8e991005 0xc3c18587769d33 0x179c363430b956e) (w 0x102417f81db122a 0x216c45988c5080e 0x2e044838777105e 0x6a418d8e989d4f)) (q (w 0xc6c3fe4e999d4e 0xc2c754c1a91d4f 0x22b46a386130a66 0x3a6441188551182) (w 0x34d46fb82d505a2 0xafa69ac8ff0ec6 0x2f045a84d478582 0x2e046da4bc1896a))) (q (q (w 0x16fc47f87631bee 0x16b42048c109b6b 0x233c46889151996 0x1c8447f87450a5a) (w 0xc6c3fc4c118efa 0x3aae18d88029d33 0x3a644f582d51822 0x34f2608cdb50352)) (q (w 0x304469a4db5811a 0x23047548b809823 0x2046fe4c119822 0x2b9c2f384b30812) (w 0x245455b890711fa 0x1ec43d587b90f86 0x15cc31d4d358f6e 0x178c17d8ccb1bfb)))) (q (q (q (w 0x23fc48a87770e8a 0x1f6c0cf88869d33 0x25d41a24ead8ff2 0x44c7104eaf86b6) (w 0x1a2e34583248227 0xb5c3dc87b11889 0x26cc3bb4e2191da 0x16fc69a87a89d63)) (q (w 0x23b64768e2105ae 0x34d63fc88fb110d 0x102471e48ed91da 0x388627184df0c9a) (w 0x37fc10f4e3d81da 0x3ad60e080611d67 0x25743b284071c79 0xb5c07783270d76))) (q (q (w 0x224c3de87f9110e 0x23b474c881b10a2 0x16b2476c03d0c46 0x2346354c87990e) (w 0xb4427e8c5c98d7 0x101c46788d105aa 0x250439083271996 0x1df43bb86b30e8a)) (q (w 0x3ad262ec52d11fe 0x1e6c1fc8865011a 0x21440c8890717e2 0x1fe44438b8f0fb6) (w 0xc6c15488ed1d32 0x260443241919822 0x1fe4256838d075e 0x304418d81911d32)))))) (q (q (q (q (q (w 0x104c70783448323 0x1840468eb3082e 0x100449087f8882f 0x1f243fb84170fde) (w 0x6a418d8e5b0ee2 0x30440c8819b0362 0x20403d8e208323 0x241438486551272)) (q (w 0x23b60a488ff11f2 0x13f462285e71229 0x102466588cf18ba 0x1df449087450e42) (w 0x4e2467c52d11fe 0x1fe24c0c0db0382 0x214440d831b11da 0x317644380b91126))) (q (q (w 0x5d416b81c10f79 0xbec4d9890b064e 0x23fc3bb89070d66 0x1c5c62e84ab0196) (w 0x242e0c88c111d32 0x3a62ec31b0e0d 0xdc6ff81750626 0x4344c08e0f81b6)) (q (w 0x396c3b887f70f92 0x24041608c5d0636 0xc6c3fc852d0336 0x64448581b10352) (w 0x92431d41919822 0xfe42b980b3043e 0x23fc3a289211996 0x1b1c5d983269217)))) (q (q (q (w 0xbfc17e84b10812 0x2adc48389050d66 0x21925d9c8ff0eee 0x241c1fc8401150e) (w 0x30440c88623119e 0x2bcc10c80b098bb 0x214440d8bb29c43 0x2ece31188cf1126)) (q (w 0x2ecc44381551d61 0x4ec31188cf0e2e 0x233e62e8c110322 0x1fe473e85e31215) (w 0x6a40cd831b0ee2 0x1440258c11119e 0x1164604490b8322 0x1fca5d9c4a1093e))) (q (q (w 0x2ecc38387c902aa 0x1bec57a822f0462 0x136c20084070812 0x27ac49088f9063e) (w 0xc6c3fc87f51cfa 0x6a40d8813b1216 0x89a0c8c191119e 0xbfc51448cf88de)) (q (w 0x60417b828b017a 0x226c42a88b51ca6 0x242e0a4863f0cae 0x31aa20bc1c1082d) (w 0x21a43cf890b1b62 0x398c47d8bb389a2 0x23fc384803d1116 0xfa262ec8f90caa))))) (q (q (q (q (w 0x1584043825b0a22 0xebc45a8e5310d2 0x1f7a6d8c38d0766 0x36c42564e3d9c62) (w 0x295418d87fd18ba 0x18fc3bd86dd0d2a 0x31760c888ad11f2 0x1ff45738e631765)) (q (w 0x4ec01e888b0636 0x23e432a88ff0e12 0x55c71e4bb3915a 0x2ece0c88c5d1766) (w 0x184c5d383751981 0x12c47258533120e 0x156456c8a7b0946 0x19ac482890b0eba))) (q (q (w 0x24ec0a4808100f6 0xc6c3fe8e6311f6 0x226c42a88231116 0x195447f87630172) (w 0x1df439088f90df6 0x22d472986749217 0x134c1a388691556 0x113411388bd08da)) (q (w 0x12ac1c684250892 0x1b7448383f9095a 0xc6c3fe88f90dea 0x242e3ac86231216) (w 0x2b660ac814f1259 0xb5c2e0846d0211 0x24043098ba70a26 0x103c199853306ea)))) (q (q (q (w 0xc3ae86e10cd2 0x20403d866b0c82 0x2b9c0c38075010e 0x1c841e28ad90ffa) (w 0x2adc3b186550dea 0x23fc47c877d120e 0x4ec05c88551046 0xaa45d987591216)) (q (w 0x6444568c110c46 0x1752084c1911d52 0x17720c8c0eb15ce 0x6a43e445c1887a) (w 0x6a43f745d58362 0x242e0d487f88dc3 0x2b1a5d3c1a90e0d 0x3644671890105fe))) (q (q (w 0x2ece47f86b305ae 0x102c3bb8df9064d 0x231a608c8ff0d66 0x65c6bb4c5d9702) (w 0x105c3e280ed05a6 0x24e4043808110da 0x2164415880111c2 0xbfc01e88a51146)) (q (w 0x1e8c18d888f05fa 0x1a5447c8655191a 0x38c43f187770c7e 0x22fc47f86b3064e) (w 0x15842888732882f 0x21b445c8e17119a 0x12b41c683af0766 0x1dec36e8a55082e)))))))) (q (q (q (q (q (q (q (w 0x22c462e88bf11f2 0x8c46bc44178212 0x1cfc0ed82550a62 0x241403d866b032e) (w 0xc6c40081491272 0x2e445188591056 0x195447f87451702 0xbfc31f869511f2)) (q (w 0x19d2288c77705fa 0x21b41d688b91c2e 0x1124461887f1666 0x33d42558c93071a) (w 0x1b743f18511111e 0x105c3b588f91c62 0x105e08488b1117e 0x16b417f82fd0a5d))) (q (q (w 0x1af4288c9d1064a 0x14be27187150e1e 0x19ca39fc2ff0c9d 0x144633686b30a22) (w 0x14ba612c27d1849 0x21644158a8707f2 0x1444342452f9146 0x20ac297886d0802)) (q (w 0x200444788a310b2 0x12dc25987e302a2 0x22c44478ab70962 0x144608488bf082e) (w 0x14440ab8cc90fc5 0x9d2288c4170212 0x20ac476452f85fa 0x200405c88a310b2)))) (q (q (q (w 0x1dac44788bf0636 0x1f8a476c1090a22 0x1dac47681551c62 0x105e20b81090a22) (w 0x105c0d4831b1001 0x73c2e741098212 0x1b243268417839a 0x259c07f80f90696)) (q (w 0x14a288c42d164a 0x14cc185405380b6 0x179455a861305aa 0x200a185c77d11d6) (w 0xd1c659838d15fa 0x22cc4b386750a22 0xf474088c51c7e 0x1bd45f2877d0eaa))) (q (q (w 0x23b625984b111f2 0x1ffc57ec17f1271 0x2d9428887ee98bb 0x219434287f88a23) (w 0xd1c5a08511191b 0x209c62e4cc192ce 0xc6c6518cc1115e 0x12c425983f911da)) (q (w 0x2adc4838be51bee 0x195401e822715ca 0x1d5447588f90dea 0x2bd2476c1090efa) (w 0x15843c9823f0932 0xb4416a84e91a4e 0x2d2471f882f1166 0x1dec52a8e81118a))))) (q (q (q (q (w 0x317655b84b315ca 0x2b440c881490f51 0x23fc35981250236 0x23c43d44cc188d2) (w 0x245c1f94d91931a 0x1efc72e84e90462 0x364449c807111e2 0x328c4c6831b15a2)) (q (w 0x23fc35988f90caa 0x241c1fc877b14aa 0x245e08485a318ba 0x49607581251a69) (w 0x328c56888f10f79 0x23c43e14895912a 0x215c4138ca31766 0x317444a89171142))) (q (q (w 0x168c55b84b10966 0x23b447f86b30212 0x23b66108e6c912b 0x3ab248bc8c50fc2) (w 0x259c2888cb311da 0x37dc18d8c55122e 0x12dc25983f917ca 0x1bd447587550962)) (q (w 0x1df45728ab7120e 0x89c27a803d11f2 0x245e64b8a7e91db 0x241c1fc8c551982) (w 0x225447684f50016 0x2ecc3d448958212 0x49447d87e70fda 0x12cc25880eb0236)))) (q (q (q (w 0xb541934125956e 0x12c42598c1091db 0x229c417885b0f4a 0x30465728ab7120e) (w 0x33060e581cd0e95 0x34d6401817f1ca9 0x207c4298afd0ff5 0x22ec0c0880295fb)) (q (w 0xbec24c81b29b23 0x6ce1188a070e96 0x23e432a8d9115fa 0x1dec52a863f0cae) (w 0x1df44758df715ca 0x1fe257ec31b156e 0x9a457e88ab0302 0x18fc32b831b1b66))) (q (q (w 0x13cc2df800b044e 0x6ce13481b29b63 0xafa4e9c9d30689 0x18403889471c42) (w 0x1f946088e5504d2 0x23e432a84f31b22 0x12dc572863f0cae 0x364648383f9156e)) (q (w 0x97c15f81b31c99 0x165c579800d043a 0x274c1c485b50b76 0xfe46c88bad131a) (w 0x42455b8907024a 0x295447c865509e6 0x197c4e94d918ef6 0xc6c6758d909bf3)))))) (q (q (q (q (q (w 0x225644a8db109e6 0x20bc453831b1a69 0x1a144374db190b6 0x1954608880318d6) (w 0xc6c48383f911f2 0x393657288951c7b 0xfe451b86f712a1 0x1bde3be890711d6)) (q (w 0x225644a81091c9a 0x34b42888ce10fdd 0x21aa288c42d16ca 0x144628887ff0d0a) (w 0x1c44b389390ffd 0x33865a08643068e 0x1fdc3d4848113a5 0x33842888c8c9a5b))) (q (q (w 0x34b2288c22717ca 0xfcc0388ad11272 0xb041934be58cbe 0xe242dd8af3057e) (w 0x29fc06b843f13a6 0x14440928be5122e 0xc6c4c68ca30772 0x37dc25884b307f2)) (q (w 0x168c62e84df09c6 0x1d8c38486b30212 0x1bec37a865511fe 0x22543be875511f2) (w 0x1c1c342880c887f 0x2f966d888b28a23 0x6ce3b681b31b65 0x202c741817f09a9)))) (q (q (q (w 0x19541a6850f0fde 0x1ca45c8832911f2 0xd1c19b86c91682 0xce41b986130652) (w 0x10944e985e308da 0x9f42f08b3d0bb6 0xc6c5f2898d0366 0x13cc08485a3044e)) (q (w 0x1dec52a86550b7e 0x12cc27183f91bee 0x2b9438484df0962 0x23fc3b188f90dea) (w 0x2ca20bfc895087e 0x14420d9c9710896 0x274c32f8aad0896 0x33ac09281b3131a))) (q (q (w 0x2b941fc817f0636 0x13cc44a810909c6 0x195447f8709087e 0x1c470c412591f2) (w 0xb541fa86c90c9e 0xd1c1ba8cb305a2 0x20bc42d89671692 0x12cc1fc88c5114e)) (q (w 0x2b9437a86950962 0x23e431f8ab7120e 0x28b4121860682ff 0xf3c47841b39cda) (w 0x28f460881c102e6 0x216c5d987c701b6 0x25c445988a9105e 0x2b9425884b314b6))))) (q (q (q (q (w 0x5fc11384f5156e 0x17941818bc082ff 0x13d40d9817e8a1f 0x5fe0848125112a) (w 0x23e4572865517c9 0x205a288c5bf0dee 0x74c0f081d5145a 0x144411348a983ae)) (q (w 0x14460bf81250212 0x23c4242858b1659 0x270e7518a7f1386 0x22a4288844b023e) (w 0x2254084812502fe 0xd041e68a8c824b 0x5fe5a083ef0672 0xd063a1850f12e1))) (q (q (w 0x143e19f841113a5 0x221448383f91739 0x2954118855d0ae6 0x6cc44484e90ef6) (w 0x220c409830b1122 0x221c08484f5109e 0x14346934511911a 0x18e42f185730c26)) (q (w 0x23fc3b182fb0c6e 0x1436118877b14aa 0x224437b88890eee 0x2fa237bc8871702) (w 0x1dda442c8ff0d66 0x1bdc08442cd859a 0x39b2092c125112b 0x1d0a594ca2d0486)))) (q (q (q (w 0x1c5c0e386b10616 0xd0c2aa4b2d8dfe 0x241c1fc84510676 0x2d0c2818d048687) (w 0x2c1d483430876 0x241c1fc8109024a 0x28040e6830a8687 0x3a0433a88ba8aab)) (q (w 0x305c4594a018aaa 0x28045c088c4973b 0x89c2368329173a 0x1d5447c86f50d66) (w 0x23fc3b18df70efa 0x2cb659689709403 0xe341a18a010892 0x49425584ad084a))) (q (q (w 0xd342aa886a8687 0x11b46598329173a 0x12ac2568425075a 0x1d8c37a87551bee) (w 0x23fc47c877d0d66 0xecc5964555844e 0x155425584ad0892 0x1efa1a1c1250686)) (q (w 0x15563de87c304ce 0x233e075811b119d 0x33ba105c9c70415 0x2cb61418a018536) (w 0x233c10582bf01ae 0x109416082d70aaa 0x241c1fc84ab110a 0x1d5447c86f5024a))))))) (q (q (q (q (q (q (w 0x6cc3bd8a550efa 0xd0e084834309ea 0x1556113834d1739 0x25c2467cb811965) (w 0x233c1d78be59702 0x89c47c86f508da 0x12b4212844d088e 0x233e09283430956)) (q (w 0x13dc5b1cb630c6d 0x2214160820b057e 0x89c23780eb17d3 0x109422388f90dea) (w 0x233c48383f90956 0x49608481250686 0x25c21a1ca1307dd 0x2242467c81515ca))) (q (q (w 0x213c443888d0616 0x23fc3b18c5d1bee 0x4ec08485a31982 0xd0440a430b824a) (w 0x3a0446e87dc8683 0x23764d88af50462 0x237262ec13b02ae 0x4ec62e8be502aa)) (q (w 0x492185c1250616 0x323618584f5143a 0x32ce160820b057d 0x34c48383f91692) (w 0x32341a08109019a 0x26c43bb4341824a 0x13d450e8be502aa 0xc2e092830b0682)))) (q (q (q (w 0x1b21a0c43f0a21 0x6cc1a0406d838a 0xd06084830b09ea 0x1c5c118850d15e9) (w 0x29645b1443f8eda 0x4ec21f8059094e 0x14361858341024a 0x3340698cb31109)) (q (w 0x494286890707f2 0x190a286c30b0212 0x351a288c05900a2 0x7444428ad10322) (w 0x4ec543831b03aa 0x1dde47f86b308d2 0x4ec5f48beb0321 0xc6c3bb8ac508d2))) (q (q (w 0x312431b47779946 0x165c24882bf08c6 0x5545ca88f10416 0x1ddc06980cd01aa) (w 0x241c1fc8ca3131a 0xc2c1a0850d024a 0x13d418581b30212 0x54469a430b8212)) (q (w 0x25c452d88b310b6 0x2bf474e88aa8683 0x13cc2df8db304d2 0x143611386f70276) (w 0x1bde06980d50bc1 0x49408484f30a1a 0x4d415f450d8616 0x70471080af02f6))))) (q (q (q (q (w 0x1f1c0c882fb04d2 0x2ecc17b874b1822 0x216c74084b102a2 0xfe402580511166) (w 0x2b9455b88dd0cae 0x18fc4838905119e 0x59209ac13b1982 0x4d45d4831b1b22)) (q (w 0xc2c0928469112a 0x49437b84f30a1a 0x2f9209ac4f30616 0x291469c419198ba) (w 0x221416082bf09ee 0x129c212846f01d6 0x82c21f805902ae 0x1df448386f307f2))) (q (q (w 0x6442798bad0276 0x4941858135044e 0x16425341918212 0x644223891f03aa) (w 0xc2c27981350dee 0x19dc1a04135824a 0x20bc453863f156e 0x15b42c4889515ca)) (q (w 0x89c454805900ae 0x4d408485bf024a 0xfe465941918616 0x4241a0c9071222) (w 0x3542ee85e3019a 0xc2c092819101a6 0x22545728e3c8323 0x16402b856d0b12)))) (q (q (q (w 0xc2c09a81091152 0x3544e1443f824a 0x4940c8843f019a 0x64618581350212) (w 0x1304253855517bd 0x18fc55b86f30d7a 0x243c69e82270efa 0x15c0ab856d0b12)) (q (w 0x494454805900a2 0x64418581350212 0x17742f18340826b 0x4d406980cd01aa) (w 0x49618581250212 0x4d60dc81b70f09 0x1fe43ff87810fdd 0x5fa0c8c1a90fe6))) (q (q (w 0x37540c8841904d6 0x494084831b0ee2 0x27d418184c48323 0x6a43f987ff1006) (w 0x4240c881b30617 0x646092831b09ea 0x1fbc32f84191519 0x8c42b985610726)) (q (w 0x1fdc4dd87fb1a4e 0x6a43bd8a550fe6 0x242c0c8830b0366 0x494084831b0ee2) (w 0xb54480419189ea 0x2bd40608ac70d2e 0x37dc1188a070afa 0xc2e18188ff0ec6)))))) (q (q (q (q (q (w 0x352c5b781fd0d35 0x36d43f7834d0992 0x17ac1e3830b0ff6 0xc0c262862f0bda) (w 0x1c24694880309ba 0x1df437988ff0ede 0x1fcc01e863f0d2a 0x28a2185c7e70fda)) (q (w 0x281c0a582ff05fa 0x36cc11882690e96 0x1fb43f984f30ff6 0x37dc0d4830b18ae) (w 0x16fc2d182a9044e 0x1d8c72d812b0ee2 0xc2e01e890b11fe 0xe342128cdb14fd))) (q (q (w 0xd0625a8a5d093e 0x373a21fc41918d5 0x159a27bc2310afa 0xe340fe83511c3e) (w 0x1094264849d157e 0x1fec21f8a7f0fde 0x17b42f5857309ee 0xd04262862f0296)) (q (w 0x1c2469488030606 0x1df439088ff0ede 0x1dec4d1863f0d2a 0x1fb43fa87f3007a) (w 0x10646fc43418fce 0xf8c2f1850a86a3 0x15842b984db0c66 0x10941c986911576)))) (q (q (q (w 0x8c41a88a7f0fde 0x295447f87630ff6 0x1fcc3bf86db0ef6 0x2f344e943518fee) (w 0xd04240835112be 0xc2c08d81a90fee 0x1dc472d8109174e 0xf8e092831b1216)) (q (w 0xc1c6814d0945 0x1fbc334841907de 0x6a43f987e7020a 0xca41a38353069a) (w 0x112c113846d08de 0x43406d80d9084a 0x268c1f180b904fa 0x4ac3be877b0de6))) (q (q (w 0x396c3b885d51216 0x49408482a90636 0x16242b643e38322 0x6a41a0848106a2) (w 0x63c02b830b0236 0x1dc472d8109174e 0x185a0c7c1251216 0x4e2185c2c1190a)) (q (w 0x35418582bf0432 0x63c06980cd018e 0xc6c72d88ff0ec6 0x4940cd819107c6) (w 0x63e0d88760818f 0xfba0c8c81911e1 0xd343f78419075e 0x7f412c4219868e))))) (q (q (q (q (w 0x11c46a580150617 0x1f9c3f6803d0432 0x64411343418352 0x18fc37986950682) (w 0x2e9c0d487f70efa 0x4ac3b881090552 0x31c18d890b1cb6 0x8e45014191824a)) (q (w 0x12f425f857316de 0x15ec57b862b0ff6 0x200c30983030a66 0x1f9c3f685a313ea) (w 0xd0647f876f0ec6 0x1ffc0d982670ff5 0x29fc1d084a884cf 0xd04113844911e2))) (q (q (w 0x1dec3aa8a5504ce 0x6a43fb87ff0efa 0x42427a8191021a 0x31c18d890b1cb6) (w 0x8645844191824a 0x109422382270352 0x86648587710956 0x113413e810d17a1)) (q (w 0x4240c88219174e 0x31c18d85d51cb6 0x5545d34191824a 0xc6c2ea819102ae) (w 0x34fa063c125018e 0x6a43fb412589d2 0x231c0d98e168323 0x392210ccc1704ae)))) (q (q (q (w 0xe3452f42678862 0x10641f988b91c2e 0x1c43d1886d0366 0x24ec2688685118e) (w 0x1dec32a8a551702 0x6a4084888f11f2 0x13d4458831b1002 0x369a1a0c0c71186)) (q (w 0x1d410c43518832 0xb36166886c8433 0x1a5410c87a306a2 0x42447f863f0d66) (w 0x1dac18d88010352 0xd061a080c709ea 0x60425182690809 0xfcc27988b9071a))) (q (q (w 0x1e8c4368419087e 0x24ec268868500e2 0x195437d86570292 0x6a408488f90c7e) (w 0x223c1a0831b1002 0xb321a0c0c70ed6 0x20041a081a90e3a 0xd06063876b0636)) (q (w 0x10641f9850f0771 0x1c443681b30d3e 0x24ec34287a3118e 0x1acc34a82191702) (w 0x23e447f863f0caa 0x6a44528109111e 0xd04005831b1002 0x95a10cc0c709ea))))))))) (q (q (q (q (q (q (q (q (w 0x19d41c6864300e2 0x230c45888b91c2e 0x13d40058e691456 0x6a4166863f0d2a) (w 0x31c1a0831b1002 0x11144e942198432 0x1e8c06c83730832 0x24ec26880db1c96)) (q (w 0x195407587c50fc6 0x2be46f284b70962 0x21fc55b88f911f6 0x229445188591056) (w 0xb3644780b90352 0x284c4e980dd0c19 0x2ab42328ea30bba 0xb34225811f01b2))) (q (q (w 0x86413e88a50212 0x31c18d88010682 0xb36532886c81bb 0x20040d4888f01ba) (w 0x134a06ec0c70636 0x22c443f88f90dba 0xe341d6886d08f6 0x11342f084af09e6)) (q (w 0x200410c827d01ba 0x3761a080c70636 0x8662b68ddd046d 0x114c54843418b72) (w 0x31a21f1c00713d2 0x7ac72b4405800e 0x348c15f443f8a02 0x132658085d70a4e)))) (q (q (q (w 0x170227bc9b11801 0x112c2f0450b8bf6 0xea4253450d84fa 0x15560ac8c8a8a67) (w 0x15ee19f83cd17a5 0x170628185050b69 0x31922f5c11f1211 0x14cc56245ed9d0a)) (q (w 0x18360fd89428a67 0x1a7e19f84411589 0x22b23bbc0950331 0x34ca3c2c8430c1a) (w 0x141dc47f783be 0x13cc50b81d690ff 0x1fde0eb87f6912b 0x302a452c15b1789))) (q (q (w 0x170463a48a98a82 0x148c10a859e919f 0xd122cfcd630a82 0x8ac4f7489d913a) (w 0xf442b348dd845e 0x23fe02f88fe920f 0x2242484c2310f7d 0x16ce45d886f0b66)) (q (w 0x1a16444868510cd 0x1e724ddc1b90f21 0x6a43f949c38372 0x28a60d487fa942f) (w 0x17c09f83090d59 0x29160db87be8d5b 0x17c6bd80f111b5 0x319c6f787a491b7))))) (q (q (q (q (w 0x25ea52ec05f10de 0x397a4bdc05f03f6 0x196252fc25f04ba 0x25b44c5465980be) (w 0x1ff255bc66f1317 0x1dbc5a84abf96e6 0x2bf611b856c95f3 0x222a584c5750d21)) (q (w 0x1ff25b1c85f0802 0x1f5a5b7c7ef0802 0x1cbc6934b738362 0x2ece0d887de9703) (w 0xc9a5e2cb8f0fb9 0x17c5af4bcd999a 0x2f7e16387b696bf 0x210a5f2c4871cb5))) (q (q (w 0x35aa5f4c8ad03f6 0x17c3be4beb8362 0x304602f8d888efb 0x1faa624c1a91001) (w 0x17c55c4c5d8352 0x31962c486389573 0x16d2634cc331cd5 0x17c0c24c858a9a)) (q (w 0x62602f8188830b 0x138a236c05f08d9 0x17c26f44e380be 0x61e02f818689bf) (w 0x12820c5c05f0315 0x17c24f44a180be 0x127602f849c893f 0x1372270c05f09c1)))) (q (q (q (w 0x17c23844dd80be 0x11ce02f847288e3 0x128a237c05f08dd 0x17c4a044a380be) (w 0xf9602f83e49283 0xfa21f3c05f07cd 0x17c47e43e980be 0x2a8e02f8aa291fb)) (q (w 0x2ad2552c05f1549 0x17c4974ab580be 0x244602f8910925f 0x1dea31fc05f0c7d) (w 0x17c47c477b80be 0x1dfe02f877e91f3 0x10e23a5c05f0e95 0x17c573443980be))) (q (q (w 0x2ec602f8bb095cf 0x314a5abc05f16ad 0x17c4f14c5380be 0x282e02f8a0a93c7) (w 0x30721c2c05f0709 0x17c3864c1d80be 0x322e02f8d1c8e1b 0x2452646c05f1991)) (q (w 0x17c536491580be 0x258e02f896294db 0x2bda659c05f1ac1 0x17c3884af780be) (w 0x1aa602f86a88e23 0x281a660c05f1a49 0x17c3a44a0780be 0x332602f8dc28e93)))))) (q (q (q (q (q (w 0x1cca33ac05f0ce9 0x17c4ca473380be 0x2f6e02f8bda932b 0x2bd2482c05f1209) (w 0x17c7184af580be 0x338602f8de499b7 0x3702677c05f1c65 0x17c6224d0580be)) (q (w 0x252e02f894a988b 0x24024f5c05f13d5 0x17c744490180be 0x321e02f8c869a3b) (w 0x31a357c05f0d5d 0x17c5a440c780be 0x2f0602f8bc09693 0x2fc2084c05f0211))) (q (q (w 0x17c4904bf180be 0x264602f89909243 0x221247dc05f11f5 0x17c67b488580be) (w 0x17e02f80dc99ef 0x11c206ec98d1869 0xadc14a4c358dea 0xade25d86ac852b)) (q (w 0x12ee2c68ddd0b71 0x300a2c6c98f08e5 0x5ca356c9730826 0x8c44b14d2580c2) (w 0x3cc3e149638726 0x34ce04683f49a5b 0x1d1427083c90b55 0xf9a69ac4070e12)))) (q (q (q (w 0x12cc2704d39810e 0x19b44a044e187f6 0x115c06186c09a8f 0x352e10782548d83) (w 0x11400d820f129d 0x61c12c82570176 0xa3c33b86950312 0x253e2248ad68037)) (q (w 0x2f1a684c5971a11 0x2f1e101854505ba 0x358659a824b159d 0x35ee1188c171191) (w 0x366229ec2130a79 0xb4c33d4d899a96 0xc9c00d83249b23 0xbf4190401b8d7a))) (q (q (w 0x8bc32581db0586 0x95c0f981f90456 0x369e35e869504b2 0x6640388db18c7e) (w 0x370e05c814f1b83 0x21144138857113e 0x66c0d887e10636 0x1d0a6e7c1a90ffe)) (q (w 0x1c226eac08f0116 0x379626e8ddd91fe 0x14ac7124def87f2 0x1adc46185b511d6) (w 0x25944a28bed0ae6 0xb046f780af00ce 0x1ade42288a10272 0x3940b4895f015d))))) (q (q (q (q (w 0x1ade25a86b692cb 0x5b450682a10c6d 0x2d45b880af04be 0x5b43c180ac9bdf) (w 0x106c4898a9d18f6 0x1adc4628def12be 0x1ade45089650272 0x244c0328d830169)) (q (w 0xb0419082fb02f6 0x28431c47838272 0x1e0c0b4816b015e 0x1aa416288dc8143) (w 0x2314181894515ea 0x23fc35e87450142 0xcc35b88bd0c7e 0x54c3a1888d0026))) (q (q (w 0x37540cc813b02a2 0x215c44f88a11b9e 0x6e43d0831b108a 0x6dc3e181b10fc2) (w 0x2860cd81a90ffe 0x1840cd812f02e5 0x1d0c0a881b90f42 0x6dc3e1810b0222)) (q (w 0x6c43f081a90ffe 0x1e0e09980ae8d6f 0x5ea050c6b70141 0x19dc31f40a98152) (w 0x23760468d728d6f 0x2da4b2c9990ef5 0x35ce0338173026e 0x5ca6c1c2fb1bf9)))) (q (q (q (w 0x155a6e7c06102a2 0x8c43a54dd583ca 0xb1c18d88449bdf 0x2841934df98f86) (w 0x121c6fc88ff0d66 0x360e6c18b049bf3 0x1c3c35e89d1064a 0x1c3e20084e30e2a)) (q (w 0x118c70cca331a3d 0x28468f4e1f8142 0x24c3d04e2185f6 0x2fc468a886b081a) (w 0x2841fa8ce10ffe 0x118c3104e31911a 0x148c6038217068a 0x387c1a24e338a92))) (q (q (w 0x388431c4e3d9142 0xe0c1be83ee9c43 0x163c71043ef9c7a 0x104463d4e2187de) (w 0x8da724c589166a 0x366c5538057181e 0xe0c1be8aaa954f 0x2a9e5538e3d1c97)) (q (w 0x22f41c1837d1c61 0x21f45f687c31c92 0x38c624988a11806 0x4fc26f896b0941) (w 0x283418987e1096e 0x18dc2c885631c66 0x38c41a28463153a 0x228405083ef071a))))))) (q (q (q (q (q (q (w 0x25ae1d68aa687df 0x22341f783a31c41 0x268c25143ef92d6 0x1bc44d1849c92d7) (w 0x2a9e2168ab88de3 0x128a710c6f512cd 0x93405b4e31885a 0x1be4251424d8492)) (q (w 0x161e6f685868df3 0x37b636f8677030d 0x284c1a28b351639 0x263c2374e33951e) (w 0x9ac43f8c3c931f 0x161a43fcb411806 0xbda2c3c233045a 0x210a71ec23f047a))) (q (q (w 0x26c0cc4e498636 0x393600583b48137 0x16ea6f6cded07c9 0x4ec4d54e578a96) (w 0x397625384ab071a 0x24e260fc597183d 0x61a37cc1490df2 0x10b42394e5f80ea)) (q (w 0x141e2838dd69cc7 0x375e2b383cb1661 0x2fbe2cb8bef1459 0x1d1246dc1a111b5) (w 0x1482735c5ad11fe 0x144a73ecb1706f6 0x268c3bd45138696 0x3a163a9877a9d07)))) (q (q (q (w 0x9c44974e898b9e 0x6860d08ab09d33 0x18aa74ec6f508e5 0x1bd447c4ea392ca) (w 0x62c23583e89d53 0x1c943bd4ead8dba 0x72c0e785608e4b 0x62c1f084729d63)) (q (w 0x1b6c3bf4eb38946 0x3ade20c85b89d6b 0x256a54aca950efd 0x137a01ac035022e) (w 0xa84174495b896a 0x6c31f42a18c3a 0x3ae605381728c3b 0x2da75dc5450b75))) (q (q (w 0xc9275ec0670836 0x1c5417d8ebf8d7a 0x3b0e06d81729d83 0x98a698c29d1a61) (w 0x1dfa762c1e503d2 0x15d47514ec78e6a 0x1454391877e9d47 0xfd41d08d0c9d93)) (q (w 0x1672686c92307e6 0x30fc6284ecb8bf6 0x138a766c33f0676 0x12dc2504ecf8802) (w 0x14fe155853e9da3 0xfd2769c2c11691 0xe4c54a4ed58126 0x3b5e35b8186952b))))) (q (q (q (q (w 0x18ba76cc3930945 0xefc1cd4edb92ca 0x5411689f0877f 0x2b9c0c382f70082) (w 0x1dec4b688f90caa 0x2b463598ad093e3 0x23e209fc13f1da1 0x3b461a68c35986a)) (q (w 0x146276dc3031db5 0x12aa76ec4ed03fa 0x20b268dc4a71a36 0x49c3ac4edf833a) (w 0x10b43784ee1823e 0x3b1c2b046f192ce 0x11c443887f29d8f 0x29ec3eb487192ce))) (q (q (w 0x52444547d78f92 0x3b8e1188ec694f7 0x2402772c2710e95 0x387c4624ee78592) (w 0xe94774c3451afe 0xd6c1f980a11142 0xbfc46b4eeb87ea 0x7f40fa807b051e)) (q (w 0x145c12b8b491a3e 0x157c2b985b50a56 0x1df439082311d8e 0x3ba2776c77f12f2) (w 0x295477688b717fe 0x228418d87ff0ef6 0xd1c1f9838d0142 0xd9445784f506b6)))) (q (q (q (w 0xfd41b387430172 0x230c65b88c49dd3 0x30446bf8a0d0582 0x16ec12f825d1692) (w 0x1df439085170a56 0x284774884503f6 0xfd41b288af068e 0x29dc4614cb79dd6)) (q (w 0x15cc1e68ccb068a 0x274417d88c50c72 0x22843bf8d1f1afe 0xd6c65b88bd1dd3) (w 0xd9445780a107e6 0x3ba44574cb787ea 0xfcc050836506b6 0xdf47744eeb87ea))) (q (q (w 0x22bc1fa83f30142 0x38ce2c58e329dd3 0xc6c42280a11821 0x23140508d7e9ddb) (w 0x2cd46038dd29ddf 0x22841f78a1309de 0x13bc6fc8c0a9ba7 0x3bbc70f8dd30a82)) (q (w 0x25426e9ceed1186 0x15046e98df99a2e 0x3bb44618eef0142 0x387e5f78e6c9ba7) (w 0x22dc778c2310e65 0x22bc0fd8e1f1de7 0xc6c4228dd309ea 0x2fc445e4dd39dde)))))) (q (q (q (q (q (w 0x15a26e9c0a11ba6 0x21aa777c6390486 0x3bb44618dd307de 0xfbe0508d7f118a) (w 0x5dc50682510c71 0xbe40dd85490276 0xaac42e87c30a46 0xbec32b82c703e2)) (q (w 0x18fc5a487330fc2 0x22dc1188c8d1a3e 0xc6c42283ef09de 0x35fc4628eed1186) (w 0x2fb43e142518142 0x2d2417d82c71012 0x3bb446188a11a3e 0x3bcc0508d7f118a))) (q (q (w 0x211412888af03f6 0x313c45b42518636 0x36243d082311a1a 0xbfc17e80750c6e) (w 0x347c34a801b05f6 0xaa4462863f1692 0x227c42b831d1afe 0x1ffc05088a1104e)) (q (w 0x18721f7c50904a2 0x215c1f787e180e2 0x1ffc0508827113e 0x15cc58243ef84a2) (w 0x1d1417d8639108b 0x35fc47f8d1f118a 0x23f26e9c0a110d6 0x3ba40388bed1a5a)))) (q (q (q (w 0x332c2d588c307f2 0x1d1417d86390ae6 0x35fc47f8d1f118a 0x11a462083ef115e) (w 0x9443ff80a11142 0x1f8477543ef9ba6 0x18e42b985ab07f2 0x347c462874505f6)) (q (w 0x227c42b8d7f11fe 0x9443ff80a1104e 0xfbc43e87e19ba6 0x16a41098ac087df) (w 0x24e431c80f90ae6 0xbec17f82fd10fa 0x1f8446287450cee 0x23fc31f8b491a3e))) (q (q (w 0xfbc4468d7f11f6 0x284413889f10ae 0x76a1f7c2510ffe 0x318c44647e185fa) (w 0x9443ff813b0292 0x9d40d38938915f 0x1d2c33b80f905fa 0x8c431f88fb15ea)) (q (w 0x239463d41a78292 0x32dc43e81a7116e 0x1064450882710ae 0x35fc462831d0552) (w 0x9443ff83ef117a 0x1adc49c41a78142 0x2840d380711143 0x1d0a0d3c2510ffe))))) (q (q (q (q (w 0xd8c1d6809119ea 0x18fa1a8c3510832 0x2934462474393ce 0x97c12e8d7f141a) (w 0xe342af85731d6e 0x29543a1807107e6 0xd4445b82310ef6 0x28420c81a7111a)) (q (w 0x1d0a0d3c3ef117a 0x341c0c3435180ea 0x3f416182c505fe 0x23f45a48d1f0cee) (w 0xbf432440fd8c7e 0xfbe0c18da905ea 0x2b9c4978cd11791 0x18fc32b89ef07de))) (q (q (w 0x1ffc1a888b687df 0xd460d387a104a2 0x3b5c12880750ffd 0x9443ff80a1115e) (w 0x69e0d387a106a2 0x227c42b80870c39 0x9443ff80a1104e 0x20c1f7425190d6)) (q (w 0x3f417f82c500fa 0x23fc3598325064e 0x69e0d3825081fb 0x9465098c4f146d) (w 0x2ef21a8c3ad186d 0x3c447d461d8796 0x25dc11089508f43 0x215e1fc89da904f)))) (q (q (q (w 0x2a4a054c0ab0151 0x29f2055c6210c02 0x21c1f4486b9246 0x92c2d38264911b) (w 0x169e542846e84cb 0x16a2457c77d0de6 0x22de3fe8803157e 0x3a42461c34d1cc5)) (q (w 0xc4419249e7836e 0x21bc5e0885e8623 0x66c0568770941b 0x272c170875094fb) (w 0x52472181868ea3 0x14f61bc853c9527 0xb6e16d85f91b55 0x36ac23189cd091d))) (q (q (w 0x2afe06981d2939b 0xfd2288c0050a21 0x2242560c3f70796 0xbd425087d70612) (w 0x32cc337896d1346 0x109423647d79abe 0x112c08f847c977b 0x10ec2554bc986ca)) (q (w 0x32de1a68bbc989f 0x91a696c0910d25 0x34cc35042478a0a 0x44e08b81128d43) (w 0x17aa699c5f50bb1 0x97c5e345eb800e 0x373e0de8dce978f 0x23c2299c9af0a65)))))))) (q (q (q (q (q (q (q (w 0x17045464dd38672 0x21ae19d886a951b 0x3382350c0050d41 0x165431c4e438346) (w 0x1b0619686c09cc7 0x21c26b9c1c11ae5 0xcb4133487188d2 0x13262648ad684cf)) (q (w 0x35ea2c3c1cb0b0d 0x183c063423d847a 0x35ee19e8dd2818f 0x132219ec33d10d5) (w 0x23640c344c986ca 0x1524279486b80ea 0x374e16487ea91b3 0x11f40ac836b03ad))) (q (q (w 0x3a462238e9b08f6 0x3442774c36b0bd9 0x6b47454eeb9246 0x32ac1f94eed8242) (w 0xc1c38f48d591aa 0x128c09d8176860f 0x32ae50088288e3f 0x2ade1818ab71275)) (q (w 0x2cc250dca1b0c5d 0x9042da4b318b42 0x1a342c58dd70b72 0x57c025817a8483) (w 0x39040ba415f82ca 0x3a1e74387ee9c83 0x222a76cc1491db1 0x8da779c8c1156e)))) (q (q (q (w 0x1440b24d879b0e 0x22ec1c986f89deb 0x1be643788031122 0x1ff2233c4671121) (w 0x93c4144ef78352 0x3be64ce8dbf0ee6 0x3bee0cd81770ba9 0x22fa77ecdd31001)) (q (w 0x2db277fc8430592 0x2fc445f4b6d8482 0x24dc4a54f0190da 0x36fc12787729e07) (w 0x3c1e1648c129e0b 0x1cde2ad873707c9 0x21ba6a3cd47030d 0x21c4344f09896a))) (q (q (w 0x17f45f94f0b8ffa 0x57e0af81749e1b 0x11b2784cf0910bd 0xc0c5a54f0f869a) (w 0x314c34087269697 0x1df439085189e23 0x159c12385709e27 0x3c561d78c38848f)) (q (w 0x1bc278bc31b0ee1 0xfcc1fa838d068e 0x398673088688de3 0x3c6641f81010ff1) (w 0x11bc41f80f50f79 0x162c6424f1b9e1e 0x15962fc8564990b 0x2a042ee4f1d848e))))) (q (q (q (q (w 0x25fa540c5fd1402 0x24619800f167a 0x25fe540800d1052 0x11b44c18b2f1e31) (w 0x260e2368d4d08de 0x137c27183fd061d 0x1ea416b88009503 0x2cf67318344965f)) (q (w 0x27ea592cea91649 0x1c44df87710462 0x2f2427985e0937f 0x26fa78fc27d0896) (w 0x26fe3fd8f1f1362 0x1b6629686d912b1 0x22e21a5c34b12cd 0x1c924acc841144e))) (q (q (w 0x165c5334f2184e2 0x3c8e18087d294cf 0x2bd2756c6551d59 0x28d42724f258462) (w 0x13963a9896d149e 0xa0c06980c902e5 0x293e0a48838946b 0x6763fe819d0fbd)) (q (w 0x1dec47c8ead12d5 0x1e8a4b5c0870726 0x1c5374ead8372 0xb1434d864894df) (w 0x1fc4bd469b8586 0x3ec6be4f27845e 0x84c10785149afb 0x3bbe2c88eee841f)))) (q (q (q (w 0x38ca794c1f10e65 0x284c72b4e33867e 0x13c437b4e57868a 0x1f145048b969e57) (w 0x2e065c086b2972f 0x271c61985fd0c6d 0x150c5cd8a670a4e 0x244c731834506c2)) (q (w 0x2ee412043619336 0x1acc15589448483 0x8c447f8a070e66 0xaac3994a678606) (w 0x1acc4a28a0b1cc7 0x6c43d34f2d91fe 0x36fa797c1b70f4f 0xc5e5d68f05062e))) (q (q (w 0x249a5a6cb4d1081 0x328c63d4f318462 0x30fc72583449e67 0x25dc41382609c97) (w 0x3cd62238b8a904f 0x1bc67d82151ac5 0x1aa46a98af49e6f 0x159c49585709aa7)) (q (w 0x265e67689969257 0x3ce604781110331 0x18407382a302ed 0x52425142a38016) (w 0xe6a79ec42d1e77 0x13f41e1823f0ed2 0x3cfe03a801a8ed3 0x1ffc43e81a10f85)))))) (q (q (q (q (q (w 0x1ffe4c68caa8f87 0x220c44f8d4310e5 0x242a439c4ff09f2 0x3bdc624887d9242) (w 0xf441e686be913f 0xa0c5f685f50c66 0x28064e580071402 0x224440181490e95)) (q (w 0xc62655cd7f1d02 0x1dc477d8033049a 0xf3c7028cab0336 0xc6c35f83a10746) (w 0xafc13c8a0104d2 0x345a126c11705c2 0x934209831b0ee2 0x350e1d18a3c849b))) (q (q (w 0x32aa7a0cf3f0c7d 0x104435f83cf1df6 0xce42778b190aa6 0x208435f4cab9c0a) (w 0x8dc3108cab0746 0x7940f4829b052e 0x1c12682831882 0x280413480050636)) (q (w 0x2fb41708117057e 0x2fb2126c2e11396 0xbc0138ac10ea2 0x6843e0424d849a) (w 0xafa14dc7fd14f6 0x36fc0178751965a 0x1c68a83f907ea 0x280668a83f913fe)))) (q (q (q (w 0x36fc01280270ea1 0x1d4600382fb1402 0x216c5588cd11895 0x229c41788030f8e) (w 0xbfc14783030ea2 0x4c5a4831b1a3e 0x23e432a824d044e 0x150464a47519da6)) (q (w 0x14ac42b8c869403 0x17dc2ee4857992a 0xaec56083450882 0x140c2a38369004a) (w 0x30343e042bb992a 0x4ec42b8b2d8ffa 0x11042448e5b0956 0x2b0411383f9068a))) (q (q (w 0x140c2a386ab13b6 0x28041b48c950636 0x35fc3d249db8576 0x337a388c711181b) (w 0x12ac09d87111ca6 0x110476684891cb6 0x2e0c5964c4b868a 0x93472d82bf0582)) (q (w 0x129c1fc813b0bae 0x312c1d086bf095a 0x276c0488f35044e 0x28042a38b190576) (w 0x81c51185030a56 0xaee64a831b06d2 0x32542818c411c95 0x276e58c82bb09de))))) (q (q (q (q (w 0xafc11b81e91469 0x121c0e2882107a6 0x276c21d83451a46 0x25c0128c471232) (w 0x287c6318aab0122 0x81c00282bb09de 0x28042a38b1906d2 0xf8a15dcc950a06)) (q (w 0x81c0028e790992 0x2441fb44c99632 0xcfc1dc8b410846 0xda4002824d091e) (w 0xaec2648c950a8e 0xda41038a231402 0x1ff453d8b2c8847 0x28d618d8e5a93b7))) (q (q (w 0x276e73589db044d 0x6146db80eb1831 0x39ca3e1c60f0f86 0x36423e1c7c30c72) (w 0x1b2c3e187a90fce 0x15cc1e388c90e7a 0x305c2d4887305fe 0x195435e87450ea6)) (q (w 0x2d2476982fb051e 0x23e431f88ff0ef6 0x13bc2ac84e71a3e 0x93472d89db1632) (w 0x132410384230636 0x280464a852b0576 0x10b4079898e8d97 0x222c3fe87c10536)))) (q (q (q (w 0xc6c12686cb117a 0xaec26482270846 0x39cc558429b9402 0x136215dc7c71006) (w 0x9843bc82bf0aa2 0x34b41328adb004a 0x395c1af854b0d26 0x170400388cf068a)) (q (w 0xeb42798b39049a 0x22132c29b0d7e 0x346c31083130a9a 0x1804684845d1da6) (w 0x28d42e0800714ee 0x22ea211c265049a 0x22cc4628e810cea 0x136601289fe8993))) (q (q (w 0x13222a6c6bd182d 0xe341268a351afe 0x108c14d86bf075a 0xeb413284f318ee) (w 0x99618d829b0d7e 0x22444018ce10f8d 0xcfc63d887e8847 0x13262e08bd5091e)) (q (w 0xc6c2648d7f0845 0x89c1268a3504ca 0x1f5c4df42658536 0xafc0b9826914b6) (w 0x2c4430f8e0501ce 0x325c27985b50ee6 0x31cc1e683cf146a 0x9c0e2838d0742))))))) (q (q (q (q (q (w 0x300c2438071012e 0x27a466c8d110d7e 0x99409383671522 0x39e14d80070b82) (w 0x28d427182c118f9 0xfe460184871396 0x39a132c0e70822 0x9941268a351a2e)) (q (w 0x1dcc3888ef281cf 0x1884601852b079a 0x273c1c589cb00e2 0x962132c447057e) (w 0x1a540f88b1f1cea 0x243431f8d6b04ca 0x2a441b3831b088e 0x1d441fc86bf024e))) (q (q (w 0x1e62132c29b01ce 0xe841a2889d081a 0xfe435f826507c6 0x1d44241812713d2) (w 0x39e7698d1501ce 0x1d44048812719b1 0x99476989ca84cb 0x121c12640e781ce)) (q (w 0xfc2073c0e7146a 0x24447889230c3a 0x66c18d81910066 0x3842126c11713d2) (w 0x394054426585b2 0x19412480af1246 0xd7c246429b9862 0xd401880e505b3)))) (q (q (q (w 0x99414d80090402 0x93418d85d50322 0x66c78b80910066 0x5fa126c11701ce) (w 0x275457e417f9426 0xe2e0938a908537 0x15b2126c24d1469 0x1721f8c3b100a6)) (q (w 0x2a1c1d2806300a6 0x37cc2b44053811a 0x3a440ac898680bb 0x22c0cc43a588f6) (w 0x24c355442382a2 0x3514619806e8993 0x31840158cd88aa3 0xd122e0cb010242))) (q (q (w 0x12ec11b46cb9582 0x12ee2088daf0746 0x25c2211c1bd0845 0x27b477647119afe) (w 0xd944f686ca8ea3 0x146c067847c8d97 0x186c067c5d90bba 0x1e6613c8db28ef3)) (q (w 0x72c0e78d3f103d 0x170c5fe85a88f87 0x27440c6855d1416 0x18fc32b877f0e6a) (w 0xf141818ea308b6 0x2d523ebc5751db6 0xb141e287d706f2 0x27444a287490b52))))) (w 0x116c31f86bd0efe 0x15d476d83031d46 0xe93 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(13,130869909619354619324129294),(15,515043509127709532471063355532),(26,6752269527285920596103),(29,435805674616520401644369838214),(41,936862535705043083),(46,9298240006267967348906),(47,1117019163707261062),(52,1139523417747366029),(53,9334975834338937225364),(54,505136361888348656149128708240),(55,1121528813870399654),(59,43432789884945),(77,510079659085119510680716787846),(80,16241279009),(84,7711585796857854591121),(85,76473745614134474224230584),(99,126456119214201),(103,73753441163577923699622035),(110,9335174031211086119112),(115,136903090692231),(116,20268245034),(126,30226060373197189734989855),(132,1117024664419754118),(137,824242854582894622),(144,8523413693780991590534),(146,109412029908202684592807978),(148,963870386017198219),(152,616563054829780458474331816075),(154,10201727009),(159,190221619118109),(175,65893393865431817148072082),(176,1040418382992457758),(183,62871116281940435107168392),(191,5030634339535196795101708847538374),(192,1414189112973738015),(194,1288047087694594070),(195,1288047087694594062),(196,1288047087694561294),(197,1288046537603203086),(198,1414199006162493482),(199,702641815480746017),(200,15369224225),(201,120410617405591),(203,255045873673483131460744527882),(206,1080950782457413665),(207,6107160605),(208,1288077324264357913),(211,1982578),(213,9335174030106943537182),(214,127008760782983),(215,9335137983717805637662),(217,9335169527061703123170),(218,7932757553115999174680),(227,80273610948643),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,282282671486174455608686067746),(237,14905419600110310195234),(238,92918531571846),(239,95117554827398),(240,99515601338502),(247,194621209362531),(251,13208413748962376736809),(255,10847144912192706764806),(260,100066833784966),(261,1085493967993495686),(263,1612345298024603689),(268,1062978718233141386),(271,72543223797119520225738892),(275,1753174),(283,11544125578),(286,13430670897469796474912),(288,72846451628441024945823924),(291,1058470170803470504),(294,113811735502881),(296,76473450479740094760231119),(306,55315034689386229911437448),(307,2332724718724998253256490438705158),(309,126458200121478),(314,11289920813158069854226),(319,100067639189650),(320,133053122248883),(321,133052988022930),(322,133053122240658),(328,1819518574713471015),(330,12416606354),(333,1062978718233239690),(336,134702591033512),(337,524934939482757098784515301515),(347,562999986166775837),(349,708177872841365307330000511008),(357,1396182408629731369),(358,9150512868059980759071),(364,9150548947442320597127),(365,9187573055923462529205),(387,1711436585663029293),(389,166033168121863),(391,15053106169082238533698),(392,11807051246232075632672),(395,9335174031210079248540),(411,14499591248083033849922),(414,1040445326866129038),(416,8892393622246639878282),(417,8892357580805170086086),(421,12618090917005437362249),(424,1058470171944542347),(426,12027664488512367419398),(427,12027736546106405347334),(428,12027736550504451858438),(432,76473524293739636361691324),(433,1058466322915647630),(450,517972787932479526),(451,138554573168781),(453,968389382498607239),(455,2028466291749516073564784185065478),(461,12175256455500821782538),(462,12175328513094859710474),(463,14362787926),(466,73450766923757304285487254),(479,12175256457150223441930),(490,968361341193633816),(497,8929206034605582499975),(498,1504246261309063182),(499,1504246261309030414),(500,1504245711217672206),(502,32988167667738),(503,136123914014982089956113005037780050460678),(504,1062978718636040331),(514,1089990971020664967),(523,203417369329699),(526,1085494517279621265),(529,716158662482206859),(537,57491443542417847953778846112267059206),(538,12470404365078758055954),(539,34458149440711615975153682),(540,103375628089504463476916294),(543,1925349),(563,9298212975317508284491),(566,188022327492678),(567,188022327492630),(568,188022327394326),(569,1540278906820018198),(573,133605361377434),(584,9150553451042148909206),(590,1558296054712647754),(591,1558296054712647706),(592,1558296054712582170),(593,1558295504352788506),(605,1085496716705767562),(608,1135020366264770638),(610,68727262109756),(611,1585335794150318160),(612,69823878766430176404488337),(613,3506207),(614,124829265653053476420935767),(615,117112015798416),(616,1288079523354763281),(617,12322888959833657655327),(618,8296213655892576140887563882840074),(619,43432857034774),(620,114363102060679),(622,23623073872),(623,23623073824),(624,1585317101915709472),(625,23622975520),(626,126039851265290379261829146),(629,194620672491619),(630,194621209395299),(631,16242262243),(633,15705358563),(634,16242229475),(635,1414268831929294898),(643,9335174032310597722319),(645,1139544310817661106),(646,1094498968694874259),(647,626472622171585122908306514120),(648,1035945575932190859),(649,13208337187768711700553),(655,124807925784691),(663,11289920817006494769170),(665,128657559011467),(669,13282160193960348811304),(670,297137347494756763937762803746),(671,59822521210098784730594229708680224808),(678,29059162144),(679,1085481323140030609),(680,75264524642111064458494120),(681,1080992019110232232),(682,120410818732179),(683,1117024664621220008),(690,1121529913650462901),(695,1062978719843696715),(701,1090001416650145997),(704,601711705544336766525186425038),(705,277331515939561726010775109666),(706,307042076882487431396084695084),(707,2515296122368783587791313867784198),(710,1292580927314640918),(713,1058458625931321514),(716,1121528812594897041),(718,1139544862251368652),(719,76171514199766513923932342),(720,1135039063399170220),(723,1540351479419428886),(727,13429788193594314154028),(729,856730678146176996341057290266),(736,69823878815974173573562536),(746,10604478497),(751,120410952949907),(757,8486488680436113793171),(758,1117024664487215302),(759,36272091640008663909163026),(760,13724936101522781667380),(761,13724936103172250435636),(767,1058472916629209118),(770,9335156008563756302517),(771,9335169527061702738093),(772,1117027414004367540),(773,138554908754100),(774,1396182411850997810),(778,1085497268072161446),(782,7564079388915934544008),(790,517249969260297448407461202620828797698114),(799,432),(800,14351864145614343323654),(801,8486466158039661658246),(802,14499438098204019736582),(803,14647012050793696149510),(804,14315123789751604543522),(805,14942159955973048975366),(806,15089733908562725388294),(807,15089887040847405711394),(808,3449143),(809,9187577560622870315190),(810,3514655),(811,3547451),(812,309519165923766794971811274812),(813,3186959),(815,1053962174002225353),(816,3318031),(817,9335174031210683580598),(818,3186967),(819,118477903405421912725274630),(821,14942159955973921456143),(822,3383583),(826,517972787932512298),(827,3547423),(828,14499591230488700059682),(829,14647165183078376472610),(830,14794739135668052885538),(831,3187043),(832,3187015),(833,16309330098),(834,86446830160570457639878687),(837,32988167716896),(838,129207784546474),(839,129204025663563),(840,1630362445917413455),(841,1085481323139809415),(842,3547439),(843,282280554095039643588122443794),(845,117276946786430853025415202),(846,98416425255046),(847,1094503367010066638),(848,936862535235387531),(849,1094498968359321746),(850,3547447),(851,3383611),(852,4026941466),(853,8523422700980246069390),(854,75264155693711646371954833),(855,4612231017210392838176),(856,80273610948675),(859,287),(862,3547457),(863,114363102478471),(864,2028471242300489109506482273075206),(865,3219805),(866,14647165200672710262850),(867,14942313105852063088706),(868,15052993570294320398402),(869,69823399137573463825432678),(872,3187019),(874,3318091),(875,15052948530999511834634),(876,36574175471421786637852686),(877,3481935),(878,3514703),(880,113260301500449),(884,3187027),(885,116010692018355),(887,19109802627393729415825154918708428832),(888,62871780211581608019058775),(889,3449175),(890,3514711),(891,133605830647955),(892,5111746641952664443995934819614734),(893,3514715),(895,80273610948709),(896,2515266406971510306941989988876316),(899,711649014735487006),(902,544999333566218272),(903,1139544853727272992),(904,1134987379708313632),(905,11437373169657520209951),(907,1035908187906162790),(910,120410416038027),(911,856711332602670283501880361034),(912,3449191),(913,3481959),(914,63779392602162),(919,3383659),(920,2973999),(921,344102),(922,3481963),(923,32644945174223510810738702),(927,15089887045795744907298),(929,876558),(931,4612194984015327526972),(932,2535598340221989752000680542240802),(933,3355787290),(934,1657386792527913033),(936,69823804979456633566838886),(937,3416435),(938,3449203),(940,1080944184179867760),(944,702641815480746012),(946,23622975519),(947,297137346941367964621597106216),(948,2211005499581924213504224828604426),(949,1116972981198831736),(950,1053922586415644778),(952,10604380193),(953,139104933011692),(955,7637672709877644050571),(956,75264598438096210168004755),(957,416),(958,420),(959,424),(960,517970588104056911),(961,62870046267198069988769932),(962,93700606493217119598936114),(963,10470162465),(965,10551929453568162258970),(969,307042983687456028022492430370),(972,73450582451812417874075794),(976,409857804808216601),(979,85772107784216),(982,684627416971264024),(993,1630431714076123171),(998,1090000867430719627),(1002,1010270902270517682980094640147),(1008,14905419605058112520226),(1012,391851652568793113),(1019,9298240006262598221958),(1023,139100234809512),(1027,819735405792378934),(1028,139103993176252),(1030,927821796849270862),(1031,5132066196407620030196674308202700),(1032,14315123807345938333762),(1034,981864992377716826),(1035,9298276039463032750258),(1036,120410281820299),(1038,1080977172481056822),(1040,129206643695786),(1042,15436406921),(1043,9335137998013805723792),(1044,1026919683100868776),(1046,175925618802717),(1048,1135006073687965820),(1051,139104530112700),(1058,202326045237327),(1067,69823103859028156788645920),(1070,139104932561077),(1077,270233571908861969),(1080,103371201177208933120139334),(1081,1666464917665529957),(1082,481928594864726042),(1083,166031557738513),(1084,1116992773615460380),(1086,8486213909175555719201),(1087,616564870211096047188646158540),(1088,1135043460169924701),(1090,139096341544992),(1094,1504245711217672223),(1098,70730536206127803474788490),(1103,9150666050924947570721),(1104,50029926801422),(1106,129207314407563),(1108,9187564043226314358990),(1111,120406858719254),(1115,111230473644551597720403998),(1121,103367400792108542871592982),(1125,1504246261309063238),(1126,1504264403250921542),(1127,623997044324487271618285527244),(1128,196819561537571),(1129,125358554357963),(1130,8744783628215493673102),(1131,29922832695026112912244742),(1132,1121524965713928361),(1133,270246216292581401),(1134,62871780292669494613074056),(1135,1288079523354763286),(1136,10552654622726823018518),(1137,770202407363797126),(1138,1058459725644046478),(1139,119856968712225),(1140,19260702752),(1141,3449209),(1142,175929980952608),(1143,1094503917638443206),(1144,125358755643545),(1145,3383599),(1146,1693419988130340967),(1147,360305564456271894),(1148,428),(1149,50029926801430),(1150,17594266599438),(1151,413),(1152,8121024568),(1153,3088695),(1154,50032946708506),(1155,1058470171273437386),(1156,128653061349400),(1157,126454441230369),(1158,1080950781651853342),(1159,133605361377482),(1160,8121122872),(1161,139103523446972),(1162,66528239034471),(1163,599232500292500697545736077446),(1164,129207314825423),(1165,74962256293719262832951494),(1166,1026937277166174350),(1167,1094498968963571890),(1168,66528037625936),(1169,1026937277300465809),(1170,129758144512043),(1171,166033168457770),(1172,2515288693821595256373964144181282),(1173,8670987639217533353998),(1174,1080983767806247005),(1175,30790016974870),(1176,2482463),(1177,113813010046991),(1178,131951865233469),(1179,113260302041103),(1180,1288079523354763278),(1181,157236269932558),(1182,1094498968963571893),(1183,20267753486),(1184,27649507360),(1185,1396182408629731366),(1186,21475860536),(1187,9298276039463032791218),(1188,72846267160992591470190726),(1189,189168778616193038),(1190,716156463526002742),(1191,8523382168583599734931),(1192,1139543212648366288),(1193,1026938926702125198),(1194,1139547611231568050),(1195,3121505),(1196,11807033228536776048672),(1197,193522435842080),(1198,3514721),(1199,1085492868750647441),(1200,68725584298016),(1201,481935193277063182),(1202,381),(1203,1540294300586926150),(1204,1666430276136091730),(1205,3948013107173992423450),(1206,3416379),(1207,14362976408),(1208,1134987379708313724),(1209,1040449725382910154),(1210,120410416455834),(1211,1139543212648169648),(1212,3481903),(1213,56628540162062),(1214,623997044361407791257462669479),(1215,76473524235177996791939240),(1216,55616380669045303061651592),(1217,103371644007166290231484498),(1218,1080950782457413659),(1219,8966135553749580955794),(1220,1396179110161997862),(1221,15385679000908801212447),(1222,2072805),(1224,3210048738393644548118),(1225,2547999),(1226,6912663566),(1227,1094503917571309772),(1228,3416445),(1229,16980418748),(1230,1139547611231699122),(1231,1094504467595583658),(1232,2892111),(1233,3416411),(1234,515045625596326953934933082138),(1235,9298280537558256320614),(1236,968388282987126926),(1237,23879015370781403396653070),(1238,1139543210634641553),(1239,120410617798795),(1240,16912711741),(1241,126454307012669),(1242,8043748777478558138458),(1243,1040455772025569414),(1244,8633787858466026315806),(1245,113259361976353),(1246,127558851551271),(1248,1504264403250921486),(1249,128652524994593),(1250,9003105606939157643476),(1251,132505111175335),(1252,1085494517682217105),(1254,75264524642103368145567896),(1255,1080977723311128718),(1256,3481969),(1257,626472622171585122908642083016),(1259,139104530301141),(1260,1085481323207401670),(1262,120410080493651),(1263,1040449725315760270),(1264,64987400504012844940984455),(1265,827016490278240978391219650574),(1266,1035947773277192231),(1267,927825093705998369),(1269,66528037625912),(1271,247607957162471252242194317318),(1272,145657469730896576173971670838614411132946),(1273,1693419988063002680),(1274,9298275992726473170974),(1275,166033436753934),(1276,1117021357562339383),(1277,32988167667726),(1278,68722295570446),(1281,129758144512172),(1282,1396172513092231218),(1283,7181140018),(1284,136349642858551),(1285,8389017642),(1286,76170370343943075518709792),(1287,810742502202261534),(1288,213862662881379),(1289,1085492868750647503),(1290,8523413693231168536710),(1291,119857371365409),(1292,1612345298024710199),(1293,4612172457768705671194),(1294,129207784136843),(1295,1058466322848465038),(1296,129207784038539),(1297,1094503917571063974),(1298,1094503917638443174),(1299,175929981067296),(1300,128653464518689),(1301,120410952908947),(1302,1139543212648317098),(1303,491576),(1304,16980476021),(1305,16980541501),(1307,139104597450987),(1308,16980541613),(1309,1040455773166289031),(1310,129207784521866),(1311,1666395090623021111),(1312,508966138500431886),(1313,136355885498548),(1314,128653061865505),(1315,13651730088480027197522),(1316,16980082805),(1317,131955220938833),(1318,16980476085),(1319,981884777949028379),(1320,75264229273503114548084790),(1321,486447588594647066),(1322,3416427),(1323,127007083511974),(1324,1103514963975757970),(1325,138553096110173),(1326,12323560061603440197706),(1327,8892312527214696603738),(1328,16980082797),(1329,16979435581),(1330,50033080926239),(1331,8389484599),(1332,120410953392330),(1333,12322906976431257542726),(1334,827014676003959742973000204302),(1335,8966153565948462940307),(1336,1612416766616289350),(1337,1058466323049865370),(1338,26296202859679909463449626),(1339,139104932765884),(1340,14020088508102268911676),(1341,1080983764852793371),(1342,6493965560761608634401),(1343,8486470663288824971398),(1344,123323420671525001649209376),(1345,1094495120404078731),(1346,14698102867),(1348,48060409819999336426815512),(1349,1085485721589465289),(1350,9150670557827942711496),(1351,1121528814205788361),(1352,968389382498336903),(1353,481935190055444494),(1354,486447589735653418),(1355,120406859178123),(1356,136905573728361),(1357,16980475965),(1358,16980476117),(1359,1139547611231781052),(1360,117661570228358),(1361,6174507040),(1362,193521630052369),(1363,517964540790104090),(1364,133605361361050),(1366,118211594494102),(1367,819734300642762767),(1369,2028466291749516060052333485178886),(1370,68727597850680),(1371,1094443435034927118),(1372,50583642456090),(1373,481935743771099215),(1374,68725584314442),(1375,806238351946498182),(1376,113813212414094),(1377,1099011915513651410),(1378,1053962723422486732),(1379,2454431560583041301546289728946210),(1380,916185041101089603360561643547),(1381,62476251402708055010567875212901515298),(1382,62871485144761566481203340),(1383,1121528813870252208),(1384,226507515756569),(1385,321),(1386,564565645462391544464620978314),(1387,1040449725517127830),(1388,8855153312943353757789),(1390,414381199000338458),(1391,360331405865566240),(1392,1139539913509396685),(1393,1139539913509298381),(1394,8389353504),(1395,17594266632214),(1396,6936745973573070520459),(1397,1657386792527921231),(1398,172631714578458),(1399,1085494518957400233),(1400,193519348686880),(1401,126455716831366),(1402,4026875930),(1403,563016481593065532),(1404,1855551773738754108),(1405,55616491349509745386070151),(1406,1062978718233100426),(1407,7584055375),(1408,1040455773166624934),(1409,8486466158589753508040),(1410,202317723697231),(1411,172626681258013),(1412,13356005721448725045327),(1413,2515308503280075497729613917339700),(1414,13208413754460270772294),(1415,1121523315976364201),(1416,1121529913046130869),(1417,1044962122311327955),(1418,119861130453138),(1419,8560329705974331457736),(1420,1040455772629557383),(1421,9335174030110903369933),(1422,8671005660219488985293),(1423,76473745663680668939780263),(1424,1121529911972389045),(1425,9187442435589269823671),(1426,63228026216470),(1427,74961333870937287085834423),(1428,1139543212648317117),(1429,7302553858654636807934968194465862),(1431,1116979579207491614),(1432,623994324019996184319509495980),(1433,12322934004626561294410),(1434,1121528814205984976),(1435,175925551693849),(1436,8486488679886492393677),(1437,65894353330339971014918343),(1438,9335137994165783691452),(1439,70730683825120790760251596),(1440,8634058125577939419334),(1441,9298244509318241714380),(1442,1585329197416046624),(1443,563012082808258592),(1444,458784),(1445,68726725247008),(1446,8634112154473641828406),(1447,8892393607397393236000),(1448,1711436585662898236),(1449,2454453842596057850413397265711122),(1451,9187564043219535364128),(1452,9335137995814782738576),(1453,1040449725516931207),(1454,599233709255209296722970951818),(1455,4026990624),(1456,114852565067372739238002739),(1457,1080983771161509969),(1458,12618090917005437362255),(1459,76171182131347190535807180),(1460,1666466560019808338),(1461,12618090908207934595091),(1462,626470506330030860124707995828),(1463,1080977170870444062),(1464,72845455256526777952116878),(1465,119857237147681),(1466,13577366650333239771215),(1467,9335174029561348923596),(1468,14698496027),(1469,14697455643),(1470,9335174027361922941128),(1471,75264524642109967228846280),(1472,176478864892002),(1474,139104396075189),(1475,1139547061408858324),(1476,64080005226082965445083276),(1477,118211594018951),(1478,7383693401798483610300883088785451),(1479,745501),(1480,113652309244507547402813512),(1481,13208332681419566997559),(1482,139104865894636),(1483,11807033183452638183479),(1484,1085494518957547718),(1485,1085494518957662409),(1486,1441290434659532832),(1487,132506990485703),(1488,132506990485680),(1489,623996742166823858302160109778),(1490,1094504467595583690),(1491,711649014735487009),(1492,1139544311555875029),(1493,1044962120432017577),(1494,1139544311555612853),(1495,9335137999114055860430),(1496,1504253408134668358),(1497,131951865233441),(1498,127558852821063),(1499,120410080534685),(1500,1085496717980950733),(1501,968389381894381703),(1502,188030649032774),(1503,1085481323139948679),(1504,563013731203121184),(1505,8892371093253520957623),(1506,128653330301019),(1507,8892371075658583056529),(1508,8966158069548157690003),(1509,1135043461982617789),(1510,1441288232415461408),(1511,139104396075209),(1512,63475173277808086433841299),(1513,1089991520709935306),(1514,1139543211507310793),(1515,11585654290204038152252),(1516,133606435250377),(1517,3800421136337516027918),(1518,10551929453568162258958),(1519,981868287690743863),(1520,9298244509318174605513),(1521,14698102859),(1522,136903627358241),(1523,73148646149317541506957516),(1524,1080990366620844071),(1525,753693),(1526,136904500150425),(1527,1139543212648317101),(1528,7583948832),(1529,139104596959389),(1530,1666395641519685651),(1531,1044962122311057576),(1532,139104597450957),(1533,1085496718383489169),(1535,1085496717980852429),(1536,172630506700850),(1537,136904500240588),(1538,1058470171004977307),(1539,1121523315976560841),(1540,262473514573395310948597170186),(1541,1044962122311319758),(1542,138548129038352),(1543,139103993151661),(1544,8120623136),(1545,175930249510944),(1546,120410617389203),(1547,21475860512),(1548,828762947891413043),(1549,1139547610493149365),(1550,63779392733266),(1551,139104395567261),(1552,139103992914077),(1553,97318256050320),(1554,1094498968963309715),(1555,1135039612953878729),(1556,7890714018136336801458602056630287),(1557,130306826453197),(1558,9335174031210213761239),(1559,1085497268139303115),(1561,124806650757288),(1562,5839044630),(1563,1058470171944501387),(1564,120410080518283),(1565,1044962122311327951),(1566,1035945575999725770),(1567,129207314849999),(1568,1089991520709894349),(1569,767614100285683726121861111835),(1570,307045703955184262902748561440),(1572,136350046027809),(1574,921139219441970303187357958226),(1575,120410953392282),(1576,76473745650166571388731592),(1577,103375185313601849316196424),(1578,1058470171206344843),(1579,1139547061341741270),(1580,129207314391179),(1581,1139544861982433437),(1582,100066161770529),(1583,13208386729564038815782),(1585,129207314800794),(1586,139104396075196),(1587,1135020365459718225),(1588,76473745663674068514472104),(1589,1058460275534078091),(1590,1121529913046376658),(1591,9298244509318241714379),(1592,9187564043225576104141),(1593,1058460275534569670),(1594,623997044324487280414646984908),(1596,1139540463399305416),(1597,1139543212648333516),(1599,16644751565),(1600,13208337187767973437495),(1601,981899631557959818),(1602,9187564045424129581225),(1603,62129386946592),(1604,7261726632732959085979889155498082),(1605,450585),(1606,262173),(1607,1630361895557480459),(1608,1044962120432017543),(1609,133605360902291),(1610,1044962121035997319),(1611,133055538421906),(1612,1044962120431968425),(1613,1040449725315375251),(1614,1121528813870096557),(1615,226507516444776),(1616,21476384800),(1617,1139547061408899277),(1618,172626144370714),(1619,828760199112409238),(1620,503638508511097500995821946896978467684418),(1622,1121530463137489065),(1623,16175112368),(1624,5903674262249538740366),(1625,10552519480644684996622),(1626,9150666051479267508390),(1627,1540347077950365775),(1628,1950089428668301334),(1629,1139547611097333965),(1630,9298280542513306992820),(1631,136355549880497),(1632,563012083009732650),(1633,614091710584585833374241325254),(1634,116009685147786),(1635,6715331001493094449206),(1636,50033148035101),(1637,1657391190910009447),(1638,136351656902713),(1639,1094503917571096746),(1640,14351864145615215878150),(1641,579421832554398342737652990090),(1642,8892141388778314014750),(1643,9298276032309361516649),(1644,8412683685340961161351),(1645,29),(1646,15089733908563597942790),(1649,175925417476121),(1650,819754099772031030),(1651,1121528812259319953),(1652,12064621012759039246370),(1653,16309305557),(1654,133606435250389),(1655,5302198304),(1656,8892393620048891740359),(1657,262466865186225991416331493382),(1658,14698496147),(1659,414381199000682528),(1660,71032730812578762820239498),(1661,1121528814205984944),(1662,846764701413171340),(1663,70427603630808318149271692),(1664,16979992749),(1665,7637771781922016583734),(1666,63225945579546),(1667,2028404384168011861222356397809670),(1668,1139543210836074669),(1669,6174670880),(1670,69823878784447326914224270),(1671,1026919682631098536),(1672,968388282986668167),(1673,1896078671618916402),(1674,655392),(1675,1712160),(1676,111230326070596813047300186),(1677,986403777719533714),(1678,10552519508132475691030),(1679,491552),(1680,1139544862318485692),(1682,5903665253400882323595),(1683,199018853261410),(1684,1135026963468754974),(1685,74962256293718161576345773),(1686,1085481323139833991),(1687,5839142982),(1688,136904768463029),(1689,1139547611231699154),(1690,226506979254304),(1691,9150639029324163661929),(1692,1504246261309030431),(1693,1116991675178483832),(1694,8671005660219421343883),(1695,13355924648408021327914),(1696,9298244509318241714317),(1697,1058470171139219594),(1698,1026919682631073959),(1699,360305564456271886),(1700,9150404784419448447030),(1701,166030081343529),(1702,8486430102296889712670),(1703,1396179110161997846),(1704,1121521114201645228),(1705,3689646085306356916250),(1706,810742502202212376),(1707,1053941280395296874),(1708,76473745663672971553325268),(1709,927840490828922958),(1710,1035941176207327271),(1711,119857236664347),(1712,1121528813870252205),(1713,9187564043226314096808),(1714,1139547611231748280),(1715,8486484121854260568154),(1716,128655074705451),(1717,753696),(1718,8043483057952845250653),(1719,481935190055444497),(1720,1117019163639873575),(1721,62871706577750794416890001),(1722,76473708765689469635887285),(1723,50180385245267462592221979176201240582),(1724,911233885738926308899611574316),(1725,14430052505),(1726,1396163716931960851),(1727,1024032),(1728,1360215745762869262),(1729,13577943183103957262397),(1730,1630371792169033826),(1731,819754100241825963),(1732,6125540270296067348021251699720226),(1733,8744693534779314937998),(1734,109412029908191688335450154),(1735,14942425704639981224002),(1737,9298240006267967209515),(1738,11143157534889733341224),(1739,1024031),(1740,6125540270295956658545212006924322),(1741,1139539912234213546),(1742,1040445877024596103),(1743,1914089222441812010),(1744,129207314800787),(1745,1058466322915647623),(1746,15237996952032933019690),(1747,130869909619366164330332174),(1748,117570471175457090184601610),(1749,1121530463808970936),(1750,262471398731836522570574807046),(1752,3689646082556168388622),(1753,8966135553199758000274),(1754,8671005660219421368459),(1755,921139219441970303187357696050),(1756,139104396075125),(1757,8560329705972183736487),(1758,959370085461631116),(1759,139104933011644),(1760,3245579248065938547540564530970642),(1761,3245579248972633123939411334455330),(1762,1121528814205984849),(1763,14351864150563219456006),(1764,199026839224427),(1765,262474119626695491017844785186),(1766,1058466322848145565),(1767,716158662347989131),(1768,27649876000),(1769,819742001720664094),(1770,1117024664621220021),(1771,8707921672962785812686),(1772,4125806661722910743014263376384913609589063714),(1773,33798608172834084806772845579529702251787645681698),(1774,353),(1775,9335174031210683621558),(1776,8892357563211104788625),(1777,111829881506892948152139803),(1778,753744),(1779,1135026962529230864),(1780,139104597409853),(1781,20605488376131206670254114306051637282),(1782,24181431311140196295327758),(1783,7181058074),(1784,1548320),(1786,1085497268072161425),(1787,25233924197),(1788,1139543212648366112),(1789,166030349656078),(1790,139104597016685),(1791,9334831712004035788945),(1792,74962293110617624653537429),(1793,309515236398254127625273671714),(1795,72845418363038630533013646),(1796,1135007167762841632),(1797,7563885732483294199953),(1798,4787188471190629277647046802907276),(1799,5132014178744612506526785484234889),(1800,55617266144289887205113992),(1801,9334867740801054752921),(1802,8080601732130087682126),(1803,136355146301483),(1804,16980541472),(1805,9335174031210683146397),(1806,1582191367446992315706533235212294),(1807,139104396075234),(1808,1932107468168159302),(1809,2312447264809442618846977190068263),(1810,206716307046455),(1811,13208332681419566997542),(1812,8855491110951476633678),(1813,1117005969499996217),(1814,9150404814659709632569),(1815,1121530463137374361),(1816,12765664862997775466522),(1817,75264524660125465249964237),(1818,1080962878159519856),(1819,113260167282721),(1820,13651108582384393183287),(1821,539769061058762446553242501160),(1822,172630640795674),(1823,1135035763588415581),(1824,9297969749054008279188),(1825,50033617788953),(1826,14942272563556993163270),(1827,2028466291749516082574179912728582),(1828,131952066560054),(1829,1058471271456170188),(1830,981897982156300435),(1831,74962256293718160368271494),(1832,73450656238788712510881960),(1833,131957099724843),(1834,86447494243330724112629774),(1836,131951596797985),(1837,10604445729),(1838,66196436612234760943820814),(1839,1288047087694594065),(1840,8855473096552094556231),(1841,31339772796970),(1842,1094503917571096749),(1843,981897978128842767),(1844,1058470171944542346),(1845,7584153680),(1846,1139543212648317100),(1847,8671005666816961405067),(1848,1135043461848514770),(1849,1135026961186545691),(1851,136353200799896),(1852,1022435325195247754),(1853,986403780672331915),(1854,8560329705974331482318),(1855,9150666051479267893455),(1856,138554169589803),(1857,347),(1858,371),(1859,981897979068268571),(1860,63228495937586),(1861,8523422700980582080654),(1862,74961333870937287085711431),(1863,13826056343),(1865,1040455771018895529),(1866,8670987639219748421766),(1867,1090000317138518221),(1868,63225677144086),(1869,1094495120403980427),(1870,1932092074401251350),(1871,1360215740929785870),(1872,481935193209569311),(1873,563013732679901244),(1874,12322934004626561294350),(1875,131953677172766),(1876,343),(1877,138550747037726),(1878,136349106503713),(1879,68916852360328629752225946),(1880,199018785882147),(1881,57496048109911269118111202800784588822),(1882,335),(1883,1085497266461343889),(1884,63172277740117775260721295),(1885,1085494517749383337),(1886,72845344589573134576918664),(1887,29058629664),(1888,23690977312),(1889,5903665253401217884300),(1890,16107610289),(1891,58830449360938),(1892,57181517660198),(1893,9335147007963584700620),(1895,193521630437408),(1896,56630687948822),(1897,1515552),(1898,936862535235395729),(1899,17594266632206),(1900,12765628834200420999199),(1901,8389492828),(1902,108211921663782136048041991),(1903,175925618794525),(1904,8855405529915917942896),(1905,7181451338),(1906,63225609928730),(1907,8121024567),(1908,9150666051479267893383),(1909,8412683688093565460615),(1910,69823878815974173909311670),(1911,139103993348269),(1912,876582),(1914,981871590588432527),(1915,131951999451169),(1916,76473745663674071601545384),(1917,846763601700159521),(1918,1116992773749678110),(1919,1117024661197946937),(1920,1117024662808625184),(1921,62265509529822132948951066),(1922,139104933011629),(1923,1441220608355917856),(1924,1135026966689980494),(1925,1080977170870697999),(1926,139104529850525),(1927,1540287703248683087),(1928,109118173252581696601702472),(1929,56631426072614),(1930,120410416062603),(1932,8486322015906839584791),(1933,103371643899063401735405647),(1934,9187573052624592257192),(1935,8966171580347039801491),(1936,63779392602167),(1937,113260167282749),(1938,7181139994),(1939,56630150881291),(1940,1368106),(1941,1094503917570711699),(1942,8389058602),(1943,10470228001),(1944,166033437286455),(1945,9335169527061703123172),(1946,1094495120403849351),(1947,9187564045975429071030),(1948,5903674260600472608903),(1949,1558295504352788511),(1950,12765664862997775466527),(1951,130869909619354619324129297),(1952,3689646071011162185745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d223ebce7f044d 0x22e445188591056 0x1d2470b818c8e93 0x2d220c6c63f0cae) (w 0x109c55d41a5834a 0x338c68344b98972 0x22761a88e688e93 0x345425883fd0d91)) (q (w 0x23e44ae84e11ad6 0x23161698b48917b 0x50c57380bf0945 0x129a464c8f90df6) (w 0x12ac09d8ded071a 0x209c6848606931f 0x26fe1e38928904f 0x3aca4e5c4951195))) (q (q (w 0x27624eac42f01f2 0x88464c49d986ba 0x276e75a8a6a8443 0x27a619c85951519) (w 0xc620c5c1490315 0xe3456449ed993a 0x4ec2558425095a 0x17b627385ec93ff)) (q (w 0x2842f1844717ad 0x1af46098911156a 0x286181863f0cae 0x1efa500c5e51d45) (w 0x1d746264a358ace 0x2a1e22f859c94d7 0x1c92555c5731b91 0x9c457b8d05092e)))) (q (q (q (w 0x288c0d34ab18bca 0x1f044f385ac9447 0x14ac71287c50a82 0x2b263de89e78a4e) (w 0x23fc76887450ec6 0x232c26d84a095b7 0x12c42598810965b 0x272e4e584dc96ab)) (q (w 0xfa41c98edd071d 0x136c408867f1852 0x1c8c4e583fd07f6 0x23e43bf86fb12ba) (w 0x1b741a68427085a 0x1ee43d887ab11f2 0x1a8c21981a687f7 0x272c27383fd09b6))) (q (q (w 0x11f40fd83470a32 0xc6c0cc87af0276 0x1eac0038123011e 0x109e212819b0f72) (w 0xad434d80c50c81 0x3ac0fd8f270566 0x1eac18d8a7f0f5e 0xf6421287b90f62)) (q (w 0x18fc35286950a12 0xfec3da84271cb6 0x23e44ae86fb0dba 0x4d472d877f0e46) (w 0x314042830a818b 0x373a062c63f0d2a 0x1194151430b8546 0x1e9c151c1511b9e))))) (q (q (q (q (w 0xfee72d819b026a 0xe4c3df84f11479 0x23e436e83e9071a 0xdac6e187ac884f) (w 0x1ebc1fd83d508fa 0x1ee43d887ab0636 0x10940cd8e5b0f4e 0x108a1fdc0c50f7a)) (q (w 0x391c4e541298252 0x1eac213808500fe 0x1c2421681a70f72 0x109e47c86dd11fe) (w 0xacc34d8dc70e65 0xd3c23589e703e2 0x1ec43d58427068e 0x1ef421783d90f72))) (q (q (w 0x18fc3528695018a 0x1ebc47f87630e8a 0x1e9c1fd81290f6a 0x369a062c1351cb6) (w 0xf6c26e434f80fe 0xd243208b55093a 0x1bec237846d003a 0x23e41a787090dea)) (q (w 0x36c21a4c63f11fe 0xd3e3dc87b10f56 0xd3a1fdcdbf034d 0xd24544819900e2) (w 0x1ec43d587ad0172 0xd3e72d819b0f72 0xb40158adb0f69 0x23c0cc80eb07aa)))) (q (q (q (w 0xf6418d87af069e 0x5da016ce5b0336 0xb60cd802d00c2 0x15cc2c48b050f81) (w 0x128c1c987bf0c72 0x23fc47c87450df6 0x3c82016c02d0276 0x1dcc31981a70bc6)) (q (w 0x2c141908573199a 0x23fc3a2863f0d7a 0x109e5d08c78869f 0x15cc2c486910f7d) (w 0x1f0412f89ad084e 0x1cd43d787bb069e 0xc4c6aa82fb0efe 0xb472d831b062a))) (q (q (w 0x396c3d3831b018a 0x8a4796402d826a 0xe343df85730ada 0x12d455e8abb1db6) (w 0x1ebc062802d0f8e 0x2b32016ce5b0636 0x3162098ac100ce 0xd1c1b28a190f79)) (q (w 0x11f415183d4869f 0x10f467584e7069e 0x3b52213c31b0f5e 0x10ce491834506b6) (w 0x1841ea8cb10f59 0x24c76a8d11159a 0x13d42748a3488d7 0xd941a783eb0f7a)))))) (q (q (q (q (q (w 0x24943df434f834e 0x30ec3de8f31124e 0xec41ea86aa924b 0xfdc49284ef09ea) (w 0x16ac2958573069e 0xfe420c87c11cd6 0x1eec219842708d6 0x1d1431f86950f5e)) (q (w 0xc6c3bf872311fe 0x1f1a1a7c093018a 0x10643e08d851d96 0xd143df83b907e6) (w 0x139c3dd833d09e2 0x26541178e1c867b 0x35f428c835304aa 0x69c19e87bd03f6))) (q (q (w 0x1ec43d584e71c72 0x1a543d980930926 0x1cd4391863f0d4a 0xcf63be87550efe) (w 0x1684213c663034d 0x136c3e28d8b0de2 0x15cc2d58ccb07f2 0x3cc411487bf0ad2)) (q (w 0x24c0cd85a304aa 0x11ae3d781fb1cb6 0x1f1c2b984b51db5 0x8dc1dc8a2d0ad2) (w 0x124c20c8e0707e6 0x3ac2384663818a 0xd1c3d6814f0332 0x396c0498ed51b3a)))) (q (q (q (w 0x159c48446f18336 0x14840f883eb04aa 0x16ac29585730a46 0x1ef437883f91cd6) (w 0xcf433187c108d6 0x3141a787b50252 0x24c3d781b90352 0x23fc3a2863f0d2a)) (q (w 0xb43d988f90dea 0x4d472d87a70636 0x2a1c686402d8336 0x3cc43e387bd0956) (w 0x318c3df85a30aea 0x15541a2433d8f76 0x3b5426c837f0f5a 0xcf43e084190b6a))) (q (q (w 0x1a5439a855f0ae6 0x8c41c6863f0efe 0x6643df84ad018a 0x54c3dd809318c6) (w 0x1ebc094802d0f6e 0x4d472d87a70636 0xd3456440c58336 0x10946628473068e)) (q (w 0x1bd425580eb0f66 0x23fc47c87450ec6 0x396c18d87af02a6 0x1eb405c8da6867b) (w 0xcf40cc8071011e 0x1ee43d887ab0c7e 0x396c18d87af02a6 0x4a401687b70336))))) (q (q (q (q (w 0x396c3d3831b0f6a 0x1eb2062c0c5026a 0x12ac0cc8449011e 0x313c185412987aa) (w 0x1edc0a980c50252 0x4d472d87a7005a 0x247c0d340c58336 0xc2e4c581a68253)) (q (w 0xcf63e080f51085 0xd3e6b288d91a65 0x12721f5c5e1034d 0x27bc179446b885a) (w 0x139c2e383ea88e7 0x36ec291449d884a 0x15563aa8dd889b3 0x62a2b3c955034d))) (q (q (w 0x29bc0d3418b810e 0x24d40ce8d1e8b8f 0x2ae43b78b60833b 0x16b22f0c8ff0d52) (w 0x23fc3a2853707fe 0x198e0438ed687ff 0x198c378cd7f10dd 0x1eae0dc80108f4f)) (q (w 0x22d23d6c9451005 0x179460e47b59a6e 0x52457647b9885a 0x51c1ca84a28f77) (w 0x50e0a189d4872b 0x69a46cc3af1cf5 0x13c42b24909933e 0x111e22381a6923f)))) (q (q (q (w 0x69a141c5bf0505 0x9ec0d3427984f2 0x17e62fc81a684f7 0x69a2fec5fd034d) (w 0x17640d345db8bb6 0x17762ee81a68bb3 0x1822278c4f1034d 0x16fc27746098b7e)) (q (w 0x174e2e981a689df 0x69a2ebc5d7034d 0x16fc22945d18ba2 0x17d62fa81a688a7) (w 0x69a2fdc5fb034d 0x11040d3443d887a 0x111622281a68883 0x69a228c5bf08a1))) (q (q (w 0x112c0d3444d889a 0xa162df82848897 0x69a140c5bf0501 0x9f40d345f78bee) (w 0x1f362df87cc84fb 0x13d2492c5bf14b1 0x16fc52144f58b7e 0x262e55481a692ab)) (q (w 0x69a3b9c773034d 0x2e8c0d3499f9642 0x279e2df8b8693ab 0x69a516cba9034d) (w 0x275c0d348ef91de 0x28d65d281a693af 0x69a521c5bf17cd 0x16fc5e94a59985a))))))) (q (q (q (q (q (q (w 0x27164e281a694df 0x328a543c5bf1729 0x330c0d34a898b7e 0x2aee67581a69553) (w 0x69a560cced034d 0x261c0d34ac99926 0x24f649e81a6930f 0x25f2329c653034d)) (q (w 0x2f640d3497d8b7e 0x251e4a381a6959b 0x69a4cec99d034d 0x16fc3034817902e) (w 0x2a7e54f81a68c0f 0x69a56dcd65034d 0x2a0c0d346a38d46 0x11ee23d81a69507))) (q (q (w 0x69a305c5bf0c15 0x2c440d34aed975a 0x2c866d981a69623 0x69a5b0cddf034d) (w 0x39940d34b83999e 0x2b0e56181a6970f 0x69a5cac5bf1ae9 0x16fc74b4b1f963e)) (q (w 0x2e8e74d81a69743 0x69a286c50d034d 0x142c0d34ba5984a 0x6ce2df81b28a17) (w 0x10122bdc5bf0af5 0x16fc1f144058b7e 0x245e2df891687c7 0x69a37bc6f7034d)))) (q (q (q (w 0x243c0d3469f8d3e 0x2ea670d81a6921f 0x69a5aec5bf16b9 0x35640d34bad9ca2) (w 0x2f5e69981a697a7 0x69a06ec0dd034d 0x16fc6204a25944a 0xb6e16d81a697b3)) (q (w 0x325a5f3c5bf1979 0x1a0c0d34bfd8b7e 0x2f265e481a68d07 0x69a612cc6d034d) (w 0x31a40d34c299e0a 0x30c678681a6985b 0x69a2b2c565034d 0x3c7c0d34c419df2))) (q (q (w 0x25fe4bf81a6988f 0x69a55bcab7034d 0xd840d34c4b9e3a 0x20de41b81a686c3) (w 0x69a3ccc799034d 0x3cac0d343a5874a 0x33e06781a6989b 0x209a4cbc997034d)) (q (w 0x16fc43948278b7e 0x318673881a690e7 0x3cca18bc317034d 0x1de40d345bf8b7e) (w 0x31a679a81a68ef3 0x69a2c0c581034d 0x247c0d3434f869e 0x247e17f8324834f))))) (q (q (q (q (w 0x1af416282c30c92 0x31de0e0817298db 0x2d2263cc2c716bd 0x15c5744c7d999a) (w 0x18dc2ca860495d3 0x20d2302c1ed0c72 0x13a46cf4c93952a 0x21944338c978efe)) (q (w 0x2a546b3855c9933 0x18aa651c77f0e6a 0x324c4204cab8606 0xb6c2798b109927) (w 0x330e4cc862e997b 0x1fe43fd89b91a4d 0x30041498724998b 0x333e31f865704da))) (q (q (w 0x337e67e816502ed 0x16a262fc52d18bd 0x316a29ec5ab0a7a 0x6dc0164ce18b36) (w 0x33ae2008ade805b 0x210c676c2c71d31 0x9c46f74cfd8f82 0x348e2f189109a0f)) (q (w 0x333455a4d338bba 0xd9468183f49a6f 0x2fc420688350f1a 0x336c3e74d0387f2) (w 0x356619c8e769aab 0x290a6b2cbf11085 0x18e26b3cac508ba 0x11745374d759be2)))) (q (q (q (w 0x34dc4234d91894e 0x367e0d48d1e9a6f 0x51c0c380431c61 0x35ac1ba8b550c82) (w 0x2c9407c80ff1a2a 0x36be47c86fb0caa 0x1f5a6d8c137015d 0x115c60e8c5309ce)) (q (w 0x19e432786cd0d92 0x20fc41a832505fe 0x20ec42189151d9e 0x1c243598833100a) (w 0xf1447c86f511fe 0xb5416883791ad6 0xc923ebc8470c22 0x36ce20486c90e7e))) (q (q (w 0x5242e189ff1071 0x8b417f8af505e6 0x1aac4f488f08b87 0x21c403880eb044e) (w 0x124c49d88fb106a 0x1b2426183fd06ea 0x170c33e864f0e06 0x36cc4218a371082)) (q (w 0x178c2f385e51092 0x184c66682d105aa 0x20cc402883b0c32 0x211c6aa8167107a) (w 0x1bd432a87630d66 0x195c3be875511f2 0xfe43bf87350c7e 0x1c243b28d6b078a)))))) (q (q (q (q (q (w 0x170e3f581a911fe 0x2d32381c6111691 0x21242848c1d12a2 0x1b241878b9108ae) (w 0x20ec33c864f0e52 0x23fc3b18833100a 0xb543eb891f0b46 0xde4381891105a2)) (q (w 0xfe41e285c30a56 0x1c240d487651ad6 0x1fac42388ff0d66 0x2fc42dc8842861f) (w 0x107a2e1cd1507f2 0x111c1e58ac518f6 0x1eba394c90f0706 0x1844a6491f836e))) (q (q (w 0x201a49dc199015e 0x22c0478cc71d86 0x4bc0cc40a7814e 0x5ac48949ff814e) (w 0x4e24ffc83d13fe 0xc544a68ce5043a 0x27fc0bd8dcf0626 0x244a4ffc0a7015a)) (q (w 0x1844a6819902da 0x29e41e80a713fe 0x4e431b821d0541 0x1840b4816d129a) (w 0x29c05a80af1276 0x20fc20086d882db 0x211c1cf85271086 0x19c4788aa10b76)))) (q (q (q (w 0x87417282170446 0x36c4c08ce502e6 0x331c4038dff1c26 0x22c0478835129a) (w 0x29c0b680710126 0x384c67240a7907a 0xcc01b8cc71bfe 0x66c62e816d814e)) (q (w 0xa860d887ce8447 0x1e32111c91f0446 0x88e11186d98372 0x317249dc93b18b9) (w 0x66c4ffc139129a 0x2a840b4893a9543 0xa840cd80af00c2 0x201c79c8c5c9277))) (q (q (w 0x1840cd816901b6 0x1840cd89ff0542 0x373c4a641698542 0xa840cd813918ba) (w 0x27fe1248318929b 0x2a86150819b02ed 0xd1442083d10431 0x320c25a83830e8e)) (q (w 0x2a840a881531072 0x210c62e89ff0606 0x394071892312be 0xfe40b480ad129a) (w 0x21240cd883d1276 0x201a0b4c2a10446 0x317410cc08b011e 0x5a4150894d01b6))))) (q (q (q (q (w 0x1d1e1818a2e82d3 0x5a416082231092 0x3174761821882d3 0x317210cc2a10336) (w 0xcc1508219198e 0xba2051c1690146 0x4cc0cc4219853a 0xa840cd8c5d198e)) (q (w 0x1b6405181690066 0x5a613485dc8147 0x2b9a051c0a3123d 0xe9c48742238276) (w 0xa8670b82f2853b 0x257c60f87871941 0x275c31c81eb1a12 0xba631f86bd0b2e))) (q (q (w 0x9242db861b1471 0xc822dbc5970c72 0xbcc35e8e170592 0xbec31f82710cae) (w 0x16fc17485b70c0e 0xba60f582e90b6e 0x181a2dbc1b10fc5 0x1c44ca46d9862a)) (q (w 0x24ee0f78ec6923f 0x22c24a6cb9f1731 0x40457349d79e62 0x2a861808d049473) (w 0x1d6c396853f1b6d 0xb0c162867d0c9e 0x2e66243839e8a7f 0x2e7e41c88a10fd5)))) (q (q (q (w 0x317612e8065016d 0x28a52bc37d14ad 0x6dc0624c838636 0x34260d887da9943) (w 0xc9435c89d10b51 0x261c37b847a8d73 0x212466680a0930f 0x211c200884318f6)) (q (w 0xe9c60188f115be 0xd1c1b5883509e6 0x20f4051847d1522 0x243c1c68987088e) (w 0x48c57387ea8143 0x4ec05080eb0146 0x210a050c4470956 0xdbc28d85b519d6))) (q (q (w 0xd1461583a1106a 0xd1c1be846311a6 0x334069847d0bba 0xe3402c80a1100e) (w 0x20f4051890f0956 0x5a2050c987088e 0x16243b941698bc6 0x3c5467a88069523)) (q (w 0x36ee0518d7e99d7 0xe8420886bf19d5 0x23c469b4ceb9aaa 0x19d26dfc83d1806) (w 0x36fc61e838d1ad2 0x33ac7258841107e 0x1cac5c84dbf907a 0x184c1bc86c71b87)))))))) (q (q (q (q (q (q (q (w 0x34541e284bd11d6 0x211c6a48d6b0efa 0x20cc41d85090b3e 0x13bc42186230146) (w 0x371c68b8dbe9b8f 0x28c4218ceb1c96 0x28c68b4ceb907a 0x367460a88069b7f)) (q (w 0x3454206878d1b7e 0x20f41a2845d11b2 0xe6a46cc0a31aaa 0x2d3464b855b0466) (w 0x124c46c8dc9907e 0x20f472588410aea 0x2044368877b14aa 0x35ac1e284bd0812))) (q (q (w 0x20ec1ec80a31a2a 0x372442048d99066 0x204442186d10aea 0xcec1b98c07119e) (w 0x20d431188331076 0x33aa19dc4ef1082 0x20d4725833b11b2 0x295468a83c51b7e)) (q (w 0x35ac25e883d0ef6 0xcee0518ae51072 0x20ec19288c51c05 0x1acc0518833100a) (w 0x35ac19d83fd11fe 0x2fb43d780a31a2a 0x10a4380433b907a 0x20ec41f8f1b16ca)))) (q (q (q (w 0x31ec27788a91066 0xf6420083fd1086 0x2fb41e28d5502ce 0x212441e8c03073e) (w 0x150427784d8919f 0x36fc41e8c7b159e 0x203a46cc33b1092 0xd1c76a480f89de)) (q (w 0x20e472189670fd6 0x1e344078b659c96 0x36fc46c8843081a 0x2fb43d78c03073e) (w 0x233c41a8849107a 0x34543be86f30676 0x2d92407c0a31ad6 0x1ebc601839f1b7e))) (q (q (w 0x233c41a883d17da 0x34543be86f30676 0x21fa46cc0a31ad6 0x30725b2c83d0926) (w 0x29aa675c42908b6 0x33ac38086c7085a 0x10343c688d9169a 0x59c419883b0812)) (q (w 0x34546b583c51aaa 0x183c3be87550146 0xcec41e8c03073e 0xde428948d9901e) (w 0x2d3467587010a27 0x23644218c7b16ca 0x233c41a880f107e 0x300c1cf833b1092))))) (q (q (q (q (w 0x59c41e88331076 0x35ac1e28dbf1aaa 0x1c8437980a31a2a 0xc1c563433b8efa) (w 0x2ad42e586130512 0x33ac28987011a92 0x201441d883f169a 0xf146aa81671066)) (q (w 0x23ac0518d151ad6 0x26643be87550e42 0xc1e42088470ef6 0x1cac5c88e031401) (w 0x184c1bc82130d8e 0x20ec25e8d49156a 0x211c1e28833100a 0x1cae2168c528427))) (q (q (w 0x142441a8b3f073e 0x3bb41cf480f8926 0x142441e88350e56 0x2cd454448cf867e) (w 0x233c20088430b2a 0x12d45aa88490d02 0x1bcc27788331076 0x35ac68a83f90efa)) (q (w 0x32ec54448cf8146 0x23646e3884891b3 0x2fc44218d1507f2 0x35246e14a018146) (w 0x211c419883b1b1e 0x2b1e5cd8d6694d7 0x29ac3808455068a 0x14242778a010676)))) (q (q (q (w 0x20f4419883b07b2 0x23ac6aa81671072 0x210c6b583c50efa 0x2d960518d1517e2) (w 0x30ec580821b0b81 0x115c7888b908437 0x1a044074b9188b6 0xe7c5c887011022)) (q (w 0x23ac37983c50436 0x35ac3be8d151b7e 0x14243118c7b09de 0x20f405188331076) (w 0x168c41a8d5502ce 0x1df44758a6a8437 0x168c10d88491ad6 0x86e42380a30a12))) (q (q (w 0x20e472582131081 0x20d441e850915ca 0x23ac0518d151ad6 0x184a109c33b0efa) (w 0x20ec380845b0fae 0x1df447581671066 0x34545a48409078a 0x210c4238d6b1aaa)) (q (w 0x1a0439547d78146 0xe7c3eb8b55101f 0x1bcc6b588331076 0x28c68a84090efa) (w 0x19045aa47d79086 0x61c41c80ef028e 0x1c43f58e4b11fa 0x3b543d784ef0172)))))) (q (q (q (q (q (w 0x23c473f8d0307ea 0x1e3410987d706ca 0xcec32a840d0812 0x35ac47c8d151b7e) (w 0x20cc402883b0a12 0x210c41a883d0146 0x33941898b9481df 0x102c36c878d1392)) (q (w 0x3bc424821b06e6 0x20d468a833b0426 0x2d92077cd550146 0x84e07780a319de) (w 0xff463d8a6b1091 0x345419d821311d6 0x14242498d6b0efa 0x168c077883d0146))) (q (q (w 0x9cc0a582f88427 0x19940ed8105045a 0xdd44208b550d8e 0x2c944b38c7b003a) (w 0x23c46d9839f1086 0x333416b82d505a2 0x20f441988051076 0x1bcc25984b11a2a)) (q (w 0x1acc3bd896d0efa 0x21240be884711fe 0x28c6b5833b15ca 0x1c0c488421b9072) (w 0xcec423821b1202 0x36bc438421b8146 0xe7c4788bcc8db3 0x1acc10d87eb0db2)))) (q (q (q (w 0x1df447f833b0de6 0x20cc402883b1072 0x1c0210dc83d0146 0x33344f9890106f2) (w 0x59c419883b1a6e 0xf143be88eb1aaa 0x211c0518d6b1a2a 0x1c0e19d830e8db3)) (q (w 0xf640778e4b060d 0xcec10d8493107a 0x20fc65b84aa81df 0x20d45f888430426) (w 0x20f4478839f01de 0x54c3be86f30146 0x1b6410d87031aaa 0x3be10d84930676))) (q (q (w 0x173435482930be5 0x24e2109c2730296 0x84c082864100f6 0x1b1c408875d0cca) (w 0x259c258801d06ea 0x34546b58b25085a 0x19543be87550de6 0x280441f421391f2)) (q (w 0x21046b4838d0cea 0x2f645d08a6f106a 0x183c09582131072 0x20ec1cf8c7f091e) (w 0xce40518833100a 0x84e07783bd067e 0x13a45b287511069 0x3bc19f8841169a))))) (q (q (q (q (w 0x139c57084e70926 0x1c0422d84570b92 0xef40b388331076 0x84c24980ef1aaa) (w 0x1d540518d6b1092 0x236442141678efa 0x34541fc81670812 0x59e07788490146)) (q (w 0x35540e0816d061d 0x210a0b6c0ef1ab2 0x5b43c6840d1512 0x5b607780a31a2a) (w 0x12c43aa84951951 0x35ac3be8ec70816 0x20cc41d8b4d1a2a 0x29b210dc8410146))) (q (q (w 0x100c03c84e31342 0x86c2848751106a 0x86e05184ef1ad2 0x2a941fc8c851085) (w 0xc9435d895d09c6 0x293431c8ce505f6 0x86c051858f1842 0x183c42483bd067e)) (q (w 0x339412f85c28437 0x307c2ca86390626 0x355405184011086 0xc4c672430781de) (w 0x307c2ca863919ce 0x233c5a68ec6861f 0xe341d188411ad2 0x35a464b433b81de)))) (q (q (q (w 0x20fc2b9858f1082 0x102419d897307ae 0xc1c41a830f1086 0x86c3c6806707f2) (w 0x84c0b3883902da 0x345407788491aaa 0x3b92077cdbb0146 0xa5c1404167829a)) (q (w 0x84e6b2883482db 0xbfc6ec421b8146 0xc1e16483228503 0x1c92187ce9d11f1) (w 0x10b46828aa70c4e 0x259453c433b84e2 0x170e18d883c8817 0x27ea2f9c2fb145d))) (q (q (w 0xc6c0c88a0f010e 0x22641188a67107a 0x98420c88631406 0x140c28085b5195e) (w 0x79c41883030a0a 0x642281c1ed03d6 0x281c68f82710b86 0x140473681919132)) (q (w 0x266a282c50303d6 0x1416281850505f6 0xbec7368a071131 0x1414341899b04d2) (w 0x140e28181eb0a02 0x282a1f1c12707c5 0x10fc0c845059b26 0x79c4c688310606))))))) (q (q (q (q (q (q (w 0x281a0c8c1eb03da 0x20c4181868304d2 0x7ac0f681e7131a 0x9a4282443f8322) (w 0x64421f88990d06 0x263441885030a02 0x6460f581ed03ce 0x2e9a0f3c40d0b55)) (q (w 0x11ba0f5c771011a 0x3ac113877d0de6 0x5ca0f6c477084a 0x3492027c04f00b2) (w 0x13c2ea443f8382 0x9c4689404f8336 0x1c5c27485018efa 0x201c2ed89b70eda))) (q (q (w 0x8c44bd450383ae 0x11e4240891c8a0b 0x64460144798322 0x2ffc0c882408b87) (w 0xd160c883448483 0x234a313c1911291 0x64447846658322 0x1b660c88ad48d07)) (q (w 0x2752381c1911235 0x64400747518322 0x360c8800c801f 0x31d2004c1910011) (w 0x6445be47d78322 0x218e0c88c50907b 0x2962438c19118f5 0x6445f648998322)))) (q (q (q (w 0x234e0c88aa8919f 0x1aaa46cc19119b1 0x64441446ab8322 0x23c60c889529053) (w 0x244a48dc1911425 0x64468749138322 0x4c60c88130923b 0x274a49cc1911d15)) (q (w 0x6441a149498322 0x143e0c8850e8687 0x37824a9c1911d5d 0x6444af498d8322) (w 0x1ab60c886ac92bf 0x21fa4cdc1911759 0x644491487f8322 0x26860c88d0c9247))) (q (q (w 0x3baa128c19104a1 0x6446a249d38322 0x2ae0c880aa93ab 0x23524f9c1911dd9) (w 0x64461648d58322 0x28060c88c4093f7 0x38ca509c1911679 0x6444bf4a598322)) (q (w 0x29ae0c88b6c92ff 0x17024cbc191132d 0x6442a845c18322 0x5fe0c8817e8aa3) (w 0x392a264c1910991 0x6442df4a6d8322 0x10ce0c884328b7f 0x383a2c0c1910b01))))) (q (q (q (q (w 0x6443944aa58322 0x11bc21285668323 0x23e449786f504d2 0x40c23840f581ea) (w 0x2ae4250838f07b6 0x1bec37a84db07fa 0xcac771438f91f2 0x31c42e14729865e)) (q (w 0xcb41978a3e9553 0x13c45ff8996947f 0xeb461f834295ab 0x3ad4446434386ca) (w 0xcb41958f3a967b 0x28fe7428a3e96cb 0x212c19583291679 0x213c15b87d0967b))) (q (q (w 0x324069898b02f2 0x205c42d834504fe 0xba412182450482 0x3cdc501822903d2) (w 0xaa41958909129a 0x916394885309e2 0x214c122858b132d 0x31c454342458e52)) (q (w 0x91215bc58910e2 0x2af44274245947e 0x242675a83e88fa3 0x25363f68e8316c9) (w 0xcbc19481fb1e25 0x9161228b6d90a2 0x2862173c8cf05cd 0x23325bec32f0652)))) (q (q (q (w 0xcac194877f0db6 0x2e461228855119b 0x213419683291a5d 0x2eb6278889c972b) (w 0x2d8444e87d110b5 0x1c845be885109e2 0xaa4196832b0efa 0x214c51f8b911096)) (q (w 0xca423647d18e52 0x3ba40904b7d865a 0x2df44268b6d09e2 0x28fc75488530fa2) (w 0x212c12282a90e52 0x2aec4f941219722 0x1ca4429424589e2 0x2c341fd88588fa3))) (q (q (w 0x1dfc68f872305f6 0x35fc42d832f0652 0x20cc18d87ed0352 0x2eb4429484d8242) (w 0x233442547298e52 0x215442688510e52 0x213622389ae8e53 0xca409d80871355)) (q (w 0x11ec3f681a90656 0x21365d1884d1096 0xfe416b8563169d 0x2b7c42c8c610f62) (w 0x212c2e188710d06 0xcac19483ad074e 0x1fb40d48729088e 0x26340584329921e)))))) (q (q (q (q (q (w 0x8c1e583cf0f1e 0xedc094893d00ee 0xe2c279847d1096 0x20cc6348b5b024e) (w 0x1ca43f6884d0242 0x111c255813b121e 0xf2c678432b8652 0x17ac1db847d1856)) (q (w 0x1ac4623811f174a 0x20cc48783290656 0x213422387290242 0xca609088330636) (w 0xcae090831b1065 0x1602194c3291729 0xc6c3f6458195aa 0x20cc194884f16ca))) (q (q (w 0xca647c86fb0242 0x17ae2fa8bf90b85 0x484419831b1299 0xcb41978e888d63) (w 0x3b4c15f432d8652 0x1c450f851f065f 0xcac3f681a90652 0xc92090c1211066)) (q (w 0x1af4090818705da 0xcb431f865504d2 0xcac3f681a90996 0x29ca090c6b1109e) (w 0x48407581ed0446 0x213c19587ed0352 0x1ac4427889d0d62 0xe9c36c84aa8243)))) (q (q (q (w 0x1fb40908b3c83db 0x194a090c7d10656 0x111461242238c36 0xcae23a8b3a8653) (w 0xcb61ae83a30689 0x13c40f2827917ed 0x91c101827e888b 0x11162788a25088a)) (q (w 0x51e03e8147030d 0x2a5228fc95f0b71 0x92413146538ae6 0x118c31d401f803e) (w 0x1ac647481868c77 0x2d9c1d689071b45 0x1ca621d83448db3 0x5762568cf502b9))) (q (q (w 0xd123c7ca690689 0x106468847b1945a 0x1fb6360846e8fa3 0x18a2419cabb17a5) (w 0x18a625a895b12ae 0x210c3cf81b91821 0x12c4585484b917e 0x253a426c1210966)) (q (w 0x13c440b484f823e 0x214e570899690a3 0x12d44408ee71091 0x3b9c41c485599ee) (w 0x16e242ac855111e 0x21540cd861d1846 0x162c51a8dd7071a 0x14ac278868d11a6))))) (q (q (q (q (w 0x88c4698e1f11de 0x841028425088e 0x23bc511847d040e 0x2b3456089971272) (w 0x88e278836b035a 0x280c19c8bef1a55 0xeac3b981d30a1a 0x265c346858f146a)) (q (w 0x1d4242ac22309e2 0x2166278844b1576 0x216e13f8dd50889 0x216c40b81e51c9d) (w 0x13c44cb8339079a 0x265c2c5822310b2 0x24dc4958a7a90b7 0x3bec0588a4b1e06))) (q (q (w 0xc642228e93044a 0x13c45108817001a 0x24c465940b18bfe 0x26c4506808704b6) (w 0x2f2c1538efb15d2 0x32d42ed81f10bc6 0x17fc05881e504f2 0x1342c5885b0636)) (q (w 0x8d451a83d118aa 0x21640e9805700b6 0x1a34114833f0446 0x32026c4f1132e) (w 0x16e2788b0f1622 0x16c4db84750d45 0x1a34111800b046a 0x215402684f1132e)))) (q (q (q (w 0x8240f18d8680b7 0x1de41f58a2504f6 0x16c0e9844b0a1a 0x265c3468223009a) (w 0x4a2026c85509e2 0x134541847b157e 0x13c411189970d1a 0x16e7158b48809b)) (q (w 0x211c41f84011241 0x2c46088f008163 0x1fc32040b180b6 0x22fa104c121010a) (w 0x9ee42182259822 0x3ac35540b18162 0x14360de8cb0888b 0x48445e88c50c9d))) (q (q (w 0x18c454c8aea8ef3 0x389c40d46318ae6 0x1e7a40bc1c9039e 0x2d5242ac98500ee) (w 0x19541fe81471b52 0x48447c8d151ad6 0x216e5c28a6a90b3 0x22f615889930309)) (q (w 0x88c015836b1445 0x88e2438e7e8057 0x61c33686b30621 0x672466c7fd0623) (w 0x13ca0acc15502b2 0x33409485c71232 0x21ea066c0d501a6 0x564255419d9472))))))))) (q (q (q (q (q (q (q (q (w 0x3452474c44d11a7 0xf7e47e8c3507be 0x6a443d87c101e6 0x241e3a188b491df) (w 0x15cc312863d1181 0x12b42f1838d0abe 0x1cd446984250e4a 0x394c503877f05f6)) (q (w 0x23a41388159116a 0xcba312c8431b42 0x1ff40d4873303e2 0x394c06b80d10636) (w 0x261446640d78c4a 0x56463180d6865f 0x13a445a40d791a6 0x1ff447788688c4b))) (q (q (w 0x2e842218344919b 0x3c2c00d48d38956 0x4843fe889b1046 0x1ff406b81a90c7e) (w 0x6640388da691df 0x370248cc1210336 0x292c68a492b8242 0x226c411892b037e)) (q (w 0x226c41180b91232 0x23bc085863f01ae 0x35e4778e4902b2 0x21ea477c31b11dd) (w 0x23bc67e833d1456 0x35e474815901ae 0x5660df80930331 0x66c0dd89350649)))) (q (q (q (w 0x2e447f86b31256 0x210c085889b1046 0x35ac56c81bf8636 0x6fe0df814f1766) (w 0x1f0418d8c8b1085 0x338c3bc41bf837e 0x23a617d88da8ef3 0x22f2477c1211e81)) (q (w 0x34fa495ca7b04e2 0x1ff2498c393171a 0x22d249ac1bf1b3e 0x2f2402688691d42) (w 0x1ff40d480d71116 0x147456d4939837e 0x253658f893d933a 0xafc4a68d971181))) (q (q (w 0x9f40df87fd05c2 0xc0c460494f821a 0xdf45668b4092af 0x21a42468c7f1226) (w 0x20dc08489390cc6 0x4340df87fd0352 0x24d417d800712ae 0xbd21bec0d7129e)) (q (w 0x1c5422c86570bde 0x12d44ad8bc115ba 0x183c2b388c112ae 0xaa406b888b0172) (w 0x6fc3fe81a904fa 0x2b94460448d8896 0x47c24684910a16 0x9f406b888b0896))))) (q (q (q (q (w 0xdf40df87fd0352 0x18641bb884c823f 0x22fc16b86170fd2 0x137c33888eb1136) (w 0x684336870912b6 0xafa246c1a910f6 0x26740688d51129a 0x338c24685671852)) (q (w 0x1acc384895b1182 0x47c43d81a10cda 0x9f40d4837d0f82 0x6fc3fe80d71116) (w 0x210c0d4819c81a3 0x47e0df87fd01a2 0x256c14683791099 0x1c2430b861909be))) (q (q (w 0x22f4338866d11d6 0xbd20d0c18511ee 0x177442682690526 0x186427185e306f2) (w 0x25b447587090c2e 0x226c33786710cda 0x12d445f811f0896 0x103a1bec0d71116)) (q (w 0x36a4372814700e6 0x4842588b550d8a 0x112c1bc89008897 0x222c44d882309c6) (w 0xdf40c38ddd077a 0x68407887c10d06 0x226c06b888b117e 0x34442181bf0ffa)))) (q (q (q (w 0x3446b58eff023e 0xdf60df87fd0352 0x256c46088e907f5 0x3c40c2866d0e12) (w 0x121c3e041858346 0x47c1be8185830a 0x35c44580d11086 0x191a068c1bf0ffa)) (q (w 0x484001411f8242 0x68e090864a8007 0x13521bec1210c99 0x484380444b8242) (w 0x135609086c6891b 0x1b22285c1211021 0x48419b46478242 0x19060908640866f))) (q (q (w 0x1bba322c1210c89 0x48466e464b8242 0x65e09081968c9b 0x2b2a0ecc12103b1) (w 0x4846c746c58242 0x1b260908d768d8f 0x36a2335c1210cd5 0x4844f746e58242)) (q (w 0x1c060908cd08ddf 0x18b22c2c1210b09 0x484722462d8242 0x20460908c448fd3) (w 0x161a00dc1210035 0x4846d345878242 0x21ee09089f0909b 0x3f21f7c12107dd)))))) (q (q (q (q (q (w 0x48454040fd8242 0x23a60908d52917b 0x1d2247bc1211e7d 0x4841a447498242) (w 0x11ce09084728693 0x36ba49ac12116a9 0x32e431f41218242 0x24ba49cc84317d2)) (q (w 0x3c0a0b4c91102d2 0x9cc6f7494d82fa 0xfdc1a3846c929f 0x1441138425075e) (w 0x255e223877d0de6 0xc924c9cc8d0f91 0x27be0c389af9bf6 0x18fc32a86bd0d2a))) (q (q (w 0x21ac3ce49f191f2 0x255c68d486b8ff6 0x2c18d871d02ae 0x27ce4d88d1e92af) (w 0x3c544f9831b0ba9 0x175446a8d74941b 0xc6c1d784a70876 0x1c740288157141a)) (q (w 0x255e1d789571b22 0x1e2a506c4410a65 0x22e22c6c1010b1a 0x288e45d88411e0e) (w 0xebc2b68c3f11a9 0x289638e805100ae 0x19540808aaf030d 0x13cc4c385109457)))) (q (q (q (w 0x14464ab871d144a 0x4ec6b48ca50f9d 0x1c7431f865702ae 0x1f7251fca2512ae) (w 0x144451f8d071542 0x1c7451281570276 0x56c0ab85d48a23 0x10942534a258e3a)) (q (w 0xd442738e850b9e 0x4ec68382710ff6 0x56c1d789570fd6 0xc0479243518e3a) (w 0x4ec3e4835102c2 0x1c74288815b02ae 0x23e45158ae686a3 0x277c1cf813b1342))) (q (q (w 0x1c7402883af0a22 0x28341a88a2512ae 0x1c7402b83af1706 0x28cc57a47c98a22) (w 0x1094492858d1ad2 0xd1c09d800b094e 0xe7c1a88a2507ee 0x1441d7851113be)) (q (w 0x163638e87c912ae 0x1f3c424830915e9 0x4ec2c68a391ad2 0xe7c1a88a2502ae) (w 0x1441d7851113be 0x29b2184c9570e3a 0x1441f983091042 0xc261d7871d00ae))))) (q (q (q (q (w 0x75c1848da11d29 0x200a1a8ccf50612 0x190428543af8352 0x1636019861c8a23) (w 0x1d9238ec26901b1 0x319c47b87c98e2a 0x249641788a70f4a 0x1be621284470df1)) (q (w 0x119e2338e731355 0x269c4abc36b1921 0x30bc25349ab9166 0x21c37c84671856) (w 0x21bc18d8803075e 0x277e1a380e70b86 0x21c37c861b0bb1 0x21bc18d8803075e))) (q (q (w 0x142427989df01ce 0x3aaa37cc5a31356 0x111c37d88911db2 0x1be423e88f9084a) (w 0x39c43781271176 0x198c2238e728df3 0x200c073886f08fa 0x26ae093831b075e)) (q (w 0x106c2cc8c851061 0x26ac23a899f124a 0x170c18d8803075e 0x11d637c80e708fe) (w 0x10442c583f10975 0x12ee00d863e87e3 0x1b061ba83c50d81 0xb2430b85c50561)))) (q (q (q (w 0x49e09388d88b8b 0xbd21cbc397191d 0x2b9a37cc2f3008a 0x14fa492c6a9055a) (w 0x13a417f87230eaa 0x347c3bf877d1692 0x226c45a8c111afe 0x3c4495453f9046)) (q (w 0x1aac113492b858e 0x14fe29f88ac9357 0x14fc11180fd10d1 0x1f0427788231136) (w 0x29ec53a82271256 0x1f4207453f84e2 0xcdc32086e300e6 0x12ce25884b3126a))) (q (q (w 0xd42371c6410c91 0x277e6d1892b875a 0x1432351c4f10d45 0xc540bd4a0d8216) (w 0x30cc1234a2580ca 0x353c18f82f29457 0x1df431f86510cae 0x10044c74a3384e2)) (q (w 0x24261a68908947f 0x34a2534c2711085 0x1c247674a6b8c72 0x1816189860494e7) (w 0x68a53ac25f1d75 0x190449a4a8181da 0x199e32286669507 0x192251dc2071475))))))) (q (q (q (q (q (q (w 0x8bc2e5864109fe 0x2a660e582710456 0x2bd4115822f0ddd 0x2a8631f865705ea) (w 0x2fda557c66b03b5 0x28940074abf89e2 0x46457d4a2581b6 0xb2c6e585ca9597)) (q (w 0x11e623c86aa959b 0xd6256cc1b90f49 0xddc149823b19d2 0x7cc4808911145e) (w 0x96412b82c90392 0x1d8c34a83e71bee 0x23e447f863f0dba 0x8ee0388013132a))) (q (q (w 0x16d4149c58b1b01 0x14ac1fc8a4b0a4e 0x1c416489010476 0x18fc34a8029004e) (w 0x11a475680a31376 0x25c243831b0d06 0x2ff423e4097811e 0x2b642f986368477)) (q (w 0xb244888ab50bc6 0xc6c05184871d5a 0xa54708827e86b3 0x3ab41648910852b) (w 0x28c2ee84870bc6 0x1e46f38ab886ef 0xcac1bb45b59cce 0x1c0cd8023052a)))) (q (q (q (w 0x8e6bd84810f0e 0x252454685b50525 0x1a541a283f91496 0x27ac42542938c7e) (w 0x1e42da879b17f2 0x178c1a2829307ce 0x23e436e82c91222 0xa4e75689bb0146)) (q (w 0x270c195c1f11de1 0x14ac149804d0a4e 0x109405182c91202 0x962149cead08fa) (w 0x149c31b81f10b6a 0x28bc29585e305f6 0x109416489011222 0x26ec31f869508fa))) (q (q (w 0x16d60dc879a86ef 0x265473383e10945 0x1bec14983770b6a 0x121c2128ead11f2) (w 0xd64240802308fa 0x28c4dd878702a6 0x35ec0cc813b0636 0x66c091809711b2)) (q (w 0x18cc4a28cd68047 0x257c1e885e3115a 0xb2405786171202 0x66c4588d0900ce) (w 0xa4e47f87630d66 0x2f40018669020d 0x7ec2348a050566 0xb144518aa086b3))))) (q (q (q (q (w 0xd641bbc2c9063e 0x265449381cb0082 0x28c31f86a50d2a 0x2d41e980ac86b3) (w 0x4c1ac8292815b 0x121c24086830146 0x4ec18d812b02fa 0x25c01180330332)) (q (w 0x1b22149c19b0246 0x28bc14580bd0a72 0x250c4808e530566 0x385c4af8df70592) (w 0x1d8c34a86a50396 0x23fc31f8733015e 0xe94026816300ce 0x6640098007000a))) (q (q (w 0xc6c05184870902 0xcc1b5803103e2 0x25c14986830046 0x26c2011c1230336) (w 0x341439282fb1492 0x8c11d815304e2 0xa4c1b5847d084a 0xc6c0cc80a30276)) (q (w 0x48c003819b012e 0x163434140239942 0x66c4878e5b0ee2 0xf5a04bcc690046) (w 0xa4e5c584a5108a 0x97c6c082650011 0xa4c27a8ef7147a 0x9c08c80050a4e)))) (q (q (q (w 0x92c47f87450052 0x1a545c584a507ae 0x25c04886e10c7e 0x19c05b80af00e2) (w 0xcc0cd85d50d06 0xa601187711cb6 0xf5c01485b1197d 0x2dc2438b8b094a)) (q (w 0x17543418067015e 0x1dc472d80330336 0x270477b40298046 0x23e436e84ad071a) (w 0x38c124800904be 0x1b840148c7702ee 0x2bc05b80710122 0x17540cd868300ce))) (q (q (w 0x8c72d87710066 0x87412480088053 0x5ea04bc0b702ee 0x38c1328acb0432) (w 0x46462e825f0012 0x66c01980b7090e 0x1dc42ea868300ce 0x281c51442198046)) (q (w 0x8dc13485d70d1a 0x25c17d8249057e 0x1c002816519be 0x2bc05b8ec5004e) (w 0x1dc42ea80670336 0x1343a18a28812f 0x25c051891f1216 0xa45c584050432)))))) (q (q (q (q (q (w 0xcc05780710232 0x175434180670336 0x8c72d80230ee2 0x25e01187708053) (w 0x8c04b80331cb5 0xfe41b5887c812f 0x257c77b84871892 0xa43b88e5b0902)) (q (w 0x2eec72d40b78046 0xfe449042198046 0x257c77b84871892 0xa43b88e5b0902) (w 0xe4c50b424b8046 0x155c29284e70e6e 0x2b40f18071004e 0x38c2ba89ff0632))) (q (q (w 0x59402681731452 0x25c1fc819b08a6 0xf4c24383830baa 0x257c77b89230dc2) (w 0x141d787710902 0xf44319824b1216 0x2dc10c80070052 0x8c72d81190d06)) (q (w 0x17942f68c1c812f 0x92c4858097121e 0x8642128633075e 0x19942438c49016e) (w 0x12044af868307a2 0x8c01487711cb6 0x14ac47f8c9e812f 0x121c62482050a4a)))) (q (q (q (w 0x11f42e880231cb6 0x2448a890b06d6 0xa945e58609062a 0x4642ea80970bc6) (w 0x257c77b84871892 0xa43b88e5b0902 0x3c8405140978046 0x149c10c8207084a)) (q (w 0x184c485852b06d6 0xebc3b185e51242 0x243c4aa863d11fe 0x25c0bd80e319be) (w 0x19941e983d11dee 0x12043418c4912be 0x396c2ea8771090e 0x14011802907f2))) (q (q (w 0x55425440238336 0x30e45d340298892 0xa62ea80230052 0x25e2ea84491829) (w 0x25c5d383a90d05 0xa60148e5b0046 0x10fc0bb80e313fd 0x2ee4281409780c2)) (q (w 0x27041a387590d06 0x2f8c18d81d707d2 0x23e439286dd0bc6 0x12ac4068071084a) (w 0xf5413881590332 0x28c1428011018a 0xc6c0dc81b7130e 0x66c2ef802303ae))))) (q (q (q (q (w 0x2a5c0cc40ad8052 0x33b205bc19b022a 0x31409a842301d6 0x2dc18d80a308f6) (w 0x63a056c029015a 0x1e1c08a81990116 0x177c01180ad1e5e 0x63a056c0290336)) (q (w 0x177c056815b02a6 0x1f72014c0230052 0xf9c1c984db17d6 0x1f8a056cb7307d2) (w 0x28c0d8887902d2 0x1fc0018669020e 0x31343e180ad010a 0xd1c5b980d50172))) (q (q (w 0x1dfc39a88f90dba 0x18241438acc815b 0x16dc31b8df70bc6 0x72c11582fb1362) (w 0x3b941388d071a0a 0x1d8c3528755015a 0x142447f863f0efa 0x8c2348e3714fe)) (q (w 0x28c09d812b0052 0x35423e8f2f0902 0x2a1c4d88d04815b 0x239427983cd0dee) (w 0x2b4264892307e6 0x2ab42408345090e 0x5f40ca831b0146 0x4ec79781150f0e)))) (q (q (q (w 0x2b6014816301aa 0x6c43e587d91231 0x28c0c780b90c7e 0x45401180ad0636) (w 0x248c1f940ad9e5e 0x1bec31785b2816f 0x23e44d88a5b0ede 0x87c2c5859511fe)) (q (w 0xd141eb85731b16 0x2f12083c0af0072 0x18e417d81199e4a 0x5644d8811882b3) (w 0xe0c1a283d10ada 0x2dcc24080b7020e 0x12c02c813b0052 0x2b4045819900ae))) (q (q (w 0x66c79781150f0e 0x2b601688e680af 0x26d2083c0290902 0x1db208cc115005a) (w 0x1ccc219823111ca 0x1324286871703f6 0xc6c05180230846 0x14c21941598126)) (q (w 0xa40ac81191246 0x56608a8ca08233 0x3b0a0adc0290159 0x38b46914163829e) (w 0x34144fd85db0ed6 0x5ec09d82fb0632 0xc6c051819b02e6 0x194a0b2c02303ae)))))))) (q (q (q (q (q (q (w 0xeec3b683d70462 0x75c0e9880d0d1a 0x8c0cd8163102a 0x19c21181190052) (w 0x63e48c863e82d3 0x41c0ac816902b5 0x5ac31c416980ae 0x299c03889710332)) (q (w 0x15ac0b28d5712c6 0x7840ea81df03ba 0x20540eb81d3101a 0x28c01480230336) (w 0x2b20b2c4230636 0xf2c1e8816502c6 0x66c033816907f2 0xa4083811902b2))) (q (q (w 0x2ab41a240ad80ae 0x2b43418ca0820f 0x4660a88776815b 0x8c0cd814f0135) (w 0x4d408a80230f56 0x5661648a2e8137 0xc6c05184871d5a 0x664024817705f6)) (q (w 0x26c0a88135022a 0x12602b819b015a 0x25cc2da891f07e5 0x1eac0b183cf07a6) (w 0x46418d80a30d06 0x2b409a81150092 0x126011819b00ae 0x3a6202bc18d118d)))) (q (q (q (w 0x114a04dcd05063e 0x2b619f83d31d86 0x3618a83130019 0xa450b83f913b5) (w 0x46602483470dc2 0xebc18185e50989 0x464514804d150e 0x1a0c24383d11892)) (q (w 0xa450b8e5b0236 0xdec011836f0092 0x28a4558804c8233 0x121c7478c4913b6) (w 0xd1c3708e5b07f2 0xebc1bd802306de 0x2b406a8452826b 0xebc1818134815b))) (q (q (w 0xa450b81190146 0x162420f41358092 0x378c465416387a2 0x1df477286dd0eaa) (w 0x1a0c410822911f2 0x375c27384f104e2 0x4d44ed8a2902c6 0xdec1b781190146)) (q (w 0x396c1fc8023068e 0x1243708029142e 0x34a40a48a528233 0x28a41c985750cb2) (w 0xebc2128a17009a 0xc0c77b89211216 0x396c2438c49075e 0xb245188910826b))))) (q (q (q (q (w 0x121c011810882c7 0x174438141659cb6 0x58c05181650c66 0x66c23e80ad026a) (w 0x312424285d507f2 0x12043b8895f090e 0x2b672d868307a2 0x28c0af82c90be5)) (q (w 0x2b408d810f025e 0x1b842ea80290336 0x396c2438c490232 0x104c34140ad8092) (w 0x2b40248e5b0ee2 0x312401180c6815b 0x139c34641198092 0xd1c4bd85190452))) (q (q (w 0x1c844728c7300e2 0x28a2097c1fb0efa 0x464051812f1e62 0xd14485863f0d2a) (w 0x2b43b884850902 0x4660248e5b0092 0x492097c5e51955 0x295409aca290462)) (q (w 0x974501415f8ef6 0x24542958ef70b7a 0x1dc427a80ad0c26 0x4bc0af85730bca) (w 0x1d8c1d78c490ede 0x464370890b11fe 0x57e0248029142e 0x4d63708135142d)))) (q (q (q (w 0x1a0c09a858f13cd 0x1dec52a815f0902 0x46402480291216 0x43c2e3413582b6) (w 0x162c6658ef682bf 0x1d141d583d70ae6 0x28ba0b1cc4911fe 0x1c7c17d80c71dfa)) (q (w 0x58c51483931db2 0x1bec011819b0d06 0x184624890b11f2 0x2b453f84250ee2) (w 0x2e9c3708029142e 0x8c08c815b02be 0x58e02481350baa 0x184096891f015d))) (q (q (w 0x5cc77a878282cb 0x58c08d80a302ca 0x1dc44858ba700c2 0x175405680230336) (w 0x4d40af80290092 0x2f9208cc11902b6 0x10da08cc1190092 0x1284251855b08ae)) (q (w 0x23e43bd86fb14aa 0xeec1c983d70ae6 0x2c2848c4d1452 0x1b8450b813b0172) (w 0xebc2ca821e8237 0x1dec4cc812f013a 0x8c0cd8573049e 0x1b7437d8b2c826b)))))) (q (q (q (q (q (w 0x4d41eb838d11f2 0x11f437083470236 0x35464d8a171892 0x5cc0bd84870276) (w 0x11a4242834500ce 0x2b402480290336 0x464240810f0016 0x1754024877101b6)) (q (w 0x3bd46d8410f8092 0x17540cd8efb02f6 0x18401480ad0ee2 0x1754011810f174e) (w 0x28a208dc0490ee2 0x25c2b9858f0d22 0x1dec52a83d71ae6 0x1dc42ea80610336))) (q (q (w 0x7ac02a8ef50dc2 0xd140148a17015a 0x43c5d38481090a 0x294a02ac0490046) (w 0x4ec1eb83930ae6 0x13421f804f1452 0x1dc42ea8061142e 0x259409740978dc2)) (q (w 0x13c1eb412f8ae6 0x4bc3b885d500c2 0x4dc00683af012e 0x1b2c05780370266) (w 0x18408d82fb00aa 0x1dc45d383451892 0x120424284870baa 0xa4011819b021e)))) (q (q (q (w 0x46428480ad0092 0x1de2006c0491cb6 0x6d2011c8ff0d66 0x201c0068c111916) (w 0x3419340298636 0x14ac5fd404995a6 0x139c2b68515076a 0xba47368589046e)) (q (w 0x2fc43e0404f83f6 0x15600684870f66 0x1efa04bc00d0162 0x3cc44ac80ad890e) (w 0x14240068097009e 0x1a5447f86b3058e 0x1243be87210c7e 0x6640a9831b11b2))) (q (q (w 0xa404781bd0246 0x1f1c24388c6809f 0x25e27d8aa10606 0x8ec33f8f3109d9) (w 0x234427c83470d36 0x13c04b85150a2e 0x18fc3be86950e42 0x12416382c9058a)) (q (w 0x54c09d801303f6 0x23c0de81230332 0x3468f40498052 0x1ebc01980a6809f) (w 0x212402782ff0046 0x20d4402883b15ca 0xc6c00680491072 0x48c0cc815311b2))))) (q (q (w 0x8e014808f037a 0x3c2417d83fb00b5 0x12600683931e4a 0x22d45b88a750011) (w 0x34545f88c3107f2 0x128c02488671c7e 0x4ec18d800d093e 0x54c46c88f90df6)) (w 0x109404781bd0332 0x126091836b08fa 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(4,98967590600839),(6,1761313),(7,98967590600851),(8,657604719695413264),(13,15975330746489054158862),(15,4868293348386008226625727820341388),(17,64985629576047173355782247),(20,968361340858089606),(21,1058472920454586482),(22,10201292833),(26,6752269527285920596103),(29,435805674616520401644369838214),(36,4746655840538270300937283125002331),(38,1058472920454709362),(41,936862535705043083),(42,1121528263040679960),(43,9298276034508116336695),(45,1117005969499996192),(46,9298240006267967348906),(47,1117019163707261062),(52,1139523417747366029),(53,9334975834338937225364),(54,505136361888348656149128708240),(55,1121528813870399654),(59,43432789884945),(77,517944195932176406),(80,986406528108871734),(81,12214255649),(84,7711585796857854591121),(85,9335174025161289031864),(86,1121524964504977432),(88,9150666050928169631776),(91,954876934013198478),(98,10200817688),(99,126456119214201),(102,8486488680432690946162),(103,73753072219680453824766066),(104,1080944732324888602),(107,131956093378672),(110,9335174030109628235890),(115,136903090692231),(116,20268245034),(119,12214755382),(122,76473745082632192691462169),(126,3689704629351324319775),(131,968390482211733654),(132,1117024664419754118),(137,824242854582894622),(143,1787947744971800582),(144,284756435538827102573830602783),(146,109412029908202684592807978),(147,968387731620216967),(148,1017933926738837618),(152,75262126214058377735159947),(159,190221619118109),(161,856757880895007686586643243027),(163,10551947481160811274251),(172,8120664119),(174,986399379673022602),(176,1040418382992457758),(179,517963988618002443),(182,103916064104563),(183,62871116281940435107168392),(191,614091105900292572029103235270),(192,1414189112973738015),(194,5050914267512092084483130803871770),(195,1288047087694594062),(196,1288047087694561294),(197,1288079526508879894),(199,393711481671279702955601960978),(200,9335038907826954682482),(201,120410617405591),(203,31133529438102815655477258),(206,72543444887774695153459226),(207,6107160605),(208,20106885878557181853853751396178018326),(209,1823976541990764550),(210,3758350353),(211,1121525515335147634),(213,9335174030106943537182),(214,127008760782983),(215,9335137983717805637662),(217,9335169526511544582259),(223,131952066846832),(227,80273610948643),(232,91819019944070),(234,98416089710726),(235,124804368777350),(236,34458333921648856422334498),(237,14905419600110310195234),(243,202317723697169),(246,581898015085780434982102319242),(247,194621209362531),(251,13208413748962376736809),(255,10847144912192706764806),(260,1751943688038268943),(261,1085493967993495686),(263,1612345298024603689),(265,1080977172480835616),(269,131955221250102),(271,72543223797119520225738892),(272,127006882013353),(273,8855477611153751400601),(274,1117024656499859488),(275,1753174),(283,11544125578),(285,8043748798918967836787),(286,13430670897469796474912),(288,1085496717980836020),(290,8671010164368804855922),(291,1058470170803470504),(294,113811735502881),(296,9335137998014544224463),(306,55315034689386229911437448),(307,2332724718724998253256490438705158),(309,126458200121478),(314,11289920813158069854226),(316,100617462112370),(317,1117024661197946912),(318,100617327632498),(319,100067639189650),(320,4125806661722910743014263376425447106149679138),(321,98968060182643),(328,1819518574713471015),(330,450664279633971427570110054536),(333,1062978718233239690),(334,1058466323385393266),(336,11585672299648100302898),(337,5903674262249672941707),(347,76473450479741743759220851),(349,708177872841365307330000511008),(357,1396182408629731369),(358,9150512868059980759071),(364,9150548947442320597127),(365,9187564043223428407410),(371,9187397384748381143208),(372,139104395567159),(387,1441218405239021600),(388,14698537099),(389,15385147570105457541151),(391,47834259308566),(392,623994321104897108049553211406),(395,9335174021861344510066),(404,1121520566324584562),(405,1368171),(406,8671010162719537586375),(407,76171181784531529139224590),(411,1769969634775760968),(413,4612203982418153496602),(414,8855256894083166822423),(416,8892393622246639878282),(417,8892389116448727556303),(418,14228750536),(420,247615514129575095222856335378),(421,12618090917005437362249),(423,76473745623131776531898482),(424,1058466322848497798),(426,12027664488512367419398),(427,12027736546106405347334),(432,76473450461718548955234418),(433,1058466322915647630),(443,9149841795977482289158),(446,1841990940500246534),(450,517972787932479526),(451,138554573168781),(453,968389382498607239),(455,2028466291749442286577491680436250),(458,12765556771658379026443),(459,1630361895557521419),(461,12175256455500821782538),(462,12175328513094859710474),(463,14362787926),(471,138549069316129),(479,12175256457150223441930),(495,391856600438267926),(497,8043748803868984664179),(498,1504246261309063182),(499,1504246261309030414),(500,1504245711217672206),(501,124258908258418),(502,32988167667738),(503,16616465588790463223003245078957342726),(504,132506923425997),(509,139104932561010),(511,66528037429321),(517,563012083009683516),(523,203417369329699),(526,1085494517279621265),(529,716158662482206859),(531,9335174026812032729202),(538,12470404365078758055954),(540,103375628089504463476916294),(542,118211795902578),(543,5792971277609987088523),(544,120410819158130),(546,1040449725315268631),(547,120410953375858),(549,1012721393541430119660534218762),(550,120410684416114),(552,963886882650996851),(563,5111746641949638822153785721479182),(565,12765664863547799822410),(566,188022327492678),(567,188022327492630),(568,188022327394326),(569,6368924221690398223423438432845830),(570,623997044324401687277547257970),(572,1040449725315358862),(573,120410952908914),(582,307039356319764441765379637276),(584,9150553451042148909206),(590,97863179329587),(592,1558296054712582170),(601,152463117617017165790162741837097605390342),(604,4612167953621134778447),(605,450378656582459406),(608,1135020366264770638),(610,68727262109756),(611,1585335794150318160),(613,3506207),(614,124829265653053476420935767),(615,117112015798416),(616,1288079523354763281),(617,12322888959833657655327),(618,1824012830304206920),(619,43432857034774),(620,1044962122311057585),(622,23623073872),(623,23623073824),(624,1585317101915709472),(625,23622975520),(626,126039851265290379261829146),(629,194620672491619),(630,194621209395299),(631,15705333875),(632,129208120270962),(633,15705358563),(634,15436898419),(635,1414268831929294898),(640,63228495937591),(642,58830784749582),(643,9335174032310597722319),(645,1747451636638908488),(646,5866771763054372855950),(647,76473708761179823164465352),(648,247613398103517339262421909510),(649,13208332681419567013961),(655,1085497266796888209),(663,11289920817006494769170),(665,128657559011467),(669,13282160193960348811304),(670,7464223873909382567510261274869794),(671,4868357726705486884284184599461919),(678,29059162144),(679,1085481323140030609),(680,9187564043223227007144),(681,1080992019110232232),(682,4694475664285441633123424192337446827991564322),(690,1121525514999603314),(691,1139547609016713330),(695,1062978719843696715),(701,1067473522573025395),(704,8892389116448727548018),(705,277331515939561726010775109666),(706,37480722275694266527842348),(707,307042983687595652805013159942),(713,1058458625931321514),(716,1121528812594897041),(718,1139544862251368652),(719,76171514199766513923932342),(720,1135039063399170220),(723,1540351479419428886),(727,13429788193594314154028),(730,126453501706273),(731,136349911810081),(735,1139547061341741171),(736,8523413693780991590568),(737,16711868620),(738,113650464570099624745295894),(739,8486470661086043594866),(744,134705409843314),(745,134705409581170),(746,10604478497),(748,134155586912370),(749,134155586650226),(750,134154512908402),(751,120410952949907),(752,4612203982968177786906),(757,1139547611097391218),(759,36272091640008663909163026),(760,13724936101522781667380),(762,139104933027954),(763,136905641074802),(764,136905640812658),(765,139104664330354),(766,139104664068210),(767,1058472916629209118),(770,1139543210299138205),(771,9335169526508390031475),(773,138554908246131),(774,1396182411850997810),(778,1085497268072161446),(782,7564079388915934544008),(786,8855491060922825105507),(787,8892366588004559020166),(788,563013732344225824),(790,63140865388219903370051416335550390344),(792,911200342659676513356296888399),(797,139104060350652),(799,432),(800,1751918947952836614),(801,8486466158039661658246),(802,1769933346462318598),(803,1837523629186318408),(804,14315123789751604543522),(805,2332739578539273610330219106025504),(806,1841990941372801030),(807,15089887040847405711394),(808,3449143),(810,3514655),(811,3547451),(813,3186959),(815,1053962174002225353),(816,3318031),(817,43432857034778),(819,212942008510136900825406062598),(821,1823976542863245327),(822,3383583),(826,517972787932512298),(827,3547423),(828,14499591230488700059682),(829,14647165183078376472610),(830,14794739135668052885538),(831,3187043),(832,3187015),(833,14430077081),(834,86446830160570457639878687),(837,32988167716896),(838,129207784546474),(839,129204025663563),(840,1630362445917413455),(841,1085481323139809415),(842,3547439),(843,282280554095039643588122443794),(845,117276946786430853025415202),(846,98416425255046),(847,1053962723623813234),(848,936862535235387531),(849,8671010161618347769970),(850,3547447),(851,3383611),(852,4026941466),(853,1040449725315334286),(854,9187518998432672465041),(855,4612231017210392838176),(856,252219173399379982),(859,287),(860,508966138500579360),(862,3547457),(863,114363102478471),(864,2028471242300673572443619741220870),(865,3219805),(866,7626495532557135621407211329585186),(867,1824026575273435208),(868,6125535306748698934758688518455302),(869,69823399137573463825432678),(872,3187019),(874,3318091),(875,15052948530999511834634),(876,76171182131347190535807111),(877,3481935),(878,3514703),(880,113260301500449),(881,247603725516224686323537100806),(882,14351814606019314769930),(884,3187027),(885,116010692018355),(887,30225174861921610354475014),(888,138552290164768),(889,3449175),(890,3514711),(892,172627352502283),(893,3514715),(895,80273610948709),(896,1751918948825391110),(899,711649014735487006),(902,544999333566218272),(903,1139544853727272992),(904,1134987379708313632),(905,11437373169657520209951),(907,1035908187906162790),(910,7748326147773932134451),(912,3449191),(913,3481959),(914,63779392602162),(916,986406530055766216),(917,846849518568709254457546358856),(919,3383659),(920,2973999),(921,344102),(922,3481963),(927,15089887045795744907298),(931,1024056),(932,53171148181307814053027016863780118534),(933,3355787290),(934,1657386792527913033),(936,76171477279255118197964914),(937,3416435),(938,3449203),(940,1080944184179867760),(944,702641815480746012),(946,23622975519),(947,297137346941367964621597106216),(948,2211005499581924213504224828604426),(949,1116972981198831736),(950,1053922586415644778),(952,10604380193),(953,139104932954226),(957,416),(958,420),(959,424),(960,517970588104056911),(962,93700606493217119598936114),(965,10551929453568162258970),(967,986406529585987784),(969,307042983687456028022492430370),(972,68312352552513623454531698),(976,409857804808216601),(979,1135020357942763546),(982,1441290429827317790),(984,9335070433024010682482),(986,9150666053128802877545),(988,4612231017210795745367),(989,1414199008578387999),(993,1630431714076123171),(996,28991684639),(998,1062974317032202355),(1000,1085485721588998279),(1002,1010270902270517682980094640147),(1003,76171514199766512648708300),(1008,14905419605058112520226),(1012,1824007879146037254),(1014,465522895184270647144995823111639943692294),(1019,9298240006262598221958),(1023,139100234809512),(1027,819735405792378934),(1028,139103993176252),(1030,927821796849270862),(1031,963220717964813458814762860616),(1032,37481165033591828967620640),(1034,981864992377716826),(1035,1612415116274950179),(1036,120410281820299),(1038,1080977172481056822),(1040,129206643695786),(1042,15436406921),(1043,76473708761182572010143859),(1044,98968060395688),(1046,175925618802717),(1048,1135006073687965820),(1049,9335174021863693795442),(1051,139102516641906),(1054,1139547610761756872),(1058,202326045237327),(1062,15975330758034060361742),(1063,8523382168583600005267),(1064,76171477279255116050219122),(1065,9335110974218226589810),(1066,72541379050645756924518431),(1067,69823103859028156788645920),(1068,247615513834305568113009352727),(1069,9335137998015014060238),(1070,139104932561077),(1073,9335174029561348849864),(1077,70727990267159723423039514),(1080,139104396075212),(1081,1666451723256750181),(1082,481928594864726042),(1083,166031557738513),(1084,1116992773615460380),(1085,17780452833152137192924103201905655826),(1087,75264266383184937218597068),(1088,1135043460169924701),(1090,139096341544992),(1094,1504245711217672223),(1098,70730536206127803474788490),(1100,1139547609620996210),(1102,129207784661199),(1103,9150666050924947570721),(1104,50029926801422),(1106,129207314407563),(1108,9187564043226314358990),(1111,120406858719254),(1115,111230473644551597720403998),(1118,15054128499942016802848),(1121,103367400792108542871592982),(1122,2751725593),(1124,409868250168680467),(1126,8855401038961144168560),(1127,16711778457),(1128,196819561537571),(1129,71032472540144030553628787),(1130,1067469673812541582),(1131,29922832695026112912244742),(1132,968387729405624455),(1133,270246216292581401),(1134,62871780292669494613074056),(1135,1288079523354763286),(1136,10552654622726823018518),(1137,770202407363797126),(1138,1058459725644046478),(1140,450392951777189914),(1141,3449209),(1142,175929980952608),(1143,450378656582459409),(1144,118211661652110),(1145,3383599),(1146,1693419988130340967),(1147,15975330746489054158865),(1148,428),(1149,50029926801430),(1150,17594266599438),(1151,413),(1152,8121024568),(1153,3088695),(1154,50032946708506),(1155,131957099724814),(1156,463918595677175822),(1157,126454441230369),(1158,1080950781651853342),(1159,120410953302130),(1160,8121122872),(1161,16980254908),(1162,66528239034471),(1163,569518312461471699435135221875),(1164,8782677069862844573272115408805906),(1165,132505379938511),(1166,98967590625448),(1168,66528037625936),(1169,116562259992721),(1170,2213866024262623813658),(1171,166033168457770),(1172,2515288693821595256373964144181282),(1173,129207314800774),(1174,1080983767806247005),(1175,30790016974870),(1176,7383693401798483610300884095459404),(1177,113813010046991),(1178,1747451637243011144),(1179,113260302041103),(1180,8855473083357954768918),(1181,13060808273374600577066),(1182,76473745609606683595956338),(1183,20267753486),(1184,27649507360),(1185,1396182408629731366),(1186,21475860536),(1187,9298276030114432434290),(1188,76473708761179823500034248),(1189,189168778616193038),(1190,7600707099806568538138),(1191,63229099458579),(1192,1139543212648366288),(1193,8080642294766793973914),(1194,136355884990579),(1195,1044962121572868231),(1196,11807033228536776048672),(1197,193522435842080),(1198,3514721),(1199,132505379938449),(1200,68725584298016),(1203,1540294300586926150),(1204,1666430276136091730),(1205,3948013107173992423450),(1206,3416379),(1207,14362976408),(1208,1134987379708313724),(1210,120410416455834),(1211,1139543212648169648),(1212,3481903),(1213,56628540162062),(1214,623997044287575753677314777203),(1215,9334971345583723577458),(1216,55616380669045303061651592),(1217,103371644007166290231484498),(1218,1080950782457413659),(1219,1017933926738870386),(1220,1396179110161997862),(1221,120410818691186),(1222,1085466478256726161),(1223,66196436616743308373516302),(1224,3210048738393644548118),(1225,86871887839262),(1226,6912663566),(1227,129208120082546),(1229,8043744285425212391538),(1230,1139547610090455154),(1231,1121511768218574962),(1232,8523382166934332252302),(1233,3416411),(1234,515045625596326953934933082138),(1235,9298280537558256320614),(1236,968388282987126926),(1237,1040445323443552342),(1238,1139543210634641553),(1239,1441317909162057742),(1240,16912711741),(1241,126454307012669),(1243,1040455772025569414),(1244,8633787858466026315806),(1246,127558851551271),(1247,2515288693821595278891962281033762),(1249,128652524994593),(1250,9003029041347177382002),(1251,132505111175335),(1252,1085494517682217105),(1253,106397794961001806547247174),(1254,75264524642103368145567896),(1255,1080977723311128718),(1256,3481969),(1257,968390482009923719),(1258,98967590600871),(1259,11142950439680048193591),(1260,1085494517682487497),(1262,120410080493651),(1263,129207314809039),(1264,64987400504012844940984455),(1265,827016490278240978391219650574),(1266,1035947773277192231),(1268,9335169526511208890573),(1269,66528037625912),(1270,9298280541963484111028),(1271,11807276451493889433614),(1272,2147737614),(1273,16912711712),(1274,9298275992726473170974),(1275,166033436753934),(1276,1117021357562339383),(1277,9335173996571838972018),(1278,68722295570446),(1280,9335174021861143281778),(1281,129758144512172),(1283,7181140018),(1284,136349642858551),(1285,8389017642),(1286,5866771764703640297614),(1287,810742502202261534),(1288,213862662881379),(1289,1139543211104600252),(1290,8523413693231168536710),(1291,119857371365409),(1292,1612345298024710199),(1293,4612172457768705671194),(1294,129207784136843),(1295,1058466322848465038),(1296,129207784038539),(1297,96723363845204846253522976),(1298,626452067739111748440538898577),(1299,175929981067296),(1300,128653464518689),(1301,1058456975187476648),(1302,1139534964968824946),(1303,491576),(1304,16980476021),(1305,517944196536213526),(1306,1062978720179503218),(1307,139104597450987),(1308,391843406298734618),(1309,1040455773166428295),(1310,129207784521866),(1311,66196436765362096076742670),(1312,508966138500431886),(1313,70730241085246973819846771),(1314,128653061865505),(1315,13651730088480027197522),(1317,131955220938833),(1318,16980476085),(1319,981884777949028379),(1320,75264229273503114548084790),(1322,3416427),(1323,15503794342),(1324,9187564045424532250829),(1325,138553096110173),(1326,12323560061603440197706),(1327,8892312527214696603738),(1328,16980082797),(1329,16979435581),(1330,50033080926239),(1331,8389484599),(1332,1080963973845483571),(1333,8707845090874372104222),(1334,129207314800844),(1335,986405980367044723),(1336,1612416766616289350),(1337,226506979270688),(1338,1085494517749325969),(1339,139104932765884),(1340,14020088508102268911676),(1341,1080983764852793371),(1342,6493965560761608634401),(1343,8486470663288824971398),(1344,122404993754203550075928582),(1345,247616118740013794389351546886),(1346,14698102867),(1347,139104865845363),(1348,1139547061341495411),(1349,1085485721589465289),(1350,9150670557827942711496),(1351,1121528814205788361),(1352,1139547611097555058),(1353,481935190055444494),(1354,486447589735653418),(1356,7504776309180865650941055413141510),(1357,16980475965),(1358,16980476117),(1359,1139547610761625714),(1360,3689619060958806884358),(1361,6174507040),(1362,626446022704158281875865084041),(1363,517964540790104090),(1364,1121528813870309583),(1365,199027511287915),(1366,118211594494102),(1367,247603725516224686324409581583),(1369,2028466291749516060052333485178886),(1370,68727597850680),(1371,563012631691255822),(1373,15168348274),(1374,68725584314442),(1375,8671014676762847412338),(1376,129208120156274),(1377,1099007517198532722),(1378,1053962723422486732),(1379,4888640140242243127607673690333299),(1380,120407060537458),(1383,1121528813870252208),(1384,226507515756569),(1386,1085496718316396658),(1387,1040449725517127830),(1388,138548129792033),(1389,1139547610493157490),(1390,414381199000338458),(1393,1139539913509298381),(1394,8389353504),(1395,17594266632214),(1397,1657386792527921231),(1398,1139534962821079154),(1399,1085494518957400233),(1400,193519348686880),(1401,126455716831366),(1402,4026875930),(1403,563016481593065532),(1404,1855551773738754108),(1406,1062978718233100426),(1407,7584055375),(1408,1040455773166624934),(1409,8486466158589753508040),(1410,202317723697231),(1411,172626681258013),(1412,13356005721448725045327),(1414,13208413754460270772294),(1415,1121523315976364201),(1416,1121520564311597170),(1417,1044962122311327955),(1418,119861130453138),(1419,8560329705974331457736),(1420,1040455772629557383),(1421,9335174030110903369933),(1422,8671005660219488985293),(1424,8338910223695174844530),(1425,9187442435589269823671),(1426,63228026216470),(1427,74961333870937287085834423),(1428,1139543212648317117),(1429,7302553858654636807934968194465862),(1431,1116979579207491614),(1432,623994324019996184319509495980),(1433,12322934004626561294410),(1434,1121528814205984976),(1435,175925551693849),(1436,8486488679886492393677),(1439,70730683825120790760251596),(1440,8634058125577939419334),(1441,9298244509318241714380),(1442,1585329197416046624),(1443,563012082808258592),(1444,458784),(1445,68726725247008),(1446,8634112154473641828406),(1448,1711436585662898236),(1449,2454453842596057850413397265711122),(1451,9187564043219535364128),(1452,9335137995814782738576),(1453,1040449725516931207),(1454,579422134970316159343226077299),(1455,4026990624),(1456,9335174026812368273522),(1457,1080983771161509969),(1460,1666466560019808338),(1461,12618090908207934595091),(1463,1080977170870444062),(1464,72845455256526777952116878),(1465,119857237147681),(1466,13577366650333239771215),(1467,9335174029561348923596),(1468,14698496027),(1469,14697455643),(1471,75264524642109967228846280),(1472,176478864892002),(1473,1058472919582457970),(1474,139104396075189),(1475,1058472919582482546),(1476,64080005226082965445083276),(1479,745501),(1481,13208332681419566997559),(1483,11807033183452638183479),(1484,136901412724822),(1485,1085494518957662409),(1486,1441290434659532832),(1487,8043600158134588669966),(1488,1058466323318284403),(1490,1017933924591100018),(1491,711649014735487009),(1492,9335174026808475754610),(1493,1044962120432017577),(1494,1058472920723611762),(1495,9335137999114055860430),(1496,1504253408134668358),(1497,131951865233441),(1498,127558852821063),(1499,120410080534685),(1500,1085496717980950733),(1502,188030649032774),(1503,1085481323139948679),(1505,8892371093253520957623),(1507,8892371075658583056529),(1508,8523364149785433104498),(1510,1441288232415461408),(1511,139104396075209),(1512,63475173277808086433841299),(1514,1139543211507310793),(1515,1139547610090717298),(1516,986405980031524979),(1517,3800421136337516027918),(1518,10551929453568162258958),(1519,981868287690743863),(1520,9298244509318174605513),(1521,14698102859),(1523,9298280537012527595635),(1524,1080990366620844071),(1525,753693),(1528,7583948832),(1529,139104596959389),(1530,1666395641519685651),(1531,1044962122311057576),(1532,139104597450957),(1533,1085496718383489169),(1534,119860928594035),(1535,1085496717980852429),(1536,172630506700850),(1538,1058470171004977307),(1539,1121523315976560841),(1540,262473514573395310948597170186),(1541,1044962122311319758),(1542,138548129038352),(1543,139103993151661),(1544,8120623136),(1545,175930249510944),(1547,21475860512),(1548,828762947891413043),(1549,1139547610493149365),(1550,63779392733266),(1551,139104395567261),(1552,139103992914077),(1554,1121520566325100658),(1555,1135039612953878729),(1556,139104932438130),(1557,130306826453197),(1560,139100368904306),(1561,124806650757288),(1562,5839044630),(1563,1058470171944501387),(1564,120410080518283),(1565,1044962122311327951),(1566,1035945575999725770),(1569,767614100285683726121861111835),(1572,136350046027809),(1573,9187537018878160076914),(1574,1058472916428152946),(1575,120410953392282),(1577,103375185313601849316196424),(1579,1139547061341741270),(1580,129207314391179),(1581,1139544861982433437),(1582,72845455256526777952116872),(1583,108203325485551235583762470),(1586,139104396075196),(1587,1135020365459718225),(1589,1058460275534078091),(1590,130880535097076109283704864),(1591,9298244509318241714379),(1593,1058460275534569670),(1596,32989040082969),(1598,136351656902688),(1599,16644751565),(1600,13208337187767973437495),(1601,10670751777),(1602,9187564045424129581225),(1603,62129386946592),(1604,7261726632732959085979889155498082),(1605,450585),(1606,262173),(1609,70729761325728686972256298),(1610,1044962121035997319),(1611,517973337956999210),(1612,70730646877534465519370282),(1614,1121528813870096557),(1617,69521277926230652866912298),(1619,828760199112409238),(1622,1121530463137489065),(1626,9150666051479267508390),(1629,1139547611097333965),(1630,9187564044872695849074),(1632,563012083009732650),(1633,1878069771338743868),(1634,109416420787265219813277726),(1635,6715331001493094449206),(1636,50033148035101),(1637,1657391190910009447),(1638,136351656902713),(1639,63229099917365),(1641,579421832554398342737652990090),(1642,8892141388778314014750),(1643,9298276032309361516649),(1645,29),(1647,65893393865431817148006538),(1648,1139544859902058653),(1649,175925417476121),(1650,819754099772031030),(1651,1121528812259319953),(1653,517967839459205205),(1657,262466865186225991416331493382),(1658,14698496147),(1660,71032730812578762820239498),(1661,1121528814205984944),(1663,70427603630808318149271692),(1664,16979992749),(1666,63225945579546),(1667,63229099696154),(1668,126454307012641),(1669,6174670880),(1674,655392),(1675,1712160),(1676,111230326070596813047300186),(1677,986403777719533714),(1678,10552519508132475691030),(1679,491552),(1680,1139544862318485692),(1683,199018853261410),(1684,1135026963468754974),(1686,1085481323139833991),(1688,136904768463029),(1689,945853786403782712),(1690,226506979254304),(1692,1504246261309030431),(1693,1116991675178483832),(1694,8671005660219421343883),(1695,13355924648408021327914),(1696,9298244509318241714317),(1697,1058470171139219594),(1699,360305564456271886),(1701,166030081343529),(1702,8486430102296889712670),(1703,1396179110161997846),(1704,1121521114201645228),(1706,12215091254),(1707,1053941280395296874),(1709,927840490828922958),(1710,1035941176207327271),(1711,119857236664347),(1712,1121528813870252205),(1713,9187564043226314096808),(1715,8634062632476034564211),(1716,128655074705451),(1717,753696),(1718,8043483057952845250653),(1719,481935190055444497),(1720,1117019163639873575),(1722,16980475936),(1724,911233885738926308899611574316),(1726,1396163716931960851),(1727,1024032),(1728,1360215745762869262),(1729,13577943183103957262397),(1730,1630371792169033826),(1732,6125540270296067348021251699720226),(1734,109412029908191688335450154),(1736,120410886193267),(1738,11143157534889733341224),(1740,6125540270295956658545212006924322),(1741,1139539912234213546),(1742,1040445877024596103),(1744,129207314800787),(1746,15237996952032933019690),(1749,1121530463808970936),(1750,262471398731836522570574807046),(1754,8671005660219421368459),(1755,921139219441970303187357696050),(1756,139104396075125),(1758,959370085461631116),(1762,1121528814205984849),(1766,1058466322848145565),(1768,27649876000),(1769,819742001720664094),(1772,4125806661722910743014263376384913609589063714),(1773,33798608172834084806772845579529702251787645681698),(1778,753744),(1779,1135026962529230864),(1780,139104597409853),(1781,20605488376131206670254114306051637282),(1783,7181058074),(1784,1548320),(1786,1085497268072161425),(1787,25233924197),(1788,1139543212648366112),(1790,139104597016685),(1792,74962293110617624653537429),(1796,1135007167762841632),(1797,7563885732483294199953),(1798,4787188471190629277647046802907276),(1801,9334867740801054752921),(1802,8080601732130087682126),(1803,136355146301483),(1804,16980541472),(1807,139104396075234),(1808,1932107468168159302),(1809,2312447264809442618846977190068263),(1810,206716307046455),(1812,8855491110951476633678),(1813,1117005969499996217),(1814,9150404814659709632569),(1815,1121530463137374361),(1816,12765664862997775466522),(1818,1080962878159519856),(1820,13651108582384393183287),(1821,539769061058762446553242501160),(1822,172630640795674),(1823,1135035763588415581),(1824,9297969749054008279188),(1825,50033617788953),(1830,981897982156300435),(1833,131957099724843),(1834,86447494243330724112629774),(1836,131951596797985),(1837,10604445729),(1838,66196436612234760943820814),(1839,1288047087694594065),(1840,8855473096552094556231),(1841,31339772796970),(1845,7584153680),(1847,8671005666816961405067),(1849,1135026961186545691),(1852,1022435325195247754),(1854,8560329705974331482318),(1855,9150666051479267893455),(1856,138554169589803),(1859,981897979068268571),(1862,74961333870937287085711431),(1863,13826056343),(1865,1040455771018895529),(1871,1360215740929785870),(1872,481935193209569311),(1874,12322934004626561294350),(1875,131953677172766),(1876,343),(1878,136349106503713),(1880,199018785882147),(1883,1085497266461343889),(1884,63172277740117775260721295),(1886,72845344589573134576918664),(1887,29058629664),(1888,23690977312),(1891,58830449360938),(1892,57181517660198),(1896,56630687948822),(1897,1515552),(1898,936862535235395729),(1900,12765628834200420999199),(1901,8389492828),(1903,175925618794525),(1904,8855405529915917942896),(1906,63225609928730),(1907,8121024567),(1911,139103993348269),(1915,131951999451169),(1917,846763601700159521),(1918,1116992773749678110),(1919,1117024661197946937),(1920,1117024662808625184),(1923,1441220608355917856),(1924,1135026966689980494),(1925,1080977170870697999),(1927,1540287703248683087),(1932,8486322015906839584791),(1937,113260167282749),(1938,7181139994),(1939,56630150881291),(1940,1368106),(1943,10470228001),(1944,166033437286455),(1947,9187564045975429071030),(1948,5903674260600472608903),(1950,12765664862997775466527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400002 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec18183611121 0x222468a8f2516c6 0x8ec23e843d0092 0x4ec46c800d06d6) (w 0x6f4091819902a6 0x298c4594049811e 0x2b941188a951e4a 0x12443288871156)) (q (w 0x66409d8153001a 0x48c04788d9037a 0xfec2c480b0809f 0x83455082fb0c72) (w 0x346188c210012 0x33e451e40978026 0x25c77284f50452 0x224c4438ae51166))) (q (q (w 0x8ec0264097801a 0xc6c027809706d6 0x66409d81530046 0x48c04788d9037a) (w 0x3bc026404f8052 0xc6c027883f0092 0x8e01481230046 0xed2014c58f0ee5)) (q (w 0x382c1a240499c16 0x13e4af85bb0712 0x1a540248a3d1b01 0x29fc27a80cb0c7e) (w 0x177c003831b0b8e 0x24c038814f037a 0x5d2024c11d0a1a 0x6f40068d1f05f6)))) (q (q (q (w 0x25e01180cb029e 0x2634053c29702e1 0x13e083804f00ce 0x2b3c2cc825f0aa1) (w 0x37c070849112be 0x33c2dd40cb81b6 0x5d40b9816d014a 0x36475c804f08c6)) (q (w 0x143418d81bd0196 0x3902027c11d029e 0x5b414b804d0b3a 0x29619f846302ea) (w 0x3640528e0b020d 0x2cdc5f887b2814b 0x36c10d88ff0d66 0x25c02781bf014a))) (q (q (w 0x6f418d800d0092 0x4742868093029e 0x16541a240238046 0x4540de82a28093) (w 0x1aa011c0230846 0x32413b882901a6 0xfc0cb404f83aa 0x23fc3598733135e)) (q (w 0x11f2035c63f0d2a 0x3458a409791e2 0x22e44fc8d32814b 0xe3c26e8e3f0ace) (w 0x22244208897103e 0xc6c47c895d10ce 0x3260068a29044e 0x2254065c36919a5))))) (q (q (q (q (w 0x1459084f30192 0x4ec18d8295011e 0x3479c8153014a 0xcc0d887dd0336) (w 0x291451481111386 0x140658d9c819f 0x1a9418f89888197 0x22ac0fd863f1a0a)) (q (w 0x26c07d834881b3 0x10b406c80cb10ce 0x4ec0a98889019e 0x225c40f808f1e72) (w 0x6c43ee831b1082 0x341138a451386 0xd22047ca290336 0x89c216809b0296))) (q (q (w 0xaac179409b801a 0x824324869b0456 0xb14161831f109a 0xbb419040cf8d2a) (w 0x25b40a580cf125e 0x18fc47f86b30ef6 0x24bc13480c881b3 0x25b41a480cf084a)) (q (w 0x219c04d863f0ef6 0x28a418d88411112 0x207c44b800d044e 0x23a418f82b08137) (w 0x26c064cd7d04de 0x219c31f86a501b2 0xc6c4208897103e 0x6c43ee842301d6)))) (q (q (q (w 0x341138a291386 0x324113409b9112 0x32631f86a5001a 0x3940968923015d) (w 0x108c045809b087e 0x23c3b6815100c2 0x6c43ee8a290336 0x169a045ca451386)) (q (w 0x1bd40a8842301d6 0x23c3b6808b11f2 0x89c4e181b10fba 0x18fa045c00d1452) (w 0x2e45068071109a 0x1f7418d88410116 0x28a452289c30362 0x23ea045c897103e))) (q (q (w 0x8ac2c2408f90b2 0x33241ed813e8137 0x17c4146892e815f 0xe1206cc4d50eba) (w 0xe6a06fc0170032 0x11c76340e18662 0x9c415a4045808a 0x4662738a70821f)) (q (w 0x31e208dced1110d 0x9a424e411d8606 0x48e0fd8b93056a 0x216a096c2ff1b11) (w 0x23ac6fb412f89e2 0x237c0a486710342 0x1bcc2e2846e8267 0x388209ac8eb0ca2)))))) (q (q (q (q (q (w 0x1902090c4cb0242 0xf143f641378466 0x1bd41ba8019007e 0x30d457388fd1ad6) (w 0x204c4418d1511f2 0x202c360413f964a 0xf7c6b58d1510c2 0x2b9c47e803f0032)) (q (w 0x30d447c86f508de 0x5462208c24829f 0xdd439586811269 0x35ac68a86f512ce) (w 0x1e043f9415b91f2 0x57e3f887f90fde 0xff421c86e90a15 0x1bcc36d8bb1097a))) (q (q (w 0x1df43bf8d6b1a2a 0x166464e8dbc82c7 0x11c484406580ca 0x3c3c133807d030e) (w 0x1bcc36d8bb107fa 0x35ac68a80ff0cee 0x3b4431f877d0efe 0x9c42e54047869a)) (q (w 0x38c4679818682cb 0x23e437d8655120a 0x1864481898882d3 0x404087416b8a56) (w 0x5b606b8758821f 0x5c64ad882f0241 0x221a0bbcd7f1005 0x2fc4456418d82b6)))) (q (q (q (w 0x207c090419590ca 0x48444541a19112 0xa4462f41219046 0x135409089eb122a) (w 0x6842748ceb0a26 0x34541e2877d0e42 0x102468a41b59ad6 0x72c0e4825a837b)) (q (w 0x776439815a83a7 0x77e1cf877b0ea6 0x20fc41d8811108d 0x34a4181840a83c3) (w 0xce41b641eb875e 0x17f41898d20840b 0x3c3c1a689ca841b 0x223c45f88b10802))) (q (q (w 0x27e4420421990da 0x2f4210dcec71692 0x113413e810d02aa 0x20d441d81628467) (w 0x13b41be871a8477 0x96e6fb88a28497 0x9be68583dd0941 0xa1660f8a4d1865)) (q (w 0x1cec27c8931112d 0x30746dc83ae8523 0xdf438d84eb0f72 0x3b641ca80ff1452) (w 0x312421681430316 0x1424532800d044e 0x19540be877b1346 0x21c0e988f90dea))))) (q (q (q (q (w 0x198a0a1c63f0d2a 0x21c0a18a17135e 0x5f431f86bd0d2a 0xe4c46486408287) (w 0x51c41d88410a16 0xa420c5c8f90caa 0x2bc40c5808f0dca 0x2574270826f0962)) (q (w 0x20c57381470f86 0x20e47c8655030e 0xf64097896b1451 0x51e0be800d044e) (w 0x2c845c1868d1c99 0x1eec57a82690452 0x25ac51484f10606 0x1dec4b68147075e))) (q (q (w 0x299400682270292 0x50e0a183d902fa 0x6a0a3cc111071 0x204c0c5c63f010e) (w 0x50c0be8a171106 0x9be6bf88908287 0x89a121c24319bd 0xa460758101009a)) (q (w 0x1f4c3028955146d 0x228449b8df5033e 0x1112149c58902fa 0x105c6d642a380e2) (w 0x10b455380f91c62 0x1ec04086ab044e 0x1bec3a980eb00e2 0x23e43bd88fb1142)))) (q (q (q (w 0xa4c2ac82a58292 0xb545a442938286 0xbfc33581db0563 0x604792827304da) (w 0x219c31f88a10cae 0x21844058e8710da 0x89a18cc14302fa 0x3ac03886ab03ba)) (q (w 0x1dec47d88a10ea6 0xd260a181dd8a12 0x1bc2149c2930632 0xa4c1a483198286) (w 0x20d4783886e8527 0xa8c450434990da 0x3afc3ab42a391f6 0xd662f182fb0b92))) (q (q (w 0x1f821b0c9a507e9 0x68c19288ed05fe 0xdae6bf88ba86d3 0xdbe60f8c311865) (w 0x1f4c79184b71545 0x3b04271437b8286 0xe3e1fc89130713 0x30c41c78a751ab5)) (q (w 0x35bc3c8837b183e 0x50c149812f10ce 0xe56335869886f7 0xe96145839b84ea) (w 0x1d821ddc5451755 0x2d640488d6d17d6 0xd9459f86a107ea 0x25fc1278a9c87a3))))))) (q (q (q (q (q (q (w 0x93e208891b1226 0x2441b781d11601 0x1a841fa83d116b2 0x2f2456a824f167e) (w 0x93e1b283bb17aa 0x266a1b2c4f11c3d 0x2d642dc8a4d04ba 0x9761dd8b410b2a)) (q (w 0xa2c17f82d511ad 0x37bc7928ec7110a 0x32343ee87e30462 0x1c403d83f3071a) (w 0x3e407f81491142 0xd1c11381491322 0x5f4127836504ba 0x21aa1b7c29306f6))) (q (q (w 0x20dc17d83ed0462 0x27245ac83450777 0xdbc3028c1f1336 0x93c0a4825d06ba) (w 0xa4c1bd836502fa 0x10641dd891a86df 0xd940be814906de 0xe6a1b7c29306f6)) (q (w 0xdee47d828b017a 0xdbc1cdc17d0639 0x28aa18cc31906df 0x2c1d88799170e) (w 0xe9479243bb89e2 0x5244178def1192 0x10641f9838d1afe 0x2a4c0388d6f181a)))) (q (q (q (w 0xc6456a836b0552 0xa4e1cd829306de 0x13bc444832b1601 0x2e1452f4319856e) (w 0x3192195c977104e 0xcae19583f90712 0xfd40f8807113ed 0x2c1c261436f8a52)) (q (w 0xafc34382690d86 0xb5439981f103fe 0xe2611882a90582 0xd1c23684291692) (w 0xf1407580ff06de 0x10646b58d15027e 0x1a5432b87950dea 0x222431f88ef11f2))) (q (q (w 0xc64113832b09de 0x223c44188130a12 0x188c0a1829310be 0x3fc22b83888633) (w 0xd1c238846d01d6 0x34541e2825d110a 0x1e5437a84191ad6 0x18fc47788f90cae)) (q (w 0x93c1b282271112 0x14240be86230632 0x217c44788831026 0xa4c13781430526) (w 0x30ec0f8816a8287 0x50c1cd416b9602 0x93e0be86e08287 0x9762c482850365))))) (q (q (q (q (w 0x23220a1c1a90285 0x1b44142c231073a 0x56c3248d890cce 0xb4416a82ff0d2a) (w 0x241403d808105ae 0x2d2468f88fb0c7e 0x2184405886d0976 0x524154850914ca)) (q (w 0xc66168812c8527 0xd9642f8bf11115 0x23a149c1430526 0x50c42188231136) (w 0xd94149805b17e2 0x10344a0408f8286 0x1aac0ad82268527 0x351a0adc0eb00e2))) (q (q (w 0x1e8c4e7840d00e2 0x22840ad88fa873b 0x228c0adc3d90a12 0x8c40e68d88874b) (w 0xb4417f88731bde 0xc9c19286ab054a 0x1a543a9807101d6 0x1dec45088fb0d7a)) (q (w 0xaa41ec85090c7e 0xa9604783a50292 0x2224196c4550659 0x8c41fa83f31c76) (w 0x362469a83f90812 0x2d2468a807105aa 0xc9417f82fd0976 0x18fc47f86bd0d2a)))) (q (q (q (w 0x204c154808f0a12 0x50c445888f1106 0xa8c0ef42a5854a 0xa9404783d90a12) (w 0x51e0a3888e811f 0x23e0d482a5011e 0x22840efc07108f1 0x29ec33188688547)) (q (w 0x13521d2c143054b 0x19aa1e8c1db0962 0x76c6cc86d5050a 0x1ec16882d505fe) (w 0x241434a8b491a3e 0x202c74388a10c7e 0x5f41668bf110c2 0xa161b282a90a12))) (q (q (w 0xa1402d8bf10749 0x217a142c143074a 0x385c17b42cd97e2 0xd9619286b30d4e) (w 0x288451a8ac111a9 0x13c458c87590762 0xdec54943a581a2 0xe9445a8def1e4a)) (q (w 0xdee154882314f6 0x1904482873b0479 0x228c415853d1b12 0x347c17f8b49051e) (w 0x1d1431f86950d7a 0x72c17c43a591fe 0x96c1b086971566 0x241427183f90812)))))) (q (q (q (q (q (w 0x1d8c384863f0cae 0xe9416a836191fe 0x3ac026822701f2 0xbfc038808100f6) (w 0x347c45088fb051e 0xaa428481491692 0xbfc17e8e22874b 0xc9c0c087331a96)) (q (w 0x1a5432b8e17064a 0x228c45c863f0d7a 0xd821e9c2a90a12 0x1aac113836181f2) (w 0xb5417f807101d6 0x20403d88fb05a2 0xf4c5a48d1f13e2 0x50c1bd83a50292))) (q (q (w 0xdee14282a9011e 0x1a5c6f7881f155d 0x13ec27e85a8874b 0xfcc1968e3a87a7) (w 0xfe4203840907ea 0xb4416a82ff00e2 0x2d2468f89f11a2a 0x3622196c88b111e)) (q (w 0xbf45a483d58462 0x1af434a832505fe 0xff644483dd8c7e 0xa141548509065a) (w 0x50c1bd88831026 0x3bfc1488132865b 0xcb40a188bf1086 0xa4447d4133811e)))) (q (q (q (w 0xa46047832d108e 0x23ec17f807106c1 0x347c4f8808100f6 0x2d2416482d105aa) (w 0x4cc1488e7f044e 0x23c0a184f10292 0x50c13d408f850a 0x4044d54133865a)) (q (w 0x228447d807101d6 0xa8c6664143908e 0x1cfc43d42919692 0x12c420480f90c8e) (w 0x35ac68a88fb120a 0xb5441d88051082 0xa8e0a482c905a2 0x50c14882271692))) (q (q (w 0x23c19682850266 0x10fa047c32d028e 0x6a4047413381c6 0x50e04389f0811f) (w 0x26ba0a3c5891ae9 0xa1631f86950d7a 0xa14148c0870de1 0xcb60a382858f4e)) (q (w 0x35fc1b0cc111091 0x31640f684ac86f7 0x2fc2f38bf483db 0x1c04320864715ce) (w 0xbfc3a986490c9e 0x101c204808100f6 0x347c3bd82d105aa 0x10165a48d150976))))) (q (q (q (q (w 0x21a4430880b10da 0xcb6196840d8286 0x11ea20fcd7f118d 0xac094869d143a) (w 0x21ba015c4f1009a 0x23c2788d7f10a6 0xd02026c32d0286 0xc241d6858904a2)) (q (w 0x3254295870c84a3 0xeb44ef835107f2 0x40409a432d8bca 0x13468b89de826b) (w 0x198c437404d811e 0x110462686a28683 0x6a402644339316 0x10de20c89de809b))) (q (q (w 0x172c675826d0d89 0x1d5447f87630bca 0x1dbc31644398efa 0x12fc2f288ff1bca) (w 0x3862198c331066a 0x2e6c1a2433588be 0x2a2456283351486 0x27cc02684ef011e)) (q (w 0x2421d8a14866b 0x2b1c302834513aa 0x13bc5448c1f158a 0x12ac40c87288013) (w 0x24142443b82ae 0x60c22588bc8013 0x231c33183df028a 0x1c24451882b10da)))) (q (q (q (w 0x10fe47c865511fe 0xcd42778aef0011 0x2b12004c08f009a 0x13bc5cd8a890e52) (w 0x9c41818a06866b 0x1acc5118847118e 0xdec004804d11fe 0x134004808f066a)) (q (w 0x11065448d66866b 0xcd422081430691 0x23c00488ff0d66 0xc041b24009809a) (w 0x23cc12b4335827a 0x22fc70b808714e6 0x1014434434990da 0x50c1b2c8611016))) (q (q (w 0x240268349080b 0x13ec27e8aea8013 0x260d480088883 0x4ec2b98a9b1e49) (w 0x110c1c684ab0abe 0xdbc1ae834519ea 0x385c47b87a30832 0x22e441588a317b2)) (q (w 0x1dac427863f0d2a 0x107c18484ef1632 0x134047877b14aa 0x30ec2a285c0888b) (w 0xbfc11682f28897 0x51400b82c507de 0x43c3c58bdd0e26 0x194432b844b044e)))))))) (q (q (q (q (q (q (q (w 0x1df431f82710caa 0x22e4222884711f2 0x13427788a31056 0x6c1868aae87df) (w 0x1a240ff430d9a3e 0x7fe040866b0d92 0xc24580884f03a1 0x7fc68f44459632)) (q (w 0x1db405c81ff93e2 0x1a54284881f0897 0x13bc58c82a90c7e 0xe22229c2d105aa) (w 0x11b407580ff0852 0x114c1b78347186a 0x124c2848623110a 0x195c34a830909de))) (q (q (w 0xe2647c86f50c7e 0x7fe16a82d103fd 0x18641bcc3790919 0x114e1e28c13105a) (w 0x7fc0e68a0b105d 0x11b4214845308bf 0xdbc118834716d6 0xfe41e2838906d6)) (q (w 0x142468a84df04b6 0x18fc34a86bd0926 0x1bd447f87630e12 0x89c1f782a911f2) (w 0x1342778009088a 0xb240b54389811e 0x4d4077416b81de 0x1df4277816b044e)))) (q (q (q (w 0x2402683ef0712 0xd1c214846c82d7 0x102412d83f5091a 0x345426f8d3507f2) (w 0x1bd447f87630e12 0xc04038838991f2 0x5b468f8d7f13e2 0x23c18484931632)) (q (w 0x240b58e7f044e 0x22ba1f7c04d09de 0x4043c584298276 0x114e47c8655108e) (w 0x124c60b8cdb0711 0x12ea1c4c8ff0d66 0x2014421838900e2 0x1d8c3be825b026a))) (q (q (w 0x89c1f7845311fe 0x13bc047816b1cfe 0x1c72004c009009a 0x19c1a28a070886) (w 0x5d40b9835d05f6 0x43431f869506de 0x36c514819b09de 0x36745d381551cb6)) (q (w 0x175418487710832 0x260d48008826b 0x4ec1c68d8d1bdd 0x109411884ab094e) (w 0x1a7c7468e5c82d7 0x89c2238bc3010e 0x19c1eb417390da 0x385c5f185608713))))) (q (q (q (q (w 0x198c3bd813b14aa 0x312443688b909ce 0xfbe047804d02fa 0x4f469d8c1f0fc5) (w 0x2bbc21f866315da 0x23c004817307de 0x134436817d1892 0x1340be8c490692)) (q (w 0x111473c8ad682e7 0x27da1a4c309088e 0x7c42b080710e62 0x1054293838d07ea) (w 0xfbe1ae854313b2 0xfcc20ac07113e1 0x3b1c3d1838d0832 0x228c2738e1711de))) (q (q (w 0x10fe02688b91056 0xc245d28b190ed5 0x193436b85608887 0x6c4a58739028a) (w 0x215c0388a410aee 0x1dac0098c950a56 0xcd43f18e171592 0x110c273843f117e)) (q (w 0x124c0b983d90612 0x20ac4518009011e 0x13445c817d1892 0xc044928ede82e7) (w 0xcd647f86b3027a 0x21b4451882b01f9 0x5cc423817d1892 0x2b9c09d847a887f)))) (q (q (q (w 0x23c2238ad701d6 0x10a62148ae68887 0x211c22182270202 0x31240b9843f011e) (w 0x346a0b9c00902fa 0x21c4c7840101ae 0xc645a4443f82fa 0x219c34a82311a3e)) (q (w 0x50c31f88611016 0xaa40b9804d0a12 0x176a18cc39b0352 0x3674225444389ce) (w 0x142440f88ef0f3a 0x18fc34a82a90612 0x74c0c18dee888b 0xb4422281ff039a))) (q (q (w 0xaa4284888505aa 0x73607c863f0d2a 0x14241b5823108bd 0x111631f86950552) (w 0x3b7c609845b06f1 0x73422289111202 0xf1412d842901f2 0x35ac359876307f2)) (q (w 0x13424988ff1a2a 0xc640478349044e 0x2d220b9c00902e6 0x18fc34a881f03fe) (w 0x7fe0e48254839b 0x934119c233174d 0x5f40b98e5b0baa 0x23c18c83090012)))))) (q (q (q (q (q (w 0x23e16488848013 0x18dc2cb85fd1c59 0x241cd41738c72 0x18dc2fd8a128013) (w 0xbc415a431985f6 0x20ac0c5886c8693 0x35fc46043799146 0x3bfc1648056888b)) (q (w 0x23e432a86848897 0x17c06a891688a7 0x328c64c405f94fe 0x2ab41188a8d0ae6) (w 0xfe402f800717fa 0x114c68e80eb1a2a 0x13d442d88f90caa 0xdd420b8a8280bf))) (q (q (w 0x22844b3842d00f6 0x1df43aa88f90dea 0x217a06acd151ad6 0x3544098887008e) (w 0x3fc3be875510e6 0x24113814f01f2 0x20a023c00900be 0x11c41c8835149e)) (q (w 0x23e43bd86fb14aa 0x188c00484f510b6 0x13d40d940478b46 0x325a229c00900bf) (w 0x219411884e9148e 0x1df43aa814310ce 0x2a242298ac5084a 0x20a023c009008e)))) (q (q (q (w 0x20e47c86fb0292 0x221c44480870a09 0xaa402d82a90106 0x20e004877b14aa) (w 0xc1c4fc84e91161 0x178c31b82fb16be 0x2b1421285cf0b9a 0x1df43aa88ff0d66)) (q (w 0x16fc0418a8904e2 0x168c3118009008e 0x20e5ff8870808f 0x114e023800909ea) (w 0x161a22fca8b0f1d 0x54763855b1192 0xfca231c8fb1142 0x118c1c6846f9a2e))) (q (q (w 0x1dec482807114aa 0x52445084e908c7 0x2444788b11172 0xee423744798b46) (w 0xee600286930a1e 0x2423c80c7082a 0x11be22980470c46 0x21045a68463173d)) (q (w 0x5f42378839149e 0x11c2d186230012 0x9c40c0446388a6 0x11e2237c63f0cae) (w 0x114c02386231822 0x385c763446388c6 0x38459544799172 0xfdc39386d3068e))))) (q (q (q (q (w 0x1c40218641023e 0x2b9c0c380ff01f2 0xe3422f822716f2 0x228c24983d90b46) (w 0x1c8447c86551056 0x22e427484790efa 0x38654480091162 0x70407280351aad)) (q (w 0x1efc2128d1b0c0a 0xd1c568859708da 0xfd44a48227151a 0x10643e880911a5a) (w 0x31c00388ef0f3a 0x5f44208897103e 0x47e47c86f511fe 0x31c0098ad10ccd))) (q (q (w 0x1c40c480ef08d2 0x313c48d895307ea 0x23fc09d81450282 0x62675888f90caa) (w 0x199a22fc127018d 0x15cc543446984e6 0x1c422f8b4d0ab6 0x23e432a8189030e)) (q (w 0xccc33a83568313 0x1094261822d08da 0x12ac37e86490d9e 0x4ec09e87010c9a) (w 0x4dc2af413d8926 0x21ec17f87930c92 0xb5407f80f9027a 0x96c442842905a2)))) (q (q (q (w 0x89c68a84df078a 0x168c3118eb10312 0x23fc3b1870907b2 0x4de08f88f90dea) (w 0x1afc67a80c7100d 0x4dc1c68d1507f2 0x1dec52a808f0612 0x114c23180e10012)) (q (w 0x2fc453d4047808e 0xd92070c17d1d0e 0x11c1bc80e10cc6 0x2c615480b081c3) (w 0x42209bc0f902d1 0x31b41934127824e 0x3b9407b80410c82 0x4dc1138127108e))) (q (q (w 0x524450801500e2 0x228c415888f11c2 0x23fc359863f02fa 0x49e1ec88f90caa) (w 0xe3479e8cdb0919 0x23d435f84090bce 0xfe41e28121031a 0x89c4398d1509be)) (q (w 0x1d8c38480c707c6 0x1d5447c86fb11fe 0x37aa090c3d90efa 0x2d2466582fd05fe) (w 0x293c42189051a3e 0x20fc41d88051072 0x304400488ff0e8a 0x48600481270242))))))) (q (q (q (q (q (q (w 0x3cf407c83c119e5 0x382093c015154e 0x156402386230242 0x13d444e83788243) (w 0x240238121080a 0x4f627a889c826f 0x48427a889d026d 0x15e40da41218012)) (q (w 0x354693888f1116 0x4fc0d080f909d2 0xf8c1138873031a 0x1df43aa81090026) (w 0x11c090877b14aa 0x38607083d90012 0x223c45c846f108d 0x3bfc29f8842826f))) (q (q (w 0xa8c16b84688313 0x37c5a4818100f6 0x201441c8b9f11f6 0x195c0be8841107e) (w 0x38409b81890c7e 0x304402380090242 0x37e09080e1026e 0x1032070c273032d)) (q (w 0x83c3b44137808e 0x3b1c2ae807b05fa 0x12ec2748d1f1692 0x20ac45888b91c2e) (w 0x6063be87211146 0x333c71e82b10f25 0x129c25684250276 0x3b1c2ae838d0786)))) (q (q (q (w 0x22b445a8e5309d2 0x18fc32b86231046 0xf520c4c77b14aa 0x63645588931036) (w 0x190411e82730e95 0x193c32487410e02 0x14b466588d109fa 0x34d416a807b031a)) (q (w 0x2d2417e82ff13e2 0x4c0c081891a3e 0x1d1435982a90212 0x1a543be872111fe) (w 0x243bd8a550c7e 0x16720c0c3d90926 0x178c21284a70742 0x13a413885cb0b9e))) (q (q (w 0x1d5445888b9108e 0x304441f41898efa 0xbf403d87688343 0x12ec66581f51d8e) (w 0x2d3462f8d691a3e 0xf643a288411076 0x68429688d111fe 0x3044004877d0e42)) (q (w 0x4dc0c0818904f6 0x124c00480470242 0x37e142804781be 0x223c44081490bc1) (w 0x231c181889d118e 0x89c22f837a8243 0x229c72a817100e2 0x23fc384817d1122))))) (q (q (q (q (w 0x22746bf88f90caa 0x11c00484f50242 0x106435f40df81be 0x1e941c6814310de) (w 0x31c74088ef1d8e 0x22ec274882f114e 0x1bb421a41219166 0x3dc22c864f08de)) (q (w 0x173c2e582fd05fe 0xc1c0fb892f0e26 0x48442482710592 0x1af435287210eaa) (w 0x22ec31f84e90efa 0x22cc46388a7105e 0x3de004804701be 0x486116857d0ab9))) (q (q (w 0x3da09bc1970e65 0x45c01840f79afe 0x21bc3e380910066 0x31c30c8bf105ae) (w 0xd1c1b08cd7118e 0x317c58687a503e2 0x22ec46084e90526 0x23fc3b188b3118e)) (q (w 0x3dc6bf877d0e42 0x11e06f80470012 0xbac2ae85af1d8d 0x193c3a0875f1b6e) (w 0x1df43aa82fd05fe 0x5402181a281bf 0xbac57381871d8e 0x1d7c6db827305da)))) (q (q (q (w 0xbf417f864f03b6 0x1df43aa88f90caa 0x16b411f89be81ef 0x14b416882d51996) (w 0x2f4136887a82e3 0x30720c0cae70d52 0x62609d85e5150a 0x319475b83b50535)) (q (w 0x23bc3ca8a5f135a 0x83452780c7000a 0x204c6af8589144e 0x6d647f86b31106) (w 0xee447780910f29 0x223c4418813018e 0x5f40da81431d0e 0x5244478c11149e))) (q (q (w 0x6d4408888a836b 0x223c44388831ce6 0x6d602380090292 0x27ba0fbca270141) (w 0x11ec11388af0306 0x23e432a88ff0d66 0x6d409d863f0d2a 0x204445941b5808e)) (q (w 0x2ca2116c8c1114e 0x162451b86390ba2 0x248c4d48344847f 0xa8e331886c850b) (w 0x2522158c3f110e1 0x28b448d817f06b6 0x5fe15182b109e6 0xd1469d80e50069)))))) (q (q (q (q (q (w 0x30c460f81c106e2 0x67c49a87e306e6 0x10644f483f51ad6 0x21b43d187c50c82) (w 0x3cc07c807100f6 0x228433188ef002a 0x228c0bf822715ce 0xe72072c88f1056)) (q (w 0x10f41b388bf13a6 0x3941bc81090716 0x1b24276820e82ff 0xbf417f8719032e) (w 0x347c5a4807b0cd6 0x1c8441588a30ab2 0xa8e31f86950efa 0x2c8411882690e95))) (q (q (w 0x1c15184f31172 0x223c45080151162 0x4241138ae701f2 0x692072c0e502fe) (w 0x8a43d1874b055a 0xd6c1a28d9b11ca 0x249a0bfc0eb012e 0x3f4436817f1c2e)) (q (w 0x1c43e282270902 0x22843d086950202 0x394423863f15ce 0x20ac45888c7111e) (w 0x6d402380091146 0xa6c002862681cb 0x2a341a283cb164e 0x28dc31c8bcf0bf6)))) (q (q (q (w 0x4da002c589047e 0x1ec17e82ff017a 0x61c1188f251bde 0x1954432886710c2) (w 0x3f647c8ae70cc6 0x35ac27185130965 0x217c430880b030e 0x1c8407f80f910ca)) (q (w 0x2b9c33187090caa 0x89c47f88f90efa 0x3f442d800509ce 0xfe454640058b46) (w 0x5fe06384e30d26 0x5fa0d2c37f1519 0x31a0bfc0710b12 0x61c038817f0772))) (q (q (w 0x23fc47c87090caa 0x24023839b000a 0x1ce0398368800b 0x5fe2c481a512a1) (w 0x2194430880b02e1 0x3c2c3318325064e 0x23fc3a286b302fa 0x156435b8187034b)) (q (w 0x394002800901fa 0x37a435440fd836a 0x17742ec82690ac6 0x11b41a284250bf6) (w 0x1afc1fa834706be 0x89c27183f9163a 0x1bd447f870908be 0x117a11fc0c711f2))))) (q (q (q (q (w 0x23e432a818700e2 0x73440888b48547 0x3e4134825b1bde 0x13cc15182271642) (w 0xaa40638007047e 0x1c447f876315ce 0x3f447c8655030e 0x2402380e5000a)) (q (w 0xbfc5a941cd836a 0x13f4665423f85fa 0xbfc16a818d074a 0xa8e68f8b4905fa) (w 0x23943de84810509 0xa1641f879b01e2 0x2c342738ae30f61 0xd6c13d8293050a))) (q (q (w 0x1c8447f8097068e 0x19540c380710efa 0xa1657380eb11f2 0xf341e781c11c19) (w 0x2dc3ed87bd05f6 0xcd407883071246 0x1acc0be883f0f36 0x13e440842ad91fe)) (q (w 0xd141a382ad161a 0x1df4390865f012e 0x23fc14980eb00e2 0xa142798a2d04f6) (w 0x3f40728005008e 0x23e432a818715ce 0x25e0da8009039a 0x89c3c581e11085)))) (q (q (q (w 0x3940028047012e 0x73447c8655036a 0x117c3d340058012 0x99412f8830812f) (w 0x7040198b71016a 0x138c0398de707f2 0x89c15d80f909be 0x31c0cf87e5012e)) (q (w 0x1c441788a702fa 0x1acc44888a1002a 0x23e432a88ff0e12 0x3941168ae701d6) (w 0x140048047036a 0x16072800506f6 0x2ab40c88baf1519 0xccc2614097888e))) (q (q (w 0xb4416a840f061a 0x345426f8885078a 0x3e41be86e70e0a 0x5403d8097044e) (w 0x218440581871cbe 0x1c2432a80eb10da 0x23e431f8ae70cc6 0x25e2d1849311fe)) (q (w 0x111c1c581d50251 0x14ba072cba50612 0x19ac6f78f250d32 0x64641588b901fb) (w 0x96c6f7823f1e49 0x23fc3b1811f110a 0x23e432a81870322 0x3941138ae701f2))))))))) (q (q (q (q (q (q (q (q (w 0x25c154825109e6 0x15640d28378812f 0x47e47c8655030e 0x30ac1348a9b0d51) (w 0x47c27983b70252 0x11ec22384a700b2 0xe2c0eb80e4823f 0x3342538059023e)) (q (w 0x3c2a02cc44708f6 0x1d8c0ca825b1022 0x19540c38f0111fe 0x3360be809711f2) (w 0x287c25383471779 0x1c447c86f5075a 0xaa40c8411f844e 0x208c07e88b48253))) (q (q (w 0x33408f81290546 0x61c02c822701f2 0x2b9c3a286550d2a 0x25c47f88f90c7e) (w 0x251c15f40598552 0x37bc4b88269005e 0xfd427988bb174a 0x1e94184841906c6)) (q (w 0x1c40438e5f10de 0x2044460402f830e 0x2b9c32a80eb005e 0x22cc46388a711f2) (w 0x6d4023800900b2 0xe9c279402f800a 0x111c4c3890f020e 0x3c411387c50902)))) (q (q (q (w 0x16607588470202 0x1f457884570a21 0x137c0be8e2b1306 0xc642a7817280fb) (w 0xd8c420887b05f6 0xf1416882d500fa 0x345426f888507f2 0x20ec40280730f1a)) (q (w 0x7dc113878b01f2 0x5403886f50e12 0x16447c8655030e 0x6d457388ff0d66) (w 0x240238005005e 0x158c31d810680e7 0x13cc25382fb074e 0x111c0508987060e))) (q (q (w 0x20ec408884280fb 0x1f4113878b1e32 0x140be805900e6 0x3ac47f86b3008e) (w 0xbc57388f90caa 0x1a0a02cc1b50012 0x1f1c4c384f3053a 0x212408080f1044e)) (q (w 0x240178ae700b2 0x1600281b5008e 0x2627183f913bd 0xbe185870b12b5) (w 0x11e13a8395030d 0x16627f84fd0c55 0x12039ca39044d 0x17ec51b40059afe))))) (q (q (q (q (w 0x25e33f893480fb 0x11ec2128f0f044d 0x1a3c31740cd8956 0x3c62058a290942) (w 0x2892002c1a90009 0x434709813905ba 0x2e9c0aa80db154a 0x175472d819b049a)) (q (w 0x1da07ec3090ee2 0x1de43787a51ce6 0x233c30582a700d9 0xb0417d89b11b56) (w 0x2cd42c58b491a3e 0x5f46fc8d171ac2 0x257a036c0050a82 0x16244a886330c02))) (q (q (w 0x1e9c6bf8e728203 0x257a083c5410202 0x1b208fc00508fe 0x982036c005020e) (w 0x41e6b08acf138e 0x1b4277806f1a2e 0x306c6b14129800a 0x15046b08a750aa2)) (q (w 0x257c23f8e7c8273 0x2a8a09cc5410272 0x119a0aaca5b1362 0x21d20b9c86f010e) (w 0x18a442f88890606 0x5540bc813b02e6 0xae46d585e3054e 0x15442b98d310b3e)))) (q (q (q (w 0x358459a8d4114ea 0x1504290834700de 0x1b427781290272 0x4a4454811f000a) (w 0x1b6002806d09de 0x13c408fc241132d 0x295c4bf4129834e 0x2b3c58d8107043a)) (q (w 0x41e2a08adb1ac2 0x133c31983830091 0x330a024c5f5020e 0x5ec35a8a5b1362) (w 0x1884160829f128a 0x552083c5f91a62 0x71408389ed1712 0xcfc59a85731a82))) (q (q (w 0x150402481291686 0x17e41718620820f 0x5ce2e98ca682ab 0x8546d58e8f16fe) (w 0x5542a882e50442 0x2b3c03b8107090e 0x15040be8d6117c2 0x41e00280490252)) (q (w 0x1dc3b2854d0e29 0x1b4024810707f2 0x3b4c3104049800a 0x29d42a885f900ef) (w 0x1403685411ac2 0x17dc03b41078092 0x1b4024810712be 0x6a024c0050a82)))))) (q (q (q (q (q (w 0x2d8a00dc69503a6 0x3fc07c887301aa 0x89c3be813f0eaa 0x190449a84de80db) (w 0x19b44ae88df01da 0x1acc35d807b0102 0x202c74387b30d62 0x1004204832710c2)) (q (w 0x306417a40d582fa 0x2a8c11583d0820f 0x12c456e412987da 0xbfc32786470856) (w 0x35416982cf0252 0x21844058e870f66 0x5f420084070812 0x121c0248b63054a))) (q (q (w 0x3454024806d000a 0x3a8401488b480db 0xd3a06ac8690b86 0x2c544fd8ac305be) (w 0x35ac4968c291862 0x5242fa80d101aa 0x1f4c61889fa81a3 0x3566b584b71852)) (q (w 0x27ea068c0d11115 0x299406a41298626 0x34416685f5195a 0x3560c2819c81a3) (w 0x121c17d88db0f65 0x354200807307f6 0x345440e8b630292 0x3c2c55b407381a2)))) (q (q (q (w 0x1bc2068c17d1182 0x3465b180d10802 0x9bc0a489610681 0x124036807301a2) (w 0xb141934049800a 0x83c06f818080db 0x13a43908a551692 0x202c433877d0ef6)) (q (w 0x14307886510c2 0x216c0a4866300e7 0x34627a85a30c46 0x178206ac1490681) (w 0x52406a8303096a 0x13cc41940d181a2 0x3562fa85eb146e 0x267c13c8477057d))) (q (q (w 0x32145fd88310c3e 0x166423a820b0b86 0x4fe23f83f918ce 0x3440a480d50f4d) (w 0x347a068c0050092 0x13a45a4820f01be 0x183c448885b1112 0x13d444188130b46)) (q (w 0x35fc443877d0e42 0x124002877b14aa 0x2fe446740d581a2 0x89c08d80f30f6e) (w 0x46e42f85f50bd6 0x5560a28141032d 0x22f208dc11b04dd 0x35408d41798c9a))))) (q (q (q (q (w 0x34606880050092 0x3b446282ff155d 0x121c3d9832519c6 0x23fc47d88a10d66) (w 0x1453288611016 0x191c1a5819481ab 0x10c00a80f906fa 0x23ec45089050962)) (q (w 0x105c0a48d6b1e7a 0x1bd437d875510e6 0x89c21688f90efa 0x356068804901aa) (w 0x204c441818b10bd 0x170a06ac0d50237 0xc0c01741818052 0xbe532818110de))) (q (q (w 0xa472188cf0f65 0x89c5728a6510de 0xbe06a8005005e 0x21bc7848e291695) (w 0x1ae42958ada830b 0x28042b982fb05be 0x21a40c2877307f6 0xbc2798b1114ca)) (q (w 0x35406880050092 0x170a017c39b0236 0x3462568049874e 0x263c25383f918dd) (w 0x30a4656855081ab 0x22a208dc2db0bea 0x6162a08df909de 0x62e2e1838f1635)))) (q (q (q (w 0x150406889571c29 0x7c4118868a81a3 0x344277886700de 0x21bc1818b570982) (w 0x305c43740d18316 0x34447f81850d66 0x346002802f0286 0x18ca0c2cd0104c5)) (q (w 0x62e2e1861b0b1e 0x163c1d3806907ad 0x306c1fc8a4b0b86 0x1a5433b89ee8323) (w 0x21c0c887c90d7a 0x140c58005005e 0x18c0e18cfe8323 0x28ec0c287590876))) (q (q (w 0xfe4525840101ae 0x218c2778b0f090e 0x18e002817d0a8e 0x144025803b1299) (w 0x10ec25689850386 0x5f472987590752 0x2c3c51d8185190e 0xbc224800510c6)) (q (w 0x14ac2a38063131e 0x13bc0178087090e 0xee00280d10322 0x18e418a81c3003d) (w 0x38d443180690b36 0x7e1fc8a4b0802 0x120c00f8b13131d 0x13bc587803b1836))))))) (q (q (q (q (q (q (w 0x5f424380870322 0x7e0688005005e 0x19bc4b6861f020d 0x7b4770813b030e) (w 0x151c0be832f0876 0x21c28489a70606 0xecc61b403b8a3a 0x35c01d8a3b0fee)) (q (w 0x229c00d874e8077 0x12e0438b470b5a 0x14ac01d80638802 0x3164197403b800a) (w 0x1a606b8759010e 0x41e4ab817d0802 0x1a64ab817d00d1 0x12c27d801b0f91))) (q (q (w 0x41c0348087030b 0xbc00f80d10076 0x5f44c283108077 0x10ec51d816c80d3) (w 0x142a384ef00d2 0x34400f803b010e 0x7c2958063005e 0x394c4fe88c080c7)) (q (w 0x2ed469c4069810e 0x12c27d801b0dbe 0x13bc04380690802 0x34400f803b00c6) (w 0x12b41d388ce8037 0x198c09d817d119a 0x3440178a73000a 0x218a00fc01b11fe)))) (q (q (q (w 0x12b45ae848b0752 0x2fc409d80d7119a 0x5e201dc66302fa 0x226c46083df01fe) (w 0x1c2401d8bf11046 0x7c113866311fe 0x34401780050036 0x163c0558baa8037)) (q (w 0x303c3e68d5b1aa2 0x7e60d83b3095a 0x91a01dc04919e9 0x20341d9801f161e) (w 0x62c4ab8c1b0076 0x166c6ad401f8de2 0x218c6f8885d0c72 0x1bc424184ef161e))) (q (q (w 0x2c3c6ad401f803e 0x15ec5218c210ac6 0x18dc31c8a6f0c06 0xc0c791886f14ee) (w 0x23fc359832505f6 0x14068801b003e 0x37144c7401b805e 0x111c2e180871856)) (q (w 0x5b40438a3e803f 0x111c5ad801f0a66 0x265a00fc0050056 0x2c3c5888247074e) (w 0xb846d5402b89e2 0x2c5c1a285d112de 0x46c04380d50d3e 0x46c613802b0a82))))) (q (q (q (q (w 0x144098403b8056 0x12b40ae8855057e 0xf341708c31127a 0x123c4fd82630ffe) (w 0x1a7c61488630e1e 0x32b4015817d0ee6 0x1672024c0050bea 0xac2fa80490672)) (q (w 0x55c40c4049800a 0x111420081848097 0x1401d8049010e 0x7e017801b003e) (w 0x111c23d8b5b1c29 0x139c6d28dd08077 0xec613830316fe 0x21bc5ab82310982))) (q (q (w 0xee01588670236 0x15cc60d852b0d71 0xfec3b98d5b05f6 0x1bc42fa8cad1852) (w 0x6c00f803b10d2 0x22ca00dc02f000a 0x242200fc893117a 0x2da200fc01f17c6)) (q (w 0x219c5fc84e902d6 0x13d43788e1f0b86 0x29543be875510ca 0x53a01dc0050ef6) (w 0x188c70f80730306 0x27c437885a309ea 0xee017803b044e 0x1d240ed8a8115cd)))) (q (q (q (w 0x1ec16982fd05fe 0x2d2468f87b30102 0x218400284870976 0x12647f86b31016) (w 0x1724392827311ad 0x1d342d482670a62 0x18e431b85730bc6 0x34d417d82fd05fe)) (q (w 0x347c148808100f6 0x21a402482270976 0x1df43a287550076 0x2194430880b11fe) (w 0x278a01dc01b0286 0x19545f8818716f6 0x4fa024c8f90dba 0xc0c7404063982e))) (q (q (w 0xfac13482f505f2 0x111c44c806309e6 0x243c1c6888c80c7 0x55c770847d068e) (w 0x1b6c3598063087e 0x19bc339866d12da 0x263c23d813b030e 0x18e0438447147e)) (q (w 0x152c50082df15b5 0x1a7c18b80dd0626 0x17d4548863709e6 0x205c326801f0092) (w 0x1c24390813b01fe 0x23fc3be866309ae 0x140438063044e 0x6e017803b0036)))))) (q (q (q (q (q (w 0x7e68f82fb07f5 0xec00d86f1000a 0x40427781388037 0x6c1cd402f8a82) (w 0x12650588b28077 0x73c40f8cc1105d 0x11fc36540638396 0x31fc4cb40698a12)) (q (w 0xd0c52c8a6c80e7 0x35649f808a81a3 0xd1206bc5e30e49 0x3fe27884331772) (w 0x281a080c1cf0495 0x11a083c26d060a 0x2b9c32a80bd0516 0x11e47c8def1e4a))) (q (q (w 0x2f604486450cb9 0xfc05d8131802a 0x157c2f18dfc8177 0x295424b84990e4a) (w 0x126c17c41398ef6 0x18fc32b826d199e 0x65c3f4894e827f 0x15e41cc813f03b6)) (q (w 0x20ec5a68c970ac2 0x7d43bd8a55100a 0xc3a09fc83f03fa 0x35f408081030246) (w 0x7ec1a68b931e4e 0x1c8431f86a50ab2 0x1c6449d41238efa 0x58c36383db069a)))) (q (q (q (w 0x25745788d1509be 0x2b940b1414391f2 0x1a62418068829f 0x2f5a0abc4eb0b9d) (w 0x28620aec99d0dd6 0x40c08041639cc2 0x5e62b9856e82d7 0x34f20c1c00d044d)) (q (w 0x3c9c0b54185812a 0x38e4278416b9726 0x8141da418789ce 0xbca0c5ca3d136e) (w 0x3ec37141919532 0x3bf44f587fc832b 0x1440087f90552 0x67e3f481da833b))) (q (q (w 0x147a02fc05f0339 0x17543b8820d19aa 0x1acc513807d0b12 0x20040ce805f11fe) (w 0x1d1c401405f800a 0x141548efd00be 0x684352860c80bf 0x1f613882a90c7e)) (q (w 0x15cc1c68e311a31 0x3b9411485690ae2 0x21cc0e489190276 0x1d5407580fb1286) (w 0x24bc3a286fb0d4a 0x23fc47c863f0efa 0x60c00682c909ea 0x4f403e819d84e2))))) (q (q (q (q (w 0x15cc0f3407d80be 0x8a432d85690112 0xad434d80150082 0xc9c0fd8995124e) (w 0x1d14359827107b2 0x18fc352869511fe 0x35f40208130827b 0x7ec4ca8927056a)) (q (w 0x1a9409e81830372 0x22c4138863f0d2a 0x1f441588a3117e 0x1f627a800507b2) (w 0x224c6848153031d 0x2c40c180fb03f6 0x724164892f01d6 0x9c431f86a51286))) (q (q (w 0x4f40ce80b0827b 0x86209ec07d00be 0x16dc599838d176e 0x1b7437a80b10306) (w 0x22c447f88f90e12 0x1f409e886d117e 0x1f627a81b300be 0x1b342f8845918a5)) (q (w 0x4f633e86790eb6 0xc8440d82ff05fa 0x13ec4f585370a72 0x17740a980a4831f) (w 0x1e143ac82691e72 0x63c0df8bb30f3e 0x1bd435986a50bc6 0x23fc31f89011222)))) (q (q (q (w 0x6e40cd83d911f2 0xaa40db80c50306 0x340c282c90c46 0x29603e805f011e) (w 0x5411e81e70111 0x19ec15a865b0e7a 0xbfc175822f0d36 0x1d1469a86950d4a)) (q (w 0x1ccc16282c30d66 0x23fc31f8d1f132a 0x20ac1ec80051692 0xaba0cec8bf1146) (w 0x8bc11585310dde 0x1ccc76483770d4a 0x54c59084e70c7e 0x3ce408882950276))) (q (q (w 0x28343b580130066 0x6dc0c28093018a 0x66c0068ead0b6e 0x22fc4588d71033a) (w 0x17c15480a51146 0x67605880a580fa 0x2c1457f845b0b09 0x14dc190818f05fe)) (q (w 0x24e46be816a834b 0x6944568be910d2 0x1acc3a286a50e42 0x1df448089110dea) (w 0xaa447c88ff0c7e 0x6740c186230592 0x5ae2ac807d014a 0x1c846be81011725)))))))) (q (q (q (q (q (w 0x1fc31f877d0d4a 0x2c40c18bdb010a 0x22fc4588d710802 0xaa4052816b10da) (w 0x51c03ec07d0ab2 0x2c66dc8910814b 0x315a080c17f07e9 0x1f603e80a5001a)) (q (w 0x2862052c3a30d05 0x1c44bd414789da 0x5ae09d82f10332 0x5ac39982eb1541) (w 0x250c15980eb0206 0x18fc48086a50a6a 0x66c45388b303f6 0x5620b5c2c90306))) (q (q (w 0x1f40b5817f8606 0x2f420b5c05f1822 0x4c3b5419d889a 0x8bc0c28a0d017a) (w 0x2654399886d00e2 0x35f43f18a2f019e 0x60c75681b10372 0x195c5cb8d7f001a)) (q (w 0x23fc31f86b30d4a 0x231c45883031ae2 0x1f40b5882b1146 0x17e00282a900be) (w 0x233a03ecbf10fdd 0xa4467416b91ca 0x72c08186c8834b 0x7ec49382b51afa)))) (q (q (q (w 0xc720dac2eb0367 0x206c6ec41c38552 0xa3c13882ff0366 0x1acc68f806d1692) (w 0x18fc352869511fe 0x21cc0e2c77d0eaa 0x227457185c3073e 0x183c2ac82a909ea)) (q (w 0x17c3be87550c46 0x172a0e6c05f003e 0x21820e7c4ff09f2 0x71427d88931902) (w 0xaa459b8055073e 0x23fc35986230c1e 0x190202ac77d0e42 0x58c45641d38206))) (q (q (w 0x73402a801e82c7 0x262202ac05f0ab2 0x79e48581cd83f6 0x262417e81f31bb1) (w 0x73440d827105fe 0x2ac1fa41ed8642 0x16ac2d483f90a56 0x1c411485690ae6)) (q (w 0x7de5718995124e 0x816179822b1bb1 0xb0c0fb881b04e2 0x7b4160831f058a) (w 0x1d1435986230ab2 0x195c352869511fe 0x1df43aa88730c7e 0x13d444e8055001a))))) (w 0xfbc05f0c1e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1805962143481282566),(2,2031647),(4,1585396276149215264),(6,1761313),(7,98967590600851),(8,657604719695413264),(13,113261978845215),(15,139104931954720),(17,118208171581585),(20,1139547610694656114),(21,9187537021628080119922),(22,10201292833),(23,76473745654668520271782003),(26,6752269527285920596103),(29,13824688159),(34,58830448975883),(35,34458333705461779046588442),(36,1135033556780073002),(37,120410281844875),(38,136355214319647),(39,626459624078972236524669714566),(41,936862535705043083),(42,9335133494415653789728),(43,9298276034508116336695),(44,208915598712892),(45,1117005969499996192),(46,9298240006267967348906),(47,136355214311479),(49,138554169499683),(50,75264524642080826546430097),(52,1121523315238363278),(53,255045873156938267499876802578),(54,175925551767584),(55,1121528813870399654),(57,1117021915708047474),(59,136905574121504),(62,927828392240480286),(65,1139543212648317135),(69,15704342561),(71,139096341536800),(75,1598832849539784776),(77,37480722275694266527842347),(80,986406528108871734),(81,12214255649),(82,1058464123825250457),(83,54710497992602620552970380),(84,7711585796857854591121),(85,9335174025161289031864),(86,1121524964504977432),(87,12765556770008574722077),(88,1139543212647456824),(91,954876934013198478),(93,23575307996205114928005135),(94,193128923104871765245213884422),(98,10200817688),(99,126456119214201),(100,3689596530865102569491),(101,70730683825116388485349511),(102,12618559319405774037071),(103,8783060814951904845046589545521170),(104,9187564045425673199823),(106,166041959538702),(107,134697892593714),(108,20605407258870378477400997210175758358),(110,9335174030109628235890),(111,492749472769627473792103531762765305020450),(112,284757342565075569891080462346),(114,8338914727846504489074),(115,136903090692231),(116,20268245034),(119,12214755382),(120,517286690279045021532131886688563240378394),(122,76473745082632192691462169),(123,168799994745464305431037859470569772417055),(126,9335038903427162947617),(127,72846451641947975134396530),(128,626472622171607642006022119566),(131,68727195131957),(132,1117024664419754118),(135,11437499287489516716063),(137,824242854582894622),(140,1612416774937829446),(141,9335174030110903165042),(142,68723167985689),(143,8892389116449197031538),(144,1630371791766306861),(145,8670483181631697444919),(146,109412029908202684592807978),(147,470969905621178990970224874893613757292559),(148,76473745420448901505458290),(150,6125540270296214935485740306743330),(151,76473450479741743960539250),(152,193128923104894284342929514506),(153,6678428504497019035787),(154,4888640140241984819134798756732961),(155,31133529438102815856803850),(156,5131915129939209256279175743225883),(158,31240980303421450062231068343233701551281568808994),(159,38884584281562564253272300882940477479),(161,2535583483127871298573956265885728),(163,108211921663782136048042039),(167,37783138171013764282368032),(168,1121520566727778418),(170,31133529438102815655583771),(171,111838699127129623132520498),(172,8120664119),(173,69823103552760289429815327),(174,9335174021861277597810),(175,69521278372140895469199390),(176,1040418382992457758),(177,886437612163939231587115917367),(178,1666395641519816759),(179,517963988618002443),(180,156547502900490542402913964823707813822470),(181,9187537008429511090318),(182,1080984316354281584),(183,62871116281940435107168392),(184,61147003124512628533347503399548428322),(185,74055082101959102592893042),(187,138549068562462),(188,1058470168655405131),(191,8389599287),(192,1139547610694738034),(193,704545),(194,8671005660219421483147),(195,111834309324524156749537335),(196,8080236920766376722459),(197,4766938253468644947840875352899718),(198,747786514374778814253882572844),(199,3813863028596215555659879890889772645871108152),(200,503670077574543242677364596996163852451846),(201,120410617405591),(202,16617114653136088087164933247317655558),(203,31133529438102815655477258),(206,542271540198940689014212157554),(207,247615512838131851835461558278),(208,1035927977974349856),(209,1823976541990764550),(210,1139547610694230130),(211,1121525515335147634),(213,9335174030106943537182),(214,127008760782983),(215,9335137983717805637662),(217,51513710379411667327777476657130389544),(218,51513710379411667327777476657130332200),(222,7583899680),(223,131952066846832),(225,1294391),(226,4665261254241644788828413138231328),(227,80273610948643),(230,1396179113316122679),(231,203417369485362),(232,91819019944070),(233,117571245938708185448857610),(234,98416089710726),(235,124804368777350),(236,34458333921648856422334498),(237,14905419600110310195234),(238,571994192244484694799332671519),(239,1040449725315358735),(240,614087779435349809391328477216),(243,93700237234039634235154465),(245,76170370127768646083420190),(246,503671078450936789591927822234962346049591),(247,194621209362531),(251,626470204098584953214395621431),(255,20267221027),(258,33800726749073294036755263019828831618927794913314),(260,1751943688038268943),(263,1612345298024603689),(265,1080977172480835616),(269,74962034712042518119530528),(271,72543223797119520225738892),(273,8855477611153751400601),(274,1117024656499859488),(275,1753174),(281,4442300837012457113568676594728993),(283,11544125578),(285,4178627026309682111730964450689056),(286,13430670897469796474912),(288,1085496717980836020),(289,539794149479631268588825968778),(290,8671010164368804855922),(291,1058470170803470504),(294,113811735502881),(295,113254932422687),(296,1139543212648259791),(301,25234964581),(302,76473708761182569325895795),(306,55315034689386229911437448),(307,2332724718724998253256490438705158),(309,126458200121478),(311,138553095569440),(318,100617327632498),(319,100067639189650),(320,4125806661722910743014263376425447106149679138),(321,98968060182643),(329,226506978885649),(333,1062978718233239690),(336,11585672299648100302898),(344,139104396075215),(347,76473450479741743759220851),(349,708177872841365307330000511008),(357,1396182408629731369),(364,9150548947442320597127),(365,9187564043223428407410),(371,9187397384748381143208),(372,139104395567159),(387,1441218405239021600),(388,14698537099),(391,47834259308566),(396,1139543210298589245),(404,1121520566324584562),(405,626472622171607635402710269984),(406,4766938251352618795489529923788832),(408,37783396492998536334180429),(411,1769969634775760968),(413,4612203982418153496602),(414,8855256894083166822423),(417,8892389116448727556303),(418,14228750536),(420,11437229047321477734422),(424,1058466322848497798),(426,12027664488512367419398),(428,9039755839675749253152),(437,138554169442336),(439,91282422794594435391340651),(450,517972787932479526),(451,138554573168781),(452,8707800064226900549777),(459,1630361895557521419),(463,14362787926),(471,138549069316129),(477,4766938251050645703121184612245618),(479,12175256457150223441930),(488,2028471244718340748745637368234018),(489,24696987749),(494,3948062653915041382432),(498,1504246261309063182),(499,1504246261309030414),(500,1504245711217672206),(503,72846303959899092554629162),(504,132506923425997),(509,139104932561010),(510,579421828606313166423944609824),(511,66528037429321),(522,9596829727),(526,1085494517279621265),(527,138555109081120),(529,716158662482206859),(531,9335174026812032729202),(532,986336149297684502),(537,8671010166568230764658),(539,1085496717511090321),(540,2535600816706752634047420825264162),(544,202317723639887),(545,134152364900451),(547,120410953375858),(549,76171477301774763587739703),(550,120410684416114),(552,963886882650996851),(565,12765664863547799822410),(566,188022327492678),(568,188022327394326),(569,6368924221690398223423438432845830),(582,307039356319764441765379637276),(604,4612167953621134778447),(605,450378656582459406),(610,68727262109756),(611,1585335794150318160),(614,124829265653053476420935767),(616,1288079523354763281),(617,12322888959833657655327),(620,1044962122311057585),(622,23623073872),(623,23623073824),(626,126039851265290379261829146),(629,194620672491619),(630,194621209395299),(631,15705333875),(632,129208120270962),(633,15705358563),(634,15436898419),(635,1414268831929294898),(640,63228495937591),(643,9335174032310597722319),(645,1747451636638908488),(669,13282160193960348811304),(670,7464223873909382567510261274869794),(680,9187564043223227007144),(681,1080992019110232232),(682,4694475664285441633123424192337446827991564322),(690,1121525514999603314),(691,1139547609016713330),(704,8892389116448727548018),(705,277331515939561726010775109666),(713,1058458625931321514),(716,1121528812594897041),(718,1139544862251368652),(719,76171514199766513923932342),(720,1135039063399170220),(730,126453501706273),(731,136349911810081),(737,16711868620),(746,10604478497),(749,134155586650226),(750,134154512908402),(757,1139547611097391218),(759,36272091640008663909163026),(760,13724936101522781667380),(762,139104933027954),(763,136905641074802),(765,139104664330354),(767,1058472916629209118),(770,1139543210299138205),(771,9335169526508390031475),(773,138554908246131),(778,1085497268072161446),(782,7564079388915934544008),(786,8855491060922825105507),(792,911200342659676513356296888399),(799,432),(800,1751918947952836614),(801,8486466158039661658246),(802,1769933346462318598),(803,1837523629186318408),(804,14315123789751604543522),(805,2332739578539273610330219106025504),(807,15089887040847405711394),(810,3514655),(811,3547451),(813,3186959),(816,3318031),(821,1823976542863245327),(826,517972787932512298),(830,14794739135668052885538),(831,3187043),(833,14430077081),(838,129207784546474),(840,1630362445917413455),(841,1085481323139809415),(842,3547439),(843,282280554095039643588122443794),(845,117276946786430853025415202),(849,8671010161618347769970),(850,3547447),(852,4026941466),(854,9187518998432672465041),(855,4612231017210392838176),(862,3547457),(863,114363102478471),(874,3318091),(876,76171182131347190535807111),(877,3481935),(878,3514703),(880,113260301500449),(881,247603725516224686323537100806),(887,30225174861921610354475014),(890,3514711),(892,172627352502283),(893,3514715),(895,80273610948709),(899,711649014735487006),(904,1134987379708313632),(905,11437373169657520209951),(907,1035908187906162790),(912,3449191),(913,3481959),(919,3383659),(921,344102),(922,3481963),(933,3355787290),(936,76171477279255118197964914),(937,3416435),(938,3449203),(947,297137346941367964621597106216),(948,2211005499581924213504224828604426),(950,1053922586415644778),(952,10604380193),(953,139104932954226),(957,416),(958,420),(959,424),(960,517970588104056911),(969,307042983687456028022492430370),(982,1441290429827317790),(986,9150666053128802877545),(1002,1010270902270517682980094640147),(1003,76171514199766512648708300),(1012,1824007879146037254),(1027,819735405792378934),(1028,139103993176252),(1031,963220717964813458814762860616),(1034,981864992377716826),(1035,1612415116274950179),(1040,129206643695786),(1042,15436406921),(1044,98968060395688),(1049,9335174021863693795442),(1051,139102516641906),(1054,1139547610761756872),(1058,202326045237327),(1062,15975330758034060361742),(1064,76171477279255116050219122),(1070,139104932561077),(1073,9335174029561348849864),(1080,139104396075212),(1081,1666451723256750181),(1083,166031557738513),(1084,1116992773615460380),(1087,75264266383184937218597068),(1102,129207784661199),(1103,9150666050924947570721),(1104,50029926801422),(1106,129207314407563),(1108,9187564043226314358990),(1115,111230473644551597720403998),(1121,103367400792108542871592982),(1122,2751725593),(1127,16711778457),(1129,71032472540144030553628787),(1130,1067469673812541582),(1131,29922832695026112912244742),(1134,62871780292669494613074056),(1137,770202407363797126),(1138,1058459725644046478),(1143,450378656582459409),(1147,15975330746489054158865),(1148,428),(1149,50029926801430),(1151,413),(1152,8121024568),(1155,131957099724814),(1156,463918595677175822),(1157,126454441230369),(1158,1080950781651853342),(1160,8121122872),(1164,8782677069862844573272115408805906),(1165,132505379938511),(1166,98967590625448),(1168,66528037625936),(1169,116562259992721),(1171,166033168457770),(1172,2515288693821595256373964144181282),(1173,129207314800774),(1175,30790016974870),(1177,113813010046991),(1178,1747451637243011144),(1183,20267753486),(1186,21475860536),(1192,1139543212648366288),(1196,11807033228536776048672),(1198,3514721),(1203,1540294300586926150),(1204,1666430276136091730),(1206,3416379),(1208,1134987379708313724),(1210,120410416455834),(1212,3481903),(1214,623997044287575753677314777203),(1216,55616380669045303061651592),(1219,1017933926738870386),(1220,1396179110161997862),(1225,86871887839262),(1226,6912663566),(1230,1139547610090455154),(1231,1121511768218574962),(1232,8523382166934332252302),(1233,3416411),(1238,1139543210634641553),(1240,16912711741),(1241,126454307012669),(1243,1040455772025569414),(1244,8633787858466026315806),(1246,127558851551271),(1250,9003029041347177382002),(1254,75264524642103368145567896),(1256,3481969),(1258,98967590600871),(1259,11142950439680048193591),(1262,120410080493651),(1264,64987400504012844940984455),(1266,1035947773277192231),(1269,66528037625912),(1272,2147737614),(1274,9298275992726473170974),(1281,129758144512172),(1283,7181140018),(1284,136349642858551),(1285,8389017642),(1286,5866771764703640297614),(1287,810742502202261534),(1288,213862662881379),(1289,1139543211104600252),(1290,8523413693231168536710),(1291,119857371365409),(1292,1612345298024710199),(1293,4612172457768705671194),(1294,129207784136843),(1296,129207784038539),(1297,96723363845204846253522976),(1300,128653464518689),(1303,491576),(1304,16980476021),(1305,517944196536213526),(1307,139104597450987),(1310,129207784521866),(1318,16980476085),(1320,75264229273503114548084790),(1322,3416427),(1323,15503794342),(1324,9187564045424532250829),(1326,12323560061603440197706),(1328,16980082797),(1331,8389484599),(1332,1080963973845483571),(1333,8707845090874372104222),(1334,129207314800844),(1337,226506979270688),(1338,1085494517749325969),(1339,139104932765884),(1340,14020088508102268911676),(1341,1080983764852793371),(1342,6493965560761608634401),(1350,9150670557827942711496),(1351,1121528814205788361),(1352,1139547611097555058),(1359,1139547610761625714),(1360,3689619060958806884358),(1363,517964540790104090),(1364,1121528813870309583),(1365,199027511287915),(1370,68727597850680),(1373,15168348274),(1374,68725584314442),(1375,8671014676762847412338),(1384,226507515756569),(1386,1085496718316396658),(1388,138548129792033),(1389,1139547610493157490),(1393,1139539913509298381),(1394,8389353504),(1395,17594266632214),(1400,193519348686880),(1401,126455716831366),(1403,563016481593065532),(1404,1855551773738754108),(1406,1062978718233100426),(1407,7584055375),(1408,1040455773166624934),(1409,8486466158589753508040),(1410,202317723697231),(1412,13356005721448725045327),(1415,1121523315976364201),(1416,1121520564311597170),(1419,8560329705974331457736),(1424,8338910223695174844530),(1425,9187442435589269823671),(1426,63228026216470),(1431,1116979579207491614),(1432,623994324019996184319509495980),(1433,12322934004626561294410),(1434,1121528814205984976),(1435,175925551693849),(1436,8486488679886492393677),(1442,1585329197416046624),(1444,458784),(1446,8634112154473641828406),(1448,1711436585662898236),(1451,9187564043219535364128),(1456,9335174026812368273522),(1463,1080977170870444062),(1465,119857237147681),(1466,13577366650333239771215),(1467,9335174029561348923596),(1472,176478864892002),(1479,745501),(1481,13208332681419566997559),(1484,136901412724822),(1485,1085494518957662409),(1486,1441290434659532832),(1488,1058466323318284403),(1490,1017933924591100018),(1491,711649014735487009),(1492,9335174026808475754610),(1494,1058472920723611762),(1497,131951865233441),(1499,120410080534685),(1500,1085496717980950733),(1503,1085481323139948679),(1507,8892371075658583056529),(1510,1441288232415461408),(1514,1139543211507310793),(1516,986405980031524979),(1519,981868287690743863),(1523,9298280537012527595635),(1524,1080990366620844071),(1528,7583948832),(1529,139104596959389),(1531,1044962122311057576),(1532,139104597450957),(1533,1085496718383489169),(1536,172630506700850),(1538,1058470171004977307),(1539,1121523315976560841),(1540,262473514573395310948597170186),(1541,1044962122311319758),(1544,8120623136),(1547,21475860512),(1549,1139547610493149365),(1551,139104395567261),(1552,139103992914077),(1555,1135039612953878729),(1556,139104932438130),(1557,130306826453197),(1560,139100368904306),(1561,124806650757288),(1564,120410080518283),(1566,1035945575999725770),(1569,767614100285683726121861111835),(1572,136350046027809),(1573,9187537018878160076914),(1581,1139544861982433437),(1582,72845455256526777952116872),(1586,139104396075196),(1589,1058460275534078091),(1593,1058460275534569670),(1596,32989040082969),(1598,136351656902688),(1601,10670751777),(1602,9187564045424129581225),(1604,7261726632732959085979889155498082),(1605,450585),(1606,262173),(1609,70729761325728686972256298),(1611,517973337956999210),(1614,1121528813870096557),(1622,1121530463137489065),(1626,9150666051479267508390),(1629,1139547611097333965),(1630,9187564044872695849074),(1634,109416420787265219813277726),(1635,6715331001493094449206),(1642,8892141388778314014750),(1645,29),(1647,65893393865431817148006538),(1648,1139544859902058653),(1650,819754099772031030),(1651,1121528812259319953),(1653,517967839459205205),(1661,1121528814205984944),(1664,16979992749),(1666,63225945579546),(1667,63229099696154),(1668,126454307012641),(1674,655392),(1675,1712160),(1679,491552),(1683,199018853261410),(1684,1135026963468754974),(1688,136904768463029),(1690,226506979254304),(1693,1116991675178483832),(1695,13355924648408021327914),(1697,1058470171139219594),(1701,166030081343529),(1702,8486430102296889712670),(1703,1396179110161997846),(1706,12215091254),(1710,1035941176207327271),(1712,1121528813870252205),(1713,9187564043226314096808),(1716,128655074705451),(1717,753696),(1724,911233885738926308899611574316),(1726,1396163716931960851),(1727,1024032),(1729,13577943183103957262397),(1730,1630371792169033826),(1736,120410886193267),(1738,11143157534889733341224),(1740,6125540270295956658545212006924322),(1741,1139539912234213546),(1744,129207314800787),(1749,1121530463808970936),(1754,8671005660219421368459),(1766,1058466322848145565),(1769,819742001720664094),(1772,4125806661722910743014263376384913609589063714),(1773,33798608172834084806772845579529702251787645681698),(1778,753744),(1779,1135026962529230864),(1783,7181058074),(1784,1548320),(1788,1139543212648366112),(1792,74962293110617624653537429),(1796,1135007167762841632),(1803,136355146301483),(1807,139104396075234),(1810,206716307046455),(1813,1117005969499996217),(1815,1121530463137374361),(1816,12765664862997775466522),(1818,1080962878159519856),(1822,172630640795674),(1833,131957099724843),(1834,86447494243330724112629774),(1836,131951596797985),(1837,10604445729),(1841,31339772796970),(1845,7584153680),(1847,8671005666816961405067),(1849,1135026961186545691),(1856,138554169589803),(1865,1040455771018895529),(1871,1360215740929785870),(1874,12322934004626561294350),(1875,131953677172766),(1876,343),(1878,136349106503713),(1886,72845344589573134576918664),(1891,58830449360938),(1896,56630687948822),(1897,1515552),(1898,936862535235395729),(1901,8389492828),(1906,63225609928730),(1907,8121024567),(1911,139103993348269),(1915,131951999451169),(1917,846763601700159521),(1918,1116992773749678110),(1919,1117024661197946937),(1927,1540287703248683087),(1932,8486322015906839584791),(1938,7181139994),(1940,1368106),(1943,10470228001),(1944,166033437286455),(1947,9187564045975429071030),(1950,12765664862997775466527)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400002 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad427280bb1099 0x222c0be81b91afa 0x3bdc4118be914d2 0x13d444e887303ee) (w 0x18fc352877b0552 0x60c006877d0eaa 0x31205dc3d900aa 0x2b6c46782c101ea)) (q (w 0x233c06240f58306 0xa4105c1b703ef 0xa602a805f0176 0x73c15a81d30c91) (w 0xb0c1388d7d0456 0x1040e581cd058a 0x2ee0fd8995124e 0xc7c16282c30409))) (q (q (w 0x206c449827103da 0x17c30785590176 0x23fc35981830c46 0x18fc32b86a50d2a) (w 0x2ee02a877d0eaa 0x5f46be81b90179 0x1b8440583530082 0x2e4c50c8995124e)) (q (w 0x18fc352869503f6 0x1060c1877d0e42 0x219458285730ee5 0x139c47f87450082) (w 0x58c02f82a9084e 0xa405d842709ce 0x1df439080550306 0x1902014c05f0552)))) (q (q (q (w 0x26546be82b5002a 0x8ac6ec864903f6 0xb0c37c82f30396 0x60c0f6831f058a) (w 0xd4200ac271039e 0x1f1a02ac3ad0db2 0x35fc59b81c51732 0x23fc359860f0552)) (q (w 0x9c43be8755039e 0x17c2ac80290177 0x17c2ac80ba82c7 0x3b6c114817883a7) (w 0x5246948a0b157a 0x60c50b842d0676 0x3bea0a4c271075e 0x4ec2b4805d070e))) (q (q (w 0xc0c5058d050452 0x13d40148271075e 0x1acc00a405d82c6 0x18fc32b86a511fe) (w 0x24620bcc77d0eaa 0x7b60c180eb01f6 0x190438d843102ad 0x7e40abc64f0c92)) (q (w 0xad416282c303f6 0x8ac09d81ed125e 0x282c68286f90396 0x9c40e781790606) (w 0x1a9432b875500ba 0x58c0c1863f0efa 0x17602f860f0ab2 0x35f408186f90c81))))) (q (q (q (q (w 0x21ba0b1c69b056a 0x26520bcc8c117e2 0x22cc102ca191266 0x305c106c77d0e42) (w 0xa444e83ad09ce 0x5e210ac8ff0d66 0xa410a81799afe 0xe7c052820c842b)) (q (w 0xbac33f81b309da 0x1b434d82c30f8e 0x9545a48b371a3e 0x20bc45388b303f6) (w 0x23fc35985590552 0x35fc31f86a50d2a 0xe7c0118de6814b 0x48c5a287e500f2))) (q (q (w 0x21bc4488b8f132a 0x1c2415488b31182 0x8540528d7f11fe 0x1e60e1805d0052) (w 0xd1c1fb80911255 0x22741d684e70a32 0x4c41a480f08123 0x9544ca8229045e)) (q (w 0x6a477b8d290fce 0x7ec6be8771013e 0xebc1818a170306 0x7ec09186e10122) (w 0x174014890b0ee2 0x23fc3b780790306 0x1bec31f86a50d2a 0x2463be872111f2)))) (q (q (q (w 0x2963be87210409 0x139c0528dcd1a11 0x24403c889d075a 0x22cc091886e814b) (w 0x1a6c508804081e3 0x7ec0918a2f1016 0x16431f86950ab2 0x60c05280f10606)) (q (w 0x1dbc014805d00f2 0x3ec238404191fe 0x15fc16280cf0ece 0x2c1419084c70b5a) (w 0x206c45688650802 0x3c418180590082 0x174014860f014a 0x1c2435980790306))) (q (q (w 0x195c47f876f0e8a 0x17c47c86f50c7e 0x2f400989708083 0x1f946be822f141a) (w 0x249c4ca8093005a 0x22445c781b903f6 0x60c41788b315b2 0x5f431f86a50d2a)) (q (w 0x640a3402d87b2 0x8bc34d80bd0cfe 0x28bc49389950396 0x1a540c181fb1afa) (w 0x1df4390863f0d4a 0x24c0b5401982fa 0x6dc06280190b6a 0x1641ec85590372)))))) (q (q (q (q (q (w 0x340c2802d0606 0x17401488ff0ede 0x104048805f00f2 0x15640918018805b) (w 0x12d426e40a58306 0x22b444388650802 0x16438481b9014a 0x3c447f876f0606)) (q (w 0xa40488041005a 0xa603c818300ba 0x40c320822f02cd 0x1f1c243839f1afa) (w 0x262415a869b058e 0x20bc459889103f6 0x18fc35286950552 0x1df43aa8271039e))) (q (q (w 0xa3c16281b4805b 0x1a5468f8b49124e 0x1061cf863f0d4a 0x21c445388b30b86) (w 0x17c01483f10552 0x13d40a4405d9afe 0x1741f8820a80f3 0x233a02ec05f0052)) (q (w 0x322c3e340919772 0x2b943f941239afe 0x1a6a0a3c8030263 0x24244c48d7d0412) (w 0x21bc41788b303f6 0x13d470f81d282cf 0x7ec6be416b8052 0x242c37087e7019e)))) (q (q (q (w 0x18fc32b86a503ce 0x1d5413881cf0306 0xf946ae41b38efa 0x3b6c15a84db04a6) (w 0x15a409d857303da 0xc0c0e582291a0a 0x28f41c681671416 0x9c40e781b3114a)) (q (w 0x18fc35286950552 0x1df43aa88f90dba 0x13d470f81a90306 0x59e0b5802900ba) (w 0xb0c0fc819f13c9 0x7b46a782b5058a 0x72c1158d050276 0x9c40168a0b0606))) (q (q (w 0xaa40b3807910e6 0x1df43aa863f0d4a 0x13d470f816b001a 0x11f2016c05f0052) (w 0x139c50c83470326 0x1df43908987088e 0x1ef203cc2a9063a 0x1e4459811d090e)) (q (w 0x159412085c280f3 0x29741f08994823b 0x286405787e50046 0x22cc448811d09ce) (w 0x23e437d86dd10de 0x35fc0c0877d0e42 0xaa40c08079063a 0x17c02e802d0052))))) (q (q (q (q (w 0x1746bf80f080f3 0xaa403c839f005a 0x16246f88a9e80f3 0xb402f802900f2) (w 0x218400c886480f3 0x17c54880288033 0x106c1c440af805a 0x476467858b074e)) (q (w 0x33c000814b1541 0x4744438a2f058a 0x29440b85b51a12 0x6dc0dc80c50032) (w 0x1c8431f86570ab2 0xc0c02c81830efa 0x2bc07888ff0ede 0xb418e80790306))) (q (q (w 0x174014805f0552 0x661898a0e8003 0xa60588ab51005 0x94c0d1803f1dc9) (w 0x2624165884d03b6 0x40c07d82ff05fa 0x24bc0c18a2f0d4a 0x1fd45a482710c7e)) (q (w 0xaa44008dd30fce 0xb0c17f8554805b 0x35fc68f877d058a 0x304441588a31692) (w 0x9c400085090ab2 0x3b94129884c80b3 0x73c0e489190276 0x1d5407580fb1312)))) (q (q (q (w 0x18fc3be892f0d4a 0xb402ec2710306 0xb2402c8001009a 0x1e635e894480bf) (w 0x13ac0d184310b9d 0x192415a867f03f2 0x4ec11581ed03b6 0x1d5435482f30df2)) (q (w 0xb1416186a50cae 0x17431f877d063e 0x17c41588a304e2 0x156401680590306) (w 0xb6000804d0a12 0xad2026ccdb0fc5 0x55a02cc10303f2 0x1e4401405f8456))) (q (q (w 0x26da052c63f00ba 0x3ac0888471068e 0xbfc494853c815f 0x347c3a28d350163) (w 0x22fc451882b11fe 0x30445a482c50586 0x387c31185090ab2 0x33e000802d09e2)) (q (w 0x33c078cc11083d 0x79413f8850819f 0x1d442a1844d17ee 0x3fe278843301fe) (w 0xb4067800d00e5 0x1ce2e1802d8002 0xc4c467858f0c69 0x229414d40cf8c06))))))) (q (q (q (q (q (q (w 0x40e2c783a70c72 0x233c17d8c790f81 0x151c2d4834514ee 0x1d141548bf70a56) (w 0x1524605411191fe 0x20f42b98110823b 0x227408e8bf70a8e 0x446000802d0552)) (q (w 0x1ecc3e086311499 0x1d1416082c70c6e 0x233c53688ff1692 0x1cc0888c330c06) (w 0x47601681c30206 0x9c42e585e300ed 0x15243be875500ef 0x18820b3c001005a))) (q (q (w 0x172c2a385e305ce 0x7a42c88271107a 0x1df40b38755023a 0x40c039811109ce) (w 0xb400081c30552 0x40e2c785c280e7 0x40e0818eef1405 0x222c467833d1649)) (q (w 0xaa45fb852b0b52 0x2aa088c8ff0e8a 0x15242918521042e 0x4742b98110823b) (w 0xb4088ca030b1e 0x3bbc154839f0002 0x40e039802d0206 0x163c1388a310b95)))) (q (q (q (w 0xb43be87550b86 0x2f7c5a4416789ce 0x59c1cf8187119e 0xaa403981030002) (w 0x5ae016877d0eaa 0x2934619854900ed 0x1df43aa816b0b1e 0x40c016800109ce)) (q (w 0x2d240368dda80ef 0x156413881871026 0x1acc3aa88730a12 0x183c00088ff0efa) (w 0xaa41cf8623005a 0x40c0b380770472 0x15046fc407380e6 0x1ce000802d00e6))) (q (q (w 0x2ecc72c80cf1c69 0x1d1477785730b52 0x14ac2a388ff107a 0x345d0811d17ee) (w 0x4088818280ef 0xaa403b8eef005a 0x1de0398001005a 0x345d0820b0059)) (q (w 0x61c5b940cf80e6 0x2fca081c1830002 0x1d540b241118c06 0x164462d411d8efa) (w 0x4742f18e2f1866 0x40c08881b7018a 0x139c3be8755019e 0x1cc000802d00ee))))) (q (q (q (q (w 0x22a4273811c80ef 0x254431985e30a0e 0x3403b85410b12 0x1ce000802d00e6) (w 0x1cc03bc5a11405 0x3442e188a8819f 0x33e000802d019e 0x33c1d38c050959)) (q (w 0x173c09d89dc819f 0x1df43aa82711dca 0xc241d68afc8207 0xb0c16281908223) (w 0x18fc32b805d063e 0x10c4138877d0eaa 0x9c40bc80590b9e 0x1a943aa831d0222))) (q (q (w 0x1684273863f0efa 0x1cc06785c3073e 0x347a088c2a9005a 0x119405489b11e5e) (w 0xd146198d31119e 0x33ec1c1842104be 0x4440688541166a 0x40168073019e)) (q (w 0x2a42b18d908153 0x2a6067802d0b86 0x139c2b682290205 0x40e05483a7019e) (w 0x40c61584250a01 0x2a605480cf09ce 0x60c0a48187142d 0xa02067c77d0eaa)))) (q (q (q (w 0x2d2468f806d0586 0x9c40e7882f0207 0x1d541378ae50223 0x156447f877d0d66) (w 0xb4000860f0a12 0x33c000411d80e6 0x72c02f40cf80e6 0xb0c16282f30df2)) (q (w 0x1640e780a5063e 0x1df435286570eaa 0x5f413881830c7e 0x14242ac811d019e) (w 0x44202fc0730002 0x428485591afe 0x23fc35980730c1e 0x33e016877d0eaa))) (q (q (w 0x2d5a02fc0a900bd 0x72c0ab40a9896a 0x16437c81cf05e6 0x1d5418f82c3058a) (w 0x1df405286a50cae 0x60c2ac81a90c7e 0x8e4039850904e2 0x17e00080cf00be)) (q (w 0x1b469a82fd0161 0x229c4608d1f1692 0x23fc3a286b3105e 0x183c28485591afe) (w 0xaa4000802d16c2 0x350c1a2407380be 0x1da058c00b0652 0x9fc22781e9067e)))))) (q (q (q (q (q (w 0x301c05886a31642 0x1562788b6100aa 0x151c55f81e300ed 0x229451e83a7068a) (w 0x1de2788b610866 0x9fc19f81e91661 0x13c43518b21089e 0x1c005818a819f)) (q (w 0xc72067c4f1019e 0x3402a80cf00ee 0x40168b6100e6 0x47a039c05f0552) (w 0x17c2788073034e 0x22b2000c001005a 0x144fa402d8c4a 0x1acc18382a080bf))) (q (q (w 0x431f865711fe 0x7145cc407384e2 0x9c40e782a90f7e 0x183c000877d0eaa) (w 0x1acc6088b371172 0x14f203bc00111fe 0x22b40d08b4914c2 0xbec17e82ff1e62)) (q (w 0x1dc1188a0703fe 0x23fc3a282a904e2 0x1de311863f0d2a 0x22ac00a82c90399) (w 0x195c35288ff0d66 0x43be87550c7e 0x3c6200ac0770c46 0x28cc0ff813b03da)))) (q (q (q (w 0x541188d071e62 0x1dc0c18271039e 0x1d5431f86950552 0x2ec51140158efa) (w 0x447f86b30552 0x3cc40244077802a 0x60a024c2710462 0x1e418181fb02c6)) (q (w 0x207c45d88ab00ee 0x5413881cf0092 0x1a5435286570eaa 0x56000863f0efa) (w 0x2682024cbd910c5 0x72c0ff40778912 0x2ee4ba886280f3 0x2be0cc80af073d))) (q (q (w 0x1c40dd805b1602 0x2f3443c8a7303e2 0x1acc1938255127e 0x1a5447c86f511fe) (w 0xaa468f83010c7e 0x341c09d82250462 0x1acc27782a912b2 0x1acc081405b91fe)) (q (w 0x1d5413881cf11fe 0x18fc34a80790efa 0x30c06b8634819f 0x7e401f85730c82) (w 0x95449f86490a7a 0x1d14359806d064e 0x1df43aa81cf11fe 0x8c431f869500f2))))) (q (q (q (q (w 0xbfc17e82fb1a0e 0x35aa061c271140e 0x301c05d888b0272 0x12aa05dc13b09de) (w 0x11aa06bca7708a2 0x35c44583930272 0x21dc3cf8023073e 0x1f7c0df80bb10d2)) (q (w 0x4ec17d83010186 0x33c1188d07140e 0x1424154805b0c1e 0x23e437d863f0d2a) (w 0x400a862304e2 0x88c057405b8386 0x29cc091886f0376 0x1bd400a84ef0552))) (q (q (w 0x195c27b81c311f2 0x23fc4608d070276 0x8c4505893f00e2 0x1a5402d836b04e2) (w 0x114200ac0010c7e 0x12ac0ba846101b6 0x3ec0f986e280b7 0x28cc12a82fd05fe)) (q (w 0x8c46838a07007e 0x73c34a808b01aa 0x9c402c877d0eaa 0x60c000863f0d4a) (w 0x18fc34a8079002a 0x57414b885c802b 0x5415480af933a 0x1ed477388b88177)))) (q (q (q (w 0x18fc34a8c1113ae 0x360c0c740c38002 0xb2448883210bc6 0x188c00a89d71c4a) (w 0x23fc3b187450d66 0x23e437a863f0d2a 0x4061808b0306 0x33c79888ac819f)) (q (w 0x18fc34a80c30116 0x1fa43b440c38002 0x7bc6f7821b008a 0x76c38d81f90556) (w 0x193c53982550a7a 0x228c70b82c305fe 0x2d2468f895900da 0x1d1434a80791822))) (q (q (w 0xaa447f863f0d66 0x30c28480150002 0x16946f24045844a 0x7bc2f88d2708b6) (w 0x192433e867f0eb6 0x14e448882fd05fe 0x1f9c3fa8e250642 0x1acc1548c491dfa)) (q (w 0x1dec52a88ff0ec6 0xcfc1e688d480db 0x24e049859d0c66 0x1a442af83910919) (w 0x3ec10440cf8462 0x364285893f01b7 0x14dc22d80cf0aee 0x18fc34a89011222)))))))) (q (q (q (q (q (q (q (w 0x4f2067c77b14aa 0x389412d89110a6e 0x23e437a88ff0ec6 0x8c412a81f30592) (w 0xbfc17e863f0d2a 0x23fc35982c90642 0x11040678afe81b3 0x33e06c88ff0e8a)) (q (w 0x1e416483210602 0x1acc0c185090c46 0x22c31f869511fe 0x22469f888e81b3) (w 0x15841c68043176e 0x192438d865b03de 0x228c17e82ff0c9e 0xaac60040fb9056))) (q (q (w 0x7cc0fc80fb0642 0x16dc12a81b9127e 0x2954118806d01b2 0x1dec35986950cae) (w 0x1431188ff0c7e 0x22c00a80c30a12 0x24ba036c001008a 0x30e377864901b6)) (q (w 0x1fc0f982fd05fe 0x241c3998a2f010a 0x24442f1809310d2 0x1ff40dc879f1ca6) (w 0x208c44d88bf1dfe 0x4022818300da 0x7a022c2a9000a 0xc82036c045002a)))) (q (q (q (w 0x2a7c17d8c011cc6 0x195c52a8d270ae6 0x23fc31f877b0d66 0x139c036808b0462) (w 0x5400080450176 0xaa42258b48808b 0x22ca036c001008a 0x402b89eb14ce)) (q (w 0x23040bf88be8127 0x4154844b0126 0x4022806d0116 0x15c53380ce8127) (w 0x1e4154844b0306 0x14240d8863f0d2a 0x114000808b0126 0x230202bc06d002a))) (q (q (w 0x1b4045805714ce 0x22ca02bc001008a 0x24e45d806d9e62 0x11431f86951afe) (w 0xefc68a40bb8002 0x1d2c2b0803f0fd2 0x19fc0fc82ab03de 0x76c32482550daa)) (q (w 0x22ec4538e81127e 0x29cc17e82ff058a 0x2d246bf869514aa 0x18fc3bd80631a3e) (w 0x4022801511fe 0x22d200ac0bb0a12 0x11400a88c114ce 0x52c06440158002))))) (q (q (q (q (w 0xf421180bd01d6 0x1dc44880cb12e2 0x1c450688a707b2 0xbf40ca892e807b) (w 0x15e423986ef063e 0xf44378b0500fe 0x3cc40f981f91166 0x2b643f2825501aa)) (q (w 0x8c445388c1075e 0x195c47f87450116 0x60c31f869500f2 0x6e4000804500ae) (w 0x6dc06281b10352 0x40458a67002a 0x2aac2914015802a 0xfe1ae8344807b))) (q (q (w 0x18fc34a89d71171 0x38aa022c001011e 0x21dc63e893f03be 0x1a5401187a31692) (w 0x1fa444740578c7e 0xb140dd805b03b6 0xe7c02c8b491412 0xbfc17e813b00ae)) (q (w 0x1cc1388d0705f6 0x22e445181c30552 0x18fc3528e171056 0x15e0228001011e) (w 0x1ccc50981f114ad 0x1acc19282fb106e 0x23c70b805711fe 0x13402280150002)))) (q (q (q (w 0x237438b4045811e 0x284c506838106be 0x1ef403884191daa 0x3cc449f8c8b0b6a) (w 0x66c0ac82fb106e 0xb2402e863f0d2a 0x11404580150386 0x7cc061404d8002)) (q (w 0x224c432801700fe 0x3cc449f87331036 0x60c0ac82ff05fa 0x8c431f86950592) (w 0x3cc44d940578116 0x1a5402b8159009a 0x4022808b0c7e 0x349c1348442809b))) (q (q (w 0x18cc17d8573140e 0xf430a40578c6e 0x1ccc50981f10a86 0x29540ac82fb106e) (w 0x17404582310ef6 0x540e182c9009a 0x275a01ec001008a 0x281a026c63f0d2a)) (q (w 0x1741388059863e 0x18e6188d3a80b7 0x26b41a285fb00ad 0x97c0314073883a) (w 0x16dc026805b00e6 0x1dec52a803d1d5a 0xba400080450116 0x273201ec1c3002a)))))) (q (q (q (q (q (w 0x165410b88cf0b86 0x148c79b8d6309b2 0x3b4c56d40458a82 0x1162a0804509de) (w 0x3cc40878b990f7d 0x1a9434a82a903f6 0x235c06f404d8c7e 0x310c17f81f91036)) (q (w 0x37bc5038141028a 0x183c02688ab0462 0x295431f86a50d2a 0x1d5413881cf0ef6) (w 0x121c020404d8efa 0x1a541548f310f7e 0x1d5413881cf0c7e 0x221a020c2c70efa))) (q (q (w 0x1fa408a810b01ae 0x6ec03880170332 0x26cc0ed893f0e66 0x281c09d82fb05fe) (w 0x206c3de82311bde 0x1340d580411156 0x2d2416182c7058a 0x168c0008271039e)) (q (w 0x18fc34a82e90c46 0xf400a877d0eaa 0x415484f3015e 0x41548045007a) (w 0x6aa020c03d002a 0x54174871300ba 0x60c01e863f0d4a 0x9c402c82710082)))) (q (q (q (w 0x11602080010116 0x415484f3015e 0x2fe407a404d807a 0x1342a080450bea) (w 0xf600a803d0082 0xf431f86950125 0x2ce43eb40418002 0x35fc02040459236)) (q (w 0x13657288888083 0x1a540458a6700d9 0x104000803d0c7e 0x1160a880448083) (w 0x1cca02cc03d01e1 0xccc2f8405b83e6 0x193c396875f0a76 0x16c51782ff05fa))) (q (q (w 0x20bc4538e250c2e 0x8c416488ff0ec6 0x168c16480a514ce 0x5400280410a12) (w 0x164000808b007a 0x16c53388c680b7 0x164000803d0116 0xbfc3c98d2680b3)) (q (w 0x35fc68f88bb105e 0x309c2fb8345077a 0xb0416182c51b56 0x168c3bd8a551692) (w 0x542cf84ef09ce 0x1641548041007a 0x106c0fb405b8002 0x2cd45338ad9036e))))) (q (q (q (q (w 0x1dec52a8d270ae6 0x167c273805b0116 0x401e80150552 0x1ba000c0590082) (w 0x212200ac1d703a2 0x106000803d9afe 0x3ba02cce091071 0xcfc5bb405b8002)) (q (w 0x18e12680c680bb 0x2d2447f874502e1 0x20fc036cd7f1a3e 0x20ec0518843108e) (w 0x1de2ac8001100a 0x1f9c3fa806d0ff1 0xc6c00287fd1002 0x2002036c0770ab2))) (q (q (w 0x22e002806380c6 0x1dc18d807700da 0x10c33a81e080db 0x24fc33082930112) (w 0xbf417f869503b6 0x23fc31f81fd03ea 0x210468f8d7f0e66 0x28c4218d69107e)) (q (w 0xf6400088051076 0xb6203bc06d000a 0x2784323803108aa 0x24340de8033022e) (w 0x24fc2bb80710212 0x1a542d4864f03e2 0x2cbc16a87330e8a 0x14b449082fd05fe)))) (q (q (q (w 0x2d2411888ff0c7e 0x1fd43fd87f91a3e 0x143fe88010fce 0x1dc18d807700da) (w 0xc418d80628063 0x34a2018c00500ee 0x137c00483f90202 0xc447c895d1a2a)) (q (w 0x5cc31a4009800a 0x387c2c482fb09ea 0x2d2440182c11a3e 0x240128027182e) (w 0xc406388ff0d66 0x1400087eb1002 0x157c2b98a8c8013 0x34541fc86bf071a))) (q (q (w 0x1dec52a8693004b 0x1fac4008031018e 0x243fd82310002 0x1c474f4063800a) (w 0x18fc34a800900c6 0x6ec63e4009800a 0x18e0008cc70332 0x18c3e783010649)) (q (w 0x18e47f86b30002 0x1ebc2388115073d 0xfe41fa8ad1068e 0x1bd447f88471a2a) (w 0x2403180eb11f2 0x8bc0cb40638002 0xbfc05c825704b2 0x254192880705fa))))))) (q (q (q (q (q (q (w 0x1acc34a806300e2 0x20ec00488ff0c7e 0x2122031c001107e 0xc9460b82fb18ca) (w 0x2102036c8ff0d66 0x2efc0368d69004a 0x43bd806314aa 0x2418d80090062)) (q (w 0x2404580a28013 0x464140258002 0x2600480250063 0x16a473583c70479) (w 0x1d0427585cb0c22 0x366432782eb0e36 0x1acc3a286950eaa 0x1df417e82ff05aa))) (q (q (w 0x347c5a488ff0c7e 0x34a418186ae804b 0x17fc15b83431006 0x29ac1ac8a3680c7) (w 0x139c195842d0c96 0xf6470f858904a2 0x943fe8063044e 0x1f9c3fa85590bfe)) (q (w 0x2440080010a12 0xcb46944063800a 0x18c40183030d5e 0x1fac40080090bfe) (w 0x4b2031c0050002 0x347c5a4869505fa 0x1de284806d8c7e 0x1fec11887f50fce)))) (q (q (q (w 0x14004800100c6 0x1fcc407850a80c7 0x24ac22a83c90a6e 0x248c2d58de51cd6) (w 0x1bd43fa83d907f2 0x22e47f874511f2 0x19a412b822f0005 0x741fa810500e2)) (q (w 0x1fcc5928967068e 0x31ac38380b91b42 0x9343b8812b0116 0x1f9c40085091cb6) (w 0x1bd400485ff0306 0x18c31f869511f2 0x7600280010fd6 0x2be2045c25d0ba9))) (q (q (w 0x34a402f8303099a 0x10dc3f9808b1006 0x396c3b88419178e 0x18c0c180010fd6) (w 0x743fe80090bfe 0xfe4735401d800a 0x3a4c01b852b016a 0xcda047ccb50a46)) (q (w 0x115432e8e6b0a6e 0xfcc05b808907f2 0x349c1c680430786 0x27c04784e71d8e) (w 0x20041ec8e5b0ee2 0x1dec52a819b0fea 0x95400b807103e2 0x18fc34a82310ffa))))) (q (q (q (q (w 0x18fc34a80091d3e 0x1fac031801d0ff6 0xdba021c0050002 0x2262778967068e) (w 0x2240398c3119a9 0x1bd40c180fd0fe6 0x295431f869511f2 0x10642ea87fb0ef6)) (q (w 0x2243f9408f8ee2 0x23e437a8183026a 0x743fd863f0d2a 0x1dc420c80010fd6) (w 0x14004804300c6 0x1c1c089819c8127 0xb543d640958612 0x3b6c146857d0d2e))) (q (q (w 0x2543f98d29098a 0x9a409d80c10126 0x200c1818a0b1e4a 0x396c2ea824d011e) (w 0x8c43fa88010012 0x743fd88ff0d66 0x1400087eb00c6 0x2014012401d8086)) (q (w 0xf42012c0011076 0x8ac17e82d5078a 0x2d240de8d151ad6 0x2eb441c806d1a3e) (w 0x20142ac8509004a 0x210c42380011076 0x72012c0090002 0x9601280438636)))) (q (q (q (w 0x13c45d68e1f00b1 0x94000800900b6 0x201403b40258086 0x35a400480011076) (w 0x320c02180250002 0x152004c001003a 0x14c46bc401d848a 0x1ec32086490e76)) (q (w 0x34d417e82ff0102 0x205468f84bb0172 0x1d1479e88871116 0x18fc34a807911fe) (w 0xbfc177806a804b 0x347c71880b905fa 0x943fc87f30e0e 0x268c3a9838d10e6))) (q (q (w 0x89c737877b147a 0x39c3118ae30b86 0x22742ac8009063a 0x170c113402589ea) (w 0x1e94021c12711ca 0x2244038807515ce 0x195472a882f1ce6 0x1dec47c8d7f1346)) (q (w 0x1562ac800907b2 0x940bb84f5113a 0x16600f8008804b 0x39c4954025804a) (w 0xaea03bc00900c7 0x23942e18227119e 0x224426880710f4a 0x23e46bf86551caa)))))) (q (q (q (q (q (w 0xc7403b800902ee 0x1ab44714025804a 0x170c03483a31b36 0x1ea479e87b680ef) (w 0x15b446788c5071a 0xbac2b98d9b1bb2 0x1e4036853d0452 0x1d4c3a2869510e6)) (q (w 0x18fc17e82ff1346 0x347c5a4877b11fe 0x14242ac860f0002 0x1dc113892b0c46) (w 0x1de004831d01ce 0x1ff4047c15b1115 0x39c49580771136 0x1de0128009063a))) (q (q (w 0x18e00480630639 0x5dc031807700a9 0x754590405580ee 0x91c1d183b10b86) (w 0x2c3c6038b110162 0x9402a84f1175a 0x96004831d01ce 0x9ac4918c730689)) (q (w 0x4344c084890072 0x340738db5174e 0x396c17087710baa 0x14c61082368073) (w 0x244678d9b0826 0x1de0d4802480ab 0x534604840909b9 0x2a9c2f483c312ba)))) (q (q (q (w 0x131455e8edb11f2 0x1dc3fa87fd1a52 0x10b402a83af0606 0x396c0c1855907b2) (w 0x18c50b87710baa 0xeec5d34055804a 0x13c45878c070162 0x39c01c806300aa)) (q (w 0x940068009063a 0xd141bf80aa804b 0x248c05b83f50742 0x8c405c813680ab) (w 0x1543ce80110f2e 0x1c403a807b031a 0x1a5417e82ff0582 0x18fc68f8b4913e2))) (q (q (w 0xc7418480e70002 0x46004802500ba 0x295417d8a611989 0x943bd8d1f0022) (w 0x229c74081368023 0x35fc0c680b900f6 0xa3c38889f105fe 0x18fc68f8b490d2a)) (q (w 0x9400881770002 0xc2418e800901ce 0x5a41ba83548023 0xbbc28b8e6b1112) (w 0x76c39985310462 0x1b343be8721032e 0x1ec040866b0c8a 0x15647f874507a6))))) (q (q (q (q (w 0x3e407680ad044d 0x9cc0a08def15ce 0x1540c6405d8012 0x2d244f8828f05fe) (w 0x1a541ec80011a3e 0x3dc17b40558c7e 0xb453d8b491a96 0x15444d8e53116a)) (q (w 0x25b434a807900ba 0x24307877b0c7e 0x188c016c011004a 0x193c3ea819680ab) (w 0xbfc0fa87530732 0x1ccc3bd8ec7051e 0x1fec1188b491a3e 0x1fd43fc89b90fe6))) (q (q (w 0x183c31180550fce 0x4600880250012 0x440bb8d7f0059 0xbf417f81548023) (w 0x347c11880470e66 0x1db438b81c70dfe 0x39c0008309174a 0xdaa016c4f30012)) (q (w 0x35fc02c8e73008e 0x18fc34a802d00f2 0x44012831d0002 0x35fc00f8802805b) (w 0x460048011005a 0x1b403480491d01 0x35fc4f883d300e2 0x39c000830902da)))) (q (q (q (w 0x1e447f87450a12 0x13bc603863f0d2a 0x56c1fe402d8012 0x1d14284800107a6) (w 0x226c047405591fe 0x1a5403c802d00aa 0x7c740402d8c7e 0x46bf83d300da)) (q (w 0x2447f87450a12 0x29ec184816c803f 0xb400f88b5008e 0x431f869500f2) (w 0x94008800901ce 0x11342b3401f863a 0x7542ed402d84fa 0x39c184802d03ae))) (q (q (w 0x14c01f402d8bea 0x20a201fc92307ea 0x32b42b3899f1852 0xf743fd40558bea) (w 0x142400f87e70fea 0x4601280010022 0x8c42748d4b01ed 0x11a00fc63f0d2a)) (q (w 0x6a400840479ce6 0x18e016883280bb 0x233c6568ce10251 0x8ca034c5f507f6) (w 0x337a03ace5b0612 0x1224245834500ce 0x1d472d87710336 0xc7400480e70022))))))))) (q (q (q (q (q (q (q (w 0x234244803e80ef 0x4472d877100ee 0x12d450d403f8012 0x190a03bc2310aea) (w 0x39c4858675071a 0x1c43fd8231063a 0x3431f86951d3e 0x17401280090022)) (q (w 0xfe40448a1680f3 0x14ac45b8e6b0092 0x7c403c8c070a46 0x1ccc3a286f50d2a) (w 0x13bc47f88f90c7e 0x440c1800d0012 0x943fd82310ffa 0x18c0f5404980ba))) (q (q (w 0x1fec3fe800d09e6 0x18e07385d500ea 0x3a7c12a80170179 0x1dd40a6814b0d2a) (w 0x34a417d8a7900ee 0x18c034803f075e 0x27c0248075142e 0xf6472d85d50ee2)) (q (w 0x44004831d01ce 0x1fec11887fd0fce 0x10a008c05d004a 0x22844d187a500e2) (w 0x224447d877b11de 0xf6441788a71ce6 0x44041889d0ab2 0x5e6bf800909ea)))) (q (q (q (w 0x89c3df80f30851 0xfe465d85c3119e 0x19d43de40259a2a 0x30f4214838d01e6) (w 0x32ec2e188cf044e 0x240088d1507f2 0x4400b80250462 0x32ec43f40258012)) (q (w 0x240088d1507f2 0x2d2400f8f24807f 0x9400b803e803f 0x2642e18642804b) (w 0x10e07384190822 0x10c1c686751739 0x105464440438462 0x1263be872109d2))) (q (q (w 0x10c0248d7f1165 0xc7447f86b306d6 0x9400b80090022 0x13445d40438612) (w 0x39cc00f88b28093 0x24307882f114e 0x5c02180491afe 0x29644384017804a)) (q (w 0x3274283863c803f 0x2c3c4ea85971ac2 0x306c00f84ef00de 0x1cca00fcaa90a82) (w 0x1bc0f88d7f1d02 0x7c068800909de 0x2418e8011002e 0xf640ee826e804b))))) (q (q (q (q (w 0x5c18e801f004a 0x4200bc0090022 0x2aec06e40258562 0xb45ea802509e6) (w 0x960088009063a 0x10642e1826b07e9 0x395447b80710f4a 0xc74073882f114e)) (q (w 0x195431f80250022 0x29b46bf800911f2 0xb600b801107e2 0x10e27980e50089) (w 0x35fc000882f008d 0xb402180458092 0xc740088017004a 0x30ac59a402d8012))) (q (q (w 0x17742fb87d71236 0x5408d827d089a 0x2c8a00ac0e70612 0x15456d8bd508ba) (w 0x11e00a8aa90a82 0x2b5418e8015008a 0x5c0048011005a 0x387c44e8146802f)) (q (w 0xb600b801109ea 0x200c1f88a6d0261 0x5c008802d004a 0x20f42248bd8805b) (w 0xc243838177094e 0x200a022ca8f01ce 0x1143f9803f15ca 0x325c7638573071a)))) (q (q (q (w 0x24008831d1372 0xb43fd82310ff2 0x10c098403f802e 0xb401f80251006) (w 0x5c0048011063a 0x7e00f8176804b 0x11c3f980a91005 0x9400f85ff002a)) (q (w 0x4418e8009002e 0xe345478b02802b 0x5e64b86750ae6 0x14c2cc800f174d) (w 0x5c4678489197a 0x242c01c8a290462 0x106472d800d01ce 0x5ea007c77119ce))) (q (q (w 0x154415380671a62 0x15046b08dab119e 0xb8420c8ce7001e 0xc7472d85d50ee2) (w 0x540cd80090022 0xbbc0a5806a801f 0x61451e838d1c62 0xbf417f85c3044e)) (q (w 0x23e468f8ae30df6 0x20ec41f88390082 0x227400780090002 0x46007831b09ea) (w 0x4fc1c68bb71071 0x32343998ec70f9e 0x210c5a68d691082 0x3a00ac00f0002)))))) (q (q (q (q (q (w 0x4400a80178636 0x16400b80408023 0x16c00e40118022 0x3c18d80110012) (w 0x20ec6b4806c802b 0x442848001100a 0x46007831b002a 0x5600082b10079)) (q (w 0xc6419185731701 0xfbc6d582c10ee6 0x17d405784e709e6 0x21046b4800901de) (w 0x400a803d0002 0x320c007831b0022 0x1faa004c001001e 0x3e00480010076))) (q (q (w 0x6c3fe800900f9 0x26f41f340118012 0x44007401584b2 0x4618d805a801f) (w 0xc6c00480010425 0x2dbc44f400f801e 0x5e0028009001e 0x1ccc67584390135)) (q (w 0x149c29081f109ce 0x214133846d068e 0xf24295801500fe 0x1b6c37a8b051cd6) (w 0xffc6f2874512f2 0x17fc47f877f11f2 0x1fbc3fa87e70ab2 0x3c0c1800916de)))) (q (q (q (w 0xb4417e8a2e802b 0x39ac2bc85391b32 0x27444bc8b050462 0x2dbc00a8a290efe) (w 0x1f9c00788010002 0x2400287ef0fea 0x28c18d80170a12 0x3a9a00ac001001e)) (q (w 0x400780a3000a 0x2bcc53e4015802a 0xecc2574017904a 0x230c1878a17084a) (w 0x60c47c86f5069a 0xa0c14c80a68037 0x5c00d80eb057e 0x1b840cd8a1d1442))) (q (q (w 0xb8448585d50012 0x13d400080a31cb6 0xe3461c4017974e 0x8c40928675142e) (w 0x2e9c03080171452 0x1cd42ea80090dc2 0x29f200bc90b0efe 0x8044be89d51a02)) (q (w 0x233c15f8067004e 0x45c01982650506 0xb842ea819b002e 0x400780a31cb6) (w 0x9dc5f34017802a 0xd1415f8553009e 0x26042458825006e 0x1c005810d0912))))) (q (q (q (q (w 0x396c17085d5002e 0x54000800f0146 0x28a4422856a802f 0x1464114823109ce) (w 0x24370834d04aa 0x94c752401b8306 0x1dfc36d82691416 0xafc0758ed0803b)) (q (w 0x69400e83ae803f 0xeba00ece5b0306 0x281c50582fb07f6 0x9a400e8a290462) (w 0xe3400d81f1003e 0x1b6c39180171666 0xb843bf89d112f2 0x60c3708e5b1216))) (q (q (w 0x54000800f0146 0x1dc400740178012 0xafc27389688037 0x144099401d942a) (w 0x20842c9821f13aa 0x7c410182550452 0x12c50b842d003a 0x66c24483450756)) (q (w 0x1dfc4bc82e1001a 0x240c1877d0eaa 0x5c00080a30916 0x18472d80151dee) (w 0x9600d800f0baa 0x149c29584011cd5 0x1b845d38025057a 0x4051848b06da)))) (q (q (q (w 0x6c00a8ef7002e 0x3c00680091cb6 0x10b44698a16804b 0x2415f801d01a6) (w 0x4340c182e1001a 0x7672d80010146 0x7a412488090c15 0x147410f80b30c42)) (q (w 0x954114868d1042 0xd14033801d03e2 0x94005809d0912 0x25e417085d50336) (w 0x243be87550efe 0x5c00080a30916 0x396c00d80151dee 0x994141400b801e))) (q (q (w 0x81c08b8033057e 0x4051819b000e 0x8c40748528800f 0xdb40058a2909de) (w 0x1dfc4bc848b000e 0x175400d8017001a 0x396c1708ef70012 0x54000800f0146)) (q (w 0x247411a82428017 0x13c40d3868d161e 0x4051819b0056 0x149c2958b74803b) (w 0x1a543a2825503e2 0x2437087390e5e 0x3c5148231075e 0x2e940258ba6804b))))))) (q (q (q (q (q (q (w 0x361458484e7142e 0x28c006836d004a 0x175400486e10002 0xae0078a29075e) (w 0x4ec3a7865705f1 0x14ac30e84ad0b52 0x340cd8b17035a 0xafc13480330012)) (q (w 0x81c72d82e1022e 0x92016c0010146 0x5cc69386210a36 0x28c72d82e109ce) (w 0x3bdc51485750002 0x2712012c00f075e 0x9458b802d0c36 0x15d40158207022e))) (q (q (w 0x19c00e8a290462 0xebc2458489068a 0x396c2ea800b00d2 0x4051800d0012) (w 0x3c00a8ef7002e 0x2e00780310036 0x283c01a86831c01 0x335475e8d1718ba)) (q (w 0x31c019811704ca 0x143f588010016 0x2e6c605400f8002 0x13bc50786050a86) (w 0x2f1c0048c650c0e 0x1400580010fd6 0x5418a8018802b 0x3c5e38d7f1006)))) (q (q (q (w 0x2c00080050fd6 0x5e0028176802b 0x347c5a482870259 0x29544bc807319aa) (w 0x2c000877b0efe 0x8c428487f50fce 0x3c00a801702c2 0x2cbc5a4400f800a)) (q (w 0x3e002800f002b 0x1400781c10029 0x562018d14801f 0x1400487890fde) (w 0x3e0028993001e 0xc117807f04ad 0x3c3c05f81050cd2 0x18fc76886f50d2a))) (q (q (w 0x4c0c1800111f2 0x43f58801018e 0x3c00487ef0fce 0x396c09580050ff2) (w 0x3ca450a4003801e 0x2451484ef0462 0x139c0c44013801a 0x15cc11c8e3d1406)) (q (w 0xcc43158d290b06 0x22c1d7805f15ee 0xb5400380130ab2 0x168c51782c105a2) (w 0x1dbc3fa87e71002 0x175431f865711fe 0x143f58771178e 0x148a003c00b0002))))) (q (q (q (q (w 0x14ac2778013040e 0x1c18f89010052 0x200400087eb0016 0x8443994007800a) (w 0x76417f82fd1b32 0x8c431f86951202 0x1a2406081a28027 0x281c792807f010a)) (q (w 0xc7c16a893f1b2a 0x1c0b082310026 0x1fd43f388010002 0x1fbc31f86950a12) (w 0xc0078009000a 0xea001c00f1cb6 0xa243c940058012 0x158406f8391140e))) (q (q (w 0x33141188b49041e 0x387c11c87fb1372 0x2c2d186230356 0x1fbc3fa87e70c1e) (w 0x1c8c3bd8a550ff2 0x1e27a80090efe 0x146bf88030bd6 0x382007c00b0006)) (q (w 0x1c0bb4013872e 0x6aa003c0050006 0x5e001800b1852 0x1c00b814f1005) (w 0x89c6a687ef0fea 0x1e0048005001e 0x2c0d581af1ac1 0x14001800702ee)))) (q (q (q (w 0x2c0488002800b 0x1c3c08a16800f 0x13d472d890b01aa 0x21c0c1863f0d2a) (w 0x3e0048005049e 0x1a00bcc1f0355 0x1e0028e5b09ea 0x36004800d02bd)) (q (w 0x41c0908013140d 0x1c51489b9070a 0x5c4018303001a 0x1fbc3fa800b0baa) (w 0x1dec52a8d4d0ff2 0x140c18009001e 0x19c0bd40078006 0x2f9c4678d3101c6))) (q (q (w 0x66c72d85d505c2 0x150400080050146 0x2c0038009005e 0x4645fd40078006) (w 0x35420d8c851896 0x1c8c04384d3071a 0x18fc3bf86950db6 0x1b840c1890b069a)) (q (w 0x1c72d88cf0012 0xc00287710016 0x1945e38550801b 0x464501400f85b6) (w 0x233c2c5859917f6 0x1dfc391834d0912 0x3c48580090dc2 0x175400080a31cb6)))))) (q (q (q (q (q (w 0x66c0018771000e 0x4e00281830016 0x3354010802702dd 0x2c4400f8efb174e) (w 0xb840c1804b174a 0x19c00080a31cb6 0x1dc4005841b0baa 0x17ba00bc0090dc2)) (q (w 0x5c50b8b510972 0x281c09d82690182 0x4c51484f31e4a 0x3447f83030ede) (w 0x3741d7800f1216 0x396c46784890672 0x1dc400385d50dc2 0x140cd81830146))) (q (q (w 0x2400080030c1e 0x1600880038016 0xa003c0150f19 0x3aa4066400d8636) (w 0x4004883502a6 0xfa2007c0050006 0x24d421784950412 0x89c1a684df08da)) (q (w 0x1bd457880070046 0x1dfc47c87090db6 0x20ec402883911fe 0x460008009106a) (w 0x4e424834d0475 0x3554001800f0021 0x34000883f0002 0x1c1fc8a74801b)))) (q (q (q (w 0x30c460f8ce51a2a 0x1400488350016 0x50a003c00d0002 0x3fc42488411ad2) (w 0x2441a883b0016 0x405082270926 0x3c0038d54801f 0x1e000800d000a)) (q (w 0x2bc46b5809703dd 0x23e41c9895d1d8e 0x1409788411ad2 0x20ec005800d0a12) (w 0x1c41c8009106a 0x1c41c8e090002 0x320c001831b0002 0x20fa003c0030002))) (q (q (w 0x28c2c08a910026 0x89c2498009106a 0x1400380010142 0x17d402b400d8016) (w 0x1dfc6bf87351092 0x1c00688410146 0x37e2006c001000a 0x16245268ba914a2)) (q (w 0x28c2d18ae51092 0x1c002800b0002 0x572005c0011072 0x139c4ce8a9f052e) (w 0x324c76388490ae6 0x28c002800715ca 0x2441a88410726 0x20e40058d690002))))) (q (w 0x46aa8001001a 0x30636 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h24 h29 h32 h48 h55 h59 h61 h95 h96 h97 h108 h110 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u93 := (R u29 Z1447 29)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3979,(R u1 Z9 1),(R u1 Z9 1)⟩,Z951,(R u48 Z2019 48),Z3003⟩,⟨⟨(R u23 Z317 23),Z4123,(R u23 Z317 23),(R u23 Z317 23)⟩,(R Z1283 u93 93),(R u108 Z2253 108),Z3495⟩,⟨Z531,(R u32 (R u29 Z1503 29) 32),(R u98 (R u82 Z2577 82) 98),Z3745⟩,⟨Z729,(R u98 Z1829 98),Z2768,Z3885⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R Z2059 u112 112),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z377 u24 24),Z4148,(R Z377 u24 24),(R Z377 u24 24)⟩,(R u82 Z1329 82),(R Z2300 u61 61),Z3575⟩,⟨Z555,(R (R u32 (R (R Z1628 u24 24) u31 31) 32) u64 64),(R (R Z2641 u119 119) u123 123),Z3787⟩,⟨(R u32 Z783 32),Z1880,Z2805,Z3915⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4045,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),Z2096,Z3317⟩,⟨⟨(R u1 Z423 1),Z4164,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1394,(R u48 Z2345 48),Z3632⟩,⟨(R u29 Z630 29),(R u98 Z1740 98),Z2678,Z3817⟩,⟨Z814,(R u34 Z1910 34),Z2920,Z3936⟩⟩,⟨⟨⟨Z275,Z4106,Z275,Z275⟩,(R (R Z1229 u87 87) u96 96),(R u98 Z2152 98),Z3388⟩,⟨Z492,Z1430,(R (R u48 Z2459 48) u64 64),Z3689⟩,⟨(R Z668 u93 93),Z1780,(R (R Z2726 u55 55) u61 61),Z3854⟩,⟨(R u82 Z903 82),Z1971,(R (R Z2964 u123 123) u125 125),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3991,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z964 u87 87),(R u48 Z2028 48),Z3015⟩,⟨⟨Z322,Z4128,Z322,Z322⟩,(R u18 Z1290 18),(R u108 Z2265 108),Z3505⟩,⟨Z536,(R u29 Z1510 29),Z2594,Z3758⟩,⟨(R Z749 u31 31),(R u108 (R u98 Z1839 98) 108),Z2781,Z3897⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4012,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,Z2067,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z395,Z4152,Z395,Z395⟩,Z1341,(R (R Z2324 u110 110) u111 111),Z3591⟩,⟨Z562,(R u34 (R u1 Z1663 1) 34),(R (R Z2646 u119 119) u123 123),Z3794⟩,⟨(R u48 (R u32 Z787 32) 48),Z1887,(R (R (R Z2881 u24 24) u55 55) u64 64),Z3919⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4049,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1113 82),Z2103,Z3323⟩,⟨(R u65 Z440 65),(R u32 Z1401 32),(R u63 (R u48 Z2390 48) 63),Z3641⟩,⟨(R u29 Z634 29),Z1751,Z2682,Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z3940⟩⟩,⟨⟨⟨Z289,Z4110,Z289,Z289⟩,Z1235,Z2170,Z3427⟩,⟨(R Z510 u66 66),(R Z1442 u96 96),Z2499,Z3697⟩,⟨Z702,Z1791,(R (R Z2748 u119 119) u125 125),Z3864⟩,⟨(R u82 Z910 82),(R Z1984 u55 55),Z2971,Z3962⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3996,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z974 18),Z2040,Z3086⟩,⟨⟨Z333,Z4132,Z333,Z333⟩,(R u18 Z1303 18),(R (R u108 Z2275 108) u112 112),Z3540⟩,⟨Z543,(R u32 Z1516 32),Z2610,Z3762⟩,⟨(R u95 Z758 95),Z1855,Z2788,Z3906⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,(R u29 (R u23 Z1038 23) 29),Z2080,Z3221⟩,⟨⟨Z402,Z4156,Z402,Z402⟩,(R (R Z1364 u31 31) u59 59),(R u48 Z2330 48),Z3613⟩,⟨(R u108 Z598 108),(R u34 Z1719 34),Z2654,Z3803⟩,⟨(R u48 (R u32 Z793 32) 48),Z1894,Z2898,Z3926⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4091,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1121 82),(R Z2114 u97 97),Z3333⟩,⟨(R u65 Z447 65),(R u32 Z1407 32),(R u63 Z2398 63),Z3661⟩,⟨Z646,Z1765,Z2693,Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1943 98),Z2946,Z3947⟩⟩,⟨⟨⟨Z300,Z4114,Z300,Z300⟩,(R u29 Z1248 29),(R (R Z2195 u44 44) u59 59),Z3463⟩,⟨Z518,(R u29 Z1464 29),Z2525,Z3718⟩,⟨Z718,(R Z1796 u97 97),(R (R Z2752 u119 119) u125 125),Z3874⟩,⟨Z917,(R Z2006 u111 111),Z2990,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4004,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),Z2047,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨(R Z347 u87 87),Z4144,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u82 Z1322 82),Z2285,Z3560⟩,⟨Z547,(R (R Z1548 u93 93) u96 96),(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨(R Z772 u111 111),Z1872,Z2795,Z3911⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,Z1076,Z2089,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u95 Z1372 95),Z2335,Z3617⟩,⟨Z612,(R u98 Z1735 98),Z2665,Z3809⟩,⟨(R u48 (R u32 Z797 32) 48),(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128),Z3932⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4099,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R u34 Z2125 34),Z3341⟩,⟨Z455,Z1423,(R u48 Z2444 48),Z3680⟩,⟨Z657,Z1770,Z2700,Z3845⟩,⟨(R u18 Z891 18),Z1958,(R (R Z2959 u123 123) u125 125),Z3953⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4119,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1265,(R u108 Z2205 108),Z3488⟩,⟨Z525,(R (R (R u29 Z1473 29) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨(R Z722 u110 110),(R u34 Z1811 34),Z2757,Z3881⟩,⟨(R u23 Z934 23),Z2011,Z2995,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3980,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u48 Z2020 48),Z3004⟩,⟨⟨Z318,Z4125,Z318,Z318⟩,(R Z1286 u93 93),(R u108 Z2257 108),Z3496⟩,⟨Z532,(R u32 (R u29 Z1504 29) 32),(R u98 (R u82 Z2583 82) 98),Z3746⟩,⟨Z735,(R u108 (R u98 Z1836 98) 108),Z2776,Z3886⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4009,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R Z2063 u112 112),Z3177⟩,⟨⟨Z380,Z4149,Z380,Z380⟩,(R u82 Z1331 82),(R Z2302 u61 61),Z3577⟩,⟨Z556,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2642 u119 119) u123 123),Z3789⟩,⟨(R u48 Z784 48),Z1881,Z2859,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4046,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1107 82),Z2097,Z3318⟩,⟨⟨(R u1 Z424 1),Z4165,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1395 32),Z2354,Z3633⟩,⟨Z631,(R u98 Z1742 98),Z2679,Z3823⟩,⟨(R (R Z826 u96 96) u112 112),(R u34 Z1911 34),Z2921,Z3937⟩⟩,⟨⟨⟨Z277,Z4107,Z277,Z277⟩,(R (R Z1230 u87 87) u96 96),(R u108 (R u98 Z2157 98) 108),Z3397⟩,⟨Z497,Z1436,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3690⟩,⟨(R Z669 u93 93),Z1782,Z2732,Z3858⟩,⟨(R u82 Z906 82),(R Z1979 u55 55),Z2965,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3993,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z966 u87 87),(R u48 Z2029 48),Z3016⟩,⟨⟨Z328,Z4129,Z328,Z328⟩,(R u18 Z1293 18),(R u108 Z2269 108),Z3536⟩,⟨Z539,(R u32 Z1513 32),Z2597,Z3759⟩,⟨(R Z750 u31 31),(R u98 Z1841 98),Z2782,Z3899⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4013,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 (R u23 Z1025 23) 29),Z2070,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z399,Z4153,Z399,Z399⟩,Z1343,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3594⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),Z2647,Z3799⟩,⟨(R u32 Z789 32),Z1888,(R (R (R Z2883 u24 24) u55 55) u64 64),Z3920⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4079,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),Z2106,Z3325⟩,⟨(R u65 Z441 65),Z1403,(R u63 (R u48 Z2392 48) 63),Z3642⟩,⟨(R u29 Z637 29),Z1754,Z2690,Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨Z293,Z4111,Z293,Z293⟩,(R u29 Z1236 29),Z2185,Z3428⟩,⟨Z512,(R u29 Z1452 29),Z2511,Z3704⟩,⟨Z703,Z1792,(R Z2749 u119 119),Z3866⟩,⟨(R u82 Z912 82),Z1985,Z2977,Z3964⟩⟩⟩,⟨⟨⟨⟨Z88,Z3997,Z88,Z88⟩,(R u18 Z985 18),Z2041,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨Z335,Z4141,Z335,Z335⟩,(R u18 Z1306 18),Z2276,Z3542⟩,⟨Z544,Z1545,(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨(R u95 Z762 95),Z1866,Z2789,Z3907⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R u29 Z1043 29),Z2083,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨Z403,Z4157,Z403,Z403⟩,(R (R Z1366 u31 31) u59 59),(R u48 Z2331 48),Z3614⟩,⟨(R u108 Z600 108),(R u34 Z1720 34),Z2655,Z3805⟩,⟨(R u32 Z794 32),Z1898,Z2901,Z3928⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4093,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u23 Z1141 23),(R Z2115 u97 97),Z3335⟩,⟨(R u65 Z449 65),(R u32 Z1411 32),(R u63 Z2399 63),Z3665⟩,⟨Z648,Z1766,Z2696,Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1944 98),Z2947,Z3949⟩⟩,⟨⟨⟨Z302,Z4116,Z302,Z302⟩,(R u29 Z1254 29),(R Z2196 u59 59),Z3464⟩,⟨Z519,(R (R (R u29 Z1469 29) u31 31) u61 61),(R Z2537 u97 97),Z3719⟩,⟨(R Z719 u110 110),Z1799,Z2753,Z3875⟩,⟨(R u23 Z922 23),(R (R Z2008 u111 111) u119 119),Z2991,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4005,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),Z2053,(R u108 Z3111 108)⟩,⟨⟨(R Z349 u87 87),Z4145,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u82 Z1323 82),Z2294,Z3561⟩,⟨Z548,(R u127 (R u95 Z1598 95) 127),Z2623,Z3774⟩,⟨Z777,Z1874,Z2799,Z3912⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4042,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1081 18),Z2091,(R (R Z3228 u110 110) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4161,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u95 Z1379 95),Z2339,Z3618⟩,⟨Z618,(R u98 Z1736 98),Z2670,Z3810⟩,⟨Z804,(R Z1904 u97 97),(R (R Z2910 u119 119) u128 128),Z3933⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4101,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2134 34),Z3382⟩,⟨Z486,Z1424,(R u48 Z2450 48),Z3684⟩,⟨Z659,Z1777,(R (R Z2721 u55 55) u61 61),Z3847⟩,⟨(R u18 (R Z900 u2 2) 18),Z1959,(R (R Z2960 u123 123) u125 125),Z3955⟩⟩,⟨⟨⟨(R u23 Z314 23),Z4120,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1271,Z2211,Z3489⟩,⟨Z528,Z1500,(R u34 (R u18 Z2557 18) 34),Z3739⟩,⟨(R Z723 u110 110),(R u98 Z1826 98),Z2761,Z3882⟩,⟨(R u23 Z935 23),(R u48 Z2013 48),Z2997,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,Z953,Z2021,Z3010⟩,⟨⟨(R u23 Z319 23),Z4126,(R u23 Z319 23),(R u23 Z319 23)⟩,(R Z1287 u93 93),(R u108 Z2258 108),Z3498⟩,⟨Z533,(R u29 Z1507 29),(R u98 (R u82 Z2586 82) 98),Z3749⟩,⟨(R Z747 u31 31),(R u98 Z1837 98),Z2778,Z3895⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),Z2064,Z3195⟩,⟨⟨Z382,Z4150,Z382,Z382⟩,(R u82 Z1332 82),Z2320,Z3579⟩,⟨Z557,(R (R u32 (R (R Z1630 u24 24) u31 31) 32) u64 64),(R Z2644 u123 123),Z3792⟩,⟨(R u32 Z785 32),Z1882,Z2871,Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4047,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1108 82),Z2100,Z3319⟩,⟨⟨(R u1 Z426 1),Z4166,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1399 32),(R u63 (R u48 Z2385 48) 63),Z3635⟩,⟨(R u29 Z632 29),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2680,Z3826⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1916 34),Z2922,Z3938⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,(R (R Z1232 u87 87) u96 96),(R u108 (R u98 Z2158 98) 108),Z3422⟩,⟨Z498,Z1440,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3691⟩,⟨(R Z670 u93 93),Z1789,Z2736,Z3860⟩,⟨(R u82 Z907 82),(R Z1982 u55 55),Z2966,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3994,(R u65 Z29 65),(R u65 Z29 65)⟩,Z970,(R u48 Z2031 48),Z3017⟩,⟨⟨Z330,Z4130,Z330,Z330⟩,(R u18 Z1297 18),(R (R u108 Z2270 108) u112 112),Z3538⟩,⟨Z541,(R u32 Z1514 32),Z2598,Z3760⟩,⟨(R u95 Z753 95),Z1852,Z2783,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4014,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1032 29),Z2076,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z400,Z4154,Z400,Z400⟩,Z1344,(R (R (R Z2326 u110 110) u111 111) u125 125),Z3595⟩,⟨Z593,(R u34 (R u1 Z1668 1) 34),Z2652,Z3800⟩,⟨(R u48 Z790 48),Z1892,(R (R (R Z2884 u24 24) u55 55) u64 64),Z3921⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4081,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1119 82),Z2109,Z3327⟩,⟨(R u65 Z443 65),Z1404,(R u63 Z2394 63),Z3644⟩,⟨(R u29 Z638 29),Z1763,Z2691,Z3831⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4112,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u29 Z1242 29),(R (R Z2191 u44 44) u59 59),Z3460⟩,⟨Z513,(R u29 Z1453 29),Z2512,Z3706⟩,⟨Z705,(R Z1794 u97 97),(R (R Z2750 u119 119) u125 125),Z3868⟩,⟨(R u82 Z914 82),Z1997,Z2978,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),Z2043,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z341,Z4142,Z341,Z341⟩,(R u82 Z1316 82),Z2281,Z3543⟩,⟨Z545,Z1546,(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨(R u95 Z764 95),Z1867,Z2793,Z3908⟩⟩,⟨⟨⟨Z175,Z4038,Z175,Z175⟩,Z1059,Z2086,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z404,Z4158,Z404,Z404⟩,(R (R Z1367 u31 31) u59 59),(R u48 Z2332 48),Z3615⟩,⟨Z605,(R u34 Z1723 34),Z2656,Z3806⟩,⟨(R u48 Z795 48),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128),Z3929⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4095,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),Z2117,Z3337⟩,⟨(R u65 Z450 65),(R u32 Z1412 32),(R u63 Z2401 63),Z3668⟩,⟨Z651,Z1768,Z2697,Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),Z2948,Z3950⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4117,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1259,(R u108 Z2198 108),Z3465⟩,⟨Z522,(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2538 u97 97),Z3722⟩,⟨(R Z720 u110 110),(R u34 Z1800 34),Z2755,Z3879⟩,⟨(R u23 Z924 23),(R (R Z2009 u111 111) u119 119),Z2992,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),Z2056,(R u108 Z3113 108)⟩,⟨⟨(R Z352 u87 87),Z4146,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u82 Z1325 82),(R Z2297 u61 61),Z3572⟩,⟨Z551,(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2624,Z3784⟩,⟨(R u32 Z780 32),Z1875,Z2802,Z3913⟩⟩,⟨⟨⟨Z194,Z4043,Z194,Z194⟩,(R u18 Z1083 18),Z2093,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u95 Z1384 95),(R u48 Z2341 48),Z3619⟩,⟨(R u29 Z621 29),(R u98 Z1737 98),Z2671,Z3813⟩,⟨Z805,Z1905,(R Z2911 u128 128),Z3934⟩⟩,⟨⟨⟨Z244,Z4103,Z244,Z244⟩,Z1224,(R u108 (R u98 Z2145 98) 108),Z3384⟩,⟨Z488,Z1428,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3686⟩,⟨(R Z665 u93 93),Z1778,(R (R Z2722 u55 55) u61 61),Z3848⟩,⟨(R u82 Z901 82),Z1962,(R (R Z2961 u123 123) u125 125),Z3956⟩⟩,⟨⟨⟨Z315,Z4121,Z315,Z315⟩,Z1277,(R (R Z2222 u111 111) u123 123),Z3491⟩,⟨Z529,(R u32 (R u29 Z1501 29) 32),(R u34 (R u18 Z2560 18) 34),Z3742⟩,⟨Z724,(R u108 (R u98 Z1827 98) 108),Z2762,Z3883⟩,⟨(R u23 Z936 23),(R u48 Z2016 48),Z2998,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z963,(R u48 Z2025 48),Z3013⟩,⟨⟨(R u23 Z320 23),Z4127,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1288,(R u108 Z2259 108),Z3500⟩,⟨Z534,(R u29 Z1509 29),(R u98 (R u82 Z2587 82) 98),Z3756⟩,⟨(R Z748 u31 31),(R u98 Z1838 98),Z2779,Z3896⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4011,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,Z2065,Z3196⟩,⟨⟨Z383,Z4151,Z383,Z383⟩,(R u82 Z1334 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3589⟩,⟨Z558,(R (R u32 (R (R Z1631 u24 24) u31 31) 32) u64 64),(R (R Z2645 u119 119) u123 123),Z3793⟩,⟨(R u48 Z786 48),Z1886,(R (R Z2880 u55 55) u64 64),Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1109 82),Z2102,Z3321⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1400 32),(R u63 (R u48 Z2388 48) 63),Z3639⟩,⟨Z633,Z1746,Z2681,Z3827⟩,⟨Z830,(R u34 Z1917 34),Z2932,Z3939⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,(R (R Z1233 u87 87) u96 96),(R u98 Z2163 98),Z3424⟩,⟨(R Z509 u66 66),(R Z1441 u96 96),Z2488,Z3696⟩,⟨Z671,Z1790,(R (R Z2747 u119 119) u125 125),Z3861⟩,⟨(R u82 Z909 82),(R Z1983 u55 55),Z2968,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3995,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),Z2034,Z3071⟩,⟨⟨Z331,Z4131,Z331,Z331⟩,(R u18 Z1299 18),(R (R u108 Z2271 108) u112 112),Z3539⟩,⟨Z542,(R u32 Z1515 32),Z2604,Z3761⟩,⟨(R u95 Z756 95),Z1854,Z2787,Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4015,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 (R u23 Z1037 23) 29),Z2077,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z401,Z4155,Z401,Z401⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨(R u108 Z595 108),(R u34 (R u1 Z1669 1) 34),Z2653,Z3801⟩,⟨(R u32 Z791 32),Z1893,Z2897,Z3923⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1120 82),(R Z2112 u97 97),Z3328⟩,⟨(R u65 Z446 65),(R u32 Z1406 32),(R u63 Z2396 63),Z3651⟩,⟨Z645,Z1764,Z2692,Z3832⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1938 98),(R (R Z2938 u59 59) u61 61),Z3944⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4113,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u29 Z1247 29),(R (R Z2193 u44 44) u59 59),Z3462⟩,⟨Z517,(R u29 Z1455 29),Z2513,Z3716⟩,⟨Z711,(R Z1795 u97 97),(R Z2751 u125 125),Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2005 u111 111) u119 119),Z2989,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4003,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),Z2044,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨Z344,Z4143,Z344,Z344⟩,(R u82 Z1319 82),Z2283,Z3553⟩,⟨Z546,(R (R Z1547 u93 93) u96 96),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R u95 Z767 95),Z1868,Z2794,Z3910⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R (R Z1070 u87 87) u93 93),Z2088,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨Z405,Z4159,Z405,Z405⟩,(R u95 Z1368 95),(R u48 Z2333 48),Z3616⟩,⟨(R u108 Z606 108),(R u34 (R Z1729 u2 2) 34),Z2664,Z3808⟩,⟨(R u48 (R u32 Z796 32) 48),(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128),Z3930⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4097,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R u34 Z2122 34),Z3339⟩,⟨(R u65 Z452 65),(R u32 Z1413 32),(R u63 Z2402 63),Z3670⟩,⟨Z653,Z1769,Z2699,Z3841⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1955 u110 110),Z2958,Z3951⟩⟩,⟨⟨⟨Z309,Z4118,Z309,Z309⟩,Z1264,(R u108 Z2200 108),Z3467⟩,⟨Z524,(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2539 u97 97),Z3733⟩,⟨(R Z721 u110 110),(R u34 Z1802 34),Z2756,Z3880⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),Z2994,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4007,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1008 82),(R Z2058 u112 112),(R u108 Z3117 108)⟩,⟨⟨Z353,Z4147,Z353,Z353⟩,(R u82 Z1328 82),(R Z2299 u61 61),Z3574⟩,⟨Z554,(R u32 Z1618 32),Z2636,Z3786⟩,⟨(R u48 Z781 48),Z1877,Z2804,Z3914⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4044,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1094 18),Z2094,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1391 u123 123),(R u48 Z2343 48),Z3620⟩,⟨(R u29 Z628 29),(R u98 Z1739 98),Z2673,Z3816⟩,⟨Z808,(R u34 Z1906 34),Z2912,Z3935⟩⟩,⟨⟨⟨Z247,Z4104,Z247,Z247⟩,Z1227,(R u98 Z2151 98),Z3385⟩,⟨Z491,Z1429,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3688⟩,⟨(R Z667 u93 93),Z1779,(R (R Z2724 u55 55) u61 61),Z3849⟩,⟨(R u82 Z902 82),Z1965,(R Z2963 u125 125),Z3957⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4122,(R u23 Z316 23),(R u23 Z316 23)⟩,(R Z1282 u93 93),(R u108 Z2252 108),Z3493⟩,⟨Z530,(R u32 (R u29 Z1502 29) 32),(R u34 (R u18 Z2561 18) 34),Z3743⟩,⟨Z726,(R u98 Z1828 98),Z2767,Z3884⟩,⟨Z941,Z2017,Z3001,Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
