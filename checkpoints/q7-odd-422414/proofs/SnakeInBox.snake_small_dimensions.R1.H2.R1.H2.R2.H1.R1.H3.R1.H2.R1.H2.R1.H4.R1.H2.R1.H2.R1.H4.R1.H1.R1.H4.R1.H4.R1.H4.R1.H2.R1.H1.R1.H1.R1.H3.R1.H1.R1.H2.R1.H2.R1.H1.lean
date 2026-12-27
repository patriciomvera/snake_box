import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2576210 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 10939990040) (lf 155659) (lf 155659)) (lf 106113677893785) (lf 116561924391106) (lf 16040960171)) (node (node (lf 15944059559947) (lf 14362001443) (lf 15944059559947) (lf 15944059559947)) (lf 11342766217) (lf 122609439662223) (lf 134706483601589)) (node (node (lf 10403094675) (lf 136352327729216) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 122610110881991) (lf 3522847)) (node (lf 17044376608787) (lf 12282282134) (lf 1008927826794610844) (lf 3539287))) (node (node (node (lf 4764803079) (lf 10469228572) (lf 4764803079) (lf 4764803079)) (lf 417827) (lf 118211393151111) (lf 1941709)) (node (node (lf 43433863536651) (lf 102266258800686) (lf 43433863536651) (lf 43433863536651)) (lf 12550791339) (lf 6510190609) (lf 16712007896)) (node (node (lf 117110136316053) (lf 16241942642) (lf 117110136316053) (lf 117110136316053)) (lf 8855301943827497287824) (lf 66526963769431) (lf 3522863)) (node (lf 51129237069845) (lf 4094124083) (lf 123709958095008) (lf 3457383))) (node (node (node (lf 40133852274697) (lf 133051376877596) (lf 40133852274697) (lf 40133852274697)) (lf 1368103) (lf 7047159881) (lf 7584161841)) (node (node (lf 927837190414786698) (lf 13087719478) (lf 927837190414786698) (lf 927837190414786698)) (lf 1062946280693907596) (lf 133605092909203) (lf 3260675)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 133602945163411) (lf 136904298930389) (lf 3309885)) (node (lf 990879889489084564) (lf 35738221977629) (lf 128108608643271) (lf 3375481))) (node (node (node (lf 2885804043) (lf 16107044894) (lf 2885804043) (lf 2885804043)) (lf 127005875364007) (lf 1679437) (lf 134706483716307)) (node (node (lf 720655664502898824) (lf 123157785346106) (lf 720655664502898824) (lf 720655664502898824)) (lf 1450033) (lf 14832836821) (lf 3490065)) (node (node (lf 48929945346069) (lf 131956831289446) (lf 48929945346069) (lf 48929945346069)) (lf 16443154581) (lf 6107521051) (lf 3227975)) (node (lf 35736342749209) (lf 581699) (lf 108807751488355205353373736) (lf 100065222246416)))) (node (node (node (node (lf 1138823) (lf 105563317338136) (lf 1138823) (lf 1138823)) (lf 123708011454621) (lf 56630687948871) (lf 16040878251)) (node (node (lf 95118293082253) (lf 15033172003) (lf 95118293082253) (lf 95118293082253)) (lf 15637749897) (lf 1071970524325265550) (lf 16443416757)) (node (node (lf 12013723795) (lf 14362894422) (lf 12013723795) (lf 12013723795)) (lf 132503030849681) (lf 118211661586583) (lf 3260709)) (node (lf 32437673615379) (lf 35737953558569) (lf 123160269340878) (lf 3375457))) (node (node (node (lf 4765048839) (lf 100066027552796) (lf 4765048839) (lf 4765048839)) (lf 1466531) (lf 7896134315035445444742) (lf 15906480301)) (node (node (lf 43433863667727) (lf 113261375242286) (lf 43433863667727) (lf 43433863667727)) (lf 1417261) (lf 12396644405983100600336) (lf 745531)) (node (node (lf 17044108140563) (lf 13825163342) (lf 17044108140563) (lf 17044108140563)) (lf 63225610018867) (lf 66526963769429) (lf 3309875)) (node (lf 85835946946058649289785356) (lf 3959840795) (lf 13060808269526108487714) (lf 3342697))) (node (node (node (lf 110510650499207) (lf 11677319198) (lf 110510650499207) (lf 110510650499207)) (lf 56628540203047) (lf 15638143177) (lf 132507057856689)) (node (node (lf 1140973577) (lf 123157516910646) (lf 1140973577) (lf 1140973577)) (lf 1360113478899417126) (lf 5973385299) (lf 3350935)) (node (node (lf 118207768879251) (lf 15435874394) (lf 118207768879251) (lf 118207768879251)) (lf 8929061900174174208146) (lf 123709622395033) (lf 3440961)) (node (lf 17044242358287) (lf 1581121) (lf 1071984270166999238) (lf 3506553))) (node (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (lf 8486285992611741450374) (lf 15906480331) (lf 134156727894226)) (node (node (lf 792721505079361672) (lf 133053390143546) (lf 792721505079361672) (lf 792721505079361672)) (lf 62125695688745) (lf 14832803989) (lf 3375385)) (node (node (lf 88520954929301) (lf 136355548954736) (lf 88520954929301) (lf 88520954929301)) (lf 31339772698647) (lf 53332555817037) (lf 3440975)) (node (lf 53330676293663) (lf 1630403) (lf 136904835915977) (lf 13087408144)))) (node (node (node (node (lf 1204363) (lf 117657945423896) (lf 1204363) (lf 1204363)) (lf 123708011454609) (lf 98531217821732469624815622) (lf 130857723052202)) (node (node (lf 1171471) (lf 15436374118) (lf 1171471) (lf 1171471)) (lf 32438747488267) (lf 6510207053) (lf 1693419988130267224)) (node (node (lf 14161436819) (lf 15033983072) (lf 14161436819) (lf 14161436819)) (lf 106114751733905) (lf 972895731106496662) (lf 3326247)) (node (lf 50031738740763) (lf 66524279136281) (lf 6510288929) (lf 3514795))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (lf 10773348927599370633250) (lf 1646665) (lf 16175194287)) (node (node (lf 113809185431691) (lf 11677769774) (lf 113809185431691) (lf 113809185431691)) (lf 4094042157) (lf 47834460741651) (lf 1999068)) (node (node (lf 47830433718279) (lf 131955220676686) (lf 47830433718279) (lf 47830433718279)) (lf 102816619602099) (lf 136903762043093) (lf 3473719)) (node (lf 121506840682651) (lf 12550815914) (lf 860261) (lf 3441009))) (node (node (node (lf 92919001391241) (lf 548894) (lf 92919001391241) (lf 92919001391241)) (lf 88859811120682653817520134) (lf 1663051) (lf 132507124957360)) (node (node (lf 79724190736521) (lf 133053121708086) (lf 79724190736521) (lf 79724190736521)) (lf 97318524510375) (lf 7852466261) (lf 3547567)) (node (node (lf 118209782145171) (lf 15033213024) (lf 118209782145171) (lf 118209782145171)) (lf 3557187605) (lf 8265118743802991411352) (lf 3547567)) (node (lf 1288047087694561294) (lf 1441187618913452064) (lf 1908841) (lf 3416479))) (node (node (node (lf 10403045515) (lf 12483584058) (lf 10403045515) (lf 10403045515)) (lf 3288670247) (lf 15906480269) (lf 2007157)) (node (node (lf 5570207763) (lf 113262583201856) (lf 5570207763) (lf 5570207763)) (lf 62126769446957) (lf 47834326425623) (lf 3244315)) (node (lf 119307280490633) (lf 1396146674501828630) (lf 12839352759550854397980) (lf 3244369)) (node (lf 35736342732817) (lf 827465) (lf 136905372803241) (lf 123154966773776)))) (node (node (node (node (lf 1597587) (lf 126454038577176) (lf 1597587) (lf 1597587)) (lf 1008911880453030032) (lf 127008023060679) (lf 1639370194458083372)) (node (node (lf 43432789811215) (lf 16241680498) (lf 43432789811215) (lf 43432789811215)) (lf 102815948431499) (lf 7584096335) (lf 136905641238745)) (node (node (lf 86321931657363) (lf 15436636262) (lf 86321931657363) (lf 86321931657363)) (lf 7084346957107568115856) (lf 53332287348821) (lf 3359023)) (node (lf 85772310036618) (lf 66524816023593) (lf 123710025179297) (lf 3309923))) (node (node (node (lf 11208417415) (lf 123155772080156) (lf 11208417415) (lf 11208417415)) (lf 1417385) (lf 4899528713) (lf 16040911055)) (node (node (lf 113811198697611) (lf 136351119769646) (lf 113811198697611) (lf 113811198697611)) (lf 15906218155) (lf 102158438020455122562727954) (lf 3162371)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 133603213615283) (lf 123709622509721) (lf 3309881)) (node (lf 121506840682645) (lf 102816283967642) (lf 1612345848116297798) (lf 3277173))) (node (node (node (lf 900812294115631238) (lf 737310) (lf 900812294115631238) (lf 900812294115631238)) (lf 100616656707719) (lf 13893214411) (lf 7852679219)) (node (node (lf 97317584773263) (lf 13087752250) (lf 97317584773263) (lf 97317584773263)) (lf 1071953480082866342) (lf 14564368595) (lf 3293453)) (node (node (lf 963870386017198226) (lf 136354475212896) (lf 963870386017198226) (lf 963870386017198226)) (lf 7852236853) (lf 51133398278171) (lf 3293509)) (node (lf 18144022470673) (lf 1581216) (lf 66528037642313) (lf 9663922192))) (node (node (node (lf 13624369291) (lf 1597475) (lf 13624369291) (lf 13624369291)) (lf 7046832169) (lf 1504245711217672206) (lf 136905641320661)) (node (node (lf 3422773267) (lf 12885729344) (lf 3422773267) (lf 3422773267)) (lf 106114751783085) (lf 1540278906820018198) (lf 3408159)) (node (lf 972861642219094152) (lf 100617260679318) (lf 123709890863261) (lf 3359063)) (node (lf 53328528744465) (lf 1745091) (lf 1080992019110232232) (lf 133050571571216))))) (node (node (node (node (node (lf 548875) (lf 95667712540696) (lf 548875) (lf 548875)) (lf 123705863938201) (lf 1630279) (lf 15906660555)) (node (node (lf 9887797121270329483274) (lf 14362632278) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 15637749927) (lf 131405532684431) (lf 16712114389)) (node (node (lf 12013707411) (lf 13825065027) (lf 12013707411) (lf 12013707411)) (lf 132503030849705) (lf 122610110881943) (lf 3178789)) (node (lf 17044376608779) (lf 100617260679318) (lf 15101321431) (lf 3539291))) (node (node (node (lf 2617368583) (lf 10469269532) (lf 2617368583) (lf 2617368583)) (lf 811043) (lf 127007486173319) (lf 1941677)) (node (node (lf 25840603750407) (lf 105564793733166) (lf 25840603750407) (lf 25840603750407)) (lf 11745452171) (lf 7584096329) (lf 136905574121688)) (node (node (lf 954862087250813074) (lf 16643981379) (lf 954862087250813074) (lf 954862087250813074)) (lf 8855301943827363070096) (lf 53332287348761) (lf 3162419)) (node (lf 33537051025421) (lf 4094124075) (lf 123709958062240) (lf 3506535))) (node (node (node (lf 9740205152083120300038) (lf 136349911810076) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 30239724216359) (lf 14564270279) (lf 1657386792527921200)) (node (node (lf 927837190414786694) (lf 113261912113206) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 963886882651390098) (lf 3285391)) (node (node (lf 84023517438318590189256710) (lf 136353804124246) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 133603213598867) (lf 123709622493337) (lf 3350935)) (node (lf 990879889489084556) (lf 35738221912093) (lf 131407277777063) (lf 3424633))) (node (node (node (lf 2885902347) (lf 16241279006) (lf 2885902347) (lf 2885902347)) (lf 127005338427527) (lf 761933) (lf 134706483716275)) (node (node (lf 792713258540826760) (lf 12483076154) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737416622125) (lf 16443449557) (lf 3178773)) (node (node (lf 48930482233367) (lf 133056342933606) (lf 48930482233367) (lf 48930482233367)) (lf 134152566751380) (lf 12765561280206010400794) (lf 3342663)) (node (lf 53328528793625) (lf 614467) (lf 136905372803303) (lf 102264245534736)))) (node (node (node (node (lf 1204359) (lf 10201096216) (lf 1204359) (lf 1204359)) (lf 106113677861009) (lf 56630687883271) (lf 15235375275)) (node (node (lf 112710479126669) (lf 15033720928) (lf 112710479126669) (lf 112710479126669)) (lf 1044931881915957384) (lf 1071978770998050958) (lf 1117027414004367540)) (node (node (lf 14161207443) (lf 737347) (lf 14161207443) (lf 14161207443)) (lf 106114751766673) (lf 122609976533143) (lf 3309861)) (node (lf 50029859659795) (lf 35737953558553) (lf 1843297) (lf 3440993))) (node (node (node (lf 9597689991) (lf 102265050841116) (lf 9597689991) (lf 9597689991)) (lf 1859747) (lf 8486430125394151096454) (lf 1974511)) (node (node (lf 81605370651179753903570950) (lf 117659421818926) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 3288703019) (lf 1728595) (lf 16443613405)) (node (node (lf 17044108140551) (lf 123159127523406) (lf 17044108140551) (lf 17044108140551)) (lf 32439284424723) (lf 66526963769417) (lf 3326259)) (node (lf 85837127663781805736280084) (lf 3959775259) (lf 16309346531) (lf 3244397))) (node (node (node (lf 92919001325703) (lf 12214255646) (lf 92919001325703) (lf 92919001325703)) (lf 56628003266567) (lf 14564270217) (lf 132507124990184)) (node (node (lf 2214731791) (lf 12214640694) (lf 2214731791) (lf 2214731791)) (lf 1360113478899417102) (lf 6241820755) (lf 3449251)) (node (node (lf 100615582834823) (lf 16107044954) (lf 100615582834823) (lf 100615582834823)) (lf 1482805) (lf 136904298930329) (lf 3473729)) (node (lf 10551681742394114621454) (lf 35738222010417) (lf 1071984270166999206) (lf 3539321))) (node (node (node (lf 10403029131) (lf 12214255651) (lf 10403029131) (lf 10403029131)) (lf 8486322021408760414342) (lf 13758980237) (lf 134156727894194)) (node (node (lf 1204243) (lf 136351925076026) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 16443416725) (lf 3424537)) (node (node (lf 119307280507029) (lf 136355683172466) (lf 119307280507029) (lf 119307280507029)) (lf 30239992635415) (lf 53332555816989) (lf 3457359)) (node (lf 18143888220177) (lf 1663171) (lf 136904835915945) (lf 113259361976336)))) (node (node (node (node (lf 1335435) (lf 10201284632) (lf 1335435) (lf 1335435)) (lf 864779649611399312) (lf 118211393167559) (lf 129757540335786)) (node (node (lf 25839664226315) (lf 16107044899) (lf 25839664226315) (lf 25839664226315)) (lf 10994520700901422022666) (lf 7583948877) (lf 1693419988130267192)) (node (node (lf 7748434236364146507923) (lf 827459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607913) (lf 999917878962077846) (lf 3162411)) (node (lf 85232590957988797898440714) (lf 35737953542169) (lf 1585320401323098144) (lf 3539297))) (node (node (node (lf 10134610055) (lf 113260167282716) (lf 10134610055) (lf 10134610055)) (lf 1384611) (lf 598087) (lf 1958119)) (node (node (lf 96216999387271) (lf 126455514972206) (lf 96216999387271) (lf 96216999387271)) (lf 7315365933) (lf 63228026216531) (lf 1933532)) (node (node (lf 47832447000599) (lf 133054732320846) (lf 47832447000599) (lf 47832447000599)) (lf 100617462112403) (lf 119311441764505) (lf 3506487)) (node (lf 86322065875085) (lf 12550815898) (lf 958565) (lf 3457393))) (node (node (node (lf 110511187435657) (lf 1597470) (lf 110511187435657) (lf 110511187435657)) (lf 100617059377319) (lf 50033081294923) (lf 132506990739632)) (node (node (lf 97316511015053) (lf 136351656640566) (lf 97316511015053) (lf 97316511015053)) (lf 97318524510351) (lf 7852499029) (lf 3383707)) (node (node (lf 118209782145159) (lf 126458870415456) (lf 118209782145159) (lf 118209782145159)) (lf 7852171315) (lf 9150562459341049888920) (lf 3178821)) (node (lf 1288046537603203086) (lf 1441187618913386528) (lf 66528037642343) (lf 3383707))) (node (node (node (lf 11476787339) (lf 12885426211) (lf 11476787339) (lf 11476787339)) (lf 3825541159) (lf 1062970472097464460) (lf 66528306159701)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 35737416572945) (lf 1540279456911474758) (lf 3326235)) (node (lf 720660063086346376) (lf 1396146674501730326) (lf 15101305045) (lf 3162451)) (node (lf 53328528777233) (lf 11953940565911115726914) (lf 132506789159081) (lf 9664503824)))) (node (node (node (node (lf 873787397950750854) (lf 131951596797976) (lf 873787397950750854) (lf 873787397950750854)) (lf 1335331) (lf 118210990497927) (lf 1974509)) (node (node (lf 43433863553039) (lf 16643981347) (lf 43433863553039) (lf 43433863553039)) (lf 12550774955) (lf 6510206993) (lf 136905574121688)) (node (node (lf 99516071190675) (lf 16107044931) (lf 99516071190675) (lf 99516071190675)) (lf 8855301943827497320616) (lf 66526426882133) (lf 3440943)) (node (lf 102264984453258) (lf 66524816023577) (lf 123709890961569) (lf 3342691))) (node (node (node (lf 13355901063) (lf 10469810204) (lf 13355901063) (lf 13355901063)) (lf 1482921) (lf 729161) (lf 16040911023)) (node (node (lf 113811198697607) (lf 102266795671606) (lf 113811198697607) (lf 113811198697607)) (lf 11879686285) (lf 133605092925651) (lf 3187075)) (node (node (lf 30238650327047) (lf 14362124374) (lf 30238650327047) (lf 30238650327047)) (lf 133602810945683) (lf 136903762043081) (lf 3391803)) (node (lf 121506572181645) (lf 35738222026805) (lf 1612345848116297766) (lf 3309941))) (node (node (node (lf 1138699) (lf 15033171998) (lf 1138699) (lf 1138699)) (lf 127005875314855) (lf 13758980235) (lf 64329148424243)) (node (node (lf 97316510998665) (lf 113262180548666) (lf 97316510998665) (lf 97316510998665)) (lf 1071953480082866318) (lf 14832804051) (lf 3211535)) (node (node (lf 963870386017198214) (lf 16107044965) (lf 963870386017198214) (lf 963870386017198214)) (lf 7852171285) (lf 6241869851) (lf 3342661)) (node (lf 35736342749213) (lf 12953452704) (lf 66528037642281) (lf 9663963152))) (node (node (node (lf 13624500363) (lf 1597603) (lf 13624500363) (lf 13624500363)) (lf 3825541129) (lf 122609439695047) (lf 136905641320629)) (node (node (lf 5570256915) (lf 126456722931776) (lf 5570256915) (lf 5570256915)) (lf 97318524526737) (lf 122610110882003) (lf 3440927)) (node (lf 972865490711134344) (lf 12282380454) (lf 15101304989) (lf 3424599)) (node (lf 53330676293657) (lf 1679561) (lf 1117020816129196200) (lf 136349106503696))))) (node (node (node (node (node (lf 548883) (lf 100065759117336) (lf 548883) (lf 548883)) (lf 106113677893777) (lf 47834058006599) (lf 15906660523)) (node (node (lf 86321394720907) (lf 737315) (lf 86321394720907) (lf 86321394720907)) (lf 11879653513) (lf 1071978770998051014) (lf 16712114357)) (node (node (lf 14161191059) (lf 13826023502) (lf 14161191059) (lf 14161191059)) (lf 106114751783057) (lf 122609976631495) (lf 3195173)) (node (lf 32437673631771) (lf 35737953558581) (lf 15101321423) (lf 3244381))) (node (node (node (lf 2617434119) (lf 10940022812) (lf 2617434119) (lf 2617434119)) (lf 1368227) (lf 127008023044231) (lf 16175177933)) (node (node (lf 43432789794823) (lf 11677491246) (lf 43432789794823) (lf 43432789794823)) (lf 12550758539) (lf 6510157841) (lf 942171)) (node (node (lf 954862087519248530) (lf 16644595832) (lf 954862087519248530) (lf 954862087519248530)) (lf 1466419) (lf 66526426882121) (lf 3195187)) (node (lf 51131384569883) (lf 4094124059) (lf 123709823844512) (lf 3539303))) (node (node (node (lf 9740205152083657170950) (lf 286750) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 56628540153895) (lf 15638012103) (lf 132507192107185)) (node (node (lf 927837190347636870) (lf 117659958689846) (lf 927837190347636870) (lf 927837190347636870)) (lf 26941189316623) (lf 1089987672217763986) (lf 3293443)) (node (node (lf 84023517546404981246148614) (lf 15033172058) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 6863008549520194945170) (lf 136903762026649) (lf 3375425)) (node (lf 990878240020267148) (lf 11658630518499585720364) (lf 128108608413863) (lf 3449251))) (node (node (node (lf 5033385995) (lf 16643981342) (lf 5033385995) (lf 5033385995)) (lf 127005875298439) (lf 893005) (lf 134706483585203)) (node (node (lf 792721505079378060) (lf 126456320278586) (lf 792721505079378060) (lf 792721505079378060)) (lf 62125695688749) (lf 14564368533) (lf 3293461)) (node (node (lf 84628054252200188107210772) (lf 136354877866086) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 1810525) (lf 3342667)) (node (lf 35736342749201) (lf 680003) (lf 132506789404873) (lf 105562780467216)))) (node (node (node (node (lf 1335431) (lf 13087473688) (lf 1335431) (lf 1335431)) (lf 123705863905425) (lf 98530627489893313900199942) (lf 130857723248842)) (node (node (lf 918828891648401546) (lf 1335397) (lf 918828891648401546) (lf 918828891648401546)) (lf 1400875) (lf 1071978770998018190) (lf 2039929)) (node (node (lf 12013756563) (lf 1597530) (lf 12013756563) (lf 12013756563)) (lf 132504104607917) (lf 999917878962176198) (lf 3326245)) (node (lf 32437673615371) (lf 66524816023607) (lf 6510321753) (lf 3473761))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (lf 368681) (lf 8486466154191170060422) (lf 16175194343)) (node (node (lf 81605370723237347941498886) (lf 11677679662) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094009387) (lf 50033618231379) (lf 16376496348)) (node (node (lf 30238650343447) (lf 13825253454) (lf 30238650343447) (lf 30238650343447)) (lf 63225610002451) (lf 66526963769369) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 11584825526706189451290) (lf 1089997568896155810) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 12482723870) (lf 110511187370119) (lf 110511187370119)) (lf 56628540137479) (lf 15638012041) (lf 1085498367919587504)) (node (node (lf 3288473609) (lf 126456051843126) (lf 3288473609) (lf 3288473609)) (lf 1360113478899384334) (lf 7852433491) (lf 3482023)) (node (node (lf 118207768879239) (lf 16241279066) (lf 118207768879239) (lf 118207768879239)) (lf 3825639475) (lf 136903761928345) (lf 3506497)) (node (lf 1288047087694594070) (lf 35737953509409) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 11476770955) (lf 12215148598) (lf 11476770955) (lf 11476770955)) (lf 8486322024707295297670) (lf 15906611405) (lf 134156727763122)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 62126769446959) (lf 9003002018649834406036) (lf 3490073)) (node (lf 119307817394327) (lf 11437233557518980268054) (lf 53332555767837) (lf 3490127)) (node (lf 35736342732825) (lf 1728707) (lf 128108608430249) (lf 117657408552976)))) (node (node (node (node (lf 1597579) (lf 123155503644696) (lf 1597579) (lf 1597579)) (lf 1008894837687255184) (lf 127007486189767) (lf 130857051963562)) (node (node (lf 25839664226311) (lf 16107462768) (lf 25839664226311) (lf 25839664226311)) (lf 102816082665643) (lf 6510207049) (lf 1693419988130136120)) (node (node (lf 1220629) (lf 1597541) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 999917328870719638) (lf 3244331)) (node (lf 102814874558611) (lf 66524816023605) (lf 123710025212121) (lf 3162467))) (node (node (node (lf 11208351879) (lf 117658213859356) (lf 11208351879) (lf 11208351879)) (lf 1417379) (lf 5973286983) (lf 1958095)) (node (node (lf 113809185431687) (lf 131953073193006) (lf 113809185431687) (lf 113809185431687)) (lf 11879686315) (lf 50033618214931) (lf 1958111)) (node (node (lf 30238650327059) (lf 136353267253326) (lf 30238650327059) (lf 30238650327059)) (lf 133602945179827) (lf 123709622509769) (lf 3522871)) (node (lf 121506572230805) (lf 12550750362) (lf 1892455) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 13825064990) (lf 110512261177481) (lf 110512261177481)) (lf 96218610196615) (lf 50033081278475) (lf 1990771)) (node (node (lf 88520417992841) (lf 105565599039546) (lf 88520417992841) (lf 88520417992841)) (lf 97318524477583) (lf 6241820693) (lf 3211529)) (node (node (lf 819738705199775878) (lf 131956428636256) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094107701) (lf 9150593986187708924056) (lf 3195205)) (node (lf 1318945) (lf 1441187618644951072) (lf 62129454243913) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (lf 3825606697) (lf 1695823) (lf 13724904574675183108148)) (node (node (lf 3422740499) (lf 12885639232) (lf 3422740499) (lf 3422740499)) (lf 62126769446953) (lf 1540279456911474710) (lf 3391773)) (node (lf 7969714099905612644488) (lf 1396146124410372118) (lf 123709890928797) (lf 3293523)) (node (lf 53330676293661) (lf 1646787) (lf 136904835670185) (lf 126453501706256)))) (node (node (node (node (lf 1105927) (lf 133051108442136) (lf 1105927) (lf 1105927)) (lf 319523) (lf 127007083520135) (lf 16175177933)) (node (node (lf 25840603750411) (lf 16644333688) (lf 25840603750411) (lf 25840603750411)) (lf 11611234443) (lf 7583948817) (lf 16712106216)) (node (node (lf 99516339658901) (lf 16107724912) (lf 99516339658901) (lf 99516339658901)) (lf 8855234388183685070992) (lf 48934106603545) (lf 3457327)) (node (lf 1286173) (lf 94300641405253634983526424) (lf 123709958095064) (lf 3359079))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 1482925) (lf 860233) (lf 16040714415)) (node (node (lf 783705509597364358) (lf 105565330604086) (lf 783705509597364358) (lf 783705509597364358)) (lf 15906250925) (lf 118211795902611) (lf 3195139)) (node (node (lf 47830836371463) (lf 126458199326806) (lf 47830836371463) (lf 47830836371463)) (lf 102816619585683) (lf 119311441666201) (lf 3244349)) (node (lf 720662262378037388) (lf 35738222026797) (lf 1612345848116068390) (lf 3342709))) (node (node (node (lf 2885787659) (lf 827422) (lf 2885787659) (lf 2885787659)) (lf 127004935774343) (lf 13893197963) (lf 7718330419)) (node (node (lf 97317584773257) (lf 117660227125306) (lf 97317584773257) (lf 97317584773257)) (lf 1071953480082833550) (lf 16443416787) (lf 3244303)) (node (node (lf 963870385950048390) (lf 16241279077) (lf 963870385950048390) (lf 963870385950048390)) (lf 12148170901) (lf 6107586635) (lf 3162439)) (node (lf 53328528793629) (lf 12953452704) (lf 108807456308923179341512744) (lf 10939924496))) (node (node (node (lf 7453250302387237781643) (lf 13825064995) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7046897705) (lf 113813078204559) (lf 16443662549)) (node (node (lf 5570453523) (lf 131954281152576) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 119311441748167) (lf 3473695)) (node (lf 972865490711117960) (lf 12282380438) (lf 14832803997) (lf 3473751)) (node (lf 53330676293649) (lf 1745097) (lf 1117024664621220008) (lf 85772107743256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 102264782405656) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863938193) (lf 56630687899719) (lf 15906463915)) (node (node (lf 112710479093899) (lf 1335386) (lf 112710479093899) (lf 112710479093899)) (lf 15637815465) (lf 999912930287337614) (lf 136905641074869)) (node (node (lf 10403111059) (lf 14362001475) (lf 10403111059) (lf 10403111059)) (lf 132504104607919) (lf 122609976631447) (lf 3227941)) (node (lf 50029859676187) (lf 66524279136309) (lf 14967038159) (lf 3318163))) (node (node (node (lf 4764917767) (lf 95667980976156) (lf 4764917767) (lf 4764917767)) (lf 1400995) (lf 8486466157489772093634) (lf 16175177901)) (node (node (lf 43433863536647) (lf 13087653934) (lf 43433863536647) (lf 43433863536647)) (lf 6862972516324592599178) (lf 7584096273) (lf 942139)) (node (node (lf 1237015) (lf 117661569302606) (lf 1237015) (lf 1237015)) (lf 32439284441139) (lf 66526426882073) (lf 3277107)) (node (lf 51131384569877) (lf 3959840811) (lf 1859683) (lf 3211625))) (node (node (node (lf 84122371432583) (lf 1335326) (lf 84122371432583) (lf 84122371432583)) (lf 30239724199943) (lf 13490512009) (lf 132507192074417)) (node (node (lf 1187857) (lf 12214550582) (lf 1187857) (lf 1187857)) (lf 11142049619144025096206) (lf 1744981) (lf 3326211)) (node (node (lf 100615582834835) (lf 827482) (lf 100615582834835) (lf 100615582834835)) (lf 8929043885775664726162) (lf 136904298930377) (lf 3408193)) (node (lf 990879889489035404) (lf 11658617006051033448476) (lf 127008828350631) (lf 3473785))) (node (node (node (lf 5033517067) (lf 11677319203) (lf 5033517067) (lf 5033517067)) (lf 6715398561535624495238) (lf 14832738507) (lf 133605898215603)) (node (node (lf 792721505079378056) (lf 131953878499386) (lf 792721505079378056) (lf 792721505079378056)) (lf 35737416622121) (lf 16443482325) (lf 3211543)) (node (node (lf 84628054252200188107210760) (lf 133057014022256) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 31339772796967) (lf 53332555817045) (lf 3359055)) (node (lf 53328528793617) (lf 811075) (lf 132506789404841) (lf 9664225296)))) (node (node (node (node (lf 1597575) (lf 113259898847256) (lf 1597575) (lf 1597575)) (lf 123708011454617) (lf 98531217785703672605851654) (lf 130857723248810)) (node (node (lf 918828892453707914) (lf 15435874339) (lf 918828892453707914) (lf 918828892453707914)) (lf 32438747504683) (lf 8781650092016033906830) (lf 66527500640313)) (node (node (lf 14161240211) (lf 15033172035) (lf 14161240211) (lf 14161240211)) (lf 132503030833297) (lf 999917878962176150) (lf 3309863)) (node (lf 50029859659787) (lf 66524279136297) (lf 6510321697) (lf 3490145))) (node (node (node (lf 11208302727) (lf 10469531676) (lf 11208302727) (lf 11208302727)) (lf 434221) (lf 8486466157489704943750) (lf 16175194319)) (node (node (lf 96216999387275) (lf 123156980039726) (lf 96216999387275) (lf 96216999387275)) (lf 7315234859) (lf 63227757764691) (lf 1999084)) (node (node (lf 47830836387863) (lf 126457662455886) (lf 47830836387863) (lf 47830836387863)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 3424567)) (node (lf 88521223397525) (lf 102816351084699) (lf 827491) (lf 3375473))) (node (node (node (lf 110512261111943) (lf 12885426206) (lf 110512261111943) (lf 110512261111943)) (lf 88858040197222780681601030) (lf 1044953874296258696) (lf 132507124990128)) (node (node (lf 82208726765350394861289480) (lf 131953610063926) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1360112928808026126) (lf 5704933397) (lf 3514795)) (node (node (lf 118209782161559) (lf 16643981402) (lf 118209782161559) (lf 118209782161559)) (lf 4094074931) (lf 9150593986187843240136) (lf 3522881)) (node (lf 1288047087694594062) (lf 1441187618913452080) (lf 1071983720075411622) (lf 3219847))) (node (node (node (lf 13624254603) (lf 12482723875) (lf 13624254603) (lf 13624254603)) (lf 1384489) (lf 14832738445) (lf 133605831098546)) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (lf 62125695688721) (lf 1761367) (lf 3522841)) (node (lf 119307280507017) (lf 1396146674501828646) (lf 53332555702301) (lf 3539279)) (node (lf 53328528777241) (lf 1859779) (lf 136905372803273) (lf 9664413712)))) (node (node (node (node (lf 1335443) (lf 10201374744) (lf 1335443) (lf 1335443)) (lf 1008911880453062800) (lf 113812943986823) (lf 1941613)) (node (node (lf 25840603766799) (lf 16241279011) (lf 25840603766799) (lf 25840603766799)) (lf 11745468587) (lf 7583948873) (lf 1693419987324829752)) (node (node (lf 10182981059645553156114) (lf 15435874371) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 132504104607889) (lf 1777753) (lf 3309867)) (node (lf 102814874558603) (lf 35737953443865) (lf 123710025212065) (lf 3260771))) (node (node (node (lf 13355835527) (lf 10469720092) (lf 13355835527) (lf 13355835527)) (lf 1482915) (lf 7047028807) (lf 1958063)) (node (node (lf 113811198713999) (lf 133052584837166) (lf 113811198713999) (lf 113811198713999)) (lf 11611234445) (lf 63227757748243) (lf 1949918)) (node (node (lf 47830836371475) (lf 14362034262) (lf 47830836371475) (lf 47830836371475)) (lf 102816485367955) (lf 136904298930391) (lf 3211577)) (node (lf 121506572230797) (lf 102816283967642) (lf 57731273252903) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 14362001438) (lf 110512261243017) (lf 110512261243017)) (lf 127005338443943) (lf 12175256454401242972170) (lf 7852679251)) (node (node (lf 97316511015049) (lf 12482797626) (lf 97316511015049) (lf 97316511015049)) (lf 792729753094504590) (lf 7852433429) (lf 3293449)) (node (node (lf 963853893275631750) (lf 133055940280416) (lf 963853893275631750) (lf 963853893275631750)) (lf 7852204085) (lf 6241869907) (lf 3227973)) (node (lf 18144022470681) (lf 1581232) (lf 66527500755017) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 548899) (lf 11476885643) (lf 11476885643)) (lf 3288670217) (lf 5302214727) (lf 16712114419)) (node (node (lf 5570224147) (lf 123158187999296) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 1540279456911376406) (lf 3359007)) (node (lf 972865490711134356) (lf 100617327796375) (lf 15101305037) (lf 3342675)) (node (lf 35736342700049) (lf 1679555) (lf 1117024664621465768) (lf 131951059927056)))) (node (node (node (node (lf 1006706695) (lf 136349643374616) (lf 1006706695) (lf 1006706695)) (lf 352291) (lf 127008023109831) (lf 16175177901)) (node (node (lf 43432789794827) (lf 100067235512366) (lf 43432789794827) (lf 43432789794827)) (lf 102816082649227) (lf 7584096333) (lf 16712106200)) (node (node (lf 117108525703317) (lf 16241279043) (lf 117108525703317) (lf 117108525703317)) (lf 8855301943827497320592) (lf 53332287348809) (lf 3506479)) (node (lf 33537051025429) (lf 1531963) (lf 1013431976714764448) (lf 3424615))) (node (node (node (lf 7305658333200028598407) (lf 131951865233436) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 98967590600866) (lf 598025) (lf 1974385)) (node (node (lf 927820697673220230) (lf 12214362166) (lf 927820697673220230) (lf 927820697673220230)) (lf 15906218125) (lf 133604958691475) (lf 3227907)) (node (node (lf 47832447049751) (lf 131955757547606) (lf 47832447049751) (lf 47832447049751)) (lf 133603213631667) (lf 136903762043033) (lf 3277117)) (node (lf 8117288054694580748428) (lf 35738222026781) (lf 1612345298024710182) (lf 3252619))) (node (node (node (lf 1812062219) (lf 15435874334) (lf 1812062219) (lf 1812062219)) (lf 100617059360903) (lf 927853687049044106) (lf 7718199347)) (node (node (lf 6493974569610265067656) (lf 12482986042) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1071952929991475342) (lf 14295916693) (lf 3457297)) (node (node (lf 1253401) (lf 16643981413) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 6107586587) (lf 3211591)) (node (lf 18144022437905) (lf 1597507) (lf 108807751456828358694338600) (lf 95667175669776))) (node (node (node (lf 1155085) (lf 13825761358) (lf 1155085) (lf 1155085)) (lf 11879653543) (lf 122609439694991) (lf 16443662517)) (node (node (lf 10134659219) (lf 133053792796736) (lf 10134659219) (lf 10134659219)) (lf 106114751783081) (lf 119311441748119) (lf 3490079)) (node (lf 1269787) (lf 100617260679318) (lf 14832738461) (lf 3490135)) (node (lf 88521223381137) (lf 1745101) (lf 16040960227) (lf 10200793112))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25b63f882ef115d 0x25be17782f71145 0x25bc3ef82ed0fc9 0x25c624c893492df) (w 0x25c165497392b2 0x25de3e9879c92eb 0x1d144bcc7d30ded 0x1c6a4bec1cd12f7)) (q (w 0x26063cf897f8f8a 0x25624c1c0730915 0x1d124c2c9530ba6 0x14b440d49878fa6) (w 0x2f24c4c96912aa 0x2dc245498b80e6 0x1a4c36687c6931b 0x1b443a747c78f42))) (q (q (w 0x1bea4c7c3d50e9f 0x1d324c8c79f0f8a 0x264e37f83d50d9e 0x1f0a4cac17f0765) (w 0x26663a489978f8a 0x1ec24cdc3d50d26 0x12323d8c7c30f8a 0x644470499d8066)) (q (w 0x26862d585c8933f 0x1c624d1c53d0801 0x25e43e049a58fa6 0x1e2a4d4c1d1134f) (w 0x26b63e189ab8f8a 0x1e224d7c5d30d21 0x26ce0e889b192f2 0x122a4dac7d30f81)))) (q (q (q (w 0x1f0c34a49b78122 0x1f4c3c449b98d96 0x26f64bb87c09377 0x26fe2e989af0b72) (w 0x27064b084a70fe9 0x270e43084a70fb1 0x8c43ac87870e15 0x1b343d049c587e6)) (q (w 0x261e4c38718938f 0x16ea4dac9b50e59 0xfbc30647c78f8e 0x100c24249c987d6) (w 0x273620f84849397 0x1eba4e7c2830bf9 0x1c424549d18fa6 0x275622c848a93a7))) (q (q (w 0x12324ebc6d10e01 0x1efc3d549d9816a 0x1b8230cc6190e0e 0xa8416f46e18f22) (w 0x276e12482c88f57 0x5fc4eec28d0769 0x1c640e782cb13bf 0x1fea369c6d30dee)) (q (w 0xcfc1be46f7894e 0x52c12f83808e33 0x278e253894a93c3 0xf524f2c9a50f5d) (w 0x15ac41f49e785da 0x1ed437e49e99296 0x100c24649eb8e3a 0xf441df883693db))))) (q (q (q (q (w 0x27c60a3837c93df 0x73a4f9c14d0a25 0x7943f849f58322 0xd0c00d49f783d2) (w 0x107c4a449f98452 0x1f3439149fb926e 0x27f61c6836e8e47 0xba617485db0c85)) (q (w 0x176e01e841904d1 0x73a3cec9d10f39 0xe9416789d193d6 0x26540e749ff8746) (w 0x280638e86cd0dfa 0x280e0f1812d03a1 0x1842502c61b0c95 0x1efc3ab4a078c36))) (q (q (w 0x282e29f86a09413 0x1832506c6770cd9 0x25ec0e84a0f8c36 0x15242d14a1187a6) (w 0x2424441801a9427 0x1e3e3c8878e942b 0x1ed43b54a178e9a 0x28663c8876c8ed7)) (q (w 0x1cea365c6cb0e5d 0x221c00d473b8fa2 0x6540cb8887921a 0x21d400d4a1b91be) (w 0x244400d487591de 0x21c400d488b9116 0x15dc2d0487191b2 0x168c2a485430802)))) (q (q (q (w 0x15cc2004a1d8b0a 0x14cc4d14a1f8aee 0x243450e89289347 0x1c76366871c9443) (w 0x1cb2511c74b059a 0x26d41b94a258fa6 0x28a64cc8694944f 0xdcc515ca250e89)) (q (w 0x28be3678732945b 0x1dea518c6ff06e6 0x28d637d8a338f8a 0x1f4c3bc4a3789ee) (w 0x1bea51dc7c11473 0x28bc1ba4a3d8d96 0x41c0ae4a3f8dfe 0x290e38d82cc9483))) (q (q (w 0x21b6460886d0035 0xf6a368c6d10e41 0xe344a1472185f2 0x234a522c8f3118a) (w 0x291e46488c50a42 0x1a7a524c6cf0dfd 0xe344ac4a4b8a7e 0x1c12526c8c911ee)) (q (w 0x1cde11887370f9e 0x1c7a527ca370395 0x1b3e37f82cd0d9e 0x1c2419786c30e4d) (w 0x220e441823e8d87 0x1c32528c75307e5 0xb7a364c2310d92 0x19dc34f470d80e2)))))) (q (q (q (q (q (w 0x29562c186b694a7 0x295e1d980770761 0xe0a52cca1707a5 0x145252dc2250452) (w 0x184252ec3e907da 0x18f435b4a5f8542 0x298e18383d694c3 0x19aa30cc6190461)) (q (w 0x16ac3074a658cee 0x29a651183d294cf 0x1d9a535c5850d6d 0x104c24647678fa6) (w 0x29be33b869a94db 0x29c612b85e70b99 0x1cba539c9c70ef9 0xc341ed472f92fe))) (q (q (w 0x29d610783d892ff 0x123424280750179 0x29e61f4842c94ef 0x22ac53dca3703a1) (w 0x98416f4a7d9092 0x21041df88e894ff 0xfa41f785ce9503 0x2a162e985bc9507)) (q (w 0xe72543c99303a1 0x1c341da47378e6e 0x6a386c6b5053e 0x6a544c869114e) (w 0x49252dca5d14b6 0x2a2e08084e9036a 0x21fe482887f0035 0x2512546c35d0249)))) (q (q (q (w 0x742547c839030e 0x143a548c2cd13d6 0x9a225ec533097a 0xa0c3284269844a) (w 0x2a5619883b09527 0x2a5e0a3833d06f9 0x1eca54cc4490ca1 0x1e43084a9b8d9a)) (q (w 0x22ac29088b8953b 0x2a86211848c953f 0x190a551c2eb07a9 0x1cc06f49e593ca) (w 0x10842464aa580da 0x2aa625387ee954f 0xfac2424aab9296 0x9244a44aad87d2))) (q (q (w 0xc941d84aaf918e 0x24fa559c28d1563 0xec2464ab5894e 0x2ae639782ce956f) (w 0x1c0c55dc7cd0d71 0x1a4a55ec231000e 0x19cc34a4abf8ba2 0x2b0629686948ce7)) (q (w 0x2b0e165898707a5 0x1ae635d86b9000d 0x1a5a35dc03d0919 0xb7a562c373136a) (w 0xe3440f46bb8d76 0xc4c1eb4ac78716 0x227c1c688a29593 0x2b3612482ce9597))))) (q (q (q (q (w 0x2b02567c3910d29 0x9242df4ac18722 0x16b611585ac95a3 0x1852569c6cd0e61) (w 0x185256ac07700f2 0x1faa56bc07300ea 0x28ac4fe4ad9894e 0xe341ea4adb87aa)) (q (w 0x2b7e253893095bb 0x183a570c5d30d2d 0x1b343a54ae38c36 0x2b9627385808d9b) (w 0xf54366c6cd0f65 0x2b9e33886b08f67 0x2182574c61b0d59 0xe344274aeb894e))) (q (q (w 0x2bbe55a87ec95db 0x2bc6477838d1249 0x2b664958ad91261 0x1a2a4f2c9e50595) (w 0x28ac1b84af389c6 0x2b9a57bc3d115eb 0x9fc16d4af98aca 0x1e8656987a095f7)) (q (w 0x1aca569c6710d5d 0x17943254afd8c2e 0x2c06170865095ff 0x1dca581c4e70d65) (w 0x19c434a47738f9a 0x2c1e2e885b8960b 0x1fda584c65110c1 0xbb4585c8b505d6)))) (q (q (q (w 0x25bc5854b0d8586 0x2c3e51c87ae9617 0x144a588c3911201 0x2c5629a8b138826) (w 0x27323cfc7c50f3d 0x289c34949cd8c72 0xe401e8514944f 0x2c662708400962f)) (q (w 0x2c6e47e849d0fc9 0x192c32782870bf5 0x14bc29a8400963b 0x2c862a38400963f) (w 0x1a52591c4db0801 0x8e418f4b258a4e 0xc941dc431f8642 0x2c9e51287ae8643))) (q (q (w 0x2ca62de87a106e5 0xb2a595c2a305bd 0x200400d4b2d8e3a 0x1b2c1b84801901a) (w 0x1c55d8752965f 0x8cc00d4abb87e6 0x2cc62d3866a8467 0xee21c1c33f0705)) (q (w 0x138c3564b33867e 0x2cde22485a2966b 0x164a02ac0550801 0x1aa44564a5994b2) (w 0x127445a4b399142 0x27ce4d189f29677 0xed259ec4e70cd1 0x148c2c94b3f854a))))))) (q (q (q (q (q (q (w 0x17d429d869a9683 0x1454221850e9687 0x2d1e04b87e0968b 0x1b0c1184b49913e) (w 0x2d2e1a986590d87 0x38a5a6c6a91295 0x18cc5334b4f88de 0x73451a84f494cf)) (q (w 0x2d4e4d8859296a3 0x4bc0e64b55839a 0x2d6619f866e96af 0x2aea5adc33306f9) (w 0x19a25aec45308aa 0x28f40e84b5f8b56 0x19943454b6186e2 0x28a41e84b6386be))) (q (q (w 0x174433886909453 0x2d9e2e4866916cb 0x19425b4c3130c99 0x2db635a8b6b8bc6) (w 0xf625b7c1910399 0x28243b84b718402 0x2aea504c4a907e6 0x10025b9c4b5095a)) (q (w 0x2c825bac5490a86 0xd7c1d845418a82 0x2dde0c281cc9643 0x2d5c0978523146d) (w 0x1f540ec87fc96f3 0x161c20f851496f7 0x18f457d82de96fb 0x274e03c89d295f7)))) (q (q (q (w 0x2dfe22c86210c19 0x2e061af83b50689 0x96c5c1c623047d 0x19a4337835f1702) (w 0xff422284c30b96 0x16ac35a860f0852 0x2e1630f85fc9703 0x2e1e3408679047e)) (q (w 0xcd411f869f1709 0x2e1c334866b09b2 0x22ba5c2c2830802 0x130c2c18b878932) (w 0xd7c5c14b89914e 0x22d45c486690cde 0x99c5c283fd0bca 0x21a42e485cf0506))) (q (q (w 0x2e0e2d586b5114e 0x1064334867d0801 0x22a45c18b810a0a 0x183c22e845b00f2) (w 0x1ad445388690c2a 0xd125c0c0110b56 0x19a433782a50d02 0x4443485ab1702)) (q (w 0x1aa459f88a08d03 0x28bc3bf4b81915a 0x28f41b84a2f86e2 0x1a725c2c1cd1707) (w 0x1e443d185b90ba2 0x22d25c4c4f70efe 0x26ac2c94b8b8c36 0x157c27a477b8ef6))))) (q (q (q (q (w 0x1f4c3808779039a 0x1c063c987890ea2 0x28d40e84779827e 0x10b424447d389ea) (w 0x1ad445389ab8b0e 0x2e365c080710d02 0x186c5c7c4991169 0x22a42c188af1723)) (q (w 0x200c0998b889727 0x19e434f85170a8a 0x7325c4c89f1166 0x2e5609f8a37946e) (w 0x2e2a5cbc58b0b11 0x2e2e3d185b90ba6 0x75428b85730b49 0x1bfc3bf81cd09ee))) (q (q (w 0x212409f8b8b0f22 0x2e2445c8b97115e 0x227c5c988ab0812 0x1dc30a85a702fe) (w 0x2e3445486b51702 0x2282340c6811166 0xa9459946ff8d52 0x96c2f385ca9703)) (q (w 0x2e3619f86fe9713 0xf725ccc52d0b25 0x9fc1344b9b8622 0x2e7e0ee8826973b) (w 0x2e863408b811671 0xec2244c6b50911 0x22b437f8ba3867e 0x1a063408ba100ee)))) (q (q (q (w 0x180c5d0c67d0cd1 0x18141dc46818d02 0x229c59c89f90cde 0x2e9633e866c9673) (w 0x1a0400d8b39021a 0x1ac2340c869114e 0x19e434f886989c2 0x2e9e30283b09673)) (q (w 0xe025d4cb59067e 0x2ea437f4bab84b2 0x15943584bad915a 0x1de63bc8592975f) (w 0x200c4518b71104d 0x2ec60f181e903ba 0x227c33e8baf0ef2 0x21244578a9f175a))) (q (q (w 0x161c2c288ab115a 0x2ebe5c888a8975b 0x5ca3adc75b07e5 0x2e7c2c94bb3808e) (w 0x1bfc19f8ba4973f 0x169c5d04ba5915a 0x15d40474b8b9716 0x11c07085a5057e)) (q (w 0x24404c87df041a 0x12d44018b5d08f2 0x13e428b85250a4e 0x1e443b6877f09ee) (w 0x2e9444f813f1716 0x2ebc45788ad1092 0x22a45c988ab0812 0x229459c88b9175a)))))) (q (q (q (q (q (w 0x131c1ff88b110ce 0x22cc340801d0012 0x1a062d58ba08a4b 0x167445745258a4a) (w 0x2ce631a86b68edb 0x200a5aec39b1145 0x149435b4b8b829e 0x26f434b4b938c6a)) (q (w 0x22cc45a85d30b72 0x164c4dd872c974b 0x26ee1078a1c8e5b 0x2eb633485ff0d6d) (w 0x27e23bfc7910efd 0x139c2ce4baf854a 0x22bc2928bad09c6 0x14965c988a91722))) (q (q (w 0x22a25c9c20d0b45 0x1d4439a4bad8932 0x143401d850e8e6b 0x122c01b8484976b) (w 0x2ee65c388a8976f 0xdd25ddc1d50b41 0x18d45d64bbd8e6a 0x10ac2864bad8d6e)) (q (w 0x2edc2164bbf976a 0x1ad44d5442d890a 0x2ede28b85929357 0x14945e0c6210801) (w 0xe41344525914e 0x7325e1c37b06fa 0x12743ef4bc5827e 0x1d4a5e4c20d178f)))) (q (q (q (w 0x1d4e1f987950f9a 0x19d43ac87870f75 0x136c3584bcb87e6 0x229c310840109ba) (w 0x174c2dc45258a4a 0x1e2c51984f4979b 0x2f46085837c979f 0x1a825e9c6330d6d)) (q (w 0x1d5c1f94bd58bd6 0x172c01e84288eaf 0x108c2e74bd78b92 0x273c2e74bd984ba) (w 0x19dc35649cf8b92 0x2f764c1861097b7 0x2ee62c185871771 0x10b631a84590859))) (q (q (w 0x22d25efc2830bf1 0x4bc4014be1970e 0x19dc3574be389ee 0x15525f3c52517cb) (w 0x2fa62868515029e 0x22ba3acc75907e5 0x1aca5d6c8b5175a 0x14945d68beb943e)) (q (w 0x2ee445a4bad914e 0x15942bf8b9e9773 0x1f0c3e2878b0d66 0x212435786710d22) (w 0x22d44598a9f0ba6 0x22ba3e1cbb91172 0x2f9c5d687c317d6 0x1f0e29288a70802))))) (q (q (q (q (w 0x2c725cfc62b0d6d 0x1f0c315852517ce 0x2eb615a864e8f87 0x79c45183170fbd) (w 0x17443254bb983d2 0x2eb65d6861097cf 0x1f0c33c85250d5d 0x2fae09f83708cf3)) (q (w 0x22d45f6c62b1639 0x149459c88a90932 0x139c271876d0cf2 0x2c7445a476d8f86) (w 0x15cc5f04bef8932 0x18d4454862b0d5a 0x1db63b687c30a4a 0x1ada5f0c11f09d9))) (q (q (w 0x1ec22f476d8eda 0x22d25f8c60f0c1a 0x2f725f9c8b3179a 0xe6c5c54bdd88ba) (w 0x1ab2565c8a31596 0x2fd633e8b8b8ae6 0x22a45c58bef115d 0x2e3444f4b8b8d6a)) (q (w 0x15f441381dd0ef2 0x22bc54f86ad0aca 0x2e2c2c288ad1092 0x1f0c33c876d0cda) (w 0x22a25c5c8ab0a4a 0x19f45c54b8d97de 0x2ee432747c38f86 0x161c5c688ae9717)))) (q (q (q (w 0x1db435a87c30b06 0x1ab233cc5250cf2 0x16142ce476d943e 0x2e3620f850c8f87) (w 0x1aca340c6810cf1 0x1a042008bb988ce 0x14942d5860d114e 0x192a33cc6790c66)) (q (w 0x9042dd46818bc6 0x43c1d986fe97df 0x1db426e86650986 0x22b433c8525114e) (w 0x28a61cd8a288dff 0x1bfc25d85770801 0x73a33cc8a70cf2 0xe2c1ea46ff8132))) (q (q (w 0x149433c86b297ef 0xdf401c837a8cf3 0x16b61f785ac97f3 0xd22546c1031519) (w 0x89413343498452 0x9b6112826c84cf 0x10ba261c3ed0985 0xfa4213442f87d2)) (q (w 0x10a61f48428884f 0x13121a3c229068d 0x89c15344c587da 0x117e1f5845e854f) (w 0x10aa135c22504d5 0x8a41a2442b87d2 0x27362c389cc868b 0x176a585c3c91615)))))))) (q (q (q (q (q (q (q (w 0x16c42ee45db844a 0x19d62d986748bbb 0x115a208c3e10821 0x87c149445787c6) (w 0x177e2d885de8527 0xcba2f0c5b10bc1 0x874127432f8442 0x12e61f284b8849f)) (q (w 0x103a128c21d04a1 0xf84206440f87c2 0x16a611185a8881b 0x2c5225ec1490979) (w 0x18f44c64b158b06 0x2ff60a58baa97f7 0x2d2a5ffc5850b45 0xf945b94b4b8b66))) (q (q (w 0x1b16362800696e7 0x1a363c6c7000d 0x1afc00346bd8d7a 0x1e36080068d7f) (w 0x8c2360c7030461 0x1c1c11847038e0a 0x1c1e38482308e0b 0xfca118c70b0461)) (q (w 0x1f4437a43f38eaa 0x1bae3e286ea8deb 0x1bb236fc7b50dbd 0x1d4437746ed8f22) (w 0x1c263e687948ddf 0x1c4a385c7cd0eb9 0x1f3c39247138f9a 0x1af63e786bc8e4b)))) (q (q (q (w 0xfca381c7cf0e05 0x1efc3b043f38f9e 0x1afe3df86be8ea3 0x1d5a382c7bf0e09) (w 0x1eb43cb47558f7e 0x1e3d680068eaf 0x1b5a383c7ad0e0d 0x1e1c36c46d78f0e)) (q (w 0x1b963c386e48db3 0x1b123aec7870ee9 0x1e1c3ac46c58f0e 0x1bce3a186f28eb3) (w 0x1caa388c7430e21 0x1d0c363472b8e86 0x896112801a8d8f 0x6a11bc2370035))) (q (q (w 0x86c00d422b8456 0x89e113801a8437 0x6a114c2290035 0x223400d4235846a) (w 0x1d86423801a8e87 0x6a3bac8910035 0x225400d47879132 0x1e56412801a8f23)) (q (w 0x6a3cbc89d0035 0x3411f401b8fba 0x4e009823e801b 0x8fa00bc017047d) (w 0xf9c2d4423f90f6 0x13745b145a98b5e 0x8ae1f7822a8b5f 0x1d0a10dc8790435))))) (q (q (q (q (w 0x214c3b04743922a 0x1dd648c87748ec3 0x1e423c3c9210f0d 0x20c43ca4791923a) (w 0x1e5e49287968f2b 0x2d2a00dc7e90035 0x1dc54e47ad8442 0x1efe0f18b788f6b)) (q (w 0x10aa3e2c7990b51 0x3411447cd806e 0x15e42d047cf8026 0x1f761df83d08fa3) (w 0xf523f4c46d0c9d 0x6641d948258736 0x21e608783b2908f 0x13d2394c6c50e51))) (q (q (w 0x1a5a43dc6951476 0x61c5e2488d932e 0x22563128b1c9123 0x19ba44cc4db1679) (w 0x1ada44ec66b09ba 0x4dc3634a3b8c72 0x2f1a54ec1d1027a 0x42c2614b3d8422)) (q (w 0x2d8e08884c29697 0x16825bcc6c70f35 0x1a5a600c579040e 0x30161ea8c039332) (w 0x193c32582e10ba2 0x302631686b6980f 0x4c00b800d1511 0x30361468b209817)))) (q (q (q (w 0x2d5a607c49d1151 0xc945984c11830e 0x304e09f8a869663 0x2d4260ac33f0765) (w 0x4cc43d4c17825e 0x22dc35288ac90f7 0x2cf659e88a29833 0x72a60dc61f0c9d)) (q (w 0x61c41341cb946a 0x307e09984f4983b 0x21ea610c0350449 0x77c3e9487b8722) (w 0x1a523e9c527025e 0x28e43e08c2395ce 0x1c0c3d385dc984b 0x1c0e2c1859c8bbb))) (q (q (w 0x26452747a79156 0x77c5ab4a4f8812 0x30a62c28b38984f 0x200a5e8c11117a1) (w 0x80c451896f104a 0x209610381d50412 0x1832615c0370a29 0x16ac58e4c2d88ce)) (q (w 0x2962617c62b0a4a 0x19fc6054c3183ea 0x192c57485e71867 0x183c233829b163a) (w 0x14944538bf10c1a 0x9042e545258c56 0x15fc2004c358ba2 0x30e63598c378afa)))))) (q (q (q (q (q (w 0x2f8633e84bb17c1 0x302a59ac4e11669 0x17942e44c3b861e 0xeca61ec4190c5a) (w 0xc5c1ed4c3f86be 0x310e20c85c89883 0x192a622c5ab1879 0x18cc4d04c47888a)) (q (w 0x312619a837c9343 0x18cc625c5ab0c19 0x1a5c1ab8674989b 0x19f425d866886af) (w 0xd5e1ab8690989f 0x19aa628c05302f5 0x3dc25c4c538cfe 0xf6a07bc4f309ee))) (q (q (w 0x100c4d04c55840a 0x1d543c2857098af 0x1e1623580e08ae3 0x1ea2502c62b1409) (w 0x285c2c94c598d92 0x19c43354a1787a2 0x173c22285ca98b7 0x2f3e5e7859298bb)) (q (w 0x193c33f85f31875 0x22d430d8ae9140a 0x2ba624d87df0932 0x2ba2618c3bf1861) (w 0x30bc2924ae98c56 0x228423a8ae90a4b 0x22b435288b70d52 0x2e7c5c74ae9971e)))) (q (q (q (w 0x312c2338bf0985f 0x198c3574c3b8b56 0x11d42c48c2e9897 0x106c2004c2f8b16) (w 0x3186623850c98bf 0x3184631c4491409 0xdc2630c62b0c36 0xc9419f889f0722)) (q (w 0x19fc19c866a98cb 0x17b43118c0b18cf 0x18cc20c89a117e2 0x31a61fd88a70b56) (w 0x19865f886610d5d 0x186c29283fb18c2 0xed2635c8a70c56 0x31be1528c6d832e))) (q (q (w 0x228423a8c6b171d 0x22b435288b70d52 0x14945c74c6b985e 0x22dc35488a108ea) (w 0xf52292c8ad0d4a 0x25e44518acb0e8a 0x302c0e685f316d2 0x18441d9829b02fe)) (q (w 0x117c33f8663024e 0x31bc357851105c2 0x318c3278b8b17e2 0x22e4453861b188e) (w 0x212435a8b8f07f6 0x11d461786a5116e 0xff42c583fb0b02 0x22846358ae90a4a))))) (q (q (q (q (w 0x1982565c8ad0d52 0x14941fd8acb1722 0x1a9445b8c6b0d6a 0x149623a88a7115a) (w 0x2f8a565c2090b41 0x130a574c5170a92 0x13ca5b4c45f0022 0x102427b4b8b8812)) (q (w 0x2e4614d83b4971f 0x16b25f1cc630b45 0x28145f88c0b8bca 0x19e2617c61b0c56) (w 0x14944578c1917c6 0x31c619f837a98d7 0xbd40998131049d 0xf5427b85bd0e22))) (q (q (w 0x1d3c51c89770f36 0x2e943e587c10b52 0x174c0f6839b0d2e 0x228a098c8b51166) (w 0x22cc204813107b2 0x112445588031342 0x145c29a85490886 0x209c32a88b90b46)) (q (w 0x306433c85a10af6 0x93e6358525115e 0x227c388c1270e31 0x76c4488ba5839a) (w 0x30cc3574c6b830e 0x275c63588a312fe 0x209c20485b90f4a 0x17cc2bd85a71166)))) (q (q (q (w 0x16945f88c3b0ba2 0x2284631861b140a 0xfec23a88a70d52 0x22ac35a8c190cf2) (w 0x93c45688490b06 0x316a5f8c525115e 0x31942dc89af0b4e 0x28e439a89c70f82)) (q (w 0x102457487810efa 0x268409788b30ba6 0x152422184491006 0x130a619c6790a2e) (w 0x1aac334866b0686 0x49262dcc3b0b56 0x31960bd817d01fe 0x4c640185270261))) (q (q (w 0xa1c1ee88a318ca 0x22e42fb844d0476 0xeca635c82707fa 0xec0cc8175151a) (w 0x113c21780090016 0x4c4217c3fd00a6 0x31ac41388a3178e 0x1ad462d88b30812)) (q (w 0x15ec453847507fa 0x1aa44508c330b4a 0x22d445688b91092 0x93c2c188ab17e2) (w 0x22bc60c86550cf2 0x1aca098c3d90a4a 0x2f24457424f8c36 0x2d9a5e3c1310a4a))))))) (q (q (q (q (q (q (w 0x22cc37d85ab132e 0x157c201840916ae 0x306427a84f70956 0x22e4293813103aa) (w 0x30740e64b67825e 0x1e043a789d7104a 0x2f1c401812f16ce 0x22b42ce86b51092)) (q (w 0x75429288af1172 0x1e9c12788b50262 0x2d723d3c525115e 0x1f043ef86970422) (w 0x2ba453e8a390132 0x4bc0ea85d30812 0x93c45a85171092 0x14d445588b90262))) (q (q (w 0x19e43d385491006 0x209629288af1832 0x112441289a11165 0x306433c87a70886) (w 0x22d23d3c525115e 0x4c42cb8bc7173e 0x209629288af0f4e 0x1024459863318b5)) (q (w 0x2d5c37d8a3309ee 0x20944018527025e 0x22e423a88a709de 0x75460c867907fa) (w 0x61c35488a10262 0x22b42bd88271092 0x209629288af0f4e 0x186c630862b0cc1)))) (q (q (q (w 0x1f7c59d83fb14fb 0x11d433c88a7041a 0xfec4538a7c95d3 0xac436487bc94fb) (w 0x9141a784d10cea 0x1a4c34b83d107aa 0x265c3a2837306e2 0x73437d89790d96)) (q (w 0x2af259dc39b025a 0xbd4094812b013e 0x7340e782b10782 0x1d3c4eb83d107aa) (w 0x158c23b8bf2813f 0x19b433584ab0b4e 0x1e943e586930ce2 0x227c19f809f0f06))) (q (q (w 0x2294458839b1676 0x15940ea865510ce 0x209c0c38ae91006 0x22d42e988490af6) (w 0x22cc098859714fa 0x19e441288ab18d2 0x1e9c45686a91142 0x11d460c8525115e)) (q (w 0x29f445a8b3d1172 0x1e9c2cb88251156 0x22bc60c86790262 0x1a0204fc4750a4a) (w 0x144a095c6330c36 0xc5c32741318836 0x172401e826688ef 0x187432545258b96))))) (q (q (q (q (w 0x12dc09b84f88ac7 0x14ec29884008f07 0x200e2f48c428f4f 0x20962e4844317ad) (w 0x209e2a685450801 0x1aca433c6850d39 0x1a1435848b18c46 0xed408683469167)) (q (w 0x16b253ec3b11173 0x17442de4ae98c66 0x13742e285109677 0x53c350869f0702) (w 0x2d7619883b2967b 0x5ea5b3c5f10d41 0xad418c4bc780a2 0x2fc628085c89793))) (q (q (w 0x26525f9c67b0d3d 0x185c3574c1d867e 0x310e09681cc9867 0x316e33d83390cd9) (w 0x16a2634c6210d5d 0x189c35747538ea6 0x31ce30d86ae98d7 0x306433b8b87116a)) (q (w 0x2d8c3354b87813e 0x1c243604b638cd2 0x19e42a38a5298eb 0x27e5c3809f1832) (w 0x17e233cc4590909 0x2ce44544b87850e 0x11642004c77813e 0x31ee15c82a698f3)))) (q (q (q (w 0x2676210899d0a25 0x2a2263ec6830d3d 0x100263fc0b50162 0x188c3574c818d06) (w 0x187c187864e9907 0x307e2918c1e990b 0x2a760e781831539 0x29e401d803102f1)) (q (w 0x321e31086b294f3 0x260c30a4c898802 0x12124c1c63508ba 0x26b42c94485882a) (w 0x322e1f9875e935b 0x1b22646c3fd0b01 0x73a647c2f105ea 0x4fc0e84c9182fe))) (q (q (w 0x174417086429927 0xf6264ac69d07ae 0x119c58c4c97840a 0x326e2e885cc9933) (w 0x143a64ec45d0915 0x103264fc4c102a2 0x10b2014c5bb0052 0x2cd4200442d87f6)) (q (w 0x153a650c61b18c6 0x2dba651c3fb07fe 0x186c3274ca5827e 0x32a620184f6994f) (w 0xf62655c719113d 0x1d643dd4cad83aa 0x49c09f8caa995f 0x2e92658c4f51957)))))) (q (q (q (q (q (w 0x161c455855f178a 0x22b435488a11092 0x2284658809f1152 0x1e244eb8a390d52) (w 0x212445585930f26 0x22a42c38c19115a 0x294c54f4ba5813e 0x22a42c38ba50a2e)) (q (w 0x22bc63b8c19013e 0x2e9630d8be4953f 0x22bc4248bb1153d 0x99421185cc953f) (w 0x144c0858b8c9763 0x22ba63bc41f0b0e 0x273a658ca9f0b1a 0x1aca659c5c90892))) (q (q (w 0x9fc1334cb58c4a 0x2d4465588a0996f 0x21242ab855b0d52 0x22b435b85871156) (w 0x27c4548a9f1832 0x228615686c89093 0x2122014c0290b71 0x27c45486351962)) (q (w 0x1a5c32083d49093 0x1a4a320c9970e8a 0x105c2464c1986b2 0x2a7c2c788489957) (w 0x12cc27a458f915e 0x104c260850c9093 0x32c64fc83b2953f 0x22a265cca1f1911)))) (q (q (q (w 0x18d42c7809f14d6 0x1a7a04fc09f1152 0x1884356458f8d0a 0x32f60968b609977) (w 0x1aba65fc67f0d61 0x16ac3354cc18cfe 0x33162d385ba9987 0x331e22482870bf9)) (q (w 0x273a664c6630c25 0x29343494ccb8b56 0xe40858224999b 0x1b043898292999f) (w 0x334e151861099a3 0x144a66ac4991185 0x12743f04cd78a72 0x232266dc8c319b3))) (q (q (w 0x1f8266ec8cf0932 0xe6c4694cdf8936 0x338e24e88c299c3 0x89a672c2a10771) (w 0x16ac30a4ce780ee 0x335666a88ce99d3 0x2712675c9870595 0x6343634ced8a52)) (q (w 0xb9c3604cef8312 0x63c3624cf185c6 0x15d42004cf38316 0x33d62ce85758af2) (w 0x33de17182e70461 0x21b25fdc45917f5 0x1b2267cc0170026 0xb5465b4cfb8732))))) (q (q (q (q (w 0x3467c4cb7806a 0x138c26c866899f3 0x33fe15083b499fb 0x130a680c5ab19f9) (w 0x9ac16f4d0389b2 0x161c35b4d0595f6 0x29ee0978a7a9a0f 0x2d2a684c2570b95)) (q (w 0xce41d84d0b89b2 0x183c234845e9a1b 0x32bc1ab4d0f8c2a 0x32be18583da86af) (w 0x702688c3430765 0x174c6024d13832a 0x26f42de4c0585da 0x4040e349bd8d2e))) (q (q (w 0xaf43594d158386 0x3466141826a9a2f 0x346e05a80b110d9 0x340441284490801) (w 0xb6268ec5ab0c66 0x4341d84d1f84ae 0x33644674d21876a 0x348e0c381ce99b3)) (q (w 0x1eee1a987bb0ce9 0x121a692c1f31041 0x2762693c421016a 0x90416649d98842) (w 0x1f64575885a9a53 0x34b61af83469a57 0x144a697c79d0b75 0x2b12698c50d199e)))) (q (q (q (w 0x17242e785d10482 0x34d63d085be9a67 0xb2a69bc2fd0c9d 0x28b41ea4d398da2) (w 0x34ee0848228945b 0x19bc334835f0689 0x34fe221842a9a7b 0x1fc26a0c5150a1e)) (q (w 0xab455e4d43893a 0x35161308380957b 0x351e113822505bd 0x99a516c38b1459) (w 0x99e2e485cf0506 0xf4a6a4c63513a5 0x25526a5c3bf03e2 0x18e45504d4d930a))) (q (q (w 0x353e20c82669543 0x18326a8c4250b9d 0x173a63dc61518f6 0x10642004d53883e) (w 0x355e23685809aab 0x1f8a6acc6b10d5e 0xa341904d5b85de 0x269451282c906ea)) (q (w 0x327631a8c9c9abb 0x28b26afc7130d81 0x129c4a24d6185da 0x2fde1768bf69ac7) (w 0xb2227ec4fd0919 0xc341eb4987930e 0x112422285129acb 0x1d14512836e9acf))))))))) (q (q (q (q (q (q (q (q (w 0x35ae04d82cc9ad3 0x145428780371a7d 0x18042d786ae9a7f 0x173a2d7c3b50766) (w 0x190a6b6c035006e 0x10642894d6f8ba2 0x35ce01d85ce9ae3 0x32aa6bac24912a5)) (q (w 0x1f445ba4d778c5e 0x35e631a848c8fa3 0x192a6bdc6290d65 0x2d8a6bec62f0bde) (w 0x19a463483ed0f4e 0x19dc34f8cfd0cee 0x183c234861498d3 0x236c24e87e299fb))) (q (q (w 0x279617689e49aff 0x23dc6c0c49911e1 0x26c05487d89b07 0x215404b87ea9b0b) (w 0x350c4954d859b0a 0x362624c88fc9b0f 0x29ea6c5cd751191 0x4fc27a4d8d8812)) (q (w 0x364604580e89b1f 0x1f926c1cd8311f9 0x364e47b884f03ce 0x365642a849910b5) (w 0x2a1a6cbccdd1185 0x36544304d99825a 0x3a44fb8d929b2b 0x4fc5b04d9b83aa)))) (q (q (q (w 0x218424c88549b3b 0x126417688f09b3f 0x2a44274da18c86 0x18dc5954da391e2) (w 0x1fe418288fe9657 0x4c00687869b4b 0x36a617f82f91b4f 0x36ae17f82f90f9d)) (q (w 0x36b6009800d10e1 0xb6c16b863b04d5 0x36be24e88e685af 0x34113822505b1) (w 0x1e426d8c23f0026 0x36d643f8db38932 0xb6c16c80711841 0x236c24d87e29843))) (q (q (w 0x36b600b8dac9b6f 0x30826dcc49911b5 0x5c6d84dbb9a42 0x36ee6dd83b49b63) (w 0x214c6d88dbd852a 0x370624e88549b7f 0x5c00680130ec1 0x1abc273868a9b87)) (q (w 0x371e24e87d89b8b 0x34009801710e9 0x34de3188d369b93 0x193a6e5c63105b1) (w 0x26b434a4dcd8572 0x374624d87e49b9f 0x173a6e9cc5d0851 0x10244794dd58b56))))) (q (q (q (q (w 0x16ac2e54dd791f6 0x376e25388fc9bb3 0x37163118dc51161 0xd1a6eec9770b75) (w 0x7041d98119023a 0x378626d84c29bbf 0x2c0c3454de38cda 0x379602681749607)) (q (w 0x183a69bc6271a6d 0x37a614b8de78c46 0x126c4454deb8c6e 0x2b7e24d8ade9bdb) (w 0x37be47384a70fc5 0x24a46f8c4991295 0x253c29688129be7 0x37de24e88da9beb))) (q (q (w 0x19426fccd7f11cd 0x15ac4154dfb8c5e 0x186c3264dfd91c2 0x380658f85a29bff) (w 0x1fda701cd8111f9 0x18dc6874e058932 0x382625387f89c0f 0x1cc1da4e0b92ce)) (q (w 0x383e20488c29c1b 0x1f7a3bdc77b1091 0x114c5b94c0f981e 0x144073445388aa) (w 0x376e6ed87e488ab 0x1eaa703c2a11c0d 0xa8430a47ab8c6e 0x24ac6a189549c23)))) (q (q (q (w 0x249c24d87ec9a87 0x252c24e89289c27 0x2b7c70287ea9c2b 0x39a702cd4315bf) (w 0x43c3364e178502 0x160c2614e199a22 0x143c5da81549c37 0x387e13182dc9c3b)) (q (w 0x388605980af0ec1 0xb726b4cd69079d 0x1ad4711c0330072 0x38961c0837b1a76) (w 0x1a7434f844917bd 0x389e0ea85a297bf 0xd7c59080770765 0x2c405a87609c53))) (q (q (w 0x38b64298a1e9c57 0xbb4717c5d30c85 0xc3c18a8dc29c63 0x38d633185ac9c67) (w 0x216271bc2110b45 0x335a71cc8630d4a 0x18b457f4cd78b06 0x194c31685fa95ff)) (q (w 0x1a143574e3b8c9e 0x1f6271fc61b1c7b 0x17c43284e418936 0x370c2f88a049c87) (w 0x1a9c4314e3f9c7e 0x391e35488589c8b 0xb844c74e49909a 0x112422189a09c97)))))) (q (q (q (q (q (w 0x11643108c4c9c9b 0x2ebc354884c9c9f 0x21643b0845d0c2a 0x22743198853097e) (w 0xa1c16e44bf8b56 0x12fc5d04e518b96 0x108c20a8e4f0802 0x1aca25fc5ab10a6)) (q (w 0x12fc31988531876 0xed41a24ba18c0e 0x96c22f801100f2 0x19bc1af86231b86) (w 0x106462e8b690cd2 0x33f430784bf07fa 0x2da62d586331742 0x117c0048c4f0851))) (q (q (w 0x2e8467e8b690802 0x12fc2d5863310a6 0x2f042d58c4e96d3 0x2e865b48c4d10a6) (w 0x1f0424b849306ad 0x1ffc29384f31472 0x19a425584df02f2 0x340430d867d10c2)) (q (w 0xc401d8bc1098e 0x215c5eb84290ba2 0x217442888531742 0x100c2d586330caa) (w 0x313443284bf10aa 0x127458444c796d2 0x314a42ec0e30fb2 0x370c2928b09866a)))) (q (q (q (w 0xa8c036885d04fe 0x313415c885515ae 0x111c2228b690c2a 0x18cc2638c5d097e) (w 0x149c43d44bf8b56 0x4140bc87ff10bb 0xd0c33784ab199e 0x96c12b884b18f6)) (q (w 0xae4429867f1b86 0x16ac3198615189a 0x12fc3b08b630ce2 0x10742238c5d10ae) (w 0x131c1fe84430832 0x16ac319886516d2 0x10762d58c68820b 0x2c246e14105820a))) (q (q (w 0x24151829d04ce 0x16ac31985cf0506 0xa9a25fc1051342 0x44419c876104c6) (w 0x8f433f86690cd6 0x18cc08285cf097e 0x159435944bf8b56 0x370c14d8e48898f)) (q (w 0x18cc2e78283097e 0x12fe08289a10b56 0x19fc33583391c91 0x173c14186231b86) (w 0x12fc30781051342 0x66a082c6330b56 0x16144c644bf80f2 0x121e244848690f7))))) (q (q (q (q (w 0x145c29086a110c9 0x23ac29388068913 0x234c2938804931b 0x1484293881496d3) (w 0x207c29189589743 0x14b44084bd79742 0x2f5c4a18ccf9272 0x296e52d8a1497af)) (q (w 0x29fa6e0cdc110c1 0x271c2dd4a7f8c76 0x207429189569c9f 0x395617c83d69ca7) (w 0xd2272bc07305b1 0x39661c0837b0212 0xb7272dc6370d6d 0x11c40464e579cae))) (q (q (w 0x71c359806b1cbb 0x2dd42d14e5f8382 0xc4c1868dc29cc3 0x399608288629cc7) (w 0x399e143828305b9 0xeca621c1d71885 0xa7c69d4e69866e 0x1ada735c3b3076a)) (q (w 0x7f442d4e6d8c76 0x2c820fec9f70fb2 0x1a1c20049f78542 0x39be2bc8e608d0f) (w 0x230a738c11d02f9 0x2743634e738152 0x209c7384e758eb6 0x1124226817c9cef)))) (q (q (q (w 0x13fc68545fb8bf6 0x31fe05b8c7e9a17 0x1a0252fc63714bd 0x7f46c946818c5a) (w 0x2e6e1058b9a9b27 0x32625d0cba1199d 0x18f443d4c9987d6 0x2e362c38b8c90f7)) (q (w 0x19e2538c62d14e1 0x161c4ec46798c6a 0x333e2c38d2693b3 0x1eea3e7c0170f9d) (w 0x18ec68f47bb8cb2 0x349e3158dfe9a3f 0x2f826a9c6391aa5 0x161c4ce4be18a66))) (q (q (w 0x30460eb8c10933b 0x27ca6e2c23d1b89 0x18f468249f3801e 0x2cf62988b3c9a0b) (w 0x30ba2b1c62b0ac5 0x18c435b4c2f87ea 0x30400480c29bff 0x564005815a8183)) (q (w 0x183c03d845e8187 0x8fc3e741598c1a 0x1f3e2be8be082b7 0x386254fc587153d) (w 0x13ec27e4be18686 0x38663158c1a89fb 0x30ba61dc6331875 0x18cc6654c2f87f6))))))) (q (q (q (q (q (q (w 0x2a9e2c38aa69997 0x2b2330c3ed0cc1 0x30aa056c6bf0dba 0xc2432846dd8066) (w 0x12c625887589857 0x39e63eb849b1065 0x9a273dc4090b79 0x144a73ec3490016)) (q (w 0x303c45a4e7f8856 0x216c1088dc6981f 0x172c62e85fc9b8f 0x37066e087d89d03) (w 0x2d8a6e3c4991b8d 0x371c42a4e839132 0x183403d82a69d0b 0xad41534e878c1e))) (q (q (w 0x3a265338c4d00f6 0xe022efcc590bbd 0x101c5b94bef97de 0x258c2e9896a98b3) (w 0x351e00b8d469d17 0x3400980170f2d 0x374e6e985ce9d1b 0x255c4a288491271)) (q (w 0x26b64d686969d1f 0x552748c1070331 0x11c40474e93820e 0x3a5e08383b29d2b) (w 0x2c083826906f1 0x3a6e0a7837c9d33 0x1aca74ec62b0c9d 0x17cc3284e9f8c4e)))) (q (q (q (w 0x189c5818c6a9d43 0x3a8e15c83b098d7 0x3a963fc849d1265 0x5c1154ea792ce) (w 0xec2754c00d0026 0xcc40ad4eab851a 0x3abe00b82249d5b 0xf5a383c7070e7d)) (q (w 0x1e40cc473f85fe 0x122a758cd21076a 0x174c34942d385a6 0x29ae31e8a6a9d67) (w 0x1aea2e3c5c7090d 0x60436346bb8176 0x29fc2d64eb58306 0x3ae605982de9d6f))) (q (q (w 0x184a75dc3011d59 0x3ab2574c61115d2 0xdf275ec30b0622 0x3afe19f8c710072) (w 0x964760cead06f9 0x2c0c3574ec38072 0x3b1e2c9885a9d8b 0x145452e84431631)) (q (w 0x149c4244ec98a1e 0x3b36270869e9d97 0x3b3e01a80330701 0xb7a768c417090d) (w 0x41c1be4ed384be 0x3b5e19e83b09dab 0xdea76cc6370c29 0x96c7564edb84c2))))) (q (q (q (q (w 0x374a76ec37d0702 0x179c3284edf84b6 0x3b8e20488549dc3 0x2b12772cbb70d41) (w 0x3b9e1c885270266 0x89a774c2951a41 0x24a2775c017001a 0x3443f4eed8b0e)) (q (w 0x230a777c0170026 0xb32778c92f0492 0x192434e4ef39302 0x26042dd4ef58d5e) (w 0x3bde199837a9303 0x27d477cc185106d 0x3bd41eb4efb839e 0x3bf62f185249deb))) (q (q (w 0x4c006822715c5 0x1a14754823f002e 0xf5c1868ac91dea 0x3bbc6f6801a9deb) (w 0x1a1400b8013001a 0xf6434e86a10b36 0x191c31786450d66 0xf5c18b830d1dea)) (q (w 0x19dc34e46459592 0x37b60c88ef88c8f 0x2ed277ac62b15c5 0x2042591c00f1646) (w 0x2ca25dac13f025a 0x15ac4434b298492 0x222a77cc7951116 0x3bfe0098017001a)))) (q (q (q (w 0x71c0e0806b0119 0x3c0e0c3882a9e03 0x201c426812f11b9 0x201409788c49e0b) (w 0x78c3f84f07976a 0x4c00d4f0983be 0x369e00b8da69e17 0x348a786c2491521)) (q (w 0x9244b246cf8d9e 0x640cd4f0f91a6 0x2a423c4f11802a 0xdca78ac4091e27) (w 0x18455e4f17827e 0x38c278cc2cd0592 0x2cc23d9c2ed0f66 0x1a4c4fe85bb0ce2))) (q (q (w 0x2cc64cb86cb0f3e 0x2e8a6f3c29b1bcd 0x1e842dd4f1b8536 0x3c7617683d28f43) (w 0x3c7e1c581e107a1 0x89a790cec30701 0x255a791c149029a 0x3a5c1124f258cfe)) (q (w 0xdec1be80391c52 0x2a45484f2786be 0x3cae35489449e53 0x3c964a286a51e49) (w 0x3cb61758097150d 0x23f2395c72b0f79 0x2dd24b7cb0d12de 0x14e441a85791212)))))) (q (q (q (q (q (w 0x384142831a961b 0xc141ed4f2f81ca 0x3cce19f866c9e63 0x2bd61c58af517ed) (w 0x11da79ac1090a1d 0x1ba223bc62b0c36 0x1aa449b4f3792f2 0x3cee4bc81cc9e73)) (q (w 0x3cf615f82bd01c9 0x73a12ac25505b9 0x3d060c88f3f812e 0x27f27a1c09710ad) (w 0xa846dd4f458e6a 0x1d4e24f87529e8f 0x1ef27a4c6a5126d 0x3d2e33a8c8f991e))) (q (q (w 0x130a7a6c0610525 0xc044414f4f97a2 0x3d341664f5185f6 0x52c1c04f4d8592) (w 0xe1c3644f5384ca 0x65450a4f55871e 0x3d6662e84009eaf 0x7327adc2490b75)) (q (w 0x2d45504f5d824e 0x3d7e52283d49543 0xb726b6cd6d1ba5 0x1a727b0c0bb04be) (w 0x152c34f4f638bc6 0x3d9e22c86109ecb 0x152c2d24f698c3a 0xd468c86509ed7)))) (q (q (q (w 0x39827b6cdcb05b6 0x1fb441a8e619802 0x7a40f281db1272 0x784408890903aa) (w 0x19bc44e84c29edf 0x3dce24d89389ee3 0x19427bac09105b9 0x4ec35c45e58bca)) (q (w 0x3de61828c549eef 0x173a7b9cf730fd9 0x2afa7bdc2dd0902 0x3ce446e4abf8ce2) (w 0x174c661893c9e73 0x3df65ba85a49987 0x34627bfc5290eb5 0x25e40e74d19806a))) (q (q (w 0x25e41d481cc9f03 0x1bec1d08b2e9f07 0x3e161d28b2f839a 0x1d12750cea10801) (w 0x19dc3584f879f06 0x3e2e3118be49f13 0x16ec2df84370bc1 0x17862e88dfa886f)) (q (w 0x193c54c846d0801 0x3e3e1b481d09f1b 0x16ea7c8c3171bf5 0x1e6c36085a904f2) (w 0x27405186c70d72 0x3e4e12482c9059e 0x10da7bbc1351eed 0x1b243cd87a90b52))))) (q (q (q (q (w 0x15e42a085a2886f 0x35ae1248d6a8f53 0xb223d4c7a90b41 0xcac1d38f9305c6) (w 0x28944bb89fd064e 0xf443538745134a 0x3a72193c24903d2 0x3a243274e9d8c36)) (q (w 0x3e5631284009f27 0x9247188b2713f9 0x16a40138b78964f 0x19d2013c5bb0b7a) (w 0x16a429487570f72 0x16f62dd86930d2e 0x1b123abc2e10599 0xd123dcc0a3013a))) (q (q (w 0x17042434b798222 0x16f22e0c2a700e6 0x28944e387c11832 0x38c22dec36f0e62) (w 0x3d6260cc9a50f5e 0x3d6631985ab0cfa 0x220a7cbcf0710ad 0x13847c64f999982)) (q (w 0x3e6e4f582ca9f1b 0x1a5434b86711985 0x16ac6e94cc39282 0x3e76184864e9ba7) (w 0x3e7e15a82bd0c21 0x2694694cd290701 0xf4c5088745024e 0xc5418788829f43)))) (q (q (q (w 0x3e9604480e49f47 0xdec72b8e231a75 0x301a6a2c2611a8a 0x136c5a54e2397ae) (w 0xcd433f866d06fa 0x389672b8e249697 0x2e1a7d3c1471429 0x2e1e52986470892)) (q (w 0x191c7c48449186d 0x112434f4fa994a6 0x219e43386850bf2 0x2c227d5c2871409) (w 0x18847ac4fad8b56 0x11560ff84549eb3 0x1a4c34b84d10ce9 0x3ec61708e9c9f5f))) (q (q (w 0x190c2b2861717b5 0x191c28b85d114b2 0x19fc4414fb394a6 0x30e27dac30f062a) (w 0x15343504c3995fe 0x2a44fa45e98bd2 0x3ee62f984009f6f 0xe027ddcc2f143d)) (q (w 0x3ef60e88241024e 0x71a7dfc20d0b41 0xb2a7e0c0e102e2 0xf427e1c2eb0136) (w 0xe344144fc5871a 0x1ca6394832e9f8f 0x7127e4c02f02f1 0xbac56e4e5d9cba)))))))) (q (q (q (q (q (q (q (w 0xe3404b8c1295bb 0x9041634c1385d6 0x49c1da8381051a 0x275c0e781d102fe) (w 0xa7c63642c78da2 0x3f3615a83b49f97 0x100c2e64fcf8632 0x28f651e8f169fa3)) (q (w 0x5fc1da82b70389 0x164c0d283d09fa7 0x29243c78745178a 0x16227eac733144a) (w 0x22444a74fd7816e 0x193c74a80e29fb3 0x1bc40c94e95816a 0x3ab41d846f18d7e))) (q (q (w 0x3f764f582ce9fb7 0xae41da4fdf83a2 0x3f8e04b8a909fc3 0x1dda4bdc97b039d) (w 0x3ec25c81930de6 0xf841f284f88327 0xb1416e809e8de7 0xb1617080910482)) (q (w 0x1ca611080f90e51 0x252a7f2c0970fdd 0x3e6c6494fe78c86 0x56a7f5c2eb1fd3) (w 0x32a42434fed8536 0x28443a280911472 0x2ec70f4ca987a6 0x1464250875a9c3f)))) (q (q (q (w 0xbcc1ea4fef8a3e 0x2f127f8c38905e7 0xf1a5c1c13f1706 0x322c20747078e0e) (w 0x3fce2ab8b509917 0x3fa617580971fd1 0x28427fac0b915f5 0x12644b34ff7812e)) (q (w 0x3fee2048ad09ff3 0x5e2721c3151c85 0x145c5e74ffd80a2 0x19ec62d869f0956) (w 0x2f3e1508eb88cf7 0x324a75ccb9102b5 0x18c1674fff96a6 0x400e03b8ba2a003))) (q (q (w 0xb7a802c9b11925 0xbac7fb50078176 0x65c0a5888a9fef 0x402654b83b306fa) (w 0x3ffa805c6a510c5 0x3ffe4a78fe50a42 0x20fc2908b531121 0x25c3eb500d92d2)) (q (w 0x348a807c8911926 0x2d2446385931362 0x164a4d8ca471052 0x178c46750118a42) (w 0xa841d85013919a 0x24cc24d87f8a02b 0x40660c38b54a02f 0x324a80dc0a319e5))))) (q (q (q (q (w 0x128455d501d858a 0x4086290894ea03f 0x6c41d950238b26 0x13842248550a04b) (w 0x1a82813c69f0d3a 0x3d8c4a450298aa2 0xbec16d502b9296 0x22c200502d852a)) (q (w 0x39ce739884aa05f 0x33865638ce11009 0x2b1e5638b111011 0x1bc2588c2411fa1) (w 0x4cc3ff4fd1910a 0x1bc2818c4ef1e0e 0x2a40e840fb81f6 0xb7281ac12f2067))) (q (q (w 0xe0281bc30104a6 0x4c775503984a6 0x3e241a34eeb847e 0x40ee0ca81b11166) (w 0x231c3f78fe51fd5 0x3f8a7f5c09f10b2 0x23443fc82491616 0x1a8452989630be2)) (q (w 0x1a9414d815b17aa 0x294c1a3503d813e 0x234281fc58f021a 0x4fc52990418d4a) (w 0x397281ec58f207a 0xd1c15c80110232 0x1222821cf890d66 0x306c57544898bea)))) (q (q (q (w 0x30dc244815b056a 0x410c81e88530fb2 0x7fc1da828d1fd6 0x145c2c781d50d6a) (w 0x2a3408481788913 0x1a7c5298683068e 0x23fa575c58f00a2 0x23d45298feb8d4a)) (q (w 0x122628b903b0912 0x85c575903f1d71 0x122628b858f0912 0x3ae6352841d11a1) (w 0x19dc6ac5045918e 0x41263528863208f 0x100c8228b9510b2 0x5405889ab090e))) (q (q (w 0x3ac42a685450012 0x40ec81f8199042e 0x7540bf83af021a 0x164c2658570a07f) (w 0x1e2425284a11b1e 0x324c37d89791466 0x251c48587ef1fca 0x40f41da5045918e)) (q (w 0xd1c33b8b62a07b 0x410c61b83ef0032 0x186c2fc504b8b0e 0xfbc00783e904ce) (w 0x38f43428c370d3a 0x1514825823b1166 0xed4822903d0a9a 0x75435a819d03fe)))))) (q (q (q (q (q (w 0x2bac0ad503d813e 0x1ee48024aeb8b1e 0xf042b282310b26 0x188465486b30786) (w 0x64075882708b2 0x390c4a582ed068e 0x27c35a815b04de 0x4fc4858885128e)) (q (w 0x355c71e4ca9918e 0x411c65490059166 0xed414d8aeb0a8a 0xa6c5754ca9906e) (w 0x210444888d0a08b 0x164c3c989d70d4a 0x209c31086b30aca 0x411c80283470032))) (q (q (w 0x7541da90450a8a 0x3d9e3108f66a00b 0x19dc5b183ef104e 0x41362a285870d6a) (w 0x15ac827c6a51081 0x85c8028ca8a0a3 0x122481f81d5207a 0x1a842fa8feca00b)) (q (w 0xed42c79043186e 0x30dc459904a9fdb 0xed47f6854d0a8a 0x41227f6c85303fe) (w 0xed4822903d8a8a 0x40147f6821710b2 0x3e227f6c489207e 0x21242c988ff0aca)))) (q (q (q (w 0x1bec4bc8a330f12 0x7fc3f280971926 0x2d4a802c13f03aa 0x20b45a9c8910ad6) (w 0x213c45e88f5200a 0x27c2448fed03aa 0x1fc41468fe88913 0x7540ff903b076a)) (q (w 0x1a944ab4fe99192 0x3a3a802ca531fdb 0x401428b8545208e 0x20e444886fb1466) (w 0x2514464813f1fd2 0x754244885b11ee 0x2902244c09f0b0e 0xa242008179001e))) (q (q (w 0x3a3e2c386a10bea 0x3c1f4898b090d 0x18843038e8f104e 0x6bc15c86831dd6) (w 0xec445986b30d62 0x6be0ff90250766 0x4047fe829b1dd5 0xec452b8199020e)) (q (w 0x145c7f4c58f0766 0x5c0098198a00b 0x18341f58c78a077 0x2f1482088c698f3) (w 0x15942c9879313ae 0x212281fc6210d66 0x255c09f8bc5146a 0x411c81f89451192))))) (q (q (q (q (w 0x5fc7f48545104e 0xecc52b81990032 0x216481e8fe8a07f 0x3fb44a24fe9a07e) (w 0x85c8028fe8a07b 0x6be0ea8489035e 0x1acc30b86271fcd 0x129c327894a8913)) (q (w 0x12240d886ab1f9e 0x12263f786b50472 0x122475685f113c5 0x3f9417582c70f6e) (w 0x27c0ea88f50fde 0x122635085d10d3e 0xa6c1da81b11161 0x3f9e35289669f9f))) (q (q (w 0x3fa63528c6f0f0d 0x12247e78ead17fa 0x122619f81ff152e 0x40f419f85171c72) (w 0x37ea81fc1af067e 0x189c34c8ead04fe 0x15944a586b30d62 0xb1c3c98593094e)) (q (w 0x23d43f78fe505d6 0x3f3c7618fe8a087 0x12240b683812086 0x7fc54b809f03aa) (w 0xcfc81e4489867e 0x6bc81f84891f9f 0x12260d7833f1c72 0x1a8415c8283047d)))) (q (q (q (w 0x5b445986b3044e 0x2fe481283b114ae 0x2a5c244837d06f6 0x3ac43084489835e) (w 0x40fe35a829b0c46 0xa94821c6210c21 0x221c00a840108b2 0x40fc7568bfd0bea)) (q (w 0x1a7c3418a970d6a 0x545e050458d42 0x1a943c3904998f2 0x2ff45ea85f50b5a) (w 0x1ad4822903f1d5a 0x1a0c350833f152e 0x221a825c5170d3e 0x3b7476185ad2092))) (q (q (w 0xe0419f86b5207e 0x41140b6854d0a8a 0x3be43bd5049952e 0x188420080150f0e) (w 0x17d42d6812718f2 0x1ad45fe8bd51ffa 0x2a34350833f152e 0x3ab277cc69f0d06)) (q (w 0x1e1a77ccef9207e 0x209c00a90538d4a 0x3b0c2d68c790c42 0xcfc54b86b51dba) (w 0xe0477c85450a9a 0x75477c816d207e 0x85c82590491fda 0x3b0e0d7833f0912))))))) (q (q (q (q (q (q (w 0x3b0c77cca57108d 0x6be0d78a970912 0x30dc244ccb50801 0x1a7c35086830bde) (w 0x3b0e3528940996b 0x2942824c9091f52 0x415e04e90559eee 0x41665298545208d)) (q (w 0x416e49b86a51282 0x1af4373505d8b0e 0x412482e505f828a 0x6be2c381af126e) (w 0x20da824ca571429 0xdc47f28fd503fe 0x14841c6813f1b3a 0x21644a788c711ea))) (q (q (w 0x186c603506183aa 0x419630d84c6a0c7 0x2e0c1b8855b0e59 0x1cb609f8521071a) (w 0x1c1c38e82ad0595 0xe241c286fd20cf 0x25c7fb8d9d1926 0x257c44d87fb05d6)) (q (w 0x3baa834c13f0e5a 0x193c325829b050e 0x186c357866315c6 0x234419c84a7119e) (w 0x1ad435290690fc2 0xc9404f839f03aa 0x1294645506b833a 0x91c12484ad0942)))) (q (q (q (w 0x28cc1ba84f509ee 0x4fc64986fb0d96 0x1f9445e8521012e 0x41ac47c88ed1202) (w 0xc9404f847503aa 0x1a5457c85929917 0x1d243a689970f1e 0x14841c68add15f3)) (q (w 0x213c42588650fb2 0x41840ea81ff1916 0x322e04f81af064a 0x11ec2118baf19d1) (w 0x90478785ab0b9e 0x3f6437d86cb06ea 0x1cb44b589251086 0xc9435a813f0d4a))) (q (q (w 0x41b61e18230a0d7 0x41be1e98399072a 0x56a838c2ed13ce 0x233c74e830f062a) (w 0x1a94468833920e2 0x348c0e681370f72 0x164c3c9874f13ae 0x234c414856b030e)) (q (w 0x232c43588bf148e 0x2d4a835c58720d6 0x20b445e90738a42 0x41ae83590759202) (w 0x1a5c17085e110c1 0x1d3c4cb83d513ce 0x15ac2c987930f16 0x21944108521071a))))) (q (q (q (q (w 0x85c835884f1096 0x27c0ea90611916 0xb1a645c325035e 0x186c4a5506185d6) (w 0x25a283bc7ef094e 0x1a944b550798c36 0x41f630d87f6a0f7 0x3fa46e28bfd0019)) (q (w 0x23d283fcec520ee 0x7fc83f4feb9fd6 0x1d143ac9070a0ff 0x25e424f84a3095e) (w 0x3b7409381cd16a2 0xed430a817f0b5a 0x2ff444382a508ba 0x371430d8ead1296))) (q (q (w 0x22144a3833d0d6a 0x148419f894d1216 0x420604f81d5129e 0x1842841c3150c9d) (w 0x4204762508588ba 0x420619f8331106e 0x16b44eb8f5d1db9 0x11742c986150f26)) (q (w 0x1e1c2b58187054a 0x1a947aec6b51082 0xcf46e28ead17fa 0x420419f907b0a42) (w 0xcc483f8feb03aa 0x6bc645833f067a 0x322e645833f1c72 0x2aac83fc6a51c15)))) (q (q (q (w 0x65430d86051ee2 0x409435983b30762 0x4032840c58703fe 0x403641f88cf0ad6) (w 0x3dc423d800b04cd 0x161c35a85ab189a 0x422635a8c06a10f 0x1ca2845d00d10c1)) (q (w 0x265c5e2869506a6 0x1d143a4809d12f2 0x4fc17689e7150e 0x40741ea508d871a) (w 0x407635a874f13ae 0x13dc34b84031935 0x252480e87810f96 0x3f5478b82410492))) (q (q (w 0x20dc09f8521071a 0x21644a788c711ea 0xf0c3644c9b8d6a 0xf4c1c483850eb6) (w 0x3f5617689e7093e 0x3a342dd85a718cd 0xc3c18a89651e1e 0x281474e90870ba2)) (q (w 0x14647ea908b20f2 0x1d143c485930a3e 0x15ac37d89790f3e 0x2194421907b1fb2) (w 0x248c4af889b11a6 0x1bcc8464fd9813e 0x1d1439680a31472 0x148417689e7150e)))))) (q (q (q (q (q (w 0x422a396c13f071a 0x4236352872d0c36 0x233c09b87b920e1 0x275c30d8d23039a) (w 0x61c2c987930e9e 0x21ac45f88290ad6 0x4236290908d1196 0x4224352872d107d)) (q (w 0x423e290838d16a6 0x41ba836d06d07a5 0x422c74e908905c2 0x73409b87b920e2) (w 0x1e4c3a789d71a46 0x20a42b581870b26 0x423c465886b117e 0x422a846c521211a))) (q (q (w 0x279c34b82e10bc2 0x1e2c3a7899707aa 0xe342b585930f26 0x1484846884b1042) (w 0x178604f839f1fb2 0x326c2f09075109d 0x27c0ea9081042e 0x221a7eccc8b035e)) (q (w 0x41d654b8bf914ae 0x420635a82a52109 0x41d67ec8c8b20e9 0x186c3028f7120fd) (w 0xecc1d886b3032a 0x19ba83fc1ff204a 0x295c0cc810f0c0a 0x41ec842c3b30762)))) (q (q (q (w 0x3c9e79386aea117 0x42041d98a970331 0x15ac80c508ba116 0x406452b8794a033) (w 0x1e5452b87608f2b 0xdf4093814b028e 0x15946e747958a42 0x1abc359908d8ce2)) (q (w 0x7543ca908aa11f 0x322c7ec907520fe 0x2552645c1af0b0e 0x1d144f383d51f62) (w 0x20e44488fd992f2 0x4fc79687f103fe 0x23dc0ea88c9149a 0x402419f8feca0eb))) (q (q (w 0x41fe18a8e9c9fdb 0x52c0a38a571115 0x251483a8fcf06fa 0x6bc04f8c8b10b6) (w 0x14a4295901e9917 0x1e3c0e78593031e 0x1d3409d813512f2 0x25c56e8f2d0e8a)) (q (w 0x63c2958aba9f9f 0x265c33881cf0d2a 0x4ec09a86b112f2 0x1d242b285690ace) (w 0x2b747e78f2d0e8a 0x241c0ea87ed012e 0x23cc49c88811276 0x30d4321501f90ae))))) (q (q (q (q (w 0x16ac5128a9b13fa 0x279c49e87450e96 0x186c49f82ed0f66 0x2aea61ac6b50c2e) (w 0x14a4295908b893e 0x7342c9809d026a 0x1d344bc878f1a46 0x61c2b589e70e8a)) (q (w 0x24fc7d18e94a123 0x42044fc801d2122 0xce40ad8051186a 0x24ec48386b5064a) (w 0x215c49b89091102 0x3a5681f8587106a 0x42443a2813b1e75 0x93a848c18713ce))) (q (q (w 0x2c741fd83fd0b02 0x42148439091127e 0x20d435289411d2a 0x2314522901f03fe) (w 0x24ec48381d50d6a 0x215c4a188f31102 0x6bc6458939126e 0x41220d7c587013e)) (q (w 0xdf42c3814b028e 0x6bc3528941067e 0x6be2c38c8b126e 0x22e611e82b91171) (w 0x183a645c4091729 0x3a5635a8ea91dd6 0x13bc80fc1af0b11 0xfbc3108826a093)))) (q (q (q (w 0x19dc34f854516c6 0x421e3528932a10b 0x1f82849c6a50ff1 0xbac84ac7fb071a) (w 0x25a284bc3d307a2 0x8941bd50998932 0x427600680132137 0x1622790c14b1e41)) (q (w 0x421c494509f89de 0xcfc7f08ec4a143 0x36227f0c3b302b6 0x13ac09250a38c36) (w 0x198c30a50a58202 0xec46908eb1068e 0x13ac54650a78d6a 0x42ae2b281c4a153))) (q (q (w 0x252a856c0710331 0xb32857c83f030e 0x1b444eb8aa31f1e 0x14427c7c2eb0e9e) (w 0x56c1d950b18856 0xe347e750b3a076 0xf042488cec9f9f 0x41240d78e1299db)) (q (w 0x1a945d28932a16b 0x2f9285bceed15be 0x1fbc35287f920fa 0x1c1a85cc63f0936) (w 0x42ee1aa82ad04e6 0x1c1a85cd0b915bd 0x42e485b50bd855a 0x73a85ac1af216a)))))))))) (q (q (q (q (q (w 0x2b743a289790ab6 0x21f449687eb1f9e 0x230c47889351206 0x42de6c28eed10aa) (w 0x41f45028abf0d5d 0x56a85cc63f0f96 0x9243fa8c1b1dc2 0xecc1a5834f13fa)) (q (w 0xb8c173817f0e0e 0xf541e881cf05c2 0x42e43a789d70e6a 0x1f6c3f987fb071a) (w 0xe7c35a8cdf0936 0x27c56f8dd1033a 0x162485b8d851c82 0x251c2b84cdf813e))) (q (q (w 0x3b861ca90bc9ba3 0x2a8c1e982cb0732 0x85a85bc74f0da2 0x6bc85a81d519be) (w 0x1a945d2895699bf 0x337c0d789451a86 0x1b4e3698744a16b 0x216c85a895915ba)) (q (w 0x23243f8809b05d6 0x75466f88f71256 0x3bb256ec09f035e 0x429c3574cdfa10e) (w 0x3ff2843c6230536 0x66477581490202 0x2bac52b83b10766 0x3212080c53f0b1e)))) (q (q (q (w 0x421c0804c858d6a 0x252a080c53f0b1e 0x4042c44fe79fce 0x1b4c1ea410183fe) (w 0x3dfe2488f7e8da7 0x73c24a85931d6a 0x1d143a689790f1e 0x15bc2b6875aa14f)) (q (w 0x3dfe7bf8592a16b 0x19fc843907f1d29 0x7fc66f861b0d5e 0x20cc1c690911262) (w 0x24d4481887d125a 0x24ac42a88c311e2 0x421e0ff81d51dda 0xf4424a8ced0b25))) (q (q (w 0x1d143c482e305ce 0x15ac1c689790da6 0x224c4ad8969039e 0x233c48d90af1296) (w 0x306a676c0a9107e 0x3ec43694c1b8d6a 0x2a442190b9871a 0x303474650bf813e)) (q (w 0x1abc17083150596 0x1bf438e90791d3a 0x3214054894f1a46 0x43061e083d0981b) (w 0x251c34989a71a45 0x27f24d3c5b30b62 0x874397c2cf0e5e 0x125485a50c3843e))))) (q (q (q (q (w 0x42fc85c8c0ca18b 0x33e2606c09f0152 0x1abc18a90b98cfe 0x234485fc61b1d3a) (w 0x321460688c70d4a 0x303604f849919da 0x3a74357867f1c65 0x216435288630c36)) (q (w 0x3036606849910c2 0x1abc18a867f1b91 0x23f4642861b1d3a 0x23d435288ff0932) (w 0x14a45284c0d981a 0x156c7bb85930922 0x20ec4118837031e 0x429a411c495105e))) (q (q (w 0x221448586c7216a 0x208c4d38d230306 0x74424a80f30276 0x1d344bc878f039e) (w 0x208e1c683d10e8a 0x61c0548fd9039d 0x20e442d8a4d128a 0x16248438c0d11ee)) (q (w 0x27c56e81ff0202 0x9a2080c1af03aa 0x14fc59e811f1f92 0x282c0a783810506) (w 0x85c65a8ade9077 0x249c49589050a7e 0x17e24d3d049035e 0xfa42ed85c5196a)))) (q (q (q (w 0xa0c41d84c50a22 0x282c10b833f0702 0x3dcc74d853f029e 0x40454b9049134e) (w 0x171426285108bb7 0x11c1348b3d0b8b 0xe0414190a902f2 0x53c505833f0d3e)) (q (w 0x7fc80f8e9b0a7e 0x176e0808a970bb6 0x1b243c984951efd 0xf0c3698399058e) (w 0xb32163c0a90782 0x1d1485389a5004a 0x2a416383d31422 0xe6436490c4858f))) (q (w 0x2a41e083c30da6 0x9436390b49077 0xb3424a80f30306 0x1d144bc89a5039e) (w 0x2a441d83d31422 0x1077 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(19,59485265263592462049229243023200763914),(20,886463599420017561080559157320),(42,7822338328240803946633),(79,1425454),(86,1582191371073917348503010435743750),(96,113261375783055),(97,117659959230615),(123,846853145309220565352855535686),(125,1825622382324587710372599866408966),(128,554664542298685876233320013977),(130,16309346334),(149,16712081639),(152,8191327264457543041159),(172,1071986468854546636),(173,98968060395688),(201,282277532887434866873424109578),(215,554664542852110719191522484377),(229,12654610566797003505678),(254,123154966519841),(269,80273610948643),(274,873790146729820294),(275,873792345753075846),(276,873796743799586950),(277,124804368777350),(280,14905419600110310195234),(281,873791246241448070),(282,873793445264703622),(283,873797843311214726),(287,107214464712872),(295,1974492),(296,10847144912192706764806),(298,8781442908838773768327),(307,71939609680754869359984774),(308,1035923583082487942),(309,1035927981128999046),(310,1035927981531652230),(329,1342104577746755594),(339,837765199746654346),(354,130845172359183),(355,1146443612478817523951593528584397564342192309387533738013),(361,71939277553795348355735723),(363,55012618834602977764950150),(372,13577348635934796931113),(377,11806208971938969419793),(399,1080969475564880016),(400,102815746965555),(403,11053754756821742642631417309398343028288407224351),(407,11289920815357093109778),(418,837769598330101906),(419,1089971177462849682),(420,1089973376486105234),(427,62476170255734852596722090179832643650),(449,1094477526070509718),(505,14499591248083033849922),(518,12027664488512367419398),(519,12027736546106405347334),(520,12027736550504451858438),(526,16712098023),(531,1035945575865450695),(532,963883583378350214),(533,1035941177416278150),(534,8486502190685307379906),(535,315820256189040085418028718012062518943889),(539,487304290163192677936265786562576057155618),(553,2028466291749516073564784185065478),(554,6494015108604719407246),(555,1486237360156401674),(559,113263389532298),(571,16174817425),(578,8781690632659353026761),(579,113813011087502),(580,1085488470704062658),(600,1002761658176755697778466242579),(604,12470512453668838203410),(606,999917329071677587),(607,111612913737874),(609,117661972979858),(610,133055135768722),(611,1933405),(638,8781627578416547618958),(658,71939646596776408078729384),(672,1121520016837673154),(689,16175136973),(696,247616118703174372530829410332),(698,1013431425616593053),(711,16711876789),(724,23757471843),(726,16242229475),(727,1117024113388904602),(734,20106885888464330458255686320592928806),(736,4726373434563167179472825352552619),(738,4908920073965447274378494494294162),(739,8523418192982236782734),(749,616561847638130446952478023833),(750,2271889873848535090615370251567138),(751,2434149150677748454006948261855266),(752,185596003889180717903177510162529415490942531686375456),(754,1085498367583789232),(756,136904701452441),(765,74961998034765641493454996),(780,32946918275615548856664098),(800,1042470036902331519248535846944),(802,16712081601),(803,16712098024),(816,8966189606290689999052),(825,13872496542212319518776),(826,1675403390463148084),(828,122059683897542),(829,5050921686692318855614810548338710),(832,136905372827879),(835,9187582042779671871669),(860,14351864145614343323654),(861,8781650092014221738119),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,2312442300355490579888528234397714),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,3023169),(871,225319595993939682890541670414),(872,3547439),(873,463009221803552495414615990286),(875,3318025),(876,3318029),(878,999917328870269063),(879,3481873),(880,3514641),(882,3318037),(885,3449113),(886,3514649),(887,3547417),(888,1825580289944514897476308764278790),(889,188022327369750),(890,3416349),(891,1116971880479072353),(895,10551893412126692425745),(896,106691061284777037918363670),(897,123709823844567),(898,14647165183078376472610),(899,247606446115881701997610811420),(900,3187043),(901,3187015),(902,1004405532986228875),(904,133603213631511),(905,3186987),(908,133603213631638),(910,3481903),(912,106114617548960),(913,3186995),(914,3219763),(916,282270278373146871828672757766),(917,3055923),(918,1349350272047731707527124855967409183794659359),(919,299601136580997818180438376462),(922,3547447),(923,2434136757675242939008448914014232),(925,3416379),(927,12953444521),(929,80273610948709),(935,3547457),(936,3252551),(937,282284484801265540388157456450),(938,14647165200672710262850),(939,1360184397399375886),(940,14942313105852063088706),(941,15052993570294320398402),(942,3318099),(944,80273610948638),(947,3383631),(949,3481935),(950,1099008066551611586),(953,3187027),(954,1035908187906162790),(956,240188176272918695816242397215),(957,284755528881373903497283764246),(959,3514711),(961,12618090908207934595091),(962,7564079388915934544008),(963,1089951383434608754),(967,3514721),(968,1080944184179867760),(970,31074416523183684522623096225396351008),(971,1116972981198831736),(974,3023207),(975,3449191),(976,1400676665629884454),(979,1121515618656944322),(980,9187491980682326179997),(981,102816082608270),(982,4316799350066922192914),(984,3088753),(985,299615645646426766220542205984),(986,130857722667147),(988,122406174417886809864421391),(989,222109201236019),(991,3579060201952221806617),(993,123709823844559),(994,27112915043),(995,36574286156398625823326246),(998,1035941177416278159),(999,1094492921246490777),(1000,68010268685079400624136345),(1001,36573216146123571549315086),(1006,11806208973589243494429),(1012,1085498366912733360),(1024,684627416971264024),(1025,9187550532427432255689),(1041,25922400329552147678393673348104314894),(1042,589329584920792354225089265858),(1043,1121515617918664857),(1053,139941066485911588892586921976812427112677226582368285),(1059,842270997323333770),(1060,12618090910408166268950),(1070,4464634531228745654297),(1075,1121528264047108264),(1076,16376340693),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1084,116011027546259),(1085,1013423729169260689),(1087,927821796849270862),(1089,963869287847886934),(1091,80273610948698),(1093,1008886590141939808),(1094,1896081970556502072),(1096,86441553801710807428620317),(1098,9150670558927454314696),(1100,133605831188693),(1102,133605831123122),(1104,123616354679158742481960994),(1112,1802413),(1113,16711909557),(1116,8929291587603662266541),(1206,8264925050529462878257),(1207,8855301942176215605295),(1208,1117005965339533409),(1209,1117015866715603057),(1210,11142049619144025038865),(1211,3383655),(1212,3383583),(1213,1445673074652561422),(1214,1445673074652561430),(1215,132504104575136),(1216,1364647868610920486),(1217,124259713802379),(1218,9150621011627119288416),(1219,1445681871819456550),(1220,9150666047626010296409),(1221,783720353071489158),(1222,9150422813659485626426),(1223,1950094376537817120),(1224,2941215),(1225,1292568830941724704),(1226,12550815771),(1227,3449209),(1228,3088705),(1229,36574286156377732283760672),(1230,1071975473000079495),(1231,8264979067335235330075),(1232,133606233923782),(1233,977399330331181209),(1234,3383599),(1236,1697874653785276430),(1237,569519823323580325634753282182),(1238,36573843403009611417452576),(1239,13872496542763753201752),(1240,2765597333179099147058343545027152129365901343),(1241,1589788262728384526),(1242,3088695),(1243,1071978770998050831),(1244,1896081971361808440),(1245,1013423728632537241),(1246,36573843430029008950460454),(1247,36574286196931022469922886),(1248,1080990364070625377),(1249,131951059804190),(1250,2028448957264014187371642338213922),(1251,3481959),(1252,15973843139),(1253,1071978770998050887),(1254,127008023109834),(1255,74962256325246109491986630),(1256,1364608281359892494),(1257,1071978770997665931),(1258,1071978770998075534),(1259,3547423),(1260,1071974922706886791),(1261,11142297321521979711530),(1262,12550619179),(1263,12549709851),(1264,100617059246215),(1265,131947905630225),(1266,34156139369243293977493518),(1267,11806425149669892284448),(1268,1080949679992873053),(1269,2482463),(1270,1071978770997559367),(1271,96719821358681035907727392),(1272,100617260572819),(1273,8191322754810400415879),(1274,10551947470165694996494),(1275,134702725243055),(1276,8965991420966902775942),(1277,932354531118497878),(1278,11437526296992653131814),(1279,18438295676613867996438542),(1280,11179569179656989171726),(1281,10551974489564368805902),(1282,1974504),(1283,132507124711594),(1284,247617025176151133020431597584),(1285,136904768675993),(1286,136905506832562),(1287,132507124908234),(1288,19647258394216945615552526),(1289,1013431975439237273),(1290,963850593868234838),(1291,29319845722916825407619104),(1292,3514703),(1293,707150362641645626),(1294,1013423728632266905),(1295,123709890822338),(1296,1013397887356977230),(1297,1445681871819423758),(1298,3383607),(1299,36574286156372784414244886),(1300,36574286084320138514137113),(1301,2629943),(1302,19647073926779507122053142),(1303,1544765462205054998),(1304,1292563883072208918),(1305,3449175),(1306,2810143),(1307,26599578080260235488083990),(1308,3383639),(1309,15503966415),(1310,10588822942266880737311),(1311,1292563332980850710),(1312,963870386218524806),(1313,1891538234929102862),(1314,9150548936445525671993),(1315,9150593984536427307062),(1316,3514655),(1317,136905573982361),(1318,9150593972441799458873),(1319,2089306092920087586909012038434833),(1320,14315123807345938333762),(1321,16712098008),(1322,15973753047),(1323,12550815883),(1324,29319845722916825407553568),(1325,67102135172563114608607318),(1326,122060220686486),(1327,129755929600175),(1328,14899863727),(1329,16174817455),(1330,136905506963634),(1331,133606502359210),(1332,19647258394225192422604814),(1333,15101190319),(1334,8781650096414415986830),(1335,136905507012824),(1336,1085494517078286505),(1337,2941271),(1338,15101075609),(1339,71939277553793149130899590),(1340,69521204585161304847884436),(1341,26599578080260235488075790),(1342,1089973926376145066),(1343,1040432130981970062),(1344,8929061886975671803965),(1345,130857387450534),(1346,13208413754460270542886),(1347,19647110820264355939139598),(1348,783706608773414958),(1349,121508115734677),(1350,116560246309013),(1351,1008892084880662555),(1352,14508844000472858901004302),(1353,1085498363892539559),(1354,102816619602090),(1355,102816619372691),(1356,1085498366644265136),(1357,3481969),(1358,8296213655892576140887563882962958),(1359,8966090515553747280019),(1360,1040453573605990535),(1361,11806208971939372072977),(1362,6494024117452704669832),(1363,1071974922706862215),(1364,79172421296218),(1365,131951059804250),(1366,130856783569091),(1367,1035927975893524519),(1368,12550750259),(1369,12549775403),(1370,1080981564823355409),(1371,8781650092012610896007),(1372,1400645325454360590),(1373,2028448957264014187361744988487686),(1374,16616688737389691836617105506075492358),(1375,1693488165703065656),(1376,13872496542762679066649),(1377,19647258394225192691040270),(1378,36573843362457421347078166),(1379,1116998270905163831),(1380,16174817449),(1381,1013431976714576029),(1382,11142297321521912561678),(1383,13872496542762075086873),(1384,13208332681418425950255),(1385,1933429),(1386,130857051578507),(1387,130857051480203),(1388,1080987069696835662),(1389,299601136617913825975664427040),(1391,131955220938849),(1392,13872496541113814548536),(1393,132507124908202),(1394,1103505068840812700),(1395,1802357),(1396,133056746307754),(1397,616559428273799648607244329105),(1398,864757652734271518),(1399,1080981567977562198),(1400,1116999922856960055),(1401,1117027414004408500),(1402,279794095952431733781381193750),(1403,19647258430258388293386262),(1404,11843354684208663953440),(1405,932341341543014542),(1406,1802349),(1407,132506990731465),(1408,132507124957233),(1409,1117027414004564148),(1410,1693488158186602552),(1411,1612416766616289350),(1412,133605830877365),(1413,1080959577744744497),(1414,8302030247994227081244),(1415,3023191),(1416,1071984270165729319),(1417,8191327264457946112150),(1418,1013428127551529110),(1419,999917328870465671),(1420,995414828352340162),(1421,1080969473349509184),(1422,9150670558927857172680),(1423,1013429227600052418),(1424,134702725243050),(1425,67103537422388229521866887),(1426,13872496542762007986201),(1427,299615645646426766220475121711),(1428,31435871654542306642878486),(1429,96218408665227),(1430,1914056233065988110),(1431,151046518514938761147261861910),(1432,8539496118570289373311757392994342),(1433,1094477526070542490),(1434,15839469781),(1435,1049462423135264928),(1436,1818831),(1437,1612416766616059942),(1439,12550619275),(1440,12986944727638752886809),(1441,1121530462063894697),(1442,999917328870744214),(1443,6715263390866586460175),(1444,6715398548333900587023),(1445,1094496219848695989),(1446,16107044923),(1447,8154384215269987958920),(1448,26599578134303431016529942),(1449,240187873930778806523334483997),(1450,29319845722898681519357974),(1451,10551929440923711389721),(1452,1094498968359362743),(1453,100617461874835),(1454,102816619602074),(1455,134156727935186),(1456,16926990841650492131688462),(1457,1099011914909532372),(1458,1693488165703065688),(1459,136905372663977),(1460,9150404799260976144438),(1461,1121528814340202672),(1462,1121528813870375088),(1463,10551947470165694996502),(1464,12953297049),(1465,2028466291749516060052333485178886),(1466,1013429226861772953),(1467,10551803340134145040406),(1468,950361788171845811),(1469,5756068777307792465944),(1470,1040449725517127830),(1471,130857052004557),(1472,1094477526070411403),(1473,26296202859679909463449626),(1474,16926990841650492131721238),(1475,1121529913986039985),(1476,8892402627248079167657),(1477,12618036865563303231567),(1478,1040450275608510671),(1479,12618036865563303206934),(1480,12550774938),(1481,1013431976445812881),(1482,26599578080272879938953242),(1483,122609909481569),(1484,12987052816778924392473),(1485,106114214731921),(1486,1035925232752582790),(1487,1974494),(1488,1008923974476701785),(1489,133603213631658),(1490,16712098033),(1491,130307363135666),(1492,1094505015673315511),(1493,100616656568455),(1494,1085498367919341741),(1495,8965991420966903046278),(1496,8781695141206782566535),(1497,5903647236803349586055),(1498,963853886832238615),(1499,1585386372356341792),(1500,15839371467),(1501,123709958094881),(1502,1950088878576943126),(1503,569519521424225367597751271618),(1504,130306356609218),(1505,1035928531555958952),(1506,10551929453568162258970),(1507,7969754636150751019153),(1508,7084346957107501006992),(1509,289712427268365160154757873716),(1510,13208413754460270772294),(1511,8781492448434473541767),(1512,14161469587),(1513,1892574),(1514,136904701575337),(1515,1117015867252736089),(1516,8781690634858376011911),(1517,136905507045596),(1518,1071986468586119307),(1519,1121530463741853863),(1520,134156727574675),(1521,1085491220154228896),(1522,16712098028),(1523,132507124990057),(1524,5030592245946530158944270576828599),(1525,11437373169657520209951),(1526,1117025214578606280),(1527,13208692997978200006754),(1528,71939646596776410830545111),(1529,136905506881717),(1530,133606502310101),(1531,96718234826095207838384153),(1532,12282380423),(1533,999912930488475793),(1534,100616656593031),(1535,123709555335328),(1536,1013431975707648145),(1537,1445722007819452472),(1538,299615645461891771489036132384),(1539,596759038729228549665967243296),(1540,16175128798),(1541,1090003616613032137),(1542,337597164110639148773983219859345245855776),(1543,1080977171944701998),(1544,10551947485558790660121),(1545,299607786041963098112555999249),(1546,133603213631642),(1547,26599578134303431016529945),(1548,91580595456840136128995375),(1549,132506117865645),(1550,133603213631515),(1551,12618009843415447429145),(1552,71938244396500788295458962),(1553,1693474414291255352),(1554,1544855626588028984),(1555,10551929440373620023313),(1556,1843407),(1557,1085498367650685073),(1558,1071986468854669517),(1559,133057081884873),(1560,29319845722916825340444701),(1561,1998957),(1562,2709863166361882879127148274431670210475188256),(1563,121509458231453),(1564,1085497268072104093),(1565,8966180596343327277250),(1566,1085494518957662409),(1567,134702725243034),(1568,132504104468625),(1569,10551785325185745502233),(1570,1094507216106086601),(1571,1085498367919333575),(1572,133602945179798),(1573,133606502326451),(1574,133606502359242),(1575,133605831139541),(1576,7969898751338826875025),(1577,133605830860978),(1578,106114684526737),(1579,133606233923655),(1580,17115838912022541379696567684838801414),(1581,1121529911972421813),(1582,1071983720075436198),(1583,7933054826979652026503),(1584,1085489570417098953),(1585,16175014089),(1586,65289816489413132611166344),(1587,133605830910133),(1588,16712098018),(1589,1117025764669554861),(1590,102815746990219),(1591,12550643851),(1592,133603213631654),(1593,1999089),(1594,13097638680886774136866),(1595,1040450275608486035),(1596,8781713152856848720072),(1597,8781668103664690380938),(1598,16711876821),(1599,932325396946477102),(1600,1121531011081502914),(1601,1999021),(1602,132506117841041),(1603,1802445),(1604,120960507773122),(1605,255042247670909141905804877850),(1606,1008927826257715356),(1607,112736502093620529255030818),(1608,1288114707726852110),(1609,10551929453568162258958),(1610,13577925168710816768108),(1611,12953297041),(1612,121510599155912),(1613,41210591322097993348722099939537444896),(1614,122059683381387),(1615,8966117537701804040339),(1616,132505715441858),(1617,1117015867454570701),(1618,86441553801713007995387935),(1619,16175186096),(1620,6874894331657356847773174197482651638267020169781024690941046123500142623),(1621,8781650092015966339207),(1622,1581089),(1623,106114483224721),(1624,8965991420965225054342),(1625,74962256325246109492125894),(1627,100067437764751),(1628,123709286842562),(1629,16376365261),(1630,16926990841650492131713038),(1631,16309256373),(1632,16309387445),(1633,7626715903111505820551145128116280),(1634,1612413468148555814),(1635,1117024664621359281),(1636,9039999100583060857002),(1637,9150679567226287751366),(1638,7626800096939443895885715120914528),(1639,968387732895309959),(1640,247605539200120032794440384522),(1641,1071986467243679883),(1642,1080977172481187894),(1643,1013428126947156118),(1644,1080963975791370294),(1645,927841588461051958),(1646,1080987068085690422),(1647,1089993719800250446),(1648,1116992773347090489),(1649,927841586380193809),(1650,102816284008602),(1651,873792346357121158),(1652,1094505566838538410),(1653,1445681871819456526),(1654,2765619106764437556766772797587205550927773727),(1655,123615100291544634567647238),(1656,117269494144196338226946082),(1657,122407096840658888262115334),(1658,8302034751047253639325),(1659,122105197422654854925770786),(1660,819754099772031030),(1661,1012671525831125987457279295522),(1662,130857051988138),(1663,12550791322),(1664,133606166700245),(1665,119311374639250),(1666,69520872399639044158505094),(1667,15973671119),(1668,8781695141208057569449),(1669,14564352151),(1670,133603213615274),(1671,1071980969953935498),(1672,133603213394067),(1673,8117409653533988520083),(1674,990879889489027212),(1675,14765400237),(1676,1049465169229701263),(1677,7637771781922016583734),(1678,73450766914749556885913794),(1679,1040428282691272873),(1680,12550750355),(1681,10551947455322220896270),(1682,702614870398582801),(1683,16175136944),(1684,11142657661718971670542),(1685,131956428898334),(1686,1103514961828012178),(1687,1661885444017373222),(1688,67103352950434546278785162),(1689,4827785482278861670450123736801302),(1690,1400676115538296870),(1691,16174669997),(1692,1950085030084952078),(1693,873796744135131270),(1694,8966135548799832473746),(1695,69521425950599287017750671),(1696,69521425950599287017750662),(1697,1080987069696835680),(1698,8781690617264579412143),(1699,4827693860812459306241722286162054),(1700,122059683487883),(1701,11806208973588706598929),(1702,9150666050929376960608),(1703,589329282504820461436558229638),(1704,8781690634858912858247),(1705,1040455773166624934),(1706,8523364152535621886146),(1707,1067476271821914268),(1708,134155452711068),(1709,6862837375892594237487),(1710,1022594995413635990054074892310),(1711,11031603344631304355874),(1712,279794095952418218034696757270),(1713,123152886349841),(1714,16174817453),(1715,1049460773398061206),(1716,19647258430258388293517350),(1717,91277699765998297211592721),(1718,71939609680763667063554191),(1719,1657452763561164848),(1720,8523395679932774949014),(1721,8781690634855624401031),(1722,8486511133003174240295),(1723,8892330556458223648903),(1724,122059683840142),(1725,14765629613),(1726,1121528814205788361),(1727,927843787484307514),(1728,927847083938684992),(1729,1080987069697228864),(1730,113259361722383),(1731,1008919575893254240),(1732,1080969470195392576),(1733,8486511180284925698087),(1734,255042247670909129261354000398),(1735,12617969311018801094687),(1736,7563957791726800871560),(1737,123158188392481),(1738,131956429406238),(1739,1080987069697146934),(1740,160949132097932079029763121166),(1741,67706930240854047609593887),(1742,26296202859679909463449614),(1743,131955220553758),(1744,911186135677808726171221499951),(1745,927847080649941007),(1746,8929021365024385925136),(1747,1089970077414260850),(1748,73147133340642768407642226),(1749,58640023505268317957251218),(1750,837768498281513018),(1751,1080966170452377617),(1752,8781460923787441963176),(1753,8855094756801476567119),(1754,8855364977177434046561),(1755,927843787484176442),(1756,927843785403801658),(1757,8781523980229606236330),(1758,8781523980229606236333),(1759,71937986160098704962682910),(1760,131955220938782),(1761,98967590600734),(1762,16644980909),(1763,869283246352490526),(1764,864790096045736000),(1765,1085464278964977830),(1766,1085498363892572331),(1767,36574286124867380446691360),(1768,28110846098317551004565532),(1769,73451025232216983602512006),(1770,1094505566838505638),(1771,8486466149785069477952),(1772,1094505566905884838),(1773,1080969473349656640),(1774,1860043827621675046),(1775,599229476834104884326806274201),(1776,121510397894802),(1777,9003105604190109843602),(1778,65289410570967669760229511),(1779,130857051840685),(1780,130857051742381),(1781,15168037037),(1782,85765866643483),(1783,1080966174814773306),(1784,131947905630287),(1785,131955220553818),(1786,1116976276981891161),(1787,927843785403482129),(1788,1080977172750008378),(1789,132506722099376),(1790,8264979100320718872634),(1791,16175055023),(1792,8302034750497766260896),(1793,1080977173152276544),(1794,131956429406352),(1795,1017926778034184330),(1796,1089950282312196193),(1797,1090003060883603553),(1798,102814673133707),(1799,7600878270131204579382),(1800,1071980969685639343),(1801,963883579619418198),(1802,131955220496401),(1803,6494015114102747308174),(1804,16174678189),(1805,1013432525933666450),(1806,67103352950441142543122578),(1807,8781690624410935222407),(1808,788210208870621214),(1809,337600155806741837421720887645652851818528),(1810,71939314388726255191449766),(1811,123709958062113),(1812,134702725243019),(1813,932325396946477086),(1814,123709890822174),(1815,13577348635934797389872),(1816,111225640025577860217970735),(1817,1085466478122246174),(1818,134705611301043),(1819,1013431976446140561),(1820,1982494),(1821,9150670557825929183400),(1822,16712040629),(1823,136905372303390),(1824,79171347406878),(1825,1121528814339694737),(1826,16240828446),(1827,483358),(1828,1523742),(1829,1950155949793017888),(1830,133606166700233),(1831,1914087023150120998),(1832,71939609680742224103784590),(1833,8929233021562488823895),(1834,12953444525),(1835,1071953480082833547),(1836,1089973376687440038),(1837,1818799),(1838,586850075887736166076705276042),(1839,8117342099539577962640),(1840,68010268581477917295583377),(1841,1085473625149415454),(1842,15503081502),(1843,1071984816164249742),(1844,102816485163155),(1845,7158178969947227742342),(1846,15503966383),(1847,68010268703093799133618329),(1848,7969808679346547925128),(1849,927841582420713487),(1850,136126905203972540194209550650157849239558),(1851,616555801939071663091001532552),(1852,927827294809759772),(1853,13208337187767973437478),(1854,599232499111751435999570624679),(1855,569519521424225365398324953222),(1856,74962256325246109491724454),(1857,1099011914909589718),(1858,927847636915855390),(1859,8781713152855103619244),(1860,8966180596340978229422),(1861,9150675058121249792105),(1862,1116991675178483832),(1863,338958294065162637674334371820194564874388),(1864,85772310077578),(1865,819740354534367366),(1866,1062972119686938792),(1867,102816283811987),(1868,69519986937908557700620435),(1869,118209782366361),(1870,1974448),(1871,16175038637),(1872,72846562236835777731756201),(1873,130304678707373),(1874,1089984369185931377),(1875,1090003065044598898),(1876,124806650757288),(1877,12550815787),(1878,842273747646120104),(1879,58639543853887556504600710),(1880,111612980969628),(1881,13872496542763753201720),(1882,123615100178952994481725446),(1883,8929246549407895470222),(1884,1121523313022820406),(1885,56524034381556543437242513),(1886,7121285486199533084817),(1887,133603213631623),(1888,842273747176325270),(1889,133055269003350),(1890,136355684122804),(1891,12987516684791496048670),(1892,8191349782456284315798),(1893,103367622207080622914215958),(1894,136905574031573),(1895,12282093703),(1896,932356187030143111),(1897,8781474434036232470663),(1898,100617260589203),(1899,102816619511955),(1900,124258371362986),(1901,127005875388591),(1902,1040434330542112918),(1903,589329282504815960585776996486),(1904,20106601838157861110640076714921967644),(1905,927798153926205470),(1906,12987629351748598726688),(1907,4464580488031405129753),(1908,102816082665619),(1909,98967590625448),(1910,122609975640142),(1911,927840490828922958),(1912,8486430115490425069607),(1913,1616818657659502606),(1914,16175087786),(1915,100617462005907),(1916,102816283852946),(1917,10552240204141474078734),(1918,616566986126441793164238241960),(1919,1008905284121591904),(1920,66498447125093785481150608),(1921,6862891406993494630427),(1922,963872585039691799),(1923,963870386016215063),(1924,1008885483583037465),(1925,54408008319304680359378960),(1926,255032272593907155633241767950),(1927,9150620988537844391975),(1928,13087752347),(1929,12322780866295170981919),(1930,100949106358957323512569887),(1931,11437373169657520111647),(1932,3367548648892260790728930442054176270729756678),(1933,133603213631661),(1934,11806425149670160719904),(1935,11806208974138932191257),(1936,842273747176202375),(1937,7932973744041330139274),(1938,134705208270944),(1939,1062956177238188213),(1940,23878056036510077672480790),(1941,15033172027),(1942,19647110815760756311769105),(1943,594269253716565678909459382412),(1944,106114617442449),(1945,1099011913835569335),(1946,8191327264458147258515),(1947,2351385),(1948,14362820694),(1949,1860004240370647062),(1950,1067448230181216398),(1951,10551749296938616569873),(1952,86441553675605619815735313),(1953,963817602411536399),(1954,15975425339125202829350),(1955,1071963376492871855),(1956,14362239062),(1957,2373324208112046637570627813646370),(1958,91284893901607603404111910),(1959,117661972979895),(1960,7896017208799139078230),(1961,127005875183751),(1962,123617129618052973334986786),(1963,64684431138816591129526358),(1964,9039999101134762950822),(1965,13208337187768711438383),(1966,1483622570879387109822362016178613727809209200599963533343),(1967,6490985156112635803088851235635232),(1968,8781582524825738797191),(1969,136905574195431),(1970,136905574064281),(1971,130855776919722),(1972,1085498365973209258),(1973,1121520017038639257),(1974,72846562317888475188551850),(1975,8191318186330660544543),(1976,1094498968627724434),(1978,1071953480082833423),(1979,117570471175457090184601610),(1980,106114617417873),(1981,589329282504856493531709431974),(1982,8302025737250526199961),(1984,1860004240370647054),(1985,15237276345301798739990),(1986,18438295717155610491609110),(1987,11843075435739241242646),(1988,16712098012),(1989,16712097965),(1990,8892402621749917139120),(1991,1072075721095061590671534202894),(1992,1085495067438227601),(1993,73451135944218719557206190),(1994,1085497816552898754),(1995,963870386016665623),(1996,8966180586994189795414),(1997,1292559484488859662),(1998,1085498367919120529),(1999,130855441146029),(2000,453105701636843405805099409422),(2001,8892294512816187121750),(2002,6494033124652764766350),(2003,64684283546847403920375894),(2004,136905506701469),(2005,16174686377),(2006,133606166421685),(2007,113652751966364216383176756),(2008,1974321),(2009,7464543301729791778023770968948768),(2010,74055672654501029612757078),(2011,86441553765684210439553055),(2012,8892380098803105546409),(2013,8929309622895510143170),(2014,10552361790336296804366),(2015,1013431976714248337),(2016,544759207414946667439267627148),(2017,11142189240628413808657),(2018,11806461178467179749408),(2019,6715317470896962609180),(2021,102816082534539),(2022,102816216883354),(2023,11053721301619726183210795354219865268137601785873),(2024,222849156487340519047714390022),(2025,8117409660680814100507),(2026,29231292874850840706006160934788625124795439382557),(2027,8265145765398272155791),(2029,842273747176341672),(2030,1292558934397468686),(2031,14206428078128464511811598),(2032,9150427334307650797722),(2033,14508844000472858901004305),(2034,648567827518971919),(2035,16242311280),(2036,8929066391127203037275),(2037,16241918016),(2038,67706745804947854895874139),(2039,123314123386405015691739153),(2040,11806208971389213605905),(2041,230284353616495751679690620950),(2042,932341341543014539),(2043,19647258389713345988182033),(2044,1090003058870198351),(2045,108202661326189092844003375),(2046,7969754632302258978961),(2047,41208988776503494136579753749348876319),(2048,11142045110595588571147),(2049,1094477526070419595),(2050,75262532155020739345522777),(2051,8781582520427289559175),(2052,67706745804959400036868192),(2053,16241090590),(2054,41210936098294595000270728518506381343),(2055,5801155427461321985286155127750687),(2056,12987052816778924843040),(2057,9187527987483609186358),(2058,12550815919),(2059,1089984369185931361),(2060,29319808829410534100279318),(2061,1002758937318736161087940681743),(2062,8782835505935229478751349927837727),(2063,554664543110365136223456207001),(2064,1116946039942357079),(2065,106394622148047674742071328),(2066,995398333932773533),(2067,9187577550176570228888),(2068,75264192569184845861290136),(2069,1121530455150870618),(2070,8781492448434943303822),(2071,7822320313841489158285),(2072,819738700904062999),(2073,10551893420373096783894),(2074,86441406191725022686732313),(2075,8781474434036165386382),(2076,100617059377302),(2077,810742502202245275),(2078,16242180192),(2079,122608097271964),(2080,133053121519670),(2081,130855642677418),(2082,41376744880999786648991411520417243226),(2083,1121529912912150684),(2085,5050872175135598286763246312693849),(2086,75264598393052516775706777),(2087,133051376689180),(2088,1089956878240948315),(2089,1089951383434608731),(2090,16617053857906804222961999335368351754),(2091,136126905203972540194504757103782497804303),(2092,1121529912911691929),(2093,9187487472682102104150),(2094,75263897416772214831915094),(2095,1744450650320982378149293051691014),(2096,8782746403266620561577615816794126),(2097,72846561826944431308603424),(2098,1974365),(2099,578496640352913301921263884307360479674382),(2100,22654881164327969535530067974917823760733011435548),(2101,12455143125899111734319535952873041744421905581873293953335327),(2102,67132504405819074936500290808904417309),(2103,67132504457823135167063773071087501341),(2104,67132504457827065467285634022837059613),(2105,299610809315886946104511815709),(2106,337597330264126236140438892558914693750815),(2107,130301792362586),(2108,136355347628144),(2109,136355683172443),(2110,130301792485392),(2111,16174620817),(2112,1062972121499000971),(2113,1085498367919071377),(2114,1121529913784582297),(2116,596758433786703396434931548192),(2117,18777373921608059592012752877174996998),(2118,74054860457265503704383520),(2119,8707408191678040178720),(2120,90553272406407051696618229517571089819014613279432733),(2121,133050571382800),(2122,9150404794861318774800),(2123,792356585258722879859044245536),(2124,1117024657037074511),(2125,7158160957197448724614),(2126,58639654570386293674803346),(2127,123160269275223),(2128,16242032718),(2129,1067458671313281088),(2130,1103480875222524053),(2132,134702188167317),(2133,707149813825765469),(2134,85772310036623),(2135,1080949679992332315),(2136,569517707998579937309006938246),(2137,842272097908883612),(2138,123314123386407213708361757),(2139,4828276048764138091910038450300082415185567758),(2140,9039999070894233550902),(2141,247606446115904219445924741148),(2142,247606446115881701447854997532),(2143,8966203087400140415030),(2144,11806208971939774726173),(2145,36572404367797585227046926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576210,get4 s2576210 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576210 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28041468241059d 0x269e19f8ba30706 0x24cc500c33f1d35 0x41f256eceed0d4a) (w 0xcfc1988ec50936 0x53c4d343319d36 0x2b7c31f8330934f 0xbac85b433195ba)) (q (w 0xcc47f68944967b 0x407c10b85db0202 0xc547464331835e 0x41e43278f27061e) (w 0x24944ac849912d2 0x2a4c1c04cb58d6a 0x3dfe1be8ead1ee7 0xbb44a586b5190a))) (q (q (w 0x242c41b82c705c2 0xb1a7e4c947110a 0x247c4ae89671f62 0x413c3528499112e) (w 0x3a7c7bf42c79f92 0x20ec17082ed1296 0x251c442890b106e 0x269c16385650d6a)) (q (w 0xb1c828814f0152 0x40f405489a7029e 0x27c0548cb5134e 0x1ad418a8f72858f) (w 0x31ae11e8c6a9077 0x1264430883b1d82 0x2b74163885b1402 0x53c2ed81af03aa)))) (q (q (q (w 0xcc40ff8101203e 0x1a9438c88fe835f 0x53c0d782c791ea 0x1a82080c101203e) (w 0xcc647281af8bc6 0x145c4748a331091 0x324c198841d0df6 0x22ec47388e5027e)) (q (w 0x1bf41d18b2c8663 0x324c1758ff70bb7 0x231c3f78fe5027e 0x1aa43f14add91be) (w 0xcc2596c09f012e 0xbac5488249094e 0x1aa445d87e3027e 0x3ce404f8add165a))) (q (q (w 0x251435488e08663 0x4040ea833115bb 0x3d6a596c1011c92 0x1a6c47285a70ba2) (w 0x19dc20e8c690f3e 0x2d4c47486fb0a2e 0x237c41586a51122 0x3a744a54cb59176)) (q (w 0x3dce17082ed1eb7 0x2ddc4bc874507a6 0x231c41b813f077e 0x2b7404f8cb50d52) (w 0x7fc7248cb59e72 0x2cb608081d5165a 0x3b927bfc6a90fdd 0x1b2447290b50bc6))))) (q (q (q (q (w 0x21bc54882430492 0x3cb2772c8e311ae 0x304c3f14fc9871a 0x304e45d884d11d6) (w 0x3f264a78fc90fdd 0x3f66723813f0d52 0x15a42b384a51389 0x164c1dd83bd0732)) (q (w 0x1d143c483d31546 0x291c1758f4112f2 0x231c42587e111a6 0x3f64465886b117e) (w 0x216c83a89449e83 0x27c0ea8c131e82 0x304e0808f39165a 0x1aa447590731055))) (q (q (w 0x3d0656e809f1936 0x22ec7ecc6a9118d 0x3d0679c8f411fdb 0x15ac290838d142d) (w 0x212c4268859077e 0x3d04410886510b6 0x3f43d64a179e72 0x304c0ff8a169e83)) (q (w 0x285e08081d5165a 0x2cb646a86a911e9 0x22c250bc101142e 0xcd41f78ea9186e) (w 0xe041be8b630506 0x191c0b6854d0a8a 0x1a94474867714a6 0x40450b821711be)))) (q (q (q (w 0x1a9482c88e89827 0x9cc39b501f91be 0xf5416683c10786 0x1cde38f874d07a6) (w 0x40460981ff203d 0x15141f78b629827 0x40f652986771f52 0x1a9c81e86a91299)) (q (w 0x413e1758f7ea093 0x41266099049042d 0x3ecc81585d1004d 0x1a9c4a686770c8e) (w 0x49c09b83810482 0x25e44bb8a9b16ee 0x22141e987450e96 0x27a013c3bf1216))) (q (q (w 0x2740134fb39ee6 0x20dc1df8fb31f42 0x7fc013c6a9013e 0x40479c81d52092) (w 0x304c7238c13142e 0x3e4a609c10115ba 0xc627c9c61b0d6a 0x3a7450288b1050e)) (q (w 0x129c2c988e70aca 0x25c0ce8b3d0f26 0x21bc04f87e3042e 0x2fba7d9c1d511c6) (w 0x3e4c50288e50ba2 0x1e6483885a911ce 0x275c4bb81cf0f72 0x4dc3c987890e9e)))))) (q (q (q (q (q (w 0x40642c988e9024e 0x20ac6fe86a5030e 0x237c2908fb303fe 0x23ac43788d711c6) (w 0x40479c809f03aa 0x396250bcc13142e 0xe8c69c4bef84b6 0x3e4e83290230f26)) (q (w 0x2b0c3a283ab1f01 0x129c4a58f9307a6 0x413c3548fe50fde 0x42d421980f69f03) (w 0x4dc04e86c70eee 0x28e45bb81cf027a 0x15b4353874512f2 0xefc0c28c3107a6))) (q (q (w 0x251c442890b0a42 0x1dde354894f106e 0xb8435a8ca71295 0x1ddc3548f9385da) (w 0x75450b8f8103fe 0x304c0808f39013e 0x164a50bc10115ba 0xe0485a81271366)) (q (w 0xf0c1cc82410d92 0xf4c1ea82cd0782 0x176c1d281ce9367 0x3ece74e89309827) (w 0x3da815ce9d107d 0x33dc3b9875907c2 0x16c434840f799e2 0x40472445b38b66)))) (q (q (q (w 0x9fc3264773942e 0x33a423d85ce8c9b 0x1dcc596447b8b56 0x161c6db47738202) (w 0x36de3548eec942f 0x41266db849b1efd 0x285a827c2410701 0x2b743b981012092)) (q (w 0xda47724a178202 0xf541e982ad06aa 0x1c747d882cb059a 0x25e43c487450dfa) (w 0x3ec439b4ee59a46 0x21bc0af868d1dca 0x3b966918a4911c6 0xf4c156835519f5))) (q (q (w 0x3a7417082cb07aa 0x3b9447585290eb6 0x1264248849511ce 0x1c743a287890b26) (w 0x37f469186fd12f2 0x236c46f882b0152 0x33ee43788d711c6 0x25326dbc0a91b6d)) (q (w 0x14fc772c6a714a6 0x124404150498d52 0x42d41d681ad0522 0x33dc36483250db2) (w 0xb8c17383951d36 0x208c1e983d1118e 0x20dc24a83bf030a 0x3bb44a388851216))))) (q (q (q (q (w 0x1be439d86f5129e 0x36dc77d89790e8a 0x75467d90490d52 0x1dcc2c38101013e) (w 0x2b7450b81ff018e 0x1c7469440838202 0x20c72443ad8dfa 0x20e0808b2d0202)) (q (w 0x3afc7b88a570455 0x251c3834101867e 0x7a44bc874507a6 0x24547d4895c8db3) (w 0xd5436c86a50e0e 0xf4c10e8273055a 0x1d1416682cb1546 0x7a437e89790e3a))) (q (q (w 0x1b6604b82eb033a 0x1cee49b813f118d 0xd541ce822d078d 0x8b61cf81e90da6) (w 0x1d0411689dd1585 0x21ac45f8cf30e72 0x6740f4813f027a 0x40f44a0422d82fe)) (q (w 0x1a34116839d8d4a 0x74439d81cf05d6 0x7a40af839f0db2 0x40f43fc422d812e) (w 0x8b436cc7ef0d4a 0x32445c8422d813e 0x1ce60a58f21075a 0x2a5c0f48c6f110e)))) (q (q (q (w 0x3e823b9c09705d6 0x245604b82eb03d2 0x2a5c0f487391fd1 0xbac04b81010ee6) (w 0x62c55d4739952e 0x8b439c86d88ee7 0x1cec7e4422d813e 0x164a36cc1e9118e)) (q (w 0x1ce652388cf20ca 0x4fc548836720d1 0xd9e04b82eb03d2 0x2cf43c984a70e71) (w 0xd9c465886b11a6 0x6741cf81e90da6 0x1b4a1b3c09705d6 0xbac04b8367148a))) (q (q (w 0x1cb483e436783d2 0x14841c6908f0d4a 0xd9c3f687e10ff6 0xd9e1cf81e90db2) (w 0x1e4c8119077098d 0x7a404f809720c2 0x2ff46e28ec0898f 0x4042638fe90296)) (q (w 0x131e04f8367152e 0x250439cca970201 0xd9c26389370d4a 0x40484944c7813e) (w 0xd9c26387ef152e 0x348a116c09f045a 0x4fc3a2882912f2 0x25c0f48f2d1546))))))) (q (q (q (q (q (q (w 0x1d6428c859286cf 0x8c425084a5216a 0xf041e183890d92 0x3fdc7968793098f) (w 0x20dc463873b1f1e 0x7a44a388851216 0x103c27c49dd812e 0x1afc38284b507e2)) (q (w 0x16c14987150ea2 0xab41da8d210332 0x1c7437982cb051a 0x1e0410e8249048e) (w 0xe147fb8a910dfa 0x4fc6498f8f0712 0x25c175839f03d2 0x1cdc5248d22848f))) (q (q (w 0x232c435882907e3 0xd9c123875183d2 0x57c175809713ba 0x91e346822d013e) (w 0x163c81f8b671d29 0x1d147ea87f720fa 0x25e428b851f0a32 0x1f843eb900f16a6)) (q (w 0x1fbc3f387db0fe6 0x8b40f4809f048e 0x131a123c22d20ba 0x25e47fb8f2d0f12) (w 0x20cc4618c93027e 0x21f44968d850fd6 0x131e0f489271206 0x1f6e414856b1361)))) (q (q (q (w 0xf0c5a986c91fdd 0x248c4af889b1086 0xe341c483851fee 0xd9e0f48367027e) (w 0x250c41a856b1f9d 0xd9c483893b1102 0x41cc3eb436783d2 0x1f6c1b387ed0ff6)) (q (w 0x27c26382470db2 0x112123c22d03d2 0x33c36a84a504f6 0x68c0c1813d0d7a) (w 0x73c0e886d30302 0x1cdc48a86e11492 0x251c442890b106e 0xbac1b281e902be))) (q (q (w 0x68e346809f012e 0x9ee41f812b1079 0x225c420895d07e1 0x57c0d181010d4a) (w 0x27c04b82eb06ca 0x68e54b868d03d2 0x220449b83f11069 0x57c34681a31276)) (q (w 0x27c04b82eb06ca 0x1d144d941a383d2 0x2a7437e89790e3a 0x408c29084a5216a) (w 0x22144858837129e 0x25c17581e9128e 0xcfc3ca4367813e 0x1a940f488431082))))) (q (q (q (q (w 0x257c44d873687e3 0x348c2c98a490a42 0x57c1b383f10ad6 0x41843c982eb06ca) (w 0xd9e0f4809f012e 0x1d143ac906f1545 0x25e429585290942 0x20d42b58d230b26)) (q (w 0x24ec44089371286 0x1e4c0d18367120e 0x27c175809720c2 0x340c79941a383d2) (w 0x1fe41b3c67714a6 0xfc63f78a970d4a 0x49c35287190ff1 0xfc43fd85212032))) (q (q (w 0x68c3f687ef0fae 0x68e116824703d2 0x8b61d88ea31dd5 0x8b611688b902b5) (w 0x91e1f783e90b91 0x279c1f8ca2b1e2d 0x3ec6c744a183d2 0x1e244eb8a39178a)) (q (w 0x3a3a07dc5930f26 0x22c1d9800d0366 0x3ac7978347110e 0x294411886b90552) (w 0x22144a3849f0eb2 0x294c637863f1216 0x128463e83850712 0x163c28c851f0122)))) (q (q (q (w 0x28c04e80fb0a2e 0xe7c0ce88851216 0x27c463824903d2 0x3a741878e94898f) (w 0x1b8672186d98c36 0x163c35a84c71296 0x28c04e80fb0a2e 0x221448588c7013e)) (q (w 0x131e0f4839f033a 0x3a5439bc29b14f9 0x2f543cac41d045a 0x145c2c784c71292) (w 0x27c051809d01f6 0x22140ce839f03d2 0xdd2263c8c71216 0x1bec36582cf1566))) (q (q (w 0x7a464986fd0e3a 0xe14450875a8fe7 0x279c24f8a110596 0x252a450c1e905da) (w 0x9244a488a1035e 0x147c28c87f30486 0x1d143c485930a2e 0x324c37e89790e3a)) (q (w 0x251c0f4809f098e 0x1cec463890b110a 0xdd407c8f18835f 0x275c39a83d3178a) (w 0xbb40f4874f0da2 0x131e2508389070a 0x132c20384631ba1 0x1e042c68d8f09ee)))))) (q (q (q (q (q (w 0x242c4428947098e 0x3e2411647f38492 0x252c72188b30d66 0x67435a80a30fe6) (w 0x16a23f9c8c70aca 0x33c42dd87090cba 0xdd46fd83850ba2 0x1b2c3cf894b1e2e)) (q (w 0x2a4437d82e105da 0x7a412487f31926 0x1fce4638885128e 0x39c413827f1505) (w 0x3cbc0288bd50116 0x3e243598f3d045a 0x252435a80911166 0xe1483348a18c7e))) (q (q (w 0x284454386fd0486 0xbb44508c931522 0x251c0ce839f03d2 0x1fcc2b288c7110a) (w 0x22c41348a1813e 0x3aa408e86a1038e 0x178c5b683ef061e 0x22844a58e431dfa)) (q (w 0x6bc2b287f31292 0x6be04f86b50e76 0x131c3d287530b75 0x40f44ae47538492) (w 0x228681e891e8fe7 0x1d4a45cd03d112d 0x147c28c86a10ba2 0x131c3c985930a2e)))) (q (q (q (w 0x1a943f988a11172 0x422a263c1e90492 0x40f446847538316 0x131c45cc6a51143) (w 0x16345a844c78146 0x131c0f485570ab6 0x1a9412488a0898f 0xbb40f484c71522)) (q (w 0x131c09f88b8898f 0x16361878fa4898f 0x17bc341861b18f1 0x1a8434f85ad12ce) (w 0x228635286b5207a 0x7a445085170ef1 0x2d4428b88a09173 0x7a445c855b0aae))) (q (q (w 0x19ec82048a18b6a 0x22e62b288b28cf7 0x390c2c68cf90cf6 0x1ad404888a1119e) (w 0x10da33dc4c703d2 0xb9c110834d0fe6 0x2a441ba8f1705c6 0x1e7c365868d0492)) (q (w 0x234221bc1d10df6 0x10dc46787f3974a 0x131c0f4867b0d4a 0x233c35287f2886f) (w 0x10de2638437027e 0x131e5ea858f0f29 0x1e5681e867b92c6 0x1de43f9c55b1fe5))))) (q (q (q (q (w 0x1a943ca85171143 0x1e5604f843703d2 0x1e5448aceb91199 0x1e560d7809f086e) (w 0x10dc3ca813f1229 0x24da0d7c1af013e 0x22c070439d873a 0x6bc1ce4437904e)) (q (w 0xdd455982c8835f 0x1bec37e86cb0e3a 0xf4c6ae8744873b 0x6043dc82310786) (w 0xe241ce8bc502fe 0x4fc0f484a1070a 0x10d4207418185da 0x253425b878316a2))) (q (q (w 0x8c43b187b920b2 0xf4c1c283c30d92 0x25e4519874513ce 0x28c0f48bc50df6) (w 0x242c4428947027e 0x32a221ac2ed106e 0x7a41d984c70a2e 0x145c57590048f07)) (q (w 0x10d40bf87828f2b 0x60412482431292 0x251c442890b106e 0x3bc0d44181813e) (w 0x33dc07287b900fe 0xdd41c283cb05c2 0x4fc0488f17073a 0x1bec36586f90dea)))) (q (q (q (w 0x252203fc1e9178a 0x27c03f82490256 0x20dc4858885128e 0x1e5465483b280ff) (w 0x5fc0d4c1e9190a 0x20c0c0894b00fe 0x2e443ca877880ff 0xe745e2817f0ab6)) (q (w 0x60609f81e9013e 0x19ec420851716a5 0x9240f486a520b2 0x27c1768181086b) (w 0x40147f987788cf7 0x1bec3658375064a 0x1e0e09f81e9178a 0xb843c181872055))) (q (q (w 0x258a0c0c67b0302 0x1a9482c8fe70256 0x24563428f628257 0x19ec0c082490255) (w 0x234203fc09f00fe 0x1fc46386a520b2 0x66402d829280ff 0x1c1469083b50e2a)) (q (w 0xe241e1828d0257 0x279c50882cb070a 0x251c1cf81e905da 0x164a0c0c837110a) (w 0x32143ca903b1172 0x6044a58e430352 0x1bf438e809f0d6a 0x324c4bc87890e8a)))))))) (q (q (q (q (q (q (q (w 0x2a420c0c1e9027e 0x7a409f82ed086a 0xa340bf83208353 0x27c167878306ea) (w 0x1c7437d86cb027e 0xc860f48c930dfa 0x9ec5a9903f0f29 0x6040d483210492)) (q (w 0x6bc0f4807f013e 0x233a0c0c1a30106 0xb8417681a99d3a 0x1fc0c088c70ea2) (w 0x6bc346809f02be 0x6bc82d80830346 0xf5203fc1a30106 0x64a0c0c1e907e2))) (q (q (w 0x2f141b884cb0cb6 0x25e45128d8f0d2a 0x40743a287810f96 0x4fc0f484a113ce) (w 0x42220d7c38d0a42 0x6bc4a5827b8c36 0x253c290838d01f6 0x7a404f88851216)) (q (w 0x2f1207dc19d073e 0x4fc0f4839d0ea6 0x6be28c851f05da 0x144190c28701cd) (w 0x3c3c2d58e810b96 0x1de21f8c6b50482 0xe740d78bc50ab6 0x248c4af889b07e2)))) (q (q (q (w 0xbb4352872d12d6 0x4fc1cf81e90c7e 0x6be04e80a30122 0x1abc18a867f1d19) (w 0x1a944b590791d3a 0x24429089690b1a 0x27407d88a1035e 0x4fc0f4809f0146)) (q (w 0x118c1a980f681f7 0x1a5421e84cb0cae 0x363c2c98b61150e 0x253c290838d0d2e) (w 0x265c09f8947110a 0x25e43c486fb1466 0x42f207bc1e91926 0x284416583850712))) (q (q (w 0x6be0f482ed13ce 0x30e41708f0f1521 0x6bc4b490791d3a 0x7a44af889b124a) (w 0x164a0d7c19d073e 0x6bc2908d8f0aae 0x1c743a2878901ee 0x1bec37e89791466)) (q (w 0x27c09f80fb1926 0x1fcc2c940f783d2 0x38c412840fb8e02 0xe541e38f190566) (w 0xbb44f38a590732 0x2a6c3c986d10e9e 0x42fa0d7c5930f1a 0x128c52842518b1a))))) (q (q (q (q (w 0x233c0d785690ace 0x1ae4387874104a2 0x234407d81370f72 0x244051809d0d4a) (w 0x6741cf81e9013e 0x231c45f886b1196 0x6bc12888ce873b 0x344438787411a36)) (q (w 0x275c0e7817f19e6 0xe7c0f485930f26 0x22fc43588cb033a 0x3b8416541af918e) (w 0x9bc17689e707a6 0x33e4467871d0e8a 0x19fc30d86fd12f2 0x1ac435988b1039e))) (q (q (w 0x4f40d785650ab6 0x1a9407d88d1026e 0x231c52388d3073a 0x20c07b88cb10d6) (w 0x68c1cf81e9013e 0x73207bc19d00fe 0x1d144bc849f0ee6 0x1aba0d7c1e913ce)) (q (w 0x24fc30d8e9d1f6a 0x1a944a081af04a3 0x24dc440893b120e 0x9421cec5290a56) (w 0x29443528941093e 0x14ac294839d1eee 0x220449b809d0146 0x279a128c9071276)))) (q (q (q (w 0xc9449f8cc31332 0x1a944a08c350c36 0x24dc0f48251211e 0xbb474e893e873b) (w 0x29141ce86d305c2 0x27c07b88c51286 0x3de03f81a303d2 0x27c64d906b0bc1)) (q (w 0x944369439d83d2 0x3a7430d82e12112 0x291441a9091127e 0x220449b88c51286) (w 0x3dc1ce89071276 0x68c0f4809f00fe 0x8ac7b8407f8b12 0x37a07bc33f1d7e))) (q (q (w 0x946042805104fe 0x3c841cec08901c1 0x286a1e3c0b5008e 0x221a1f8c39f1fd2) (w 0xf1c21acfe918de 0xee21e3d03d152e 0x163c81d44a1a096 0x18842d6882717aa)) (q (w 0x1ad481f90810c2a 0x66403b801500f2 0x209c822451f952e 0x420415286210772) (w 0x3c8454b8887002a 0xa9425043b9a07e 0xee435287871eba 0x7a428f903f1e42)))))) (q (q (q (q (q (w 0x3d244a043b9952e 0xf1c1b383b88943 0x1fc0d18083152e 0xee60cb8f5686cf) (w 0xf1e0ca819701ed 0x2d40b981b301c1 0x6541f880470296 0x2240e143c7878e)) (q (w 0x21405880e087e3 0xcfc19e84348a3f 0x2d747f083b317fa 0x2c0cc43c7878e) (w 0x3ab452b44358012 0x178602880e08b1b 0x163411e8f3d1d89 0x1ac08085e10162))) (q (q (w 0xf1c54b81990162 0x20c0d1807f06ce 0x5cc2728a8c8b1b 0x11c0a58bf902f6) (w 0x1786829888689cb 0x139459f865781ee 0xd9c2c683c7152e 0x162403f81a30106)) (q (w 0x68e0ae817680ff 0xd9e1d98c6f13f1 0xf1e00680171e15 0x1622272c35f02b5) (w 0x66a03fc07f08ea 0x66a2c6c0090016 0x3e7a33dc0170026 0x15340728fc11932)))) (q (q (q (w 0x11ca380c0890d6a 0x2a2c20084bf1e7a 0x5dc029811f0232 0x3c44044870102f6) (w 0x3452239c58d1482 0x5dc28b85930aca 0x66c4bc81190f12 0x11cc04880b1039e)) (q (w 0x29040bf81e90112 0x2c479744738b1a 0x5cc08c81b30336 0x11cc33d8e4300a2) (w 0x11ce2c68a410d6a 0x1a7a380c6b51f3d 0x39dc41380530d0e 0x221c35488708d0f))) (q (q (w 0x1cb60c888ba8e1f 0x1a14343857f0d61 0xcc478884730d0f 0x54387447383d2) (w 0x11fc3804741801e 0x30dc02980e901c2 0x6f40e181190e82 0x643a047018112)) (q (w 0x5ec006815c8ea3 0x1a0c20080530bea 0x1d4e41386a10d3e 0x1dce3c386a710e1) (w 0x3cbc50680b1016a 0x1d4c1ff808b0986 0x22c0df4753868a 0x15344138c370ef3))))) (q (q (q (q (w 0x46400b805102fa 0xfac63d47538ea6 0x1e0e35a83ef002a 0x1a1c35a86e10ea5) (w 0xcc423987010f06 0x1fc041858903d2 0x22c413817c8663 0x46400b81bf00a2)) (q (w 0x1b8608689f088e7 0x17a42fa815b1785 0x1d4e08e81728e03 0x11345e1837702f5) (w 0x1a7c34184010bd2 0x35ea3c6c8270d42 0x1e3472c47958afe 0x8f411c8795207a))) (q (q (w 0x1a7c3808c808f1b 0x1c06413858f0d42 0x1a8452982831cb1 0x396412d89aa8fe7) (w 0x163433d87f3209a 0x66c0388077097e 0x47472f44bf8dc2 0x4c00682248b1b)) (q (w 0x19ee52987f31cb2 0x191a370c15b2139 0xdf41c083490506 0x8cc04381bf02d6) (w 0x15fc33d86e117fa 0xe041408172810f 0x21c08c8147002e 0xfec2bf858d097e)))) (q (q (q (w 0xd263c1878d0e02 0x3c00a80190ee5 0x19ee3c6903d0b1b 0x15fc25f8473010d) (w 0x21e343870107f6 0x21a239c11d0381 0x16241a4867b0ea2 0x21e198807f0106)) (q (w 0xe04006802f0ea5 0x426a198c14b17fa 0xa041c043498452 0x21c0f48cb4897f) (w 0x9c80f467b80fe 0x3ce4043867b03d2 0x148407d402780fe 0x23ac33dc13f010f))) (q (q (w 0x1a1e0f488bb11be 0x3e141ea8f8715ed 0x7a4354894f071a 0xbb43548f5a8e03) (w 0x3f6409f870105c2 0x1a1e79c809f0d0e 0x1ac2380caf907a9 0x1aa44a7477389ca)) (q (w 0x1e363c985928f07 0x348c0e78b3d0ab6 0x25c07d8127075a 0x8ca3f9c52103d2) (w 0xcd41a08dad04a2 0x23a4093837d0702 0x148404886a501f6 0x96c6d642518662))))))) (q (q (q (q (q (q (w 0x23a40938fad0702 0x174c35280fb11ca 0xab43a8825113ca 0x67438382a90566) (w 0x238c43781e9013e 0x3d32128c52111be 0xe0438986d10482 0x164c09386c10f26)) (q (w 0x20ac6fe90190786 0x1c041ca839904a2 0x1fcc3f1852103d2 0x27c43788e311be) (w 0x73c2518e7484a3 0x156c09e813712f2 0x3ec3a285670ad2 0x27c12883d314b2))) (q (q (w 0x238c46b886f03d2 0x3ea128c52111be 0xcd436c433183d2 0x237c1be86a511d2) (w 0x1f8c12888e71076 0x238c437809f0fe6 0x237c2908331024e 0xbb474e88e684a3)) (q (w 0x27c475825105c2 0x128c25887b884a3 0x2d440e685db093e 0x73a198c3a503d2) (w 0x49c09b87b9075a 0x1c041cc82310662 0x7a41de83bb074a 0x315c4a443318a42)))) (q (q (q (w 0x1a444d784f30ba2 0x128c6e884d30996 0x1d2451c8997093e 0xcc41e98a590e8a) (w 0x14840f486a7129a 0xcc64858885128e 0x3a2474a811d0bf5 0x28144a6830f062a)) (q (w 0x252c353861b1d3a 0x3e043bb819d0662 0x27c7c981e9013e 0x20c12887830d52) (w 0x1fc01386871e72 0x1fe0f48c12804f 0x3bb43528a531265 0x94601385870a7e))) (q (q (w 0x8b40bf8b911d29 0x5ec5248289039e 0x3ca416681270e3e 0x294c26389490492) (w 0x163c46380a91416 0x2b8a116c1e90a7e 0x186c2d68e950536 0x294c4b385f10bc6)) (q (w 0x126435286b50b1e 0x27c116853f1416 0x9c1288f73045b 0x259a198c09f0106) (w 0x2acc16743bd94a6 0x1bf4365871d06de 0x3ec41de44b18df6 0x8b417683310d4a))))) (q (q (q (q (w 0x944013853f0106 0x1714134422d813e 0xa0c017833f09d6 0x282c34f817b02ee) (w 0x53c1c0837d152e 0x9c041853f045a 0x30dc4d18c50845b 0x3ca460681270afe)) (q (w 0x30ec24d8f0f0ff6 0x20c24c90790d66 0x161c49a892503d2 0x253c352896b013e) (w 0x25a2128c22d004e 0x94417082ed1d3a 0x417a128c22d013e 0x269c4b54331804a))) (q (q (w 0x253c05482510d4a 0x7a404f822d126a 0x6ba116c0270b0e 0x274051849f20aa) (w 0x19c45f38692835f 0x6bc498861b0d5e 0x1ad4380852b0a52 0x265c496887d1206)) (q (w 0x7a41c683d50e92 0x6be1c681e90da6 0x6bc17082ed1f65 0x1a9438c8932835f) (w 0x230c0a785871dda 0x6be2c38eed035e 0x2a4128c1e90da5 0x3e5461c43bd871a)))) (q (q (q (w 0x1bc2263c6b50bca 0x1cc40e7871d2002 0x4d41cf89fd0962 0x17161c68b610276) (w 0x176e4a4861b1871 0x1c1c1a785c50492 0xe7c0f48c0d033a 0x242c44289470152)) (q (w 0xbac3f782e3121a 0xef417382ed1296 0x1a3404f81af118e 0x1a5a1dec027045a) (w 0x1d7c2e883f30a52 0x104424889490b9a 0x11e412082490806 0x1bc40318065059e))) (q (q (w 0x74424a80f30276 0x26943b38997039e 0x6743a2874912f2 0xe341de882307a2) (w 0x251c442890b118e 0xe7c27781e90d6a 0x9c11681af0152 0xc3c85c4065813e)) (q (w 0x186c74e86af062a 0x126c24c87e1119e 0x1b4c1c686a511a2 0xef604f80a903d2) (w 0x1a4c4b085d11bb1 0x12c44cb82410492 0x35421f9c6b50df6 0x90412489610b56)))))) (q (q (q (q (q (w 0x344414687910e5e 0xfcc0e7817f076a 0x1c1c6378359069e 0x256c4498967033a) (w 0xe7c0f486b519da 0x3b121f9c0a90d1a 0x3a741f944b18c36 0xb8c17383cb0d4a)) (q (w 0x1941de82e105da 0x8b404f8027035e 0x88611090c287e7 0xb8417683f30351) (w 0x9c11681af077a 0x10420d4c065013e 0x1c5c3b18293159a 0x62c0c78cf30d8e))) (q (q (w 0x944171822107c2 0x12542b0813b08f2 0x26943b381cf03a2 0xe341e8874512f2) (w 0x886054839f03d2 0xcc20a2c6e70289 0x73c166818f0316 0x28443a28979134a)) (q (w 0x22fc4678fb107a6 0x6a424c822110d6 0x13bc0f4815f00ca 0x9c11681af0152) (w 0x186c7934065813e 0x252c04f89a70962 0x1264054868d121a 0x9c11681af00ca)))) (q (q (q (w 0x3b020d4c1e9013e 0x259c6e284b10476 0x6a4352814f134e 0x6bc05480650932) (w 0x7a404f822d0d1a 0x3b9446f4065804e 0x294a0d4c94f0a7e 0x23ac47481af8a7e)) (q (w 0x9c0d486a90d4a 0x1f3c26341a980ca 0x20dc170894b1292 0xefc03f84990492) (w 0x231c48681e913fe 0x1a9c4a68eed0152 0x208c2ed894a80ff 0xe3403f8499064e))) (q (q (w 0x242c48688c70152 0x237c7768947110a 0x1b6203fc09f03d2 0x1abc33f864f062a) (w 0x1ad424c88e70c36 0x23a424d87e311b6 0x1aa4110c6a511b6 0x237a03fc58700fe)) (q (w 0x27fa110c5870442 0x73a116c1e9209e 0x3ec41d68ac30756 0x2a411684991296) (w 0x53c11086a91dda 0x9c03281a900fe 0x89a013c09f03d2 0x1961d88a5717f2))))) (q (q (q (q (w 0x1fe18a85f31bf5 0x1a4c0d4c61715a5 0x1a344a989851c5e 0x65c0ca888a8443) (w 0x9464888fa8845b 0x2f141b8834f0e51 0x28c04e8979144a 0xbb44f386d30e8a)) (q (w 0x3bfa193c13f073e 0x3a7435783151e4a 0x2f12198c61b190a 0x2bdc4bc8325132a) (w 0x25544f383270e8a 0x4fc79687f10662 0x243c04f88c9149a 0x4022193c9450d4a))) (q (q (w 0x255c1288327067e 0xeb601389450d4a 0x1a944ab9059064d 0x9c4a28939075a) (w 0xbb474e8954864f 0x51c0cc43bd85c2 0xcfc1be83b314ae 0x1a944ab832707e7)) (q (w 0x9c4a28939075a 0x173c01c817a864f 0x8842d584231966 0x1cc45128a9b0f82) (w 0xc944fc8371008e 0x25544ac89110d6a 0x1acc7688c36875b 0x3dc405a86050c16)))) (q (q (q (w 0xecc1d88195045a 0x4fc1d644119222 0x104419f88c9149a 0xef463782510662) (w 0x24e44a286a512ae 0xeb655c83748663 0x7f441c83310b11 0x27c041832703b6)) (q (w 0x3c945814327804e 0x1ad42d58ede8663 0x255430d90828823 0x9c1938adc8963) (w 0x6bc52686d2864f 0x6be2c3892b0152 0xa6c311845f0c21 0x131e2c386b50f2a))) (q (q (w 0x319c19c8ba70d5d 0x1ebc11045c59e4a 0xb3438d89a5132e 0xd9a110c5b50492) (w 0x35422edc911045a 0x179635a85ab04ba 0x17944a982210961 0x131c2e28eff0bb6)) (q (w 0x31bc1288959149a 0x6bc0ed81fd1072 0x161c49580a90d6a 0x1a944ab88e1013e) (w 0x9c4648327128a 0x1a944ab83bd1402 0xc9c4a2809f11c2 0x9c4a286a9004e))))))))) (q (q (q (q (q (q (q (q (w 0x6be61d86b2804f 0x35b2110c02710b1 0x1ad468742518d6a 0xef68428be4864f) (w 0x402a258c6050d5d 0x38cc69345db877a 0x16f42e885d310c2 0xe3419283391ad2)) (q (w 0x16f6082885f0caa 0x18144cb8b050d5d 0x6541648f710e36 0x16f41d883b3051a) (w 0x1484082885f0492 0x2084805838d10ae 0xe3438081f503fa 0x215c2ed88650a42))) (q (q (w 0x1ac43028e828bb7 0x176c04f46878d5e 0x9c4258221004e 0x1884413869e8443) (w 0x239a2edc67717ca 0x1abc30d86d38932 0x9c110884c8db3 0x52c0a387608443)) (q (w 0x2e8c19f82a506fa 0x1cbe7938ec48e03 0x9c380c7011c71 0x8860138221109a) (w 0x216442985db2015 0x1d8e55989fc8bb7 0x1dde4d28a250592 0x50c19787250dcd)))) (q (q (q (w 0x27f41b980f5069e 0x1d8438d801d0d96 0xecc14681950592 0x20842de8c6f0762) (w 0xf541e781f503fa 0x217c12487770e8a 0xe343528863020a 0x57c42585db10ca)) (q (w 0x1c0442c884d09de 0x9c04f8221109a 0xb8474e88608287 0x9c04f814305da) (w 0x7f61248e7a8287 0x8861c685210d2d 0x16f600a80190ee9 0x176e775815b0761))) (q (q (w 0x253a373cfc71085 0xe3449a4701871a 0x1b4c46d47259186 0x50c0138e468eef) (w 0x3400b87908287 0x242c4e247958026 0x27123e7c947110a 0x1fce449895b1236)) (q (w 0x19aa411c5d11989 0x24ca41dc66916f2 0xaf406f48a18932 0x5645dc860c81bf) (w 0xcc619886ae9173 0x2c724cacc4b0761 0x186c35a815907f6 0x24440d783309333))))) (q (q (q (q (w 0xcc625f817a835f 0x9e013814310b5 0x22e20a1c28102f5 0x1ad46f344bf8d6a) (w 0x10043108c789173 0x174c50288fc934f 0xc5424f88fc9357 0x24404e80e716e6)) (q (w 0x101c205855f03a6 0x29243bf84f71b1e 0x102e09f887311f2 0x21e633788791ee1) (w 0x102c3998375064a 0x148407d8d9300a2 0x22e463389011b92 0x13bc12488f718d2))) (q (q (w 0x235445e884f027e 0x23d435288ff0d52 0xef627783bc8817 0x26ce30586031329) (w 0x157c0e98091090d 0x1dfc27b8d8f0806 0x26aa4e2c13f1492 0x1e8c2dd89ab8ba2)) (q (w 0x240429089b3138a 0x23fc20585a7077a 0x23d435486a511aa 0x92442788f7213e) (w 0x36221dec8bd11f6 0x23fc4788c691332 0x16ea205c8f50d4a 0x3a742e882e11de6)))) (q (q (q (w 0x92424c88fd140a 0x23c46d1840b0b4e 0x23dc1de88f30b0e 0x228c04188bd11f6) (w 0xc3c3f24083804e 0x189c35a849b0c9e 0x102e1928374877b 0x1a9447a48a38762)) (q (w 0x26ce5d78cfc9333 0x106428284010cde 0x319c6e485e504ce 0x162446a8c4f1172) (w 0x16ac47786b50d52 0x9c4cc88ff11ea 0x1ad45ec45e58106 0xd9c0ca8874938b))) (q (q (w 0x7744168c6f138a 0x24046e4852101f6 0x16ac20e88b918ce 0x1a9435488ff11aa) (w 0x23cc09f88f511de 0x23dc2f288bd0b0e 0x20e0418027109e 0x2662257c4af1575)) (q (w 0x179601388ff004e 0x23d4354871911a9 0x179484f88f3029e 0x13da2f2c0270106) (w 0x20b24e2c4f518b2 0x1ce446a49dd83ba 0x161c7f588f50d52 0x9e01380830bca)))))) (q (q (q (q (q (w 0x20e24c83bd11f9 0x3baa1dec19710e9 0x27c614385e5856a 0x73a4ffc1dd1055) (w 0x77477d4a01830a 0x24a442c88370152 0x9fc2e54a1791be 0x79c3eb4a2b850e)) (q (w 0x56c7b84a4183ba 0x2ae66918a16953b 0x1b8611f80170dc1 0x2b3633f8b4b0d61) (w 0x2b8e11d823d0639 0x29065208d250fb1 0x2bae46d80a91099 0x1faa57ccd5b11cd))) (q (q (w 0x1bfa581c93105de 0x80441c885b030a 0xf640134b0583aa 0x2d2e0ee8b76967b) (w 0x39e424d8d230fb1 0x292450b8d8519be 0x184414682cb0e3e 0x1a2433f858108ce)) (q (w 0xc3435986af1d52 0x162474e82e10626 0x75435a861b097e 0x804105809f1b0a) (w 0x20aa25fc027167a 0x2b7a50bcefb1572 0x9c59e820b097e 0xb340d78d74897f)))) (q (q (q (w 0x191430d8e9d05c2 0x1bf438e8d431192 0x24ac47087f1160a 0x2cf41058d85097e) (w 0x2b920d7c027013e 0x310225fc6af08ce 0x34e43c64ab98416 0x3a5c02c81790a2e)) (q (w 0x10d42c0819907f6 0xd7c0ea828d0766 0x2c84714868906c2 0xf6474a85651e4a) (w 0xb8430d86b30d5e 0x3a74189830d1b0a 0x27c0d78b711572 0x3bac193478d804e))) (q (q (w 0x3ac47cf4b059d52 0xf5c105831d0536 0x9c35a8b7107b2 0x38120d7c78d035e) (w 0x9c3c681af1736 0x1e360ec8838835f 0xdec5fc81470449 0x13943574b3d86fa)) (q (w 0x1aca272c30d0c36 0xc7415e8f9f097e 0x1ad42c48e9b09ca 0xf5c1ec820b16e2) (w 0x38120d7c027035e 0x6bc5cd83d70626 0x9fc1eb41af804e 0x11642e08f68897f))))) (q (q (q (q (w 0x2dc433f85810b5a 0x28141868e871d2a 0x1acc35784e71d3a 0x2d4a272c6b50c36) (w 0x139401345c183ba 0x79c7ff44e5835e 0x37ba5a9c8c70fde 0x2dc40134b6d8d52)) (q (w 0x1abc22c8ae496e7 0xc7415e8f9f0d66 0x1ad41ec83d70416 0x13945b9cb7315cb) (w 0x370a5bcc027035e 0x186c81f86af0cfe 0x2dc442c86a510c6 0x19fc33d907a974b))) (q (q (w 0x1abc74a8b531362 0x186c81f8a410aca 0x27c5d28ab9049e 0x2dc40d785870c8a) (w 0x3e6233dc02716f2 0x19ec250861b207e 0x2de45b881af0b0e 0x171477f467b804e)) (q (w 0x25143528957207e 0x9c5bc8b710cf6 0x171601381af16e6 0x1a9407d813f11a1) (w 0x29047f38e391552 0x416435085170942 0x1bda33dcb710b0e 0x403409f80fb0a42)))) (q (q (q (w 0x270c2c38a410fb6 0xa1c33d8aab15de 0x2dc42c383d70626 0x6bc01385c51736) (w 0x1a9423d89568cf7 0x904124828d12a6 0x251435a8a910596 0x2f1437e871d027e)) (q (w 0x25b42c3893910b6 0x76404b8ac912aa 0x216c3f88a8f1072 0x6bc5b8867b1192) (w 0x9c2e28b9b013e 0x52c52b865688f7 0x139454b8ec11d5a 0x6bc1eb830d0b0e))) (q (q (w 0x2dc4572802708f6 0x2b24272c027035e 0x2db455545c5804e 0x1a840b683808caf) (w 0xf5c1ec828704fe 0x41ec09380868cf7 0x40413f8aab0702 0x19ec32b8a9707ae)) (q (w 0x2e6c52085871386 0x9c23d84e516e2 0x171457781af0b8a 0x6bc2c384e51736) (w 0x31c44704087804e 0x90435286a912ae 0x2b244aa896d059a 0x76469186fd0e3a))))))) (q (q (q (q (q (q (w 0x13945cd87f1012e 0x2dc441c885b128a 0x21c457802708f6 0x1a1481386b0804f) (w 0x1a9435488e8810f 0x7a40f188088203 0x204c3548806835f 0x237c353894c88f7)) (q (w 0x7ec3ff44e58202 0x409c7c445c583d2 0x1a9440e46578cee 0x2fc45ea467b9026) (w 0x148c07d46f78d6a 0x6bc47987db825e 0x9c47a884f1012 0x22be2c3858b0586))) (q (q (w 0x161c25087db1555 0xb0c01385870cae 0x195c102867b0b16 0xb0c013864507b2) (w 0x220a32bc5870b16 0x189c33f88e99592 0x159449f86b30d62 0x23724b6c593094e)) (q (w 0x275c4fa81cf183a 0x1fb404b896d0f26 0x5c7548a9c92db 0x118c2658dd09363) (w 0x25e43c48593094a 0x3f943f787d303a2 0x221a252c90b025e 0x2a7600b8013001a)))) (q (q (q (w 0x1f6c4a78c970949 0x325c4b644a5833a 0x129449b8ec3126e 0x162c161802717ae) (w 0x3ec388847a894b 0x9c408881317ae 0x129433d858b0586 0x162c16180270cae)) (q (w 0x2b3473140fb8b0e 0x161c64b89c307ae 0x32b407d8e3901f6 0x2394354894881f7) (w 0xc2c04386e0894b 0xf5c1ec82150622 0x253c80c8842810f 0x252c2e984a48caf))) (q (q (w 0xd5c2e88a051342 0x1a9c2c984cb0ade 0x1e24201843309ca 0x25e43df8c17132e) (w 0x237c5a581850df6 0x1f6c4858947106e 0x11ea2b7c47b0cae 0x2f5c79c856f025e)) (q (w 0x3a441be456f8b16 0x3af432bc3b314ae 0x1c461eb83d9042a 0x9c043858b0ade) (w 0x162c07d85870586 0x21c3888e48810f 0x162c07d82c3004e 0x78c0ee87fc810f))))) (q (q (q (q (w 0x1ffc0f788208adf 0x3ec04381ef8ade 0x21e2c582c3004e 0x85207dc12f1279) (w 0xc5e1ec83d7062e 0x2582043c087115d 0xc3460d456f8812 0x203c29689348f7f)) (q (w 0x25b64c48499115f 0x1e242c9849913d1 0x270e0548a1712f2 0x406449981271891) (w 0x270c4198eed0d4a 0xc2c18886e112da 0xf641eb8711042a 0x2e5c1618027062e))) (q (q (w 0x14c46ab47118b16 0x1a1434f86b10d5e 0x85418583110dc2 0x2e5c38883d907ae) (w 0x14c62c582c3004e 0xf64388cdc710c1 0x21542c58027062e 0x9c0f782c30a62)) (q (w 0x32ba18bc58b0586 0x1aa454e4531840a 0x14b447549c39b5a 0x1efe3df8ade93d3) (w 0x1b444eb8fbd0599 0x1fec29687d4942f 0x2aae2c988af0936 0x9c18e864520ca)))) (q (q (q (w 0x1e4c3df858b0586 0x1efe1eb83d9040a 0x285c3df831315bd 0xf5c10282e11b0a) (w 0x1efe656831707b2 0xc5c1ec82051c81 0x235218bc7bf10aa 0x20c47847bf93ea)) (q (w 0x23d2041c087062e 0x73c0bf8b5d0f7e 0x159412788fc8f7f 0x24024fac5930932) (w 0x27d428b852d0b1e 0x23c43df89790f12 0x213c0d78da31012 0xb0c0138087062e))) (q (q (w 0x41fc3f247bf8b16 0x23c424c849b11fa 0xc5c04187bf1b92 0x3bac1d84083810e) (w 0x33a415c8c4c810f 0x1efe4f48806862f 0x4bc4f4c09703a1 0x1fb479f885693eb)) (q (w 0x2ae60548d22942f 0x25b62c5896d0b25 0x7e60f381f90ffd 0x7e43ec81e30fa9) (w 0x2b363ed88f483f3 0x3a1a532c15b14c9 0xe0a572c62b0c36 0x2a46c64aef8066)))))) (q (q (q (q (q (w 0x2d4e75e8bc29697 0xa2a5aec6a91251 0x2c424645f18be2 0x5440a9822a96db) (w 0x2de62e186b696e7 0x2e5e1e48083173d 0x2fba4b8c97112d1 0x20c59c4ba58476)) (q (w 0x107c2894bb98792 0x2f9e152861497b3 0x4c11f800d1d5d 0x20f480c894897df) (w 0x2d765ae88da97e3 0x2d344734bfd8932 0x2e5c5fecbfd181b 0x145422185549827))) (q (q (w 0x19dc5ef44438a1e 0x20c59c8c129837 0x12fc5e14c138792 0x406442044bf86f6) (w 0x37f446f4c1d929a 0xf240418bd2986b 0x2f4475f82269873 0x1dc3048b5907da)) (q (w 0x1adc5d1833f0766 0x2d4e1888b5297a3 0x30e416183d715be 0xe0413f8eac9873) (w 0x30e2625c3d706fa 0x2e5e5dc8c13172e 0x237a5dcc2bd0639 0x30e64158c13830e)))) (q (q (q (w 0xf625adc14716b5 0x39f472c4c518416 0x2ce44b84c579786 0x2ddc5b7883692e3) (w 0x3166722884c96ef 0x172a636c29918d9 0x320612d8c79850e 0x2ba24e8c9d10595)) (q (w 0x3ac430a4c9b9d62 0x32be6fb88e69953 0x25ba65ac3612149 0x18b45c4496f8586) (w 0x330e1b290309713 0x275218bc633062d 0x18d47b449d58c6a 0x337e31e9006998b))) (q (q (w 0x10b237bc5eb0ded 0x42474b442d87ee 0x33b631d8d4499d3 0x131a678c6b51c49) (w 0x16c42ef44c798da 0x33ce0868e988bbf 0x3f4267dc1ff1cc1 0x3fa40804d0f9216)) (q (w 0x34460f28f2c8203 0xd5a68ac62f0c9d 0x18dc5e743578b66 0x346e0ee9018979f) (w 0x25244a58e2f129d 0xae615c8eea9a4b 0x217a694cae307ad 0x3a144304d399dc6))))) (q (q (q (q (w 0x35167bf87e29a87 0x351465786a91c29 0x35461f68668995f 0x2ba4307863508bd) (w 0x1fbc0ef88129aaf 0x77c3eb4d5b90b2 0x35a60ec8d229abb 0x35725bdcb7b0ffd)) (q (w 0x2a726aecb7b03ae 0x19ba6bacda70d4a 0x1bcc4834db78216 0x38bc3d889ae9b8f) (w 0x72e0c381ca9ba3 0x211a6f7c78311d5 0x23821bcc379028e 0x27a423c8dd0a42))) (q (q (w 0x2a0c67648dd9cb6 0x216a676c2610c76 0x1e3652087f10f1a 0x2382520c6370c1d) (w 0x20e24d6c8eb135a 0xfe45f44dfd83ae 0x12743fa4be987d2 0x18dc16986109c2b)) (q (w 0x20740eb884085a7 0x3a9c3528d249c4b 0x350c0e886fd1536 0x185c60781d51b0a) (w 0x49c5a98d291d8a 0x18d46e282e11896 0x2f441ec83d70d6e 0x2b725a9ce5b173e)))) (q (q (q (w 0x8446574c0f972e 0x27c59c8c0f195f 0x1f625a9c3d916a6 0x35745bd882103d6) (w 0x24fc290895483d7 0x185c6e84b7b92d2 0x3b2a6a1c6710d66 0x211c47541cb8396)) (q (w 0x2d4e72d8b529abb 0x2d4a1eec2ff07b9 0x2f325a9cbd3173e 0xb441d84e298806) (w 0xfb45f44e4186f6 0x3ab47204be987ea 0x390e04480e89c83 0x54433684e30885))) (q (q (w 0x110e2608c9f0682 0x2004722c39b1809 0x391e3ba88750f22 0x39860d785c5109d) (w 0x201a731c28104d1 0xdf273ac8d503f6 0x2e0273cc33d02a2 0x2c464e4e7ba006)) (q (w 0x23d42b5877a9cfb 0x23fa2b5c8f311fe 0x23d24ccc9991702 0x3a160cb882d1a36) (w 0x202429688751332 0x23ca4ccc84f024e 0x213c4cc8151159a 0x266673082c71012)))))))) (q (q (q (q (q (q (w 0x2e042b58c6f1059 0x53c0a388751d0a 0x15ae42782c7024e 0x1484479814f058d) (w 0x31bc11442c78ad6 0x20b42b5c3b3067a 0x2b36477884f03ba 0x77441681950779)) (q (w 0x26641638acd109e 0xe6c3ea42c796a6 0x27041decc05094e 0x217c1cd8d109333) (w 0xef61de88190fea 0x30141cd8c150cf5 0x21408a90aa9383 0x1e3c5f881650b26))) (q (q (w 0x279c3a4874d0dd6 0x270440c885f0736 0x203a08ac127077a 0x30141cd84991cfa) (w 0x12644c1892e877b 0x1c642d68999077a 0x456163809f022a 0x454723833d0765)) (q (w 0x204a08ac09f16a6 0xef63ff87fd1a36 0xe6c6028bf110bd 0x1a944b143bd877a) (w 0xe6c60289999292 0xef409387190cf6 0x217a4e0c09f032e 0x19ec1cd8c0501f6)))) (q (q (q (w 0x41c0ca8719077a 0x4544e08e471cf2 0x3ee163809f16a6 0x4562968b810cf5) (w 0x45403b8ba30cf5 0x2f5c73c88010a5a 0x39842c580fb0a5a 0x1a9449040fb96a6)) (q (w 0xed41d98227067e 0x178208ac147110e 0x45438c83b3067a 0xecc19e8226822b) (w 0x2cfc08a43bd876a 0x260c494411581f6 0x38e424c8c1d0d4a 0x17860938ba30b5a))) (q (q (w 0x1c424c8c9d2141 0x65c03b85e10e32 0xcfc7b845e1822a 0x8ac0cc88870202) (w 0x30624e0c14f028e 0x90476282c90c2e 0x33cc1bc828d0476 0xbb40cc833d1dae)) (q (w 0x6540808a1a86f3 0x1c641cf809f06f2 0x270438c89991382 0x3ec16381150bc2) (w 0x53c5c084a08203 0x12644c190a086f3 0x3ec1bc87190b5a 0x85a1bcc1010a42))))) (q (q (q (q (w 0x3e9a198c3311ffa 0x641de45e1829e 0xde42f08a5b1333 0xde6080852101f6) (w 0x53c24c8b39124d 0xcc413483809383 0x128428784c509be 0x440cb89c10e32)) (q (w 0x1282134c58b16a6 0x178438c8a5b1cf2 0x145c290837904d2 0x208207dc0fb0202) (w 0x6543b04101832e 0x7a408a81011042 0x3ee16380fb03ea 0x3f9a080cb811fcd))) (q (q (w 0x3ec08041158e32 0x9a64c383d28203 0x3ec08089990f21 0x26240a78b7a8203) (w 0x3f9c38c81271a36 0x65c430883f1296 0x41c08a42c78b16 0x3ec08082c70f22)) (q (w 0x2d7473e8d4481f7 0x40607d84a70932 0x45607d8b531659 0x8c436887b90599) (w 0x164c52c83c30f26 0x238c2c58c351056 0x5ca163c86f11ae 0x1f3a198c11903fe)))) (q (q (q (w 0x30c4134856d051e 0xb1c3548837077e 0xdfc1208e630662 0x1c3c0758341028e) (w 0x39242728d4508f6 0xe5424f84a3013e 0x3014253839b0732 0x1c3a147c09f05da)) (q (w 0x148479c84e5193e 0x3ec252828f0a2e 0x3922080c1150202 0x3ec08a810103d2) (w 0x4564ee884e8203 0x3ee08080fb1819 0xd22080c4bb0cd9 0x396c07d428f97d2))) (q (q (w 0xb1e2d387c681f7 0x4540fa81e91041 0x23c40f48854822b 0x23ec0f4885e83eb) (w 0x21d40f4876086f3 0x137e0f48b2c86ff 0x25c22b6c05301c1 0x102449940fb81f6)) (q (w 0xff426c8e7e8bc3 0x85c0ba44c5898a 0x13dc2f0896289b3 0x13146a045e19092) (w 0xbce1cc82f2898b 0x2b923e3c8950801 0xd7c35847cf98d6 0x261e6eb88f092e3)))))) (q (q (q (q (w 0x26662f98055089d 0x1e4a10cc2191e01 0x43c33749c19c96 0x2e7c07d49dd821a) (w 0x137e26f8e4881f7 0x12ba52dc0b70919 0x350c35844af896e 0x2b9657e8e2e959b)) (q (w 0x2bf64308e450ffd 0x2cfe1fd86210ed9 0x4025c0c5f50d41 0x130433741018cfa) (w 0x14325f8c34117d3 0xc6260cc3ed07d2 0xbb45114c1d8542 0xfa44e74c3193ce))) (q (q (w 0x8ac6a94c3587ea 0x31ae20f8c771a62 0x3e5a63bc2e105b1 0x11746354c9f9986) (w 0x31ae31a899d139a 0x3baa679c6170f65 0x336c4674d43861a 0x391e12489fc99b7)) (q (w 0x2582725c527101d 0x3a02723c8cf1c8e 0x23a112c2250466 0x391c45a4e638576) (w 0xa1c15a8c1c916b 0x3076327860f0c96 0x1002682c29f1a09 0x6469e4e7f923a)))) (w 0x742c3ef07da 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(19,123160269013145),(20,886463599420017561080559157320),(42,7822338328240803946633),(50,873801144329453714),(63,1085481323140030609),(65,1004403328727646255),(67,842272098311569576),(79,1425454),(86,1582191371073917348503010435743750),(96,113261375783055),(97,117659959230615),(111,71635238106271946609098888),(123,8966081492959718686858),(125,9150621010532305518689),(128,133605092925618),(130,16309346334),(138,105563586043937),(149,31074152797372546855684096487739162658),(152,8191327264457543041159),(161,7969754639999511502998),(162,118477903405421912725274630),(172,1071986468854546636),(173,98968060395688),(192,240186664156269352916145717279),(201,282277532887434866873424109578),(209,534854781217969164310497345670),(212,958573),(215,864774697848676383),(229,20106906138682654987015912187284865038),(245,85772108693537),(247,85772108308513),(250,927847082864787489),(252,83572548182049),(254,108202698242195238399959087),(268,4543804506497560867060990052827280),(269,80273610948643),(272,113643491624268673533354039),(274,5030631864864080928423537819074694),(275,873792345753075846),(276,873796743799586950),(277,124804368777350),(278,8264983604474263158880),(280,14905419600110310195234),(281,873791246241448070),(282,873793445264703622),(283,873797843311214726),(287,107214464712872),(291,130857454854339),(295,1974492),(296,69823805015486530030190735),(298,8781442908838773768327),(307,71939609680754869359984774),(308,19647258394225192691089440),(309,1035927981128999046),(310,1035927981531652230),(317,72846008424622220022054944),(327,614085967522769778845787701382),(329,1342104577746755594),(339,837765199746654346),(348,130304208887976),(354,130845172359183),(355,68611004897670781668360230),(361,8707863115721195528367),(363,55012618834602977764950150),(372,13577348635934796931113),(377,11806461178465904492561),(395,133606166577325),(399,1080969475564880016),(400,8596943934656338837640),(403,1017936125158047882),(407,11289920815357093109778),(408,5792966772361025167496),(418,837769598330101906),(419,1089971177462849682),(420,873798942822842502),(427,7626485626920758319577906935300162),(435,8965991420965426512006),(444,1035933474257379361),(447,7084207325725359611937),(449,1094477526070509718),(462,6383294111765278867592),(470,16624574905800796888285198),(476,7896048723000072126550),(478,7158178974345274146950),(483,810742502202146832),(494,106114617516192),(504,8117346603139205382289),(505,1094477526070427801),(517,1396214294466838550),(518,12027664488512367419398),(519,12027736546106405347334),(520,601708682786989298892510929030),(526,16712098023),(531,1035945575865450695),(532,963883583378350214),(533,1035941177416278150),(534,1035949974448890061),(535,315820256189040085418028718012062518943889),(538,10470252679),(539,5050857315925121707164537688539272),(545,614091709994231467421266542739),(553,2028466291749516073564784185065478),(554,6494015108604719407246),(555,1486237360156401674),(559,113263389532298),(569,8117382631936224346265),(571,16174817425),(573,12483493912),(578,8781690632659353026761),(579,113813011087502),(580,1085488470704062658),(592,16242098262),(594,15436562534),(599,19109680895795185690677187267669344262),(600,16376422571),(604,12470512453668838203410),(606,999917329071677587),(607,1035934029449674926),(609,117661972979858),(610,599232500440074650135412490374),(611,1004420926954381469),(620,4543794599349140874029354768793736),(623,105565599309857),(626,1982650),(638,8781627578416547618958),(655,7637672708777528352904),(658,71939646596776408078729384),(664,106114483200145),(672,1121520016837673154),(689,16175136973),(693,7158178974345475604614),(694,7416311777693990502540),(695,8855473044873370263623),(696,247616118703174372530829410332),(698,1013431425616593053),(710,16241942714),(711,16711876789),(724,23757471843),(726,16242229475),(727,1117024113388904602),(729,206716307021912),(734,126456924520550),(736,29319808829440772280672285),(738,83569393803297),(739,8523418192982236782734),(749,102816418201768),(750,2271889873848535090615370251567138),(751,297137347494716228791800496162),(752,846824135369716858559388114966),(754,98967926169768),(756,136904701452441),(760,9187564012985918996616),(765,74961998034765641493454996),(780,32946918275615548856664098),(800,1042470036902331519248535846944),(802,16712081601),(803,16712098024),(806,8892402629997260775591),(811,102816619577500),(816,8966189606290689999052),(825,13872496542212319518776),(826,1675403390463148084),(828,122059683897542),(829,16241590296),(832,136905372827879),(835,134156727795883),(860,14351864145614343323654),(861,8781650092014221738119),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,2312442300355490579888528234397714),(866,14942159955973048975366),(867,15089733908562725388294),(868,15089887040847405711394),(869,3449143),(870,3023169),(871,225319595993939682890541670414),(872,3547439),(873,1080966171660509242),(875,3318025),(876,1098980570169991226),(878,999917328870269063),(879,3481873),(880,100617394946216),(882,3318037),(883,9150404801458388541468),(885,3449113),(886,3514649),(887,3547417),(888,1825580289944514897476308764278790),(889,188022327369750),(890,3416349),(891,9187519004481060266153),(895,10551893412126692425745),(896,1116942189973676087),(897,123709823844567),(898,14647165183078376472610),(899,247606446115881701997610811420),(900,3187043),(901,3187015),(902,1004405532986228875),(903,102264380407942),(904,1080970024246173726),(905,3186987),(908,133603213631638),(910,3481903),(912,106114617548960),(913,3186995),(914,9150512902143969075257),(916,282270278373146871828672757766),(917,3055923),(918,6863008500583537827867),(919,9150675061425153990839),(922,3547447),(923,1089973926376145069),(924,1094492369746059417),(925,963870381855465495),(927,12953444521),(928,13087752338),(929,80273610948709),(935,3547457),(936,1597626),(937,6678442016945168629896),(938,14647165200672710262850),(939,1360184397399375886),(940,14942313105852063088706),(941,15052993570294320398402),(942,3318099),(944,80273610948638),(945,93698650647388621143105574),(947,3383631),(949,3481935),(950,1099008066551611586),(953,120958292951208),(954,1035908187906162790),(955,1080977172749623354),(956,66498483964537087903039633),(957,284755528881373903497283764246),(959,3514711),(961,16643981371),(962,7564079388915934544008),(963,1089951383434608754),(966,123155772473377),(967,3514721),(968,1080944184179867760),(970,1080962878159519856),(971,1116972981198831736),(974,3023207),(975,3449191),(976,1400676665629884454),(979,1121515618656944322),(980,9187491980682326179997),(981,102816082608270),(982,4316799350066922192914),(984,3088753),(985,299615645646426766220542205984),(986,130857722667147),(988,122406174417886809864421391),(989,222109201236019),(991,9150422813660022513722),(993,123709823844559),(994,27112915043),(995,74962293218733706215751874),(998,1035941177416278159),(999,9150675064176080535726),(1000,68010268685079400624136345),(1001,36573216146123571549315086),(1005,3579078225696647274521),(1006,11806208973589243494429),(1012,1085498366912733360),(1017,594245071879327059109264850984),(1024,684627416971264024),(1025,9187550532427432255689),(1041,1612416774937829414),(1042,589329584920792354225089265858),(1043,1121515617918664857),(1053,9003105606937009897652),(1059,8265105217604838694970),(1060,12618090910408166268950),(1070,4464634531228745654297),(1075,1121528264047108264),(1076,16376340693),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1084,1094498968627798194),(1085,1013423729169260689),(1087,927821796849270862),(1089,963869287847886934),(1091,80273610948698),(1093,1008886590141939808),(1094,1896081970556502072),(1096,86441553801710807428620317),(1098,9150670558927454314696),(1100,133605831188693),(1102,133605831123122),(1104,1089984367172657249),(1105,11437823592292419944470),(1111,9150512885652569923662),(1112,1802413),(1113,16711909557),(1114,6288141257870824840332470433357874),(1116,124259780747437),(1134,1818670),(1140,8892294519963214250070),(1162,136905372786869),(1206,871584749913088801011032358944),(1207,1080969473349263407),(1208,14765433011),(1209,1117015866715603057),(1210,11142049619144025038865),(1211,3383655),(1212,3383583),(1213,1445673074652561422),(1214,1445673074652561430),(1215,132504104575136),(1216,1364647868610920486),(1217,124259713802379),(1218,9150621011627119288416),(1219,8486466157489234174016),(1220,9150666047626010296409),(1221,783720353071489158),(1222,9150422813659485626426),(1223,1950094376537817120),(1224,2941215),(1225,1292568830941724704),(1226,1094504467058352298),(1227,3449209),(1228,4888595568657619472939853511205009),(1229,36574286156377732283760672),(1230,1071975473000079495),(1231,8264979067335235330075),(1232,133606233923782),(1233,977399330331181209),(1234,3383599),(1235,8781668109163658019010),(1236,1697874653785276430),(1237,864757655955890240),(1238,5030592235062102064729209459638304),(1239,13872496542763753201752),(1240,1094492369276207272),(1241,601710798517813549942376390790),(1242,3088695),(1243,1071978770998050831),(1244,1896081971361808440),(1245,1013423728632537241),(1246,36573843430029008950460454),(1247,36574286196931022469922886),(1248,1589867979603378208),(1249,102266662387880),(1250,465523393786755840861655188370248951742470),(1251,3481959),(1252,15973843139),(1253,1071978770998050887),(1254,127008023109834),(1255,74962256325246109491986630),(1256,14508844018487257410519054),(1257,1071978770997665931),(1258,122059683897486),(1259,3547423),(1260,1071974922706886791),(1261,11142297321521979711530),(1262,133605830647955),(1263,12549709851),(1264,100617059246215),(1265,131947905630225),(1266,34156139369243293977493518),(1267,11806425149669892284448),(1268,10551749296938616537105),(1269,2482463),(1270,1071978770997559367),(1271,96719821358681035907727392),(1272,128105185681579),(1273,8191322754810400415879),(1274,86441406047601588206510097),(1275,134702725243055),(1276,8965991420966902775942),(1277,932354531118497878),(1278,11437526296992653131814),(1279,6862891410292029530143),(1280,10551803340134145040398),(1281,10551974489564368805902),(1282,1974504),(1283,132507124711594),(1284,247617025176151133020431597584),(1285,136904768675993),(1286,136905506832562),(1287,132507124908234),(1288,19647258394216945615552526),(1289,1013431975439237273),(1290,963850593868234838),(1291,86446091957475162175307802),(1292,3514703),(1293,707150362641645626),(1294,1013423728632266905),(1295,123709890822338),(1296,1013397887356977230),(1297,1445681871819423758),(1298,3383607),(1299,36574286156372784414244886),(1300,36574286084320138514137113),(1301,1071983720075239593),(1302,19647073926779507122053142),(1303,1544765462205054998),(1304,1292563883072208918),(1305,3449175),(1306,2810143),(1307,26599578080260235488083990),(1308,3383639),(1309,15503966415),(1310,10588822942266880737311),(1311,1292563332980850710),(1312,129757540114602),(1313,1891538234929102862),(1314,9150548936445525671993),(1315,9150593984536427307062),(1316,3514655),(1317,136905573982361),(1318,9150593972441799458873),(1319,2089306092920087586909012038434833),(1320,14315123807345938333762),(1321,16712098008),(1322,15973753047),(1323,12550815883),(1324,29319845722916825407553568),(1325,8781650092015765282961),(1326,122060220686486),(1327,129755929600175),(1328,14899863727),(1329,16174817455),(1330,9187573047673702678696),(1331,133606502359210),(1332,19647258394225192422604814),(1333,15101190319),(1334,8781650096414415986830),(1335,136905507012824),(1336,1085494517078286505),(1337,2941271),(1338,15101075609),(1339,71939277553793149130899590),(1340,69521204585161304847884436),(1341,26599578080260235488075790),(1342,1089973926376145066),(1343,1040432130981970062),(1344,8929061886975671803965),(1345,130857387450534),(1346,13208413754460270542886),(1347,19647110820264355939139598),(1348,783706608773414958),(1349,121508115734677),(1350,116560246309013),(1351,1008892084880662555),(1352,14508844000472858901004302),(1353,1085498363892539559),(1354,102816619602090),(1355,102816619372691),(1356,1085498366644265136),(1357,3481969),(1358,98967590600794),(1359,8966090515553747280019),(1360,1040453573605990535),(1361,11806208971939372072977),(1362,6494024117452704669832),(1363,1071974922706862215),(1364,79172421296218),(1365,871584748658467005220858331168),(1366,130856783569091),(1367,1035927975893524519),(1368,12550750259),(1369,12549775403),(1370,1080981564823355409),(1371,8781650092012610896007),(1372,86441553765677612363145245),(1373,2028448957264014187361744988487686),(1374,16616688737389691836617105506075492358),(1375,1693488165703065656),(1376,13872496542762679066649),(1377,19647258394225192691040270),(1378,36573843362457421347078166),(1379,1116998270905163831),(1380,16174817449),(1381,1013431976714576029),(1382,8117112390116434444336),(1383,13872496542762075086873),(1384,13208332681418425950255),(1385,1933429),(1386,130857051578507),(1387,130857051480203),(1388,1080987069696835662),(1389,299601136617913825975664427040),(1390,15033909344),(1391,131955220938849),(1392,13872496541113814548536),(1393,1080963428250927248),(1394,13577794496696289124400),(1395,1802357),(1396,133056746307754),(1397,927843781712404495),(1398,864757652734271518),(1399,8965959893569615552647),(1400,1116999922856960055),(1401,1117027414004408500),(1402,279794095952431733781381193750),(1403,19647258430258388293386262),(1404,8855274904080005603375),(1405,932341341543014542),(1406,4868154675222150126325130835787806),(1407,132506990731465),(1408,132507124957233),(1409,8855364976073895190575),(1410,8228175697365288943754),(1411,1612416766616289350),(1412,133605830877365),(1413,1080959577744744497),(1414,8302030247994227081244),(1415,3023191),(1416,1071984270165729319),(1417,8191327264457946112150),(1418,1013428127551529110),(1419,999917328870465671),(1420,995414828352340162),(1421,1080969473349509184),(1422,9150670558927857172680),(1423,1013429227600052418),(1424,134702725243050),(1425,67103537422388229521866887),(1426,13872496542762007986201),(1427,299615645646426766220475121711),(1428,31435871654542306642878486),(1429,96218408665227),(1430,12886425664),(1431,151046518514938761147261861910),(1432,8539496118570289373311757392994342),(1433,1094477526070542490),(1434,15839469781),(1435,1049462423135264928),(1436,1818831),(1437,1612416766616059942),(1438,873798944970449034),(1439,134155519762626),(1440,12986944727638752886809),(1441,1121530462063894697),(1442,999917328870744214),(1443,6715263390866586460175),(1444,6715398548333900587023),(1445,255042247670909137507758366745),(1446,16107044923),(1447,8154384215269987958920),(1448,26599578134303431016529942),(1449,136354341593271),(1450,29319845722898681519357974),(1451,10551929440923711389721),(1452,1094498968359362743),(1453,100617461899411),(1454,13825949774),(1455,134156727935186),(1456,16926990841650492131688462),(1457,1099011914909532372),(1458,1693488165703065688),(1459,136905372663977),(1460,9150404799260976144438),(1461,1121528814340202672),(1462,8781650092015765037195),(1463,10551947470165694996502),(1464,12953297049),(1465,1022435325195247754),(1466,1013429226861772953),(1467,10552240204141474078742),(1468,128108608602279),(1469,9150666047630171045977),(1470,1040449725517127830),(1471,130857052004557),(1472,136903694819497),(1473,26296202859679909463449626),(1474,16926990841650492131721238),(1475,1121529913986039985),(1476,1085494518957400233),(1477,12618036865563303231567),(1478,1040450275608510671),(1479,12618036865563303206934),(1480,12550774938),(1481,1013431976445812881),(1482,26599578080272879938953242),(1483,106115153797167),(1484,12987052816778924392473),(1485,106114214731921),(1486,1035925232752582790),(1487,1974494),(1488,1008923974476701785),(1489,133603213631658),(1490,1089998115900416169),(1491,130307363135666),(1492,1094505015673315511),(1493,100616656568455),(1494,1085498367919341741),(1495,8965991420966903046278),(1496,8781695141206782566535),(1497,5903647236803349586055),(1498,963853886832238615),(1499,1585386372356341792),(1500,8855504605810728960144),(1501,123709958094881),(1502,1950088878576943126),(1503,569519521424225367597751271618),(1504,130306356609218),(1505,1035928531555958952),(1506,10551929453568162258970),(1507,7969754636150751019153),(1508,7084346957107501006992),(1509,289712427268365160154757873716),(1510,13208413754460270772294),(1511,842269348726972551),(1512,133605562474679),(1513,1892574),(1514,136904701575337),(1515,1117015867252736089),(1516,8523395679932774998166),(1517,136905507045596),(1518,1071986468586119307),(1519,1121530463741853863),(1520,134156727574675),(1521,1085491220154228896),(1522,16712098028),(1523,1071980969685639307),(1524,1094498968694833299),(1525,11437373169657520209951),(1526,1117025214578606280),(1527,98967590600871),(1528,1094498968694874259),(1529,136905506881717),(1530,133606502310101),(1531,96718234826095207838384153),(1532,12282380423),(1533,999912930488475793),(1534,131955221282913),(1535,123709555335328),(1536,1013431975707648145),(1537,1445722007819452472),(1538,299615645461891771489036132384),(1539,596759038729228549665967243296),(1540,16175128798),(1541,1090003616613032137),(1542,16107651184),(1543,1008912431886819375),(1544,10551947485558790660121),(1545,837701418608730139),(1546,133603213631642),(1547,26599578134303431016529945),(1548,122060287959235),(1549,1121529913986039975),(1550,72846562344934263282426000),(1551,12618009843415447429145),(1552,71938244396500788295458962),(1553,1693474414291255352),(1554,1544855626588028984),(1555,10551929440373620023313),(1556,1843407),(1557,1085498367650685073),(1558,1071986468854669517),(1559,133057081884873),(1560,34154552733070276633559054),(1561,1998957),(1562,9150666055327894225091),(1563,121509458231453),(1564,837755296490446875),(1565,8966180596343327277250),(1566,1085494518957662409),(1567,134702725243034),(1568,132504104468625),(1569,10551785325185745502233),(1570,1094507216106086601),(1571,1085498367919333575),(1572,133602945179798),(1573,869297544702034070),(1574,133606502359242),(1575,133605831139541),(1576,12953264273),(1577,133605830860978),(1578,106114684526737),(1579,73148498426729119549341864),(1580,16241868830),(1581,1121529911972421813),(1582,1071983720075436198),(1583,7933054826979652026503),(1584,1085489570417098953),(1585,16175014089),(1586,65289816489413132611166344),(1587,133605830910133),(1588,16712098018),(1589,8523395679932774998210),(1590,102815948316811),(1591,12550643851),(1592,133603213631654),(1593,1999089),(1594,13097638680886774136866),(1595,1071952929991475249),(1596,8781690634856362746022),(1597,8781668103664690380938),(1598,16711876821),(1599,932325396946477102),(1600,8781690634856765464745),(1601,1999021),(1602,132506117841041),(1603,1802445),(1604,120960507773122),(1605,255042247670909141905804877850),(1606,1008927826257715356),(1607,112736502093620529255030818),(1608,1288114707726852110),(1609,10551929453568162258958),(1610,13577925168710816768108),(1611,12953297041),(1612,121510599155912),(1613,1090000864746487964),(1614,122059683381387),(1615,963870386016411671),(1616,132505715441858),(1617,1117015867454570701),(1618,86441553801713007995387935),(1619,16175186096),(1620,1071980968678867100),(1621,8781650092015966339207),(1622,1581089),(1623,8855450578559394332833),(1624,8965991420965225054342),(1625,74962256325246109492125894),(1626,134700644655253),(1627,100067437764751),(1628,123709286842562),(1629,16376365261),(1630,16926990841650492131713038),(1631,16309256373),(1632,16309387445),(1633,83568722632727),(1634,132505044361386),(1635,1117024664621359281),(1636,9039999100583060857002),(1637,9150679567226287751366),(1638,7626800096939443895885715120914528),(1639,968387732895309959),(1640,247605539200120032794440384522),(1641,1071986467243679883),(1642,1080977172481187894),(1643,1013428126947156118),(1644,1080963975791370294),(1645,1080977172481572918),(1646,1080987068085690422),(1647,932341341542989959),(1648,1116992773347090489),(1649,927841586380193809),(1650,102816284008602),(1651,873792346357121158),(1652,12550594707),(1653,1445681871819456526),(1654,127005875372207),(1655,123615100291544634567647238),(1656,8228121655819296432294),(1657,586820152796741659992583954464),(1658,8302034751047253639325),(1659,122105197422654854925770786),(1660,819754099772031030),(1661,8302034738949739716753),(1662,130857051988138),(1663,12550791322),(1664,133606166700245),(1665,119311374639250),(1666,569514986882342018429739950214),(1667,15973671119),(1668,8781695141208057569449),(1669,14564352151),(1670,133603213615274),(1671,27202970889757340920266758),(1672,2398328957001978265617),(1673,8117409653533988520083),(1674,132506990534832),(1675,14765400237),(1676,1049465169229701263),(1677,3579078226246335963158),(1678,73450766914749556885913794),(1679,1040428282691272873),(1680,12550750355),(1681,10551947455322220896270),(1682,111230326070596805665177648),(1683,16175136944),(1684,1080970025589129360),(1685,131956428898334),(1686,1103514961828012178),(1687,1661885444017373222),(1688,67103352950434546278785162),(1689,4827785482278861670450123736801302),(1690,1400676115538296870),(1691,16174669997),(1692,1035941169831927838),(1693,873796744135131270),(1694,8966135548799832473746),(1695,69521425950599287017750671),(1696,69521425950599287017750662),(1697,8892199937224012554408),(1698,12483428368),(1699,4827693860812459306241722286162054),(1700,122059683487883),(1701,11806208973588706598929),(1702,9150666050929376960608),(1703,589329282504820461436558229638),(1704,134156727894211),(1705,1040455773166624934),(1706,8523364152535621886146),(1707,8929287105445987958922),(1708,134155452711068),(1709,83572548124705),(1710,9150593984536695742522),(1711,11031603344631304355874),(1712,279794095952418218034696757270),(1713,123152886349841),(1714,16174817453),(1715,1049460773398061206),(1716,10551947454772330766350),(1717,91277699765998297211592721),(1718,71939609680763667063554191),(1719,1657452763561164848),(1720,8523395679932774949014),(1721,8781690634855624401031),(1722,133052987965608),(1723,8892330556458223648903),(1724,122059683840142),(1725,14765629613),(1726,1121528814205788361),(1727,927843787484307514),(1728,927847083938684992),(1729,1080987069697228864),(1730,113259361722383),(1731,1008919575893254240),(1732,1080969470195392576),(1733,8486511180284925698087),(1734,255042247670909129261354000398),(1735,12617969311018801094687),(1736,7563957791726800871560),(1737,123158188392481),(1738,131956429406238),(1739,1080987069697146934),(1740,160949132097932079029763121166),(1741,67706930240854047609593887),(1742,26296202859679909463449614),(1743,131955220553758),(1744,911186135677808726171221499951),(1745,927847080649941007),(1746,8929021365024385925136),(1747,1089970077414260850),(1748,73147133340642768407642226),(1749,58640023505268317957251218),(1750,837768498281513018),(1751,1080966170452377617),(1752,8781460923787441963176),(1753,8855094756801476567119),(1754,8855364977177434046561),(1755,1094498966211584147),(1756,927843785403801658),(1757,8781523980229606236330),(1758,8781523980229606236333),(1759,71937986160098704962682910),(1760,131955220938782),(1761,98967590600734),(1762,16644980909),(1763,188030850195478),(1764,864790096045736000),(1765,1085464278964977830),(1766,1085498363892572331),(1767,36574286124867380446691360),(1768,36574286196933771584536624),(1769,73451025232216983602512006),(1770,1094505566838505638),(1771,8486466149785069477952),(1772,1094505566905884838),(1773,1080969473349656640),(1774,1860043827621675046),(1775,599229476834104884326806274201),(1776,121510397894802),(1777,9003105604190109843602),(1778,65289410570967669760229511),(1779,130857051840685),(1780,130857051742381),(1781,15168037037),(1782,85765866643483),(1783,16644522104),(1784,131947905630287),(1785,131955220553818),(1786,1116976276981891161),(1787,927843785403482129),(1788,1080977172750008378),(1789,132506722099376),(1790,8264843959342521901081),(1791,16175055023),(1792,8302034750497766260896),(1793,1080977173152276544),(1794,131956429406352),(1795,1017926778034184330),(1796,1089950282312196193),(1797,1090003060883603553),(1798,102814673133707),(1799,7600878270131204579382),(1800,1071980969685639343),(1801,963883579619418198),(1802,1035907086716551247),(1803,6494015114102747308174),(1804,16174678189),(1805,1013432525933666450),(1806,67103352950441142543122578),(1807,8781690624410935222407),(1808,788210208870621214),(1809,337600155806741837421720887645652851818528),(1810,8928926776787827171359),(1811,123709958062113),(1812,13208765039629923311714),(1813,932325396946477086),(1814,123709890822174),(1815,13577348635934797389872),(1816,111225640025577860217970735),(1817,1085466478122246174),(1818,134705611301043),(1819,1013431976446140561),(1820,1982494),(1821,9150670557825929183400),(1822,16712040629),(1823,136905372303390),(1824,6899906539617705623720),(1825,6494033124652764766344),(1826,299615645461891771488432029721),(1827,6288141257870824601636739226157103),(1828,1523742),(1829,7600743172038122463310),(1830,133606166700233),(1831,1914087023150120998),(1832,71939609680742224103784590),(1833,8929233021562488823895),(1834,12953444525),(1835,1071953480082833547),(1836,1089973376687440038),(1837,1818799),(1838,586850075887736166076705276042),(1839,8117342099539577962640),(1840,105563317608481),(1841,918831641232777354),(1842,15503081502),(1843,1071984816164249742),(1844,102816485163155),(1845,7158178969947227742342),(1846,15503966383),(1847,68010268703093799133618329),(1848,7969808679346547925128),(1849,927841582420713487),(1850,7084387477404552478753),(1851,616555801939071663091001532552),(1852,118210050842771),(1853,133603213631627),(1854,122059683405963),(1855,1080980472493310064),(1856,74962256325246109491724454),(1857,1099011914909589718),(1858,133603750527158),(1859,8781713152855103619244),(1861,9150675058121249792105),(1862,1116991675178483832),(1864,85772310077578),(1865,819740354534367366),(1866,1062972119686938792),(1869,118209782366361),(1870,1974448),(1871,16175038637),(1872,72846562236835777731756201),(1873,130304678707373),(1874,1089984369185931377),(1876,124806650757288),(1877,12550815787),(1878,842273747646120104),(1880,111612980969628),(1881,13872496542763753201720),(1882,123615100178952994481725446),(1883,8929246549407895470222),(1885,56524034381556543437242513),(1886,7121285486199533084817),(1887,133603213631623),(1888,842273747176325270),(1890,136355684122804),(1891,12987516684791496048670),(1892,8191349782456284315798),(1894,136905574031573),(1895,12282093703),(1896,932356187030143111),(1897,8781474434036232470663),(1898,100617260589203),(1899,102816619511955),(1900,124258371362986),(1901,127005875388591),(1902,1040434330542112918),(1907,4464580488031405129753),(1908,102816082665619),(1909,98967590625448),(1910,122609975640142),(1911,927840490828922958),(1912,8486430115490425069607),(1913,1616818657659502606),(1914,16175087786),(1915,100617462005907),(1916,102816283852946),(1919,1008905284121591904),(1921,6862891406993494630427),(1922,963872585039691799),(1923,963870386016215063),(1924,1008885483583037465),(1926,255032272593907155633241767950),(1927,9150620988537844391975),(1929,12322780866295170981919),(1930,100949106358957323512569887),(1931,11437373169657520111647),(1933,133603213631661),(1934,11806425149670160719904),(1935,11806208974138932191257),(1937,7932973744041330139274),(1939,1062956177238188213),(1940,23878056036510077672480790),(1941,15033172027),(1944,106114617442449),(1945,1099011913835569335),(1946,8191327264458147258515),(1947,2351385),(1948,14362820694),(1949,1860004240370647062),(1951,10551749296938616569873),(1952,4316911943906366947368),(1953,963817602411536399),(1954,15975425339125202829350),(1955,1071963376492871855),(1956,14362239062),(1957,2373324208112046637570627813646370),(1958,91284893901607603404111910),(1959,117661972979895),(1960,7896017208799139078230),(1961,127005875183751),(1962,123617129618052973334986786),(1964,9039999101134762950822),(1965,11812077658),(1967,6490985156112635803088851235635232),(1968,8781582524825738797191),(1970,136905574064281),(1971,130855776919722),(1973,1121520017038639257),(1974,72846562317888475188551850),(1975,8191318186330660544543),(1976,1094498968627724434),(1978,1071953480082833423),(1979,117570471175457090184601610),(1980,106114617417873),(1981,589329282504856493531709431974),(1982,8302025737250526199961),(1985,15237276345301798739990),(1988,16712098012),(1989,16712097965),(1990,8892402621749917139120),(1992,1085495067438227601),(1997,1292559484488859662),(1998,1085498367919120529),(1999,130855441146029),(2001,8892294512816187121750),(2004,136905506701469),(2005,16174686377),(2006,133606166421685),(2007,113652751966364216383176756),(2008,1974321),(2011,86441553765684210439553055),(2012,8892380098803105546409),(2013,8929309622895510143170),(2015,1013431976714248337),(2017,11142189240628413808657),(2018,11806461178467179749408),(2021,102816082534539),(2022,102816216883354),(2025,8117409660680814100507),(2027,8265145765398272155791),(2029,842273747176341672),(2030,1292558934397468686),(2031,14206428078128464511811598),(2033,14508844000472858901004305),(2034,648567827518971919),(2037,16241918016),(2038,12483739702),(2040,11806208971389213605905),(2042,932341341543014539),(2044,1090003058870198351),(2045,108202661326189092844003375),(2056,12987052816778924843040),(2057,9187527987483609186358),(2058,12550815919),(2059,1089984369185931361),(2061,1002758937318736161087940681743),(2064,1116946039942357079),(2066,995398333932773533),(2068,75264192569184845861290136),(2070,8781492448434943303822),(2071,7822320313841489158285),(2073,10551893420373096783894),(2074,86441406191725022686732313),(2075,8781474434036165386382),(2076,100617059377302),(2079,122608097271964),(2081,130855642677418),(2083,1121529912912150684),(2089,1089951383434608731),(2090,16617053857906804222961999335368351754),(2091,136126905203972540194504757103782497804303),(2097,72846561826944431308603424),(2102,67132504405819074936500290808904417309),(2108,136355347628144),(2118,74054860457265503704383520),(2122,9150404794861318774800),(2123,792356585258722879859044245536),(2124,1117024657037074511),(2128,16242032718),(2129,1067458671313281088),(2132,134702188167317),(2134,85772310036623),(2135,1080949679992332315),(2136,569517707998579937309006938246),(2137,842272097908883612),(2138,123314123386407213708361757),(2141,247606446115904219445924741148),(2144,11806208971939774726173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576210 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20aa744c61b02b1 0x22f2747c80703da 0xcc2894e97958e 0x76c3eb4e99806e) (w 0x3c2442d4ea783ca 0x24aa0fcc1f9102a 0x7a447a41f583ea 0x3ae60f088149d5f)) (q (w 0x20da757ceaf10b1 0x213a761c85903b6 0x3b2e416880903ae 0x238276fc1e10ff9) (w 0xe446994ee18932 0x3b960f088ee9dc7 0x25f277dc21107b5 0x1ada77ecf1f025a))) (q (q (w 0x3abc4a24f01804e 0xc541878a9c9e13 0x3c462368bec9e17 0x1fa62338f9f0fd1) (w 0x256278ccdf31289 0x76c76f4f1fa132 0x3c8615386109dbf 0x216a792c49912b1)) (q (w 0x27ca796c9451f6e 0x76c42d4f2f8836 0x45608a88f71072 0x3e7279eca310399) (w 0x5240ba4f578d6a 0x1ef47d74f5d8232 0x11b462785808f7b 0x28427b1cc3b0b56)))) (q (q (q (w 0x27c17081270152 0x28146ff8e9d1ace 0x2e4c23d4d678b06 0x6ac34b8d4502c2) (w 0x1bd44cb86ff16ee 0x1d143a3874912f2 0x37b41df839f07a2 0x6ae24e8d4482c3)) (q (w 0x5841cd847b1726 0x25246b3894b0ba6 0x20dc1df885917a6 0x251450f85830af6) (w 0x1aa4494894f11ea 0x1f1a0b0c39f0aca 0xfec64647478c56 0x24a43a38df0991b))) (q (q (w 0x32345df84db0d52 0x359e0b0858b1ec6 0x18ac630c66118c1 0x1aa44948df10c36) (w 0x5846b3857f186e 0x4c60a981309acf 0x32347b4c61b17d9 0x24a47b48df09ee7)) (q (w 0x162c6468f630d52 0x3e063548df29eff 0x3a727c2c67f1d51 0x37d42c94f878612) (w 0x25e41848789004e 0xe7c24d81cd1a8a 0x3d5c6a24f8f8b16 0x28446fa8099004e))))) (q (q (q (q (w 0xe7c7c783a514b2 0x14427c7c2e10b16 0x311c7c781270cc2 0x24a435a861b1d3a) (w 0x24a447a8df110b2 0x15fc2be84010d52 0x15940b08d671efe 0x1aa42d1894482c3)) (q (w 0x1002330c16103aa 0x318630d862b18c2 0x36246b3c1e91b3d 0x19843548eae9b3f) (w 0x186c7ab466182c2 0x19842c18f2a9eaf 0x9c7ab8d9e9eff 0x7d46c98f7f1cc2))) (q (q (w 0x5860b086610b06 0x582330cf811e55 0x1b346d0416194a6 0x32bc2d146cd93ce) (w 0xe41334caf873e 0x16ac20c8c5d0a26 0x2e7c6574d9f8c66 0x32be5cf866102c2)) (q (w 0x160c6468f631ed1 0x32bc2c18661195e 0x3dfe0968f3c9b43 0x1abc189830d1f09) (w 0x3e1630d8e9d02b2 0x5846d0857f0cc2 0x58665785830d6a 0x582330c57f1f09)))) (q (q (q (w 0x14d450f416194a6 0x32347b18f10995f 0x3c4667083d49b43 0x3e16650857f1b41) (w 0x37c27c7cc4103f1 0x24a465789451f0a 0x35626f8c1610d52 0x14dc33b8f9389c2)) (q (w 0x14ec61b81611be2 0x1d020b0c1611be2 0x183229dc019073e 0x14ec0b047418d6a) (w 0x1ffc0f6882082c3 0x168a0f6cecb1dbe 0x61c6214df18a72 0x3b7e1c88f7e9d97))) (q (q (w 0x3dfe4198d2310a9 0x2e7a7cac24914d1 0x9243f04f978b06 0xa540ad4f998fea) (w 0x3cd470e4f9d8672 0x3cd67e58cb09c3b 0x3e761da8f9d0765 0x305403b8195044d)) (q (w 0x65411540779746 0x236c77088e69f43 0x109413185ce9f4b 0x89c1d84fa78c76) (w 0x3cd47d9c9f9032a 0x65c7d04f359f96 0x3ece0cb8fb29f43 0x40ca7dacc6d0025)))))) (q (q (q (q (q (w 0x218440d8fb7825a 0x8147024fbd919e 0x3f1e10187a89f83 0x29527e4c2e11b75) (w 0x119c52f4fcf8c6e 0xe345984fd188da 0x136c2708bbe9663 0x3f660548cbc9fab)) (q (w 0x2e8a7f0cd850595 0x139c7994fe78c12 0x9244674fe989b6 0x3fce1768fef92c2) (w 0x1ef23f4c62b0fd1 0xf044cb82450d92 0x91637d8f3d0786 0xf546fc8b931d1d))) (q (q (w 0x174c1768b310e92 0x23941248f9711ce 0xe347e7809f1b3e 0x23542c188bb11d6) (w 0x15ec6578a1f14a6 0x2e7c6d746c982c2 0x38dc0b088db0fc6 0x1b262c18caf0d92)) (q (w 0x236c3decda10da5 0x1b626d7c16111c2 0x236c6d7858109ce 0x58436486d991c2) (w 0x236c62286d29b5f 0x1b4a622c161186e 0x1b2447088db173e 0x3d5c0134e8f82c2)))) (q (q (q (w 0x164c24d87bf0fc6 0xb841ea874d0f1e 0x1b4c7abc8e11d3a 0xe34747884d03d2) (w 0x22ec46d856511aa 0x58436488e111d6 0x3f543de85809d1f 0x367e7268d9e8f7b)) (q (w 0x238446d8c610da5 0x5842be857f0d92 0x19843694f979b5e 0x3a3c6d78f970d6a) (w 0x58436488e111b6 0x36be7c9869e8cc3 0x17bc3694e8f8cee 0x15fc61b87a70d36))) (q (q (w 0x198433b88e11d1e 0x19860b088db0d92 0x19ba364ca312065 0x1bac3a44a319c3a) (w 0x3e5e0968d1a9d1f 0x27e27fbc80f115e 0x14a455d4e579cae 0x164c05380a101ea)) (q (w 0xb344fe83730bae 0x26945128b310f1e 0xf543a287490e9a 0x10027fec38d0492) (w 0x160c2bb8e6d1b3e 0x3ffe2d58f63189e 0x15cc2bb858318c1 0x279c5988748a003))))) (q (q (q (q (w 0x24bc2e988c31de2 0x24c46578e272007 0x160c47889350e4a 0x25846b587f6a00b) (w 0x401e2e98b309ad7 0x1c745c98b0b1ad5 0x348c09686fd1036 0xe3412480a90d92)) (q (w 0x25a441f896110c2 0x2ae442f4b0b813e 0x924803483d907a 0x1d143a48979107a) (w 0x1b3a41ec38d13ce 0x210c4328f0f0152 0x160c58582ed107a 0x1d22367c535013e))) (q (q (w 0x9244f3883da00e 0x253c4a4894b071a 0x27c8028a1f0d9e 0x3ffc80085831cb6) (w 0x2ae609686c88d9f 0x2e4c5638809109e 0x23ec65782491636 0x396c04f90050d9e)) (q (w 0x1b3e7ff90010b06 0x1d1466d8b931e21 0x212c0548d2312f2 0x22f44678caf05da) (w 0x401436788c71052 0x40042c18e5b013e 0x7c43ec46cf9ffe 0x32bc2d14b0b9042)))) (q (q (q (w 0x1b3e36781d50b06 0x24d439290031261 0xf0429487f29637 0x1e2c1e88593092a) (w 0x3a645a747f38e92 0xc6289842b0062 0xc428b87ad0d29 0x391c1b9812701ea)) (q (w 0xb8c3f989970d96 0x3ff4170896f05ce 0x25844aa838d0492 0x256c449891b107e) (w 0x2c6c230856512d2 0x1d241248b308063 0x12644f38953130a 0x1eb679282e7871a))) (q (q (w 0x2c6c64681610062 0x27c6d08b1b19ba 0x3ffc7ea8e5b0b02 0x3dfa018c6cf191a) (w 0xb6404882e11326 0x27f23f9c2a10f56 0x174c3f982410f42 0x169c1928f691262)) (q (w 0x3f442c088990202 0x24bc42a8ff7004e 0x24d441987251186 0x1ad4646892b1252) (w 0x1fce7e483d48f43 0x49c3d587cd0a21 0x28944fe83710482 0xa841c687f30e8a))))))) (q (q (q (q (q (q (w 0x40427083251e3e 0x32347e8858109b6 0x3e5c40d47cd8d6a 0x20fc4aa88611312) (w 0x27c01387ad1296 0x1e847b98cdd0f9a 0x1b3c7ff86610062 0x3622018c6cf022a)) (q (w 0xc447b88f11ee6 0x391a018c6cf1ffe 0x1e6419285a91a6a 0xa940cb86c5076e) (w 0x144c3c8840300b6 0x206c260853d1e5e 0x4b409d81351d92 0x218412486c9024e))) (q (q (w 0xb9c449891b12c2 0x3c7c66e8655071a 0x396c04f8d9f1636 0x15ec2be857f18c2) (w 0xede0188661186e 0x1b3e4ac81e910c9 0x1e8646481e91095 0xbb405490071485)) (q (w 0x254c4aa885b0492 0x27c6cf8d670f5b 0x1b3c3d08c611cb6 0x15fc61b83b703ea) (w 0x7d6018857b0afa 0x15f42bf8c611b11 0x7d42bd88f711e2 0x275c7de41f58062)))) (q (q (q (w 0x92455c43b78f26 0x171475c885a8f9b 0x1e3c0e78ec69133 0x3c443a2874d12f2) (w 0x113c04885170a7a 0xa1c1428d9305be 0xce40ad830104fe 0xec420d82e102fe)) (q (w 0xa8479a8dbb076a 0x319c2f68b049487 0x2d3e20c85ab1342 0x3a7409682e11459) (w 0x2c6c7788855101e 0x26947f04b1b9186 0x3c445828745062a 0x1844170867f051a))) (q (q (w 0x1ad430d8e9d0d5e 0xb9c1db896c98c3 0x318466e8f1f0f5a 0x9c5a788991636) (w 0x131c22f8a43013e 0x15ec2bf856518de 0x19840fa8c370d6a 0x428c52f42e78062)) (q (w 0x20247308ab8876f 0x27c01382491d2e 0x117c5a788fb076e 0x23dc4278c6f098e) (w 0x30dc17388f1117a 0xc42bd857f03ea 0x61c76f40318cc2 0x230c7788855101e))))) (q (q (q (q (w 0x7d649489351066 0xb9e09683910d91 0xede30485ff1329 0xb346b582491c29) (w 0x1bf438e83d705c2 0x5fc66c8711039e 0x7d451883d90b5e 0x1adc1db8b9f03d6)) (q (w 0x29d472d809f1b0a 0xc47ff8caf1c6e 0x199477c41f58cc2 0x348c42d45ff8982) (w 0x1e3c2c989451072 0x3614165871f1492 0xf64170831103aa 0x17fc5df851707ae))) (q (q (w 0x184c146829b1dd6 0x16046ac846d08ce 0x319c0fa8c4f191a 0x3ffc72d809f076e) (w 0xc433086b70aca 0x1a445558d4c83eb 0x1bec4bc89970f12 0x37047ef90331e1e)) (q (w 0x3b2428b8671024e 0x36141468e1d0cd2 0xed41d985af15b2 0xf640ea81b1040a) (w 0x396c5cf83b7013e 0x15fc2bd8b710c66 0xc42b286b703ea 0xbfc85941f58cc2)))) (q (q (q (w 0xc4c6a143b785f2 0x36ec19c83b68b5f 0xede35a82a10762 0x10d42608ce92161) (w 0x4041d98ef90aaa 0xc4418590b28bff 0x12c633184b08f5b 0x1604233846d0c19)) (q (w 0x1eb41eb4899989e 0x17fc19c83d9042a 0xedc0138583191a 0x160c33080311ffe) (w 0xbfc0ad43b783ea 0xa841d88dbb0672 0x1eb681283d88bff 0x141c2278283007d))) (q (q (w 0x564355866909f6 0x8141da80c10962 0xf6420d804f0362 0x1eb419c89f902b6) (w 0x17fc6378c370afe 0x7d435a83b7098e 0x3562018c6610062 0x3aa4532404f9faa)) (q (w 0xc429b8a5283eb 0xedc646804e876f 0xede0188fff0cee 0xedc7668583208d) (w 0xc47d480310cee 0x2e8c0988ce68063 0x2fc450f8caf182a 0x2e4c1cd8806876f)))))) (q (q (q (q (q (w 0x25e43a28df907aa 0x2bac0ed8187039e 0x2e7c47382ed109a 0x23ac46a88df195e) (w 0x58472d809f1056 0x32347b187bc8963 0x58446d84b111c2 0xe6c2e989ac8963)) (q (w 0x3e144038e7511ce 0x23940988f2f0a2e 0x30dc4708c4501f6 0x1594258857f0af6) (w 0x58447588d50062 0x4c42c186d88263 0x199c28844b182c2 0xe6c403814f1d36))) (q (q (w 0x3d5c7c28c4702b2 0x236c01885650c36 0x21340f486b511d6 0x1b4c0b0858311c2) (w 0x2384258857f186e 0x236c46a81310b06 0x3f9c52a413182c2 0x53e0188131076e)) (q (w 0x1c640a98e7b051d 0xcfc0a78e9b0886 0x1da0a7c0310262 0x2dcc38c428f9d7e) (w 0x11b42338611054a 0xc47f488990b02 0xa3c1dbc5830d6a 0x4c60188131029e)))) (q (q (q (w 0x27c46d8a630da5 0x160c47083c90106 0x584018813116a6 0xa3e2aa8510829f) (w 0xedc03b81531895 0x4c40a78f1b17a2 0x32bc52941318062 0x32347b1804e829f)) (q (w 0x13e0988677029e 0x1e9c5a18bf31b59 0x19dc2bf8f8b186e 0x13c2c18dae829f) (w 0x4c433b8161029e 0x294c685837c809f 0x13c33b833f1e66 0x26ba018c0310262))) (q (q (w 0x24744fe8517136a 0x1ad431582491832 0x297c30685bd114e 0x21b41f588ef189a) (w 0x3c00a801916b2 0x19a4338866f064a 0x13e49283ef07da 0x1552098c59b07b1)) (q (w 0x3064098858116e2 0x1d041fb83f907ea 0x19a43558677009e 0xfbc1f683eb11b2) (w 0x2c2a018c1610062 0xcc16f404f9d4e 0x4c619e83770452 0x27a0a7c0331da5))))) (q (q (q (q (w 0xfbc6a8416185b6 0xfe65de87a4876f 0x110e7838c9f1095 0x29ea1d6c2490759) (w 0x17bc35044b18152 0x16f630f8bac898f 0x131a30fca3509f1 0xedc2bb8a1f0a82)) (q (w 0xd413546618cee 0x16662cc869e84d7 0x1b4e6e58d1905b5 0x1b660e68b6f1e05) (w 0x215c4628f0d1279 0x1eb67a187ec8e83 0x3b623dec09903a1 0x6fa44cc2a11d62))) (q (q (w 0x84475248a7810a 0x6144bd8d4a92db 0x26562c18df0830b 0x7424d6ce9b0429) (w 0x28d604b8a319f36 0x55e004801102ad 0x5b4238846d038d 0x2aea0b6c5510802)) (q (w 0x592236c4d501da 0x28c226ac9e71d1e 0x33dc1188a11055a 0x2af2521c393072e) (w 0x3cc031802504e6 0x7440e782cd0596 0x29961aa89d70da2 0x1b1a555c62d16d5)))) (q (q (q (w 0xb2c079802500c6 0x269481981cf059a 0x2aaa012c0a912f2 0x2f62031c681057a) (w 0x9f42ef40f38b0e 0xf5453283d284fb 0x3b40e645df8e9e 0x259a094c12902ca)) (q (w 0x6dc0704a659d3a 0x2ae60f488629557 0x7743fc8c971081 0x2ae447f886303ce) (w 0x2aee0f188629573 0x75455c85a112ad 0x2b660c78728957b 0x2ae44ab857b1579))) (q (q (w 0x2af47128862957b 0x248450f85a0957b 0x2ae44ab81d51426 0x39bc2d04a13957a) (w 0x6fc0b880e8957b 0x2b9c59241718116 0x2c2e1cd86fb132e 0x2c6e37d89971845)) (q (w 0xb341ea90bb07a5 0x1bf44bc871d0e8a 0xbb405481cf13a2 0x2d3e3108ae89687) (w 0x134c1ad849f1795 0x1a5c34a85930bb2 0x1d243a689970f1e 0xd6e1cd89e709aa)))))))) (q (q (q (q (q (q (q (w 0xcba2ecc4e310d1 0x258a395c6750e56 0x284c1cd8c0517a6 0x2dae1068f7c90d3) (w 0x299228cc5191281 0x25aa532c2e105da 0x93c71e85651732 0x3a7418a830f1b4e)) (q (w 0x2f544b54b738c36 0x248463589410a42 0x31ac4a04b998a2e 0x2eb649085170a42) (w 0x218a5a7c459169d 0x15044ab8abb0fb6 0x1e9c4a08827103a 0x3f4478047a79242))) (q (q (w 0x1acc4e6855109ca 0x18d41fd83ff0c42 0x25343d384590b16 0x1e9c61489568f4f) (w 0x25d617789748f4f 0xcc42218e5309ed 0x89c1de8d3b1282 0x100c20b8413088e)) (q (w 0x1f6c40e49cd9242 0x255c2c380271282 0xbb462a88fe977b 0x123404882cb05c2) (w 0x28e431a83b3139a 0x1b444ba87f90f12 0xa3415088b70f26 0x1e1c0488caa92eb)))) (q (q (q (w 0x25d40bf8195039e 0x25d631a879313ae 0x129c24680b50ff1 0x273620b863512ae) (w 0x35dc05a83d91839 0x1e1c4e689670c36 0x30dc2bd81950362 0x2efe15286351242)) (q (w 0x35f43578c3f1d89 0x7fc0ba4bd98c36 0x9247ef812d103a 0x369c02a8b9912c6) (w 0xecc67483370206 0x15645b8a131242 0x1ae4209851914a1 0x24404e80a3091a))) (q (q (w 0x3ac46887f900aa 0x89c1de84a7093e 0x25d44e68bb70b26 0x25745df8bd912ce) (w 0xa342b28897123e 0x15ec4ab857d0afe 0x18d44908c370862 0xa8445b82a50536)) (q (w 0x182c24240559426 0x248461b80550b5a 0x2aec5de40558c6a 0xa8402a8027103a) (w 0x1562bd8957129a 0x94c1bd81310701 0x117a242c6370542 0x2e4452f8fd10f6a))))) (q (q (q (q (w 0x146635a86231162 0x3f6c129870d0909 0x29fa305c2a11242 0x146452f85ad08fe) (w 0x182c15086231172 0x177c3db460b89ca 0x7ec5de88a08e1b 0x38e42c58027103a)) (q (w 0x253430588b70106 0x3ca458885e09143 0x1786054812f14f6 0x3b742018127146d) (w 0x14c7458187089e 0x15ec50f869b1082 0x20745ba8b6b0d56 0x24cc35a89210bc2))) (q (q (w 0x160c4a088630b0a 0x49c54349758ba2 0x25ac745868f1dba 0x24845b586ab0d36) (w 0x1a3e28b85d110c6 0x147454387591485 0x25d4347881d025e 0x190c7528493092e)) (q (w 0x29942ef87810f6e 0x139444b891f12ba 0x25043108623129a 0x161449980a90b06) (w 0x259c450895710c6 0x182c45b86170c36 0x2a6c6b786a0892f 0x40d429386fd12d6)))) (q (q (q (w 0x35bc2f0451d8a2e 0x1bec51986b50a3a 0x22dc81a86fd1536 0xf5a28ec9330c16) (w 0x207428e85e185c2 0x253424b88ff14ea 0x160c4a088630b0a 0x186c4b388a112ae)) (q (w 0x15ec5b544978c2e 0x794420881d0ff2 0xf6447f81db03c2 0x255c431849703aa) (w 0x186c31089671142 0x2e0450f44979242 0x17a42d6451d8b2a 0x369c14d8c9a8d1f))) (q (q (w 0x3b14359857b0a3a 0x24842728f271242 0x97c3d54497892e 0x1d664f684f68d37) (w 0x8a2057c0af2059 0x173a450ccdf0172 0x20c47b48ff84c2 0x381c7e588988107)) (q (w 0x3ecc1b348998b0a 0x25d630f81d286cf 0x16924e6c0272051 0x179c3a349ed83aa) (w 0x158e1fd83ff0ac6 0x2192521cfb91409 0x119c22f4a7f9c7e 0x4c0068d469577)))))) (q (q (q (q (q (w 0x34844e981989623 0x1004340842c9703 0x364246442d9afa 0x1a06317864f188e) (w 0x2e662f1862d048d 0x2ede40481331179 0x40d25dfcce11d2d 0x18ac4e44bd983c2)) (q (w 0x5400c801a97e3 0x2ddc36c88de983b 0x18c417e8dbc8db3 0x4b40f08a2c96ef) (w 0x308e32f84f8945b 0x33c261fc1e11df9 0x1c9478b4c4584a6 0x51c76e4c479186))) (q (q (w 0x15cc3558b6298ab 0x16ac2c185851876 0x287c0298c6496c7 0x2e4403c8aba9877) (w 0x1e635a8f9f1162 0x20cc2178c11101d 0x24142ca857b143e 0x21542c189271252)) (q (w 0x145c566442f8b0a 0x8ec6324acd8b4a 0x10bc40785f70512 0x160c49389291822) (w 0x15cc2cb859510aa 0x10be2c2857b1066 0x1d5428d8ad3135d 0x185c23284a90ee2)))) (q (q (q (w 0x12a6481892d1c5e 0x23c41768f471151 0x2a6c25482e11df6 0x10bc37d86fd132e) (w 0x1ad42c58a1f0862 0x24d44938931120a 0x16d406385850b06 0x1a945b18932885f)) (q (w 0x24a4482842f125e 0x10be2c28b5d0b0a 0x49c09f87191185 0x1d5639288f08953) (w 0x28e43e08ae70d21 0x10cc5ae84a909ee 0x24d442a843b087a 0x160c49384b31266))) (q (q (w 0x16ea3b8c5851252 0x275c4bb81d3058a 0x26bc6e887cb0f82 0x169c2d5892f0ba6) (w 0xb167998b590ce2 0x784454c3d911e1 0x1f2c4eb81cd03aa 0xe440978671164a)) (q (w 0x318649a880f1186 0x2d742af82c50d62 0x2dac4078527025e 0x1dc4504846108ca) (w 0x12ac25984ad1266 0x24b448286b50b16 0x215449389291206 0x31c2c28583126a))))) (q (q (q (q (w 0xe446128d8e88c3 0x321c5b544ad8a4e 0x241446184ad101e 0x160c49a8855124e) (w 0x116c30844ad8b0a 0x2cf4777827f154a 0x18840b7867f18e2 0x2dac1be85a5167e)) (q (w 0x161448286b5041a 0x3dc20b7c33f1162 0x1acc302845b832a 0x30444198ba3182a) (w 0x149c27a878113ae 0x12b419f816f101e 0x2d7435289330952 0x24d442a89271252))) (q (q (w 0x10bc23085850b06 0x24ca0b7c5851262 0x24a45ae86a50952 0x160c42a892709ea) (w 0x311c478442f8b0a 0x3d64107824104b6 0x3bbc5ba892f0b4a 0x19c433f8621135e)) (q (w 0x24cc45886b10d66 0x28e439a87c10d4a 0x249c49489050f02 0x16142c1893510aa) (w 0x1ce4499442f885e 0x160c230c9290d4a 0x264c44844a98b0a 0x2d72256c8c30e4a)))) (q (q (q (w 0x23c417b84ad0952 0x754101820f1066 0x24a421785170b4a 0x1fac2c18855124e) (w 0x15ec419442f8b0a 0xbdc25484ad0e4b 0x160c5ae89271252 0x1fac454858510aa)) (q (w 0x1c92254c5850b2e 0x215421784a903b2 0xf62217c5850fd6 0xfcc25644a98b2e) (w 0x76425488f105ee 0x1fac42a857b1066 0x5bc21784b31266 0x24a42c189271262))) (q (q (w 0x16144078b5d0b0a 0x10be2c28b5c87e7 0x16144828c8716e9 0x12b2392c2030b4a) (w 0x83c47882f708c2 0x1acc3108b750b4a 0x10bc392883303b2 0x24c4482880f07e6)) (q (w 0x160c42a89271252 0xfce2c2816f0fd6 0x19c42d589af125d 0x2e0a217cf3316b2) (w 0x31841c8866d064a 0x265c499842f1186 0x305c37d84ab0966 0x57c49481871822))))))) (q (q (q (q (q (q (w 0x10be5ae89350a4e 0x7140bf82c518c1 0x2c04681230986 0x19fc33e86170c42) (w 0x1ac43598c6f06ce 0x1a94499857b1162 0x249c49489050d6a 0x16142c1893510aa)) (q (w 0x4bc5ae842f1066 0xfcc0af81df0a4e 0x249c498816f0fd6 0x16142c1893510aa) (w 0x3a041288e5082df 0x7845ab42518d6a 0xfce59f8540858b 0x294a217c5852141))) (q (q (w 0x2414230c67707e6 0x1614850816f0b0a 0x165465d8540895b 0x3b5407b47258d3e) (w 0x13c423c40f7867e 0x29f2278ca1903a6 0xa841f78b210bfe 0x1ac435a88b11132)) (q (w 0x1cfc72083d68e73 0x4bc3de47719caa 0x84410787d70ffa 0x76c42b489983aa) (w 0x2a967b788569153 0x2cf6059804701cd 0x2cfe50a83b91cd1 0x30461848fcb167a)))) (q (q (q (w 0x285477580510661 0x36ec6088b771cd6 0xee431889091f96 0x2cf60ea8309167a) (w 0x23cc59e88a91069 0x2cf679c81d51e62 0x23ca608c1e110ad 0x30460ea8c111882)) (q (w 0x310259ecb3d1022 0x22a44794c4783aa 0x392630cc471153 0x2daa64dc0851c1a) (w 0x39c23880530aea 0x326c06240e581ca 0x9c07285850772 0x11c45ba4c9f9212))) (q (q (w 0x11c01980e902f6 0x9c32780e5193e 0x20d442b8f6f0d6a 0x2424608881118c2) (w 0x23cc79c8b3d03aa 0x16540ba4471988e 0x11c0698033038e 0x22c5ba8e70967b)) (q (w 0x11c59e80e11823 0x36c6084b3d823a 0x47459e83b9037a 0x242442b81e11022) (w 0x3e8c62388f303aa 0x23cc5528f3908e2 0x7a442b40db988e 0x23cc06d84719272))))) (q (q (q (q (w 0x318441a40db988e 0x32b445440db81b6 0x16543bc8b749153 0x15e62bc8778954b) (w 0x4642bc890916d5 0x14c67481748af3 0x2a9479c85790aea 0x7844088a150232)) (q (w 0x24240ea88a9106a 0x32b447988571ede 0x2140ea81bc8af3 0x38259ec8a9106a) (w 0x220c64d82851c1a 0x2146368b3d023a 0x20d479c81d50af2 0x215c0f088111152))) (q (q (w 0x20d22bcccad11e6 0x2cf60ea88a90386 0xcc59e8b0d02f5 0x15e402381d501c2) (w 0x23cc42b81e11022 0x2daa59ec8a9195a 0x242459e808b0376 0x78440888a9106a)) (q (w 0x2cf665688f310ae 0x11c59e8aa502f9 0x3dbc0f088110af2 0x23cc0ea890910ae) (w 0x15e64548835195a 0x24245b5808b038d 0x215c0f0881103aa 0x32b4454883511e6)))) (q (q (q (w 0x2cf601980e0954b 0x2c340db8c4782ea 0x204402381d5154a 0xee4479885703c2) (w 0x3ce445488350af2 0x2b3449e4aa5995a 0x152c4a18cc70b9a 0x169401b803505c2)) (q (w 0x6cc0da80e101d2 0x1ad44088047154a 0xee442b8f6f03c2 0x36c49f81d50af2) (w 0x20d465688f31e72 0x32b447984711152 0x7945b888f281b7 0x11c606d87ed10ae))) (q (q (w 0x11c441a81d910ad 0x215a238c0db0fda 0x1fb4238881103be 0x52c0b940db81b6) (w 0x209c7af44718096 0x397c073808b05c2 0x24e42c98565038e 0x24240be85170fa2)) (q (w 0xee4019804b0472 0x7344bc87890e8a 0x36c0bf8857024e 0x15e679c8b7111e6) (w 0x250c49e82f71c5d 0x17cc2fa85ed127e 0x185c47987ed089e 0x2dc41dc804b01c2)))))) (q (q (q (q (q (w 0xec01986b30366 0x73437e8a9b0772 0x36c0bf8857024e 0x384a454c16b036a) (w 0x1acc23480e1090e 0x167c49c88a90802 0x47c0d981b502d6 0xcc02589090af2)) (q (w 0x5ae79c83b90076 0x126449f8fa301d1 0x2d449c8469924e 0x2ad22bcc90919f6) (w 0x152c41389390c4a 0x291434a48a99212 0x1fb4454c8a91286 0x73c37d89970af2))) (q (q (w 0x5fc42b80db0122 0x5ec28b81b30476 0x6d435986b10ce2 0xee4025816b02e6) (w 0x22a22bccf3916e2 0x249a454c5170f82 0x285c37f809f14c2 0x36c3f688a912f2)) (q (w 0x1acc0bd817f10ae 0x5cc0da86b10ce2 0x2dc41dc804b02d6 0x6cc2bc80e11e72) (w 0xee4025816b02e6 0x37c441404b9e72 0x3a206fc11d0366 0x4740d98883057a)))) (q (q (q (w 0x250c52289b882d7 0x5b40e6854d0df6 0x138c0b58173024e 0x5fc06d89090ce2) (w 0x29144c7416b8a2e 0x3a4413879305c2 0x15940db857f0b26 0x36c484816b0d62)) (q (w 0x23cc49c83b9008e 0x3ce402588570a2e 0x5d20b5c90919f6 0xcc06f416d8066) (w 0x12c0b5817b02fa 0x12e79c83b9008e 0x1aca06fc97d07a9 0x11c01980e1036e))) (q (q (w 0x5ae0258f390772 0x5ac0b981b50d65 0x12c79c83b9008e 0xcc073404b96e2) (w 0x5ec143811902ba 0x1440ff86a102fa 0xcc0dd80e082d7 0x7fc08c815d0b4a)) (q (w 0x5ec02881ff02fa 0x70a0d9c05103fe 0x6cc2ca8b750116 0x70a0d9c1ff1212) (w 0x22c67d859503fe 0x73a271c90916ea 0x23cc52285799326 0x3a45b8809105c2))))) (q (q (q (q (w 0x5fc1dc804701c2 0x152c5ba808b09c6 0x215c79c81ff01b6 0x7fc2d244e39212) (w 0x6dc0da8c469153 0x7fc1dc80471152 0x6f41ae85e4836b 0x22a607483b50766)) (q (w 0x22a40448c111105 0x24240ff857500a6 0x7fc27181b50b4a 0xb842bc44e39e72) (w 0x22c07080e90122 0x6d42a58b75148a 0x1440d988f302fe 0x33ec42b84e31736))) (q (q (w 0x3ce40ff80db1212 0x2dc7a882548367 0x12c2c486b5004e 0x6cc0ff8f390772) (w 0x3d4422a41b58476 0x3f5c11d81b3004e 0x5ea22ac1b3004e 0x1440be811902ba)) (q (w 0x113c81744e383fe 0x138c019817a9153 0x1d6a271c05103fe 0x1a543a284d3004a) (w 0x209c4a18a4507aa 0x159449f8fa302e2 0x164c24a84990922 0x24242ef87930f96)))) (q (q (q (w 0x36c48388811276 0x8ec0d9893903fe 0x145c0da8b7111e6 0x5cc08f854e82e3) (w 0x7fc69384918892 0xbb449f85f100a2 0x22ac493817105c2 0x2cc05a8033006a)) (q (w 0x2dc447980510366 0x18c406244958122 0x3a4328806909a7 0x49c4d445f19bf6) (w 0x17c42e884910d2e 0x36444138943148a 0x6cc0ff80db1212 0x145c0488b7100a2))) (q (q (w 0x124642b84e3092a 0x17c637d89790c81 0x1e4c2c985651a25 0x39b445582ed0bbe) (w 0x24ec34b85d3127a 0x190606d89071102 0x1e3c2c985650381 0x250c52286410f92)) (q (w 0x22c11988270232 0x7fc06d890900d2 0x2dc447981b31272 0x24422a81b51e72) (w 0x215c27184950a2e 0x7fc0748491127e 0x4640df449180a2 0x164c28f85650466))))))))) (q (q (q (q (q (q (q (q (w 0x177c0b88793124e 0xb8418080d31156 0x138c28b84950922 0x220449d89090122) (w 0x24e40ff80db120e 0x2dc447980510366 0x344a0b8c857036a 0x24f455082330232)) (q (w 0x209c4a18a45180a 0x38449380850116 0x24242c984990aca 0x6cc49c81ff01b6) (w 0x3ce45b888f300a2 0xc04455817108aa 0x279c21b8a44836b 0x24240da87930e9e))) (q (q (w 0x23cc02881ff01b6 0xc04455817116e2 0xec45480e0836b 0x5ec08f811902ba) (w 0x242414381b502fa 0x39c0b8805103fe 0x6d60b8805103fe 0x6d449f8fa301cd)) (q (w 0x5c4028823b03fe 0x1440ff817c836b 0x113a0dfc1b50a2e 0x5ec11984010076) (w 0x38414380850116 0x6fc08f811901ce 0x24240b881b50a2e 0x2f3a0b8c05103fe)))) (q (q (q (w 0x39aa0dacf390072 0x3ce448481b50772 0x6d45d98b3e836b 0x3f2c8168883023a) (w 0x3ce40b881ff0d6a 0x12c67f8f38836b 0x10020dac1ff036a 0xa6403e84670ada)) (q (w 0x70c08f8119142a 0x3ce44848089037a 0x6cc0da80270096 0x2704073407d83fe) (w 0x6fe2b285170b26 0x4740de8085167d 0x6cc013804b1106 0x1f479c817103fe))) (q (q (w 0x29140df407d836a 0x39dc7388b7111e6 0x6f423780891106 0x24e406d89090382) (w 0x6d4013804b02e2 0x1f402381ff0366 0x4741ce8882836b 0x11c0ff8171036a)) (q (w 0x9c4383407d80fa 0xf441b981b58562 0x39dc4798a4507aa 0x34444183db0696) (w 0x6f4237808901a6 0x46436587450382 0xee40ae86fb12f2 0x2424093803303a2))))) (q (q (q (q (w 0x231406d88811276 0x215c0ff819d073e 0x1f40488f3902e2 0x6f40688172837f) (w 0x6fe0df807d03fe 0xee402580b50b11 0x1f479c81b303fe 0x11c05a84688097)) (q (w 0x9c47068a1484e3 0x46408e88830112 0x5c403e804b037e 0x3ce40ff81b31272) (w 0x1f627481248097 0x49611d823d0635 0x5c614a82f91b75 0x24e20d9c0270aa1))) (q (q (w 0x1fb424e84a7095a 0x9c61078026837f 0xbb44f380a919d5 0x220c51583d68697) (w 0x18cc2d588b918ce 0xf6e19c88788773 0xd6a1dcc3b917a5 0x9c5eb88110886)) (q (w 0x250c483893b1272 0x73a1adc0db1156 0x5bc054834b13be 0x279c3a2897906b6) (w 0x36c42b83b911e6 0x2f4c20e863f0caa 0xf621adc8ab1e72 0x29141c8881104e2)))) (q (q (q (w 0x10744a188c506b6 0x31e468f435b97a6 0xa8445c888304ae 0x2f4c31983db06b6) (w 0x38ba1adcf390b56 0x2cc454d824118ee 0x174c3f987490e96 0x17fc4a188f3148a)) (q (w 0xa84307861718d2 0x3ce446280db1212 0xee635a835b127a 0x1274253816f1271) (w 0x3d440df416f8c7e 0xee611c83b8837f 0x9ae16d826b05b1 0xee44418295037e))) (q (q (w 0xd6c31f8f3907b6 0x38d464141bf8d6a 0xee679c82a10762 0x3ce421bc2a11a19) (w 0xee61dc888288ab 0x5bc34e86630761 0x3d443f683b9050e 0xd6c0df82a108aa)) (q (w 0x20f43f9416f9e72 0x306c4798a451286 0x231406d89090bfe 0xb64120893d0c7e) (w 0xa840b7826b0472 0x5be1ad86b51e72 0x28b20dfc03504d9 0xf5c47942d985da)))))) (q (q (q (q (q (w 0x12b4013881105b2 0x18fc46288570152 0x27ac16443b99156 0xec40bf828d039a) (w 0xc2c44183390766 0xb8451688f30622 0x204422183b901b6 0x1eb405484ad004e)) (q (w 0x92431f8f3910ae 0xee625088ab118a 0x2f5c3528bf31281 0x20d42218d1b0a2e) (w 0x220c1ec82050416 0x215c2c583110616 0x209c529445587ae 0x3cf4232905488d3))) (q (q (w 0x30143d9852b0a52 0x27542348943148a 0x20d40c386a51282 0x23cc16c88110096) (w 0x2424440893b08aa 0x231412480db120e 0x2743d683b90122 0x22ac42b80a9124e)) (q (w 0x8441ec4469926e 0x124645587ad08df 0x152c4a18a451809 0x204410685a30a2e) (w 0x23cc3d6885705b2 0xee423489390922 0x22ac462824901b6 0x73c0c18f768773)))) (q (q (q (w 0x241c44088570e82 0xf0c36088c501b6 0x2044524804b106a 0xe2c1c483850e3e) (w 0xbb461882cd14d2 0x36c440893b11e6 0x22ac46282490b6a 0x24e422a89368097)) (q (w 0x12e1dc804b08de 0x1c7c5248d23126d 0xbbc1dc8249059a 0x36c455804b0fda) (w 0x3f1a0c1c857118a 0x129c49389390b0a 0x23cc6188a45093a 0x110c0c1883516e2))) (q (q (w 0x16d406d89090e82 0x92402587ed05de 0x12e1dc88ab118a 0x12c49e835b0941) (w 0x60e2a48b928097 0x1b0a1adcfbf143e 0x5bc72d43b9869e 0x1fca025c04b1282)) (q (w 0x3daa0b7c2a10c6e 0x163c34f86831876 0x3d240254455841a 0x98e1318cde8097) (w 0x1772234cb210d5d 0x209c351427984f2 0x12561018abc8923 0x192c17085d11335))))) (q (q (q (q (w 0x1a2435744e38c9e 0x12c474893e89d3 0x12c6b2893e8a3f 0x19b45f08de08adb) (w 0xce433f85dd8d62 0x12842b6851f0bff 0xce46f1451f9e72 0x36c271456d97c2)) (q (w 0x19dc4a18a450c36 0x1284025893f0ce2 0x24fa250c51f11e6 0x18ac250804b18e6) (w 0x3772025c04b127e 0x74a250c7450b4e 0x23d228fc8590e76 0x2b84466464193de))) (q (q (w 0x3e342d0468991a6 0xe5e1cb906c8d3b 0x320a351c5ab064d 0x1f723a0c6231992) (w 0x25f41e8475b83b6 0xb7c03881308f5b 0x54c3c8413186ee 0x3b0c47a47dd82a2)) (q (w 0x23ac1c688d4907b 0x237c41e864090f3 0x252c0c888e68c83 0x6be0d788f69103) (w 0x13d2441c2ed0591 0x265c51986950cb6 0x4b45c18c430df6 0x9dc021465b8a4e)))) (q (q (q (w 0x258c74580288087 0x25042c385a9175a 0x294438587090a42 0x10ec4ae891f0a52) (w 0x25ac24c8933093e 0x13e426484b88053 0x1874216427789ee 0x11741518ed8885b)) (q (w 0x12e64908fba8877 0x13264e883a51585 0xeac384c97b07a5 0xe8e05484c90746) (w 0x3822014c0290b25 0xbb41d148a98622 0xc341898da68747 0x23167d58e9c9157))) (q (q (w 0x28d2474ca0511cd 0x24263f788590e76 0x1abc493cb971a59 0x258e24c90a09277) (w 0x3da24bdc6a5202d 0x9c6d38e3d17a6 0x30bc74e881d061e 0x1e4c4bd8b73118a)) (q (w 0x225c1618a650bbe 0x2a4352895d123e 0x247e30d858b2142 0x25ee1d9817f13a1) (w 0x11a41af82e1051a 0x1abc3228ec507ae 0x139430d891f1fd6 0x1a947fc90a10152))))))) (q (q (q (q (q (q (w 0x9cc095491fa142 0xf4c1ea83c1055a 0x348c16689790e8a 0x257444b84e5073e) (w 0x21040ed8a65051a 0x34843c3412b8d4a 0x18d42468e7d082e 0x2a43fc84ad2142)) (q (w 0xa342728091012e 0x4aa44bc921143e 0x76c44b8d2313d6 0x4ae352857b1082) (w 0x287c5028c0b1de9 0xe2c6cc48979242 0x24842ec8c8892bb 0x17664908a1f0b3a))) (q (q (w 0x151c4b5851710d1 0x318c4b385490cf6 0x21a672d88b68a8f 0x27422a3c5d90a8e) (w 0x3a72095c1870256 0x176644b88c51792 0x2a444bcc292141 0x2994509894d0256)) (q (w 0x151c2ce857b1082 0x17624becfeb10c6 0x168c50f84b90d02 0x25f430d85470b3a) (w 0x12e616189211fd6 0x2e041da454788de 0x21040c389d1051a 0x18d42728a13129a)))) (q (q (q (w 0x25c10485d99c72 0x1fe417783d91c72 0x12e45cf89670a8e 0x2e7c4b385471d4a) (w 0x9fc3d544b990d2 0x151e150863705b6 0x1fcc1c6845512d5 0x1ad427282a11d4a)) (q (w 0x287c61789670b2a 0x25e43a285851242 0x76c24b88d11122 0x253471c857b1082) (w 0x115625c85831282 0x76c05482ed0255 0x11541c5867a8257 0x4ac45b82a10fe6))) (q (q (w 0x234444889790e8a 0x2534272849703b6 0x250471c90a10d6a 0x259c2bd88410b06) (w 0x16144908a1f185e 0xf647f5412b8972 0x12e42cb812b08ab 0x259c4b683d88257)) (q (w 0x4ac25c8585049e 0x1ac45908a7c8d03 0xb2c4b6c28d10d3 0x4ac27286fd0e3a) (w 0x161485080a9092e 0x3fac53284b91c72 0x377c420497d8d02 0x20740ea81db02fe))))) (q (q (q (q (w 0x13945ec81d103a6 0x125c468813f0256 0x160c4a086811fd6 0x38e42c290a10152) (w 0x21a2340c97d0972 0x125c34088b70542 0x4ae27284b90256 0x139431b89211e8d)) (q (w 0xc0c1808e0a892f 0x345c09589571b4e 0xe342bc4497892e 0x25ac468817f05c2) (w 0x22cc7ed83b51e8e 0x248424b823b047a 0x7a427282a10c6e 0x2b6a24bc12b12ae))) (q (q (w 0x234419284b9871a 0x22cc7ed83b112d6 0x4ac4ab81e9047a 0xa8416d82e10a8e) (w 0x2443d582410c6e 0x29f2340c4e5092e 0x1a045888de91d6e 0x248424b80910a8e)) (q (w 0x125e27282a10c6e 0x218a340c8b11ae9 0x2ce48504497892e 0x2ef459c481d8932) (w 0x7a44a6849712fb 0x4284095895710c6 0x4ac4ab89670932 0x341c4a04497849e)))) (q (q (q (w 0x18d471c867b0fb6 0x12643fc90a10416 0x4ac4ab894d094e 0xf640ea824f12ce) (w 0x1ada24bc4971fd6 0x13947a38e39177a 0x428431a894d1242 0x255c74e89670932)) (q (w 0x250617089218256 0x27424c9cbbd1c71 0x16040c38467136e 0x247c02a8bbd1082) (w 0x4ac4ab894d09ca 0x139c146809f1282 0xa2420c4970d5e 0x1d143a689770f1e))) (q (q (w 0x264c758848a8053 0x369485080d90c6a 0x259c25384990ff2 0x11a41ec861b0362) (w 0x4ac4ab894d14fa 0x3fac1da8921092e 0x36a445b499b89ca 0x34844cd8b97152a)) (q (w 0x3fac490812b12ae 0x22a44b348b789ca 0xa6c49088ab1dd6 0x4ac4ab84e5116e) (w 0x14b46e748a99fd6 0x25ac105867b0722 0x1abc71e867107b2 0x2e5c46884970aca)))))) (q (q (q (q (q (w 0x139445b82a1013e 0x22a47f5812b12ae 0x176402a8e389157 0x42844c9848b0122) (w 0x22ac30386010932 0x255c4a6863f063a 0x24844a084970256 0x22dc150809f0536)) (q (w 0x156454823b09ca 0x18ac30d884110c5 0x22dc150805512ce 0x25f448f405589ca) (w 0x4ac4ab894d1c72 0x182c72d45d9813e 0xa41ea838d11a2 0x125c2b2812b12ae))) (q (q (w 0x17644b580551282 0x186c2348ec48053 0x1764150802912ce 0x11a46ba402989ca) (w 0xa8430d830305fa 0x98c3c3405589ca 0x297c3da85ad1576 0x11a615086371482)) (q (w 0x1eac5ef87a70b1d 0x42841808c7f1aea 0x1aac25384990ff2 0x1544b384690c46) (w 0xa840148cff1a42 0x255c27285d90586 0x2ae449084970256 0x3aba014c12b12ae)))) (q (q (q (w 0x3aec434412b8792 0x15ec3f78f470762 0x146471c8ec303ca 0x24340958945143a) (w 0xa8431b80290d4a 0x2162095c1d509ca 0xd6c4a2446983ca 0x4ac23487ef1d5e)) (q (w 0xa4352890d0792 0x358a095c1d508aa 0x252c18287ef14ea 0x18dc4868a631e8e) (w 0x9fc098838088ab 0x3d1c02a89e288d3 0x1a94272890d0c6e 0x11a469644978052))) (q (q (w 0x3d1c45886b10646 0x34841d88cff0c6e 0x1a3c52044698542 0xa843558b210d16) (w 0x29f409881788a33 0x188c191823b050a 0x2dd454685190d5e 0x15ec2bb8573143e)) (q (w 0x31c24b894508d2 0xa841d88cff08aa 0x243431b8f4700aa 0x4c627280290d4a) (w 0x287c5ba805302f9 0x2cf40b94323841a 0x14c0ff8a1b036e 0x1a94272839f191a))))) (q (q (q (q (w 0x126477644698052 0x5e421a815d1cb6 0x3ab402a894b1a42 0x10042708c37128a) (w 0x33fc1ae832308d2 0xbec6ba89711fa2 0x3d1c09887ef0602 0xa4352890d0c6e)) (q (w 0x15627282a10762 0x38e452587011e79 0x5dc0ae8241024e 0x35c06e80470f56) (w 0x11a420084e100aa 0xd744638fd10646 0x35d475689711642 0x4c43f7830105f6))) (q (q (w 0x33fc1d88d2102fe 0xa8431b890d1e8e 0x1a9409584551fd6 0x3d1a02ac4e50052) (w 0xa4352890d05c2 0x29f206bc4e50c6e 0x151c67f8071090a 0xa4352890d0476)) (q (w 0x39b206ec4e50542 0x16b44638ead00f2 0x38e46ad8e0712ba 0x1c44438bcf0176) (w 0x15433d809105aa 0x243431b8f4701ae 0xec467f80290d4a 0x139415080dd1a42)))) (q (q (q (w 0x9842d68de88257 0x2162098c6371d5a 0x90409888c7145a 0x3741d8812b0f56) (w 0x139415080290d4a 0x35e06b80550cf6 0xc1410a85970d6d 0xf641da89710362)) (q (w 0x3d1c1d88d211b56 0x3fac150890d0c6e 0x1a94272805501ae 0x43485640558052) (w 0x4b41c088c681af 0xd1a06ec1d71462 0x24ec5cb861b15c6 0x83c10589450257))) (q (q (w 0x37433d83d707b2 0x1a9448682270066 0x24402a809f0052 0x4c627282a5051a) (w 0x3741ec820b0cf5 0x4c40058ce91316 0x20dc06b83b5051a 0x15404f80290d4a)) (q (w 0x37671c84e50122 0x25140968b97118d 0xf640ea82091462 0xed41468b710cf6) (w 0x15404f80290d4a 0x249c358413189ca 0xf6410481b1128a 0x38e406e8131021a)))))))) (q (q (q (q (q (w 0x15404f80290d4a 0x16bc4f140dd8122 0x372098c12b066e 0x274471c40dd8bc2) (w 0xf5c1ec82e103aa 0xec41d9828d02fe 0x13940488055013e 0xed40cb80d68647)) (q (w 0xf6406c898b017a 0xd4272805507ae 0x32f206ec32301ba 0x2df44a4432383c2) (w 0x30c45b082490e76 0x28844a24455918e 0x19ec22a81d51d5e 0x38e4062832308ea))) (q (q (w 0x3fac0488055013e 0xa435288c701ba 0x1216554894488d3 0x221a24bcd271295) (w 0x1a941da80711d9e 0x1466272833d0052 0x24341528ecf044d 0xa43528519067a)) (q (w 0xda4534451989ca 0x231c17684551422 0x7fc101848486d3 0x115406b83b488ab) (w 0x13944ae867b02e6 0xa435288c70122 0x14641a3835d1c72 0x3fac176802b0066)))) (q (q (q (w 0x115602a809f01ba 0x7540f081730cf5 0xc8e1c58322890b 0x5cc0bb844b1631) (w 0x221c03883b48b5f 0x13942d781d508aa 0x38e4191867b121a 0xd740488325118e)) (q (w 0xa43528c731296 0xd1c4b880dd1fd6 0x146469686af0c42 0x7540de883c88ab) (w 0x1a7c4a7838d16c2 0x221c4d1807100d2 0x1154093803302ba 0x19ec48686af0c42))) (q (q (w 0x1a944638e390646 0x3747f583250052 0xd1c1ae8d2d0122 0x3540bb40718a32) (w 0xe3423440d582f2 0x3284413894b129e 0x2f40628b4f01aa 0x4408881090206)) (q (w 0xc8c33d80710016 0x24402a890d1c72 0x231c19280dd1fd6 0x1c601486a50a32) (w 0x27443c981a50b25 0x252c17683690bbe 0x20dc10688c5128a 0x145c242833102e6))))) (q (q (q (q (w 0x262c06280d500a2 0x4440848103002e 0x242c4a3800b066e 0xa3402a809f110a) (w 0x1394038829b054a 0x231c71c83230cf6 0xc9401486a50a32 0x35604880dd1fd6)) (q (w 0x1d1429f870113cd 0xb2c51889a50e76 0x252c242817905da 0xd7463980330056) (w 0x3541a38d2d044e 0xa9471c83230cf6 0x14644638071051a 0x1a9448684e5064a))) (q (q (w 0x24402a809f0052 0x27a015c0dd1fd6 0xac048805512f6 0x38e40158eab09ca) (w 0x27c06e8feb05da 0x3042038c4e500aa 0x4742bd81c701a2 0x3abc33d87ef128a)) (q (w 0x75441e81e103ca 0xa4352890d00e2 0x34671c80dd1fd6 0x1a2c01984eb02e9) (w 0x3dac443805116ea 0x1ac452b8a9d0c42 0x25142bd88b10d66 0x794757867b0fde)))) (w 0x13940ea883d03c2 0x3fac01486a5121a 0x35671c802b01ba 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(9,98967590600843),(11,98967590600851),(13,657604719695413264),(18,8377647825138995449960361045000223),(19,123160269013145),(20,1982578),(21,16241811599),(24,133605495595214),(33,9740205157030922625030),(37,14362787926),(39,85771571175457),(42,1982639),(49,136905372786861),(50,873801144329453714),(56,133050504454176),(59,8965991420967171367046),(60,1004415979152089261),(62,995394484165582994),(63,1085481323140030609),(65,8265145753304180457519),(67,842272098311569576),(79,1425454),(86,1582191371073917348503010435743750),(87,8781492448434943303819),(96,113261375783055),(97,117659959230615),(104,133053054836849),(106,1089970075669225505),(107,98416760938639),(109,14362001441),(110,16241926287),(111,19647110820264355939172374),(114,4807488207722520537484926207008910),(121,1040450275608486038),(123,8966081492959718760586),(125,9150621010532305518689),(128,133605092925618),(130,16309346334),(138,123158188490785),(146,1080969475833340078),(148,708186330525489717430808944659),(149,4908821023044829758244703798304815),(152,2698652898083803755694446303932664230067953681),(161,7969754639999511502998),(162,118477903405421912725274630),(167,8781474434036232544391),(171,117657945956491),(172,1071986468854546636),(173,98968060395688),(176,1071953479747092526),(181,616559429454404778474337411217),(182,65287897906425678936473735),(183,96721223748140275230769184),(184,8781523983528879317165),(192,240186664156269352916145717279),(193,1013431975439179921),(194,160950038533970314825782403086),(201,282277532887434866873424109578),(209,534854781217969164310497345670),(212,958573),(213,102264245985359),(215,8265006119717513207839),(217,67708074123674889355853998),(218,247606446115881704746322771996),(223,1035927981531652239),(229,20106906138682654987015912187284865038),(245,85772108693537),(246,105563586494497),(247,85772108308513),(250,1121529909959033000),(252,123155504037921),(254,108202698242195238399959087),(268,4543804506497560867060990052827280),(269,80273610948643),(272,113643491624268673533354039),(274,5030631864864080928423537819074694),(275,873792345753075846),(276,873796743799586950),(277,124804368777350),(278,8264983604474263158880),(280,14905419600110310195234),(281,873791246241448070),(282,873793445264703622),(283,873797843311214726),(287,107214464712872),(290,14412967397604026600971711826637241687059987329807450839924758),(291,130857454854339),(295,1974492),(296,5030631862748276263157399928823974),(298,8781442908838773768327),(305,1040445325121503367),(307,71939609680754869359984774),(308,19647258394225192691089440),(309,71939572589096243238879400),(310,1035927981531652230),(312,1004408831453962393),(315,846853145309220564801958363154),(316,2271889873848535090615370587144226),(317,72846008424622220022054944),(318,297137347494716231541116469282),(327,5030592243830799285141530316308630),(329,1342104577746755594),(339,837765199746654346),(348,130304208887976),(354,10551929459065653248025),(355,68611004897670781668360230),(361,8707863115721195528367),(363,55012618834602977764950150),(364,34154552728566677006180377),(371,299605367821352953635194265625),(372,13577348635934796931113),(377,11806461178465904492561),(395,133606166577325),(399,1080969475564880016),(400,8596943934656338837640),(401,2398324455051618361358),(403,1017936125158047882),(407,11289920815357093109778),(408,5792966772361025167496),(418,837769598330101906),(419,1089971177462849682),(420,873798942822842502),(421,279798327561762288056119066655),(427,7626485626920758319577906935300162),(429,1013431974969417873),(435,1094481374629568646),(444,1035933474257379361),(447,7084207325725359611937),(449,1094477526070509718),(459,549949476092469863391115266806218150354969),(462,6383294111765278867592),(465,34155069282443334821085215),(470,31131869222130632009891854),(475,16376553667),(476,2312442301262406305528384630046738),(478,7158178974345274146950),(483,810742502202146832),(493,1094498968627798197),(494,106114617516192),(504,8117346603139205382289),(505,1121530462735114434),(508,1616822506151526422),(517,1396214294466838550),(518,12027664488512367419398),(519,12027736546106405347334),(520,601708682786989298892510929030),(526,16712098023),(531,1035945575865450695),(532,963883583378350214),(533,1035941177416278150),(534,616566985536069413916963872962),(535,133056008282190),(538,10470252679),(539,133603213615279),(541,124258706907275),(545,117659959230487),(553,2028466291749516073564784185065478),(555,1486237360156401674),(557,73450582433783175621877915),(559,113263389532298),(560,136905506955458),(566,16617236399593237087901235419493253126),(567,15101075601),(568,6752269527285920596103),(569,8117382631936224346265),(571,16174817425),(573,12483493912),(578,73145546776514693939077151),(579,113813011087502),(580,1085488470704062658),(584,9187577554573475725465),(586,1013431974969450649),(587,127555160899674),(592,1445780281935847462),(594,15436562534),(596,123710025212097),(598,131956496654414),(599,19109680895795185690677187267669344262),(600,217903743965704388027491803161),(604,36572404367797585294180384),(606,999917329071677587),(607,1035934029449674926),(609,117661972979858),(610,599232500440074650135412490374),(611,136905372664009),(612,160950038534037874867708354574),(617,8892407117098240786566),(618,2292130182306663800595177550299156),(620,4543794599349140874029354768793736),(623,105565599309857),(625,596759038729228565059130032160),(626,1982650),(628,15839436981),(632,8701861847966236941350088009269262),(638,8781627578416547618958),(654,9187491981233894211753),(655,10552501480543718948878),(658,71939646596776408078729384),(664,106114483200145),(669,1597499),(672,1121520016837673154),(675,102816082632846),(689,1117025212497936553),(693,7158178974345475604614),(694,9003105604190109917365),(695,8855473044873370263623),(696,247616118703174372530829410332),(698,1013431425616593053),(700,19647110820264355939172366),(710,16241942714),(711,16711876789),(716,1121530462735163553),(724,23757471843),(726,16242229475),(727,66800678679076634308558996),(729,206716307021912),(734,132507124711597),(736,29319808829440772280672285),(738,83569393803297),(739,8523418192982236782734),(749,102816418201768),(750,1099011914104004786),(751,71946493676246668789299004826024402958),(752,1581105),(754,98967926169768),(756,136904701452441),(760,86744892178370621763682336),(765,74961998034765641493454996),(767,133605025603765),(780,32946918275615548856664098),(783,1292580927314640918),(800,11806781000567619272760),(802,16712081601),(803,16712098024),(806,8892402629997260775591),(811,102816619577500),(813,20106906128769766346185588702034739225),(816,1121529914053107933),(825,13872496542212319518776),(826,1675403390463148084),(828,122059683897542),(829,16241590296),(832,133055672385704),(835,134156727795883),(836,931005871429744064899861381174),(845,842273747377438855),(846,596759038323855114533879546016),(849,8966158073946136985738),(860,14351864145614343323654),(861,8781650092014221738119),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,2312442300355490579888528234397714),(866,14942159955973048975366),(867,15089733908562725388294),(868,195611453197918226425913270294),(869,3449143),(870,34231515393912578560979619022712987680),(871,1117015860943790113),(872,3547439),(873,596759038619039029267589882026),(875,3318025),(876,10552375365456609140758),(878,999917328870269063),(879,3481873),(880,100617394946216),(882,3318037),(883,9150404801458388541468),(885,3449113),(886,3514649),(887,3547417),(888,1825580289944514897476308764278790),(889,188022327369750),(890,3416349),(891,9187519004481060266153),(895,10551893412126692425745),(897,123709823844567),(898,14647165183078376472610),(899,247606446115881701997610811420),(900,19647258394216945615585294),(901,3187015),(902,61312669709967341806068548343781646350),(903,102264380407942),(904,1080970024246173726),(905,3186987),(908,133603213631638),(910,3481903),(912,106114617548960),(913,3186995),(914,1121530462735163586),(916,282270278373146871828672757766),(917,35365286459710967164330002),(918,6863008500583537827867),(919,9150675061425153990839),(922,3547447),(923,1089973926376145069),(924,68010305592077798981681327),(925,963870381855465495),(927,12953444521),(928,1094485772139339946),(929,80273610948709),(931,9150670554528199803074),(935,3547457),(936,1597626),(937,6678442016945168629896),(938,9150512907648506642489),(939,1360184397399375886),(940,846822926148753870388034461718),(941,11806208973589243486237),(942,3318099),(944,80273610948638),(945,93698650647388621143105574),(947,3383631),(949,3481935),(950,1099008066551611586),(952,106115422937263),(953,120958292951208),(954,1035908187906162790),(955,1080977172749623354),(956,66498483964537087903039633),(957,284755528881373903497283764246),(959,3514711),(961,16643981371),(962,7564079388915934544008),(966,123155772473377),(967,3514721),(968,1080944184179867760),(970,1080962878159519856),(971,1116972981198831736),(974,3023207),(975,3449191),(976,1008906376451637281),(980,9187491980682326179997),(981,102816082608270),(982,19647258430245742634549270),(984,3088753),(985,299615645646426766220542205984),(988,122406174417886809864421391),(989,222109201236019),(990,10551893412126692392977),(991,9150422813660022513722),(993,123709823844559),(994,27112915043),(995,74962293218733706215751874),(998,255039526444008785631066185753),(999,9150675064176080535726),(1000,68010268685079400624136345),(1001,36573216146123571549315086),(1005,3579078225696647274521),(1006,8855405529915917942896),(1012,132505983885485),(1017,6490960391267036498490452380942368),(1024,684627416971264024),(1025,9187550532427432255689),(1038,133055806054497),(1041,1612416774937829414),(1042,589329584920792354225089265858),(1043,1121515617918664857),(1053,9003105606937009897652),(1054,105563585986593),(1059,8265105217604838694970),(1060,12618090910408166268950),(1070,4464634531228745654297),(1075,1121528264047108264),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1084,9150449853946866901047),(1085,1013423729169260689),(1087,927821796849270862),(1088,1080966172666748955),(1089,11142342363015744405542),(1091,80273610948698),(1093,1008886590141939808),(1094,1896081970556502072),(1096,86441553801710807428620317),(1098,9150670558927454314696),(1099,16242188366),(1100,5801326277998667512979586556354588),(1102,133605831123122),(1104,512565815771121345115649622159),(1105,11437823592292419944470),(1107,66496823744058005491163275),(1111,9150512885652569923662),(1112,1802413),(1113,16711909557),(1114,6288141257870824840332470433357874),(1116,124259780747437),(1122,1974441),(1134,1818670),(1140,127555831988282),(1151,8781690634857772146863),(1156,529893348252002866870522036256),(1162,136905372786869),(1198,19647073926776208520060942),(1201,133054732312673),(1206,1089992068653563947),(1207,1080969473349263407),(1208,14765433011),(1209,1117015866715603057),(1210,26297162157915291007500302),(1211,3383655),(1212,3383583),(1215,132504104575136),(1216,1364647868610920486),(1217,124259713802379),(1218,9150621011627119288416),(1219,8486466157489234174016),(1220,9150666047626010296409),(1221,783720353071489158),(1222,9150422813659485626426),(1223,1950094376537817120),(1224,2941215),(1226,123709487841433),(1227,3449209),(1228,4888595568657619472939853511205009),(1230,1071975473000079495),(1231,8264979067335235330075),(1232,133606233923782),(1233,977399330331181209),(1234,3383599),(1235,8781668109163658019010),(1237,864757655955890240),(1238,67707778822627528040218768),(1239,13872496542763753201752),(1240,1094492369276207272),(1241,601710798517813549942376390790),(1242,3088695),(1243,1071978770998050831),(1245,1013423728632537241),(1246,36573843430029008950460454),(1247,36574286196931022469922886),(1249,102266662387880),(1250,465523393786755840861655188370248951742470),(1251,3481959),(1252,15973843139),(1253,1071978770998050887),(1254,616564265526802790792652456110),(1255,74962256325246109491986630),(1256,14508844018487257410519054),(1257,1071978770997665931),(1258,122059683897486),(1259,3547423),(1260,1071974922706886791),(1261,11142297321521979711530),(1262,133605830647955),(1263,12549709851),(1264,100617059246215),(1266,34156139369243293977493518),(1267,11806425149669892284448),(1268,10551749296938616537105),(1269,2482463),(1270,123709823844385),(1272,128105185681579),(1273,8191322754810400415879),(1274,86441406047601588206510097),(1275,134702725243055),(1276,8965991420966902775942),(1277,932354531118497878),(1278,11437526296992653131814),(1279,6862891410292029530143),(1280,10551803340134145040398),(1281,10551974489564368805902),(1282,1974504),(1283,132507124711594),(1284,247617025176151133020431597584),(1285,136904768675993),(1286,136905506832562),(1287,132507124908234),(1288,19647258394216945615552526),(1290,963850593868234838),(1292,3514703),(1293,707150362641645626),(1294,1013423728632266905),(1295,123709890822338),(1296,1013397887356977230),(1297,1445681871819423758),(1298,3383607),(1299,36574286156372784414244886),(1300,36574286084320138514137113),(1303,1544765462205054998),(1304,14508844018487257410486286),(1305,3449175),(1306,14508844018487257410486289),(1307,26599578080260235488083990),(1308,3383639),(1309,15503966415),(1310,10588822942266880737311),(1311,1292563332980850710),(1312,129757540114602),(1313,1085484072120631465),(1315,9150593984536427307062),(1316,3514655),(1318,9150593972441799458873),(1319,2089306092920087586909012038434833),(1320,14315123807345938333762),(1321,16712098008),(1322,15973753047),(1323,12550815883),(1324,29319845722916825407553568),(1325,8781650092015765282961),(1326,122060220686486),(1329,16174817455),(1331,133606502359210),(1333,15101190319),(1334,8781650096414415986830),(1335,136905507012824),(1336,1085494517078286505),(1337,2941271),(1338,15101075609),(1339,71939277553793149130899590),(1340,69521204585161304847884436),(1341,26599578080260235488075790),(1342,1089973926376145066),(1343,132502694854686),(1344,8929061886975671803965),(1345,130857387450534),(1346,13208413754460270542886),(1347,19647110820264355939139598),(1348,783706608773414958),(1349,121508115734677),(1350,116560246309013),(1351,1008892084880662555),(1352,14508844000472858901004302),(1353,1085498363892539559),(1355,102816619372691),(1356,1085498366644265136),(1357,3481969),(1358,98967590600794),(1359,8966090515553747280019),(1361,11806208971939372072977),(1363,1071974922706862215),(1364,79172421296218),(1365,66799055198962212339302536),(1366,130856783569091),(1367,1035927975893524519),(1368,12550750259),(1369,12549775403),(1371,8781650092012610896007),(1373,121509860958346),(1375,1693488165703065656),(1376,13872496542762679066649),(1378,36573843362457421347078166),(1379,1116998270905163831),(1380,16174817449),(1381,1013431976714576029),(1382,68010194641357791696838704),(1383,13872496542762075086873),(1384,13208332681418425950255),(1385,1933429),(1386,130857051578507),(1387,130857051480203),(1388,2312420019852856447709170228224006),(1390,15033909344),(1391,131955220938849),(1394,13577794496696289124400),(1395,1802357),(1396,133056746307754),(1397,927843781712404495),(1398,864757652734271518),(1399,8965959893569615552647),(1400,1116999922856960055),(1401,1117027414004408500),(1402,279794095952431733781381193750),(1403,19647258430258388293386262),(1404,8855274904080005603375),(1405,932341341543014542),(1406,4868154675222150126325130835787806),(1407,132506990731465),(1408,132507124957233),(1409,8855364976073895190575),(1410,8228175697365288943754),(1411,1612416766616289350),(1412,133605830877365),(1413,10589421956753596620825),(1415,3023191),(1416,71938244414515186939265166),(1417,8191327264457946112150),(1418,1013428127551529110),(1419,999917328870465671),(1421,1292654047455281208),(1422,9150670558927857172680),(1423,1013429227600052418),(1424,134702725243050),(1425,67103537422388229521866887),(1426,13872496542762007986201),(1427,299615645646426766220475121711),(1428,31435871654542306642878486),(1429,96218408665227),(1430,12886425664),(1431,151046518514938761147261861910),(1432,1042418959786412277015595376678),(1433,1094477526070542490),(1434,15839469781),(1435,1049462423135264928),(1436,1818831),(1437,1612416766616059942),(1440,12986944727638752886809),(1441,153824246800682805358604214570015801966618),(1442,999917328870744214),(1443,6715263390866586460175),(1444,6715398548333900587023),(1445,255042247670909137507758366745),(1446,16107044923),(1448,26599578134303431016529942),(1449,136354341593271),(1450,29319845722898681519357974),(1451,10551929440923711389721),(1452,1094498968359362743),(1453,100617461899411),(1454,13825949774),(1455,134156727935186),(1456,16926990841650492131688462),(1457,8966158075046789882050),(1458,1693488165703065688),(1459,136905372663977),(1460,9150404799260976144438),(1461,8302025737250526142609),(1462,8781650092015765037195),(1463,10551947470165694996502),(1464,12953297049),(1467,1085474175374975149),(1468,128108608602279),(1469,9150666047630171045977),(1471,130857052004557),(1473,26296202859679909463449626),(1474,16926990841650492131721238),(1475,1121529913986039985),(1476,1085494518957400233),(1477,12618036865563303231567),(1478,1040450275608510671),(1479,12618036865563303206934),(1480,12550774938),(1482,26599578080272879938953242),(1483,106115153797167),(1484,136905372786883),(1486,1035925232752582790),(1487,1974494),(1488,1008923974476701785),(1489,133603213631658),(1490,1089998115900416169),(1491,130307363135666),(1492,1094505015673315511),(1493,100616656568455),(1495,8965991420966903046278),(1496,8781695141206782566535),(1498,963853886832238615),(1499,7084369463005371957271),(1500,8855504605810728960144),(1501,123709958094881),(1503,1116998272919207993),(1504,130306356609218),(1505,1035928531555958952),(1506,10551929453568162258970),(1507,7969754636150751019153),(1509,289712427268365160154757873716),(1510,13208413754460270772294),(1512,133605562474679),(1513,1892574),(1514,136904701575337),(1515,1117015867252736089),(1516,86441406191734919298015257),(1517,136905507045596),(1518,1071986468586119307),(1519,1121530463741853863),(1521,1085491220154228896),(1522,16712098028),(1523,1071980969685639307),(1524,1094498968694833299),(1525,11437373169657520209951),(1526,1117025214578606280),(1527,98967590600871),(1528,16175169731),(1530,133606502310101),(1531,96718234826095207838384153),(1532,12282380423),(1533,999912930488475793),(1534,131955221282913),(1535,123709555335328),(1536,1013431975707648145),(1537,1445722007819452472),(1538,299615645461891771489036132384),(1539,596759038729228549665967243296),(1540,16175128798),(1542,16107651184),(1543,1008912431886819375),(1545,837701418608730139),(1546,133603213631642),(1547,26599578134303431016529945),(1548,122060287959235),(1550,107212048482320),(1551,12618009843415447429145),(1552,71938244396500788295458962),(1553,12618090908207934758934),(1554,1544855626588028984),(1555,10551929440373620023313),(1556,1843407),(1557,1085498367650685073),(1558,1071986468854669517),(1560,34154552733070276633559054),(1561,1998957),(1562,9150666055327894225091),(1563,121509458231453),(1564,837755296490446875),(1566,1085494518957662409),(1567,2398346975798534291481),(1568,132504104468625),(1569,10551785325185745502233),(1570,8228121655819296432297),(1572,133602945179798),(1573,869297544702034070),(1574,133606502359242),(1575,133605831139541),(1576,12953264273),(1577,133605830860978),(1578,8523238035800989048979),(1579,73148498426729119549341864),(1580,16241868830),(1581,1121529911972421813),(1582,1071983720075436198),(1583,7933054826979652026503),(1585,16175014089),(1586,65289816489413132611166344),(1587,133605830910133),(1589,8523395679932774998210),(1591,12550643851),(1592,133603213631654),(1593,1999089),(1594,13097638680886774136866),(1597,8781668103664690380938),(1598,16711876821),(1600,8781690634856765464745),(1602,132506117841041),(1603,1802445),(1605,255042247670909141905804877850),(1606,123160135016604),(1607,112736502093620529255030818),(1608,1288114707726852110),(1609,10551929453568162258958),(1610,13577925168710816768108),(1611,12953297041),(1612,121510599155912),(1614,122059683381387),(1616,132505715441858),(1617,1117015867454570701),(1618,86441553801713007995387935),(1619,16175186096),(1620,1071980968678867100),(1622,1581089),(1624,8965991420965225054342),(1625,74962256325246109492125894),(1626,134700644655253),(1627,100067437764751),(1628,123709286842562),(1630,16926990841650492131713038),(1631,16309256373),(1632,16309387445),(1633,83568722632727),(1634,132505044361386),(1637,9150679567226287751366),(1638,7626800096939443895885715120914528),(1639,968387732895309959),(1640,247605539200120032794440384522),(1641,1071986467243679883),(1642,1080977172481187894),(1643,1013428126947156118),(1644,1080963975791370294),(1647,932341341542989959),(1648,1116992773347090489),(1649,927841586380193809),(1650,102816284008602),(1652,12550594707),(1654,127005875372207),(1655,123615100291544634567647238),(1657,586820152796741659992583954464),(1658,8302034751047253639325),(1660,819754099772031030),(1661,8302034738949739716753),(1662,130857051988138),(1663,12550791322),(1664,133606166700245),(1665,119311374639250),(1666,569514986882342018429739950214),(1667,15973671119),(1668,8781695141208057569449),(1671,27202970889757340920266758),(1672,2398328957001978265617),(1674,132506990534832),(1677,3579078226246335963158),(1678,73450766914749556885913794),(1679,1040428282691272873),(1680,12550750355),(1681,10551947455322220896270),(1682,111230326070596805665177648),(1683,16175136944),(1684,1080970025589129360),(1685,131956428898334),(1686,1103514961828012178),(1687,1661885444017373222),(1688,67103352950434546278785162),(1689,4827785482278861670450123736801302),(1691,16174669997),(1692,1035941169831927838),(1693,873796744135131270),(1694,8966135548799832473746),(1695,69521425950599287017750671),(1696,69521425950599287017750662),(1698,12483428368),(1700,122059683487883),(1703,589329282504820461436558229638),(1705,1040455773166624934),(1706,8523364152535621886146),(1707,8929287105445987958922),(1708,134155452711068),(1710,9150593984536695742522),(1711,11031603344631304355874),(1712,279794095952418218034696757270),(1714,16174817453),(1716,10551947454772330766350),(1718,71939609680763667063554191),(1720,8523395679932774949014),(1721,8781690634855624401031),(1722,133052987965608),(1724,122059683840142),(1725,14765629613),(1726,1121528814205788361),(1727,927843787484307514),(1728,927847083938684992),(1729,1080987069697228864),(1730,113259361722383),(1731,1008919575893254240),(1733,8486511180284925698087),(1734,255042247670909129261354000398),(1735,12617969311018801094687),(1737,123158188392481),(1738,131956429406238),(1739,1080987069697146934),(1741,67706930240854047609593887),(1742,26296202859679909463449614),(1745,927847080649941007),(1750,837768498281513018),(1751,1121530462668038300),(1752,8781460923787441963176),(1753,8855094756801476567119),(1754,8855364977177434046561),(1755,1094498966211584147),(1756,927843785403801658),(1758,8781523980229606236333),(1759,71937986160098704962682910),(1760,131955220938782),(1761,98967590600734),(1762,16644980909),(1763,188030850195478),(1764,864790096045736000),(1766,1085498363892572331),(1767,36574286124867380446691360),(1769,73451025232216983602512006),(1770,1094505566838505638),(1771,8486466149785069477952),(1772,1094505566905884838),(1773,1080969473349656640),(1776,121510397894802),(1778,65289410570967669760229511),(1779,130857051840685),(1781,15168037037),(1782,85765866643483),(1783,16644522104),(1784,1013431976378761369),(1785,131955220553818),(1786,1116976276981891161),(1787,927843785403482129),(1790,8264843959342521901081),(1791,16175055023),(1792,8302034750497766260896),(1793,1080977173152276544),(1794,131956429406352),(1795,1017926778034184330),(1799,7600878270131204579382),(1800,1071980969685639343),(1803,6494015114102747308174),(1804,16174678189),(1805,1013432525933666450),(1807,8781690624410935222407),(1808,788210208870621214),(1809,337600155806741837421720887645652851818528),(1811,123709958062113),(1812,13208765039629923311714),(1813,932325396946477086),(1814,123709890822174),(1815,13577348635934797389872),(1816,111225640025577860217970735),(1817,1085466478122246174),(1820,1982494),(1821,9150670557825929183400),(1822,16712040629),(1825,6494033124652764766344),(1826,299615645461891771488432029721),(1828,1523742),(1829,7600743172038122463310),(1830,133606166700233),(1831,1914087023150120998),(1834,12953444525),(1835,4929214851785857893864218459160710),(1836,1089973376687440038),(1837,1818799),(1838,586850075887736166076705276042),(1840,105563317608481),(1841,918831641232777354),(1842,15503081502),(1843,1071984816164249742),(1844,102816485163155),(1848,7969808679346547925128),(1849,927841582420713487),(1850,7084387477404552478753),(1852,118210050842771),(1853,133603213631627),(1854,122059683405963),(1855,1080980472493310064),(1856,74962256325246109491724454),(1857,1099011914909589718),(1858,133603750527158),(1859,8781713152855103619244),(1860,1085498367248285900),(1862,1116991675178483832),(1864,85772310077578),(1865,819740354534367366),(1866,1062972119686938792),(1868,999917878961627271),(1870,1974448),(1871,16175038637),(1872,72846562236835777731756201),(1873,130304678707373),(1876,124806650757288),(1878,842273747646120104),(1879,105559626563617),(1880,111612980969628),(1881,13872496542763753201720),(1882,123615100178952994481725446),(1886,7121285486199533084817),(1887,133603213631623),(1888,842273747176325270),(1889,85767947296801),(1890,136355684122804),(1893,10551947467966604615705),(1895,12282093703),(1896,932356187030143111),(1899,102816619511955),(1900,124258371362986),(1901,127005875388591),(1902,1040434330542112918),(1904,1008908578696323130),(1905,4827785482278861670450123669446678),(1906,878307482668359705),(1907,4464580488031405129753),(1908,102816082665619),(1910,122609975640142),(1912,8486430115490425069607),(1913,1616818657659502606),(1914,16175087786),(1915,100617462005907),(1916,102816283852946),(1917,123708011577489),(1919,1008905284121591904),(1922,963872585039691799),(1924,123158187950113),(1925,1085466478122246234),(1927,9150620988537844391975),(1928,96723215973969593341706272),(1929,12322780866295170981919),(1930,100949106358957323512569887),(1931,11437373169657520111647),(1932,131956429406298),(1934,11806425149670160719904),(1936,71939794040102617791955082),(1937,7932973744041330139274),(1939,1062956177238188213),(1940,23878056036510077672480790),(1941,15033172027),(1942,86446460676180006767288352),(1943,8191322754810601742471),(1944,106114617442449),(1946,8965991420966634496134),(1947,2351385),(1948,14362820694),(1949,1860004240370647062),(1950,16926990787607296603275286),(1951,10551749296938616569873),(1952,4316911943906366947368),(1954,15975425339125202829350),(1957,2373324208112046637570627813646370),(1958,91284893901607603404111910),(1959,117661972979895),(1961,127005875183751),(1962,123617129618052973334986786),(1964,9039999101134762950822),(1965,11812077658),(1966,65289927079803932852248712),(1968,8781582524825738797191),(1970,136905574064281),(1971,130855776919722),(1972,136355616964808),(1973,1121520017038639257),(1974,72846562317888475188551850),(1978,1071953480082833423),(1980,106114617417873),(1981,589329282504856493531709431974),(1984,131955220553787),(1985,15237276345301798739990),(1987,16174669969),(1988,16712098012),(1991,8892339555958145613857),(1992,1085495067438227601),(1993,1099001469213548700),(1994,255035295351214087569393582094),(1996,8486322008206566809616),(1998,1094477525533655194),(2000,1022419930287661190),(2002,1080987069697179706),(2003,1040455773166362759),(2004,136905506701469),(2006,133606166421685),(2007,113652751966364216383176756),(2008,1974321),(2010,842272097640358027),(2011,86441110935733452277014553),(2015,1013431976714248337),(2016,8855446074959766757533),(2017,11142189240628413808657),(2018,11806461178467179749408),(2021,102816082534539),(2022,102816216883354),(2023,15101255855),(2025,8117409660680814100507),(2027,8265145765398272155791),(2028,195611453197931742172597706777),(2030,1292558934397468686),(2031,14206428078128464511811598),(2033,14508844000472858901004305),(2034,648567827518971919),(2037,16241918016),(2038,12483739702),(2039,8855473083357954695207),(2040,11806208971389213605905),(2041,72544035498842526474166311),(2042,932341341543014539),(2045,108202661326189092844003375),(2056,12987052816778924843040),(2057,9187527987483609186358),(2058,12550815919),(2061,1002758937318736161087940681743),(2064,1116946039942357079),(2070,8781492448434943303822),(2073,10551893420373096783894),(2075,8781474434036165386382),(2076,100617059377302),(2079,122608097271964),(2081,130855642677418),(2089,1089951383434608731),(2091,136126905203972540194504757103782497804303),(2097,72846561826944431308603424),(2108,136355347628144),(2118,74054860457265503704383520),(2122,9150404794861318774800),(2123,792356585258722879859044245536),(2128,16242032718),(2132,134702188167317),(2135,1080949679992332315),(2137,842272097908883612),(2138,123314123386407213708361757),(2144,11806208971939774726173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576210 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec40bf828d13a1 0x24427281118766 0xda61768e390056 0x1c606880d500e1) (w 0x139474e82e10221 0xac0488055013e 0x1a94038894b1c72 0x15ec12740d18052)) (q (w 0x34441e8eaf128a 0xa435280711296 0x6540de407181ba 0x344761811081a3) (w 0x3c2c06c8c7306c2 0x186c68a82e101a6 0x27c01486a509ca 0xac06e8feb0122))) (q (q (w 0x4406280bd1c72 0xae02a80710016 0x252a068c2ed0221 0xa4352802b06d2) (w 0x15404f80dd1fd6 0x35650e89448057 0x7540f08eaf0cf6 0x2c00880c50056)) (q (w 0x1a944868e3900e2 0x3747f580550052 0x1c62bb86b08057 0x3762a185491971) (w 0xda6127908d18e5 0x115632c865f10b9 0x1d1432f8a39183d 0x2d52234cbf715ea)))) (q (q (q (w 0x2ca228cc1e31bea 0x13a42c045438ba6 0x122c4ea86070d66 0x15945a044e98c6a) (w 0x1ccc1d9878f12e2 0x115432d837102fe 0x25142748eed126e 0x8448508837153a)) (q (w 0x1fbc0548c970622 0x4b41c88a351462 0x15404f80290d4a 0xa6c1468e390056) (w 0xf640ea83d705c2 0x4c41d9445589ca 0x251404b89d102fe 0x19ec105820f0fde))) (q (q (w 0x38e402a809f08aa 0x7541eb82e1051a 0x1a9446384e507b2 0x4b433d41318052) (w 0x1fbc4848a351416 0x15404f82870622 0xf5c170828d1c72 0x253c46383d903aa)) (q (w 0x115601486a50262 0x22cc64b82111b5d 0x115454e831d0d0a 0x1a94098894f0c8a) (w 0xf5c14d80550052 0x312a098c4e507b2 0x8443f78a35024e 0x7540988b97128a))))) (q (q (q (q (w 0xa6c1eb83d905c2 0x27c01486a5051a 0x4c62728e3900aa 0x127485084ad1a91) (w 0x664574861b1296 0xed401486a51d62 0x115627281311a42 0x1154274c20907b1)) (q (w 0x15404f812b128a 0x13940988d210762 0x4ae01486a50fde 0x1594270858f0a31) (w 0x34b409689711ab2 0x251433d88c714fa 0x325c108820b1d7a 0x5fc1eb83d90256))) (q (q (w 0x4c41d883b51a42 0x38e401486a509ca 0x4c663981248257 0xec46908a7d1a5a) (w 0x34b4098834688ab 0xd1e0968af48263 0xcc40b9820d1f25 0xc7c1a3867b02f2)) (q (w 0x1a9463986b11296 0x121402a809f0052 0xcc60958feb1c72 0x251401389d512c5) (w 0x5cc579820d104e 0xc7c1a3867b02f2 0x15404f890d1296 0xa435288c70056)))) (q (q (q (w 0x4ac7f58e39090a 0xa1419888c5090b 0x33a419b81030bca 0x1a9446383250262) (w 0x15409584550052 0xe34271413189ca 0x3c2c71e894f066f 0x139408880970fde)) (q (w 0x15404f80290d4a 0xb840958feb1c72 0x31cc338861b0c56 0x3abc2bd89448a33) (w 0x1acc28c8549907a 0x4ac01486a50c36 0x17660d88aaa8a33 0x16044ea8eed1399))) (q (q (w 0x60c33d460b991a 0xf0c50f84ad187e 0x1ee419482310c16 0x66474880eb090a) (w 0x2a485085d9106e 0x139c54585490222 0x243435786b31d8a 0x27c442890b128e)) (q (w 0xb847f58e390056 0x4941d9817f054a 0xa14143826f063e 0x231c09885190636) (w 0x115414d80290d4a 0x182e09584e500aa 0x9a43a2836b1e75 0xca411883c307a6)))))) (q (q (q (q (q (w 0x3ac19882698f72 0x251c41b81991d22 0xa435288851216 0x3fac71c8055013e) (w 0xa9414682e10256 0x4442ec817f09ca 0x1a943558a8b0a92 0x38e4015809f0052)) (q (w 0xc7c09283b305c2 0x146418d828504de 0x4ac272829b00aa 0x2e543418df48653) (w 0x24dc2008945004e 0x276476885850806 0xcc6486848b090e 0x122c19885851e11))) (q (q (w 0x33ec2c1851e8663 0x1c7c33d89451492 0x2d0c16581e11d5e 0x286c19890a10152) (w 0x2434272839f033a 0x15404f8885128e 0x4ac7f58e390056 0xb8401486a5118e)) (q (w 0x1212198c6b102fe 0x32d408880eb04d2 0x20dc76181991d22 0x180419486b10662) (w 0xa1430586210c0e 0x49418f831b04de 0xecc0bf85191296 0x221448589470262)))) (q (q (q (w 0x231c7f58e39013e 0xa3417080290d4a 0x4ac22a829b054a 0x115a075c4e500aa) (w 0x124c1a5876500ce 0x1fba012c0251e26 0x282c028873b1fc6 0x1443f740678516)) (q (w 0x446033828b03ca 0x38f434286210921 0x2a47798ffa824b 0x3abc06a41318492) (w 0x9a06ac90d03aa 0xc6e6bc82698b0a 0xdd432e81312142 0x19ec50589370e76))) (q (q (w 0x349c4a582ed05b2 0x4ac7f58e390056 0x15404f824901d6 0x4c601486a5118e) (w 0x4b4194c38b06e5 0xb341e681d08663 0x16ec3d286d113ae 0x9241ba83730cba)) (q (w 0x144c66b802686d7 0x49c39d83cd8a7e 0xc6c85080a906d6 0x4c42e883310cf6) (w 0x4ac7f58e390056 0x231c02a809f0492 0x19ea098c0290d4a 0x49c39d812d079a))))) (q (q (q (q (w 0x1a944638e3900aa 0x35e4850431b8052 0x25140138eaf2066 0x15404f80290d4a) (w 0x29240958e390056 0xcc618d81310e66 0x20f21b5c1e513d1 0x288454e903302d6)) (q (w 0x8342c188b90b1e 0x1394198854b06b6 0x1fbc2da85ad121a 0x1ccc524831b06d6) (w 0x38e40958feb0262 0xa43528055013e 0xcc630d8d1482d7 0xb64819894b2142))) (q (q (w 0xc6c0b5867b03c2 0x38e409887331492 0x924075812b1fd6 0x1a944638055013e) (w 0x279c7ad41318052 0x4ac7f58055013e 0x252a0b5c0290d4a 0x1acc74e86171c62)) (q (w 0x2a6c3a2816b0a92 0x3ac1b98731144a 0xe3402a809f0492 0x1a94463812b1fd6) (w 0x160c1ad416b8052 0x79475787ef128a 0x288c551431b921a 0x125a1b5c2eb012e)))) (q (q (q (w 0x415a1e6c5d10ba6 0x30c4295852908ca 0x3a744a58c050f66 0x242c4a38cd7128a) (w 0x9241c68127110a 0x1cec096867b0636 0x27c098894f02d6 0x4ac7f58e3900aa)) (q (w 0x3ac01486a5118e 0x24dc39d84688263 0x12340138eed0cf6 0x15404f84992142) (w 0x231c7f58e390056 0x162c09889490c66 0xa4352812b1d5e 0x4284256848c88ab))) (q (q (w 0x25b451844578056 0x160c029873b143e 0x19ec106835b01ce 0x2a424e895d0fde) (w 0xac48684e508ae 0x18fc31980eb1c72 0x27c0958feb05da 0x231c098894900aa)) (q (w 0xa43528455128a 0x39607286b28263 0x7942a4867b0fde 0x24340ea883d03c2) (w 0x4ac7f58e390056 0x1a9422a894501d6 0x163c53e44558052 0x28c41c6828d129e))))))) (q (q (q (q (q (q (w 0x12b439d80a9150e 0x15404f84e50b06 0x231c0958feb1c72 0x4c222bc0290d4a) (w 0xa43528f5b08aa 0x3ac74e413181d6 0x3b141c68cf288ab 0x18d44d34469929e)) (q (w 0x12142a28c7c890b 0x252c48680d508d2 0x35611d89490b5a 0x11a408887a51675) (w 0x2a418d803d0bbe 0x35485084270856 0x221448589470476 0xbb4098840301d6))) (q (q (w 0x27c12482d90cf6 0x11544a58e3900aa 0x2524463812b1fd6 0x2a7206ac0290d4a) (w 0xc6c4c741118e6e 0x5ac542873b0f4a 0xbb40988403071a 0x27c12482d90cf6)) (q (w 0x11544a58e3900aa 0x1a94463812b1fd6 0x17d4505416b8052 0x14fc2c7811101aa) (w 0x92416c867b09ca 0x252c71c8055013e 0x231c0958feb08aa 0x1a944a4816b129e)))) (q (q (q (w 0x19c088431b8052 0x111420b812504da 0x4c4075890d09ca 0x5ac4a782d90cf6) (w 0xc6c39d8f292142 0xbb446389490492 0xa435284551296 0x15404f812b1fd6)) (q (w 0x49408840679c72 0x243427280d50bf2 0x27c12482d90cf6 0x11544a58e3900aa) (w 0x253c463812b1fd6 0xa4352894902d6 0x79407387ee81ab 0x354223806703aa))) (q (q (w 0x38e401580290d4a 0x4c4075812b1fd6 0x1d143b3802480cf 0x2faa012c2ed07aa) (w 0x107c4fd873b1846 0x289451c80252142 0x221448583d50e8a 0x4c420188c71c72)) (q (w 0x1a9422a894b05da 0x27c0958feb0052 0x9603385b500aa 0x19ec3f780e51289) (w 0x7840f28eaf0a92 0xac48681d5107a 0x3ac0958feb1c72 0x115a06ac0290d4a))))) (q (q (q (q (w 0x25143f7835b0a96 0xbb44868499093a 0x15404f84551296 0xe344a7838b0cf6) (w 0x4ac7f580d5004a 0x39601486a5118e 0x287c2c78bd50d01 0xe2c33d890d0a96)) (q (w 0x354012838d129e 0x1a94463812b1fd6 0x39485084150052 0x442075c13100ce) (w 0x209a088c58f17aa 0x3ac013811113aa 0x19ec4a780e52142 0x354012838b071a))) (q (q (w 0x243427288c700ce 0xac02a80290d4a 0x252a012c12b1fd6 0x19e5cf8b3912c6) (w 0x14fc2a681b3128a 0xa435285450a96 0x9c03340d580aa 0x15401486a5128a)) (q (w 0x147445c8e9480cf 0x1fbc1ad820d1ed6 0x1edc321849d0c2e 0x251c48682ed0bbe) (w 0x39605488851216 0x2e7c5b38de71d29 0x3ae2c7862b0c36 0x4460ea85491ed5)))) (q (q (q (w 0x2f5450f88b11d59 0x39406885ad0bd2 0x1a842e8858f121a 0x139461490a10152) (w 0x19c0888055013e 0x4ac7f5802501aa 0x19e01486a51c72 0x252c2f185ad01d5)) (q (w 0x139406a86a100ce 0x1cba033c0290d4a 0x942728067121a 0x35630d80290d4a) (w 0x1d9c30a84511e29 0x38c44f287af051a 0x2a40ac89370c2e 0x1ad425685850b06))) (q (q (w 0x3964a585d30b3a 0x29546148f530851 0x3944a48633139e 0x27c50f8cb907fe) (w 0x4ac7f58e3900aa 0x37406a8025129e 0xa4352890d00ce 0x221c1bb8a5681d7)) (q (w 0x1ad476e8f5318ba 0xa43528025152e 0x1524386411189ca 0x4444a480e51c62) (w 0x161405481590c2e 0x242c4a386b5095a 0x37144a78e39110a 0x3fac06a894b05da)))))) (q (q (q (q (q (w 0x37402a809f0256 0xa4352890d00ce 0x225a06ec0eb07f6 0x3741ad87ef093a) (w 0x1a9406a894b121a 0x9c40e40dd8052 0x3544a580dd128a 0x37602a80290d4a)) (q (w 0x9cc156835519a1 0x28c45488a11150e 0x394637883c81cb 0x49c44380a900b6) (w 0x31547a98027095a 0x3742d68bd31dba 0x371406a894b05da 0x22144a3839f00ce))) (q (q (w 0x15404f80290d4a 0x940958feb1c72 0x6740cc406789ca 0xd5402d83b50e0e) (w 0x3941468273055a 0x28c45488a11150e 0x119c57440d5873e 0xa6c31188b11aae)) (q (w 0x18cc2d68bab1d5a 0x221c24c894514aa 0x3540978937024e 0xbb405480d1067a) (w 0x27c0958feb03c2 0x13944a3888500aa 0x1a94033867b1c72 0x131206ec0250052)))) (q (q (q (w 0x251452a85830c66 0x24dc06e80090932 0xcf406a8127025e 0x251c23a80a901a2) (w 0x9401486a5110a 0x19c33d81e109ca 0x4ac7f582ed1c72 0x16b206ec055013e)) (q (w 0x2ba45f386231dba 0x139401282a508ba 0x8e476e40e58c6a 0x6c402480e081d7) (w 0x40fc0db8887186e 0x3b041da8d211162 0xa4352890d01d6 0x9459c80e50056))) (q (q (w 0x964443404989ca 0x3b041c08ed701d7 0x18d402485ad1bce 0x9406e90a101ca) (w 0x12601486a509ca 0xdf41c0833d01d5 0x3f9406a40eb9d82 0x3ac14d8d210092)) (q (w 0x2ce47768937025e 0xa43528885128e 0x19ec0f084e5004a 0x3fac1768e3900ce) (w 0x39402a809f0256 0x2d02024c0dd2142 0x3b4687878f0342 0xbb41ea84d50e9a))))) (q (q (q (q (w 0x181c24340e58a46 0xed41de86b30076 0x343a075cb410aca 0x13d425b87b9072e) (w 0x1e4c3c4874f1472 0x5fc072839301d6 0x242c4a3890d073e 0x148c09382ed110a)) (q (w 0x1a940f08c29128a 0x12ba072c0a3013a 0x3945a884a3093e 0x242c4a3809d0146) (w 0x25142918127110a 0x39635281e11852 0x394068833d01a9 0x3bb4093893702ae))) (q (q (w 0x3748508b390092 0x1a94442894705da 0xac02a809f0052 0x19ec0f084e5004a) (w 0x4ac7f58e3900ce 0x22c44628d748057 0x19ec0f08b410aca 0x4ac7f58e3900ce)) (q (w 0xa4352802b1296 0x3a7403c8a9c8093 0x251461480d1918a 0x24345cf8f270092) (w 0x252c30d84e5004a 0x1e2401486a50056 0x19ec0f081d112f2 0x4ac7f58e3900ce)))) (q (q (q (w 0x34547938f0a8093 0x25c05487ef2142 0x15404f890d09ca 0x252c30d80251c72) (w 0x15601486a50056 0x2e7c2c38f2701a1 0x186c2728025121a 0xa4352802b1296)) (q (w 0x24dc0978048804b 0x19c33d8055004a 0x9671c80290d4a 0xa609f861f1925) (w 0x92015c6371c21 0x3b442c44049867e 0x19e2048a3680ab 0x34620481e30961))) (q (q (w 0x217c4a981e31031 0x3760f081ae81ab 0x396730881510b6 0x24f44a987db1031) (w 0x2712075c94910be 0x65c45340ed893e 0x4460ea81151b26 0xed2092c0a910bd)) (q (w 0x129c1e3412b95aa 0x5ae1508a408263 0x33a44458b971511 0xdf45fc877114ae) (w 0x16b430741a18092 0xd7c1bd8edb05a2 0x1abc35a867f07ae 0x6ce72a86e0835f)))))))) (q (q (q (q (q (q (q (w 0x6de35a8d070061 0x6be39f81af0365 0xc1c18281310f29 0x30da098c6b51b62) (w 0x3b3c10a860700aa 0x1ad40a58153029e 0xf641c083d7060a 0x1561bd8971035e)) (q (w 0xd2459580b915bd 0x3bdc1eb830500aa 0xdec19a858d14c6 0xfac30a40558342) (w 0x6ce35a814f87de 0x3fc1b186ab1cb9 0x2d6c1be8215020e 0x26b2106c3490666))) (q (q (w 0x10ec2c4806f038a 0xd842d68ed915aa 0x1be35a86b10cfe 0xd8c0dc81690429) (w 0x1be1be806f0d56 0xcd42d6843b15bd 0x6cc106826100de 0x15412f8a6305a2)) (q (w 0x4c41ec83d7060a 0x6bc31181af0e7e 0x1be0e6886480ab 0x1560d0805515b9) (w 0x3962098c1a115b9 0x4c20b4c27f170e 0x4c602a809f172e 0x6be02a8c0f013d)))) (q (q (q (w 0x24120d9cd851521 0x18ec81641b9955a 0x2a404c809f0fc2 0x10f413e420d8122) (w 0x9b609984f684bf 0x6c475842738a46 0x9f61d883b512e2 0xc6e1f483eb091d)) (q (w 0x1f8c4268f051fc5 0x1ff44fa88348667 0xcca19ec8210fae 0x1184499433395f2) (w 0x2d4c46d89050d4e 0x27c59c8b971256 0x6cc42a435f9cb6 0xd8e18583d68367))) (q (q (w 0x6ce0ea8b030365 0x1c7c5248a010679 0x165c127433d859a 0xd7c1c9c13107b2) (w 0xe5c25681ae872f 0xd7e0d081af86be 0xdea1cbc771035d 0x1240d743bd8092)) (q (w 0x49c59c81b2878f 0x27c25683c706fa 0xd7c1ec8211072e 0x6ce0d783bd0482) (w 0xe5e5a9835f8c8a 0x3ab41be8ce900c9 0x6bc0d08585120a 0x6bc21781a080cb))))) (q (q (q (q (w 0x2a4c1bd4397872e 0x2e8a1e3c6b50626 0xf1c032830d1b9a 0xe5c19f81b30d6a) (w 0x1961af8b53035e 0x2d620d7c03515dd 0x6ce113822b07da 0x29f2186cba319d2)) (q (w 0x14844d7435f847a 0xf1e05485de872f 0x109e17580971f29 0x10a637d89971649) (w 0x9e2186ce7b0619 0xd6426b8675191e 0xf441ea81650562 0x21bc46b86f08563))) (q (q (w 0xe9402f801f033e 0x744094816702ca 0x1d3c4eb86ef07a2 0x7845a884f50f02) (w 0x279c04f4129825e 0x213c0ec87e4833f 0x19a2027c04f105a 0x18cc6ec442b8cee)) (q (w 0x3760af80dc885f 0x387a223c1b71d05 0x18ec68444518c72 0x115e60c8d3088ab) (w 0x16f2230c3fb1e5d 0x2e645bb44698c56 0xdae0f2836a891f 0x1b4a248c2471049)))) (q (q (q (w 0x8fc58844938c62 0x125e2c18e00847f 0x9e20c2c1db0309 0x79421342798b62) (w 0x12be0f187da884f 0x26620e5c12f0395 0xf2436643fd87fa 0x12c62c28d788793)) (q (w 0xcf206ac0d501d5 0x18dc16d40eb83d6 0x1a3407d41eb8542 0xcf63158e8881f7) (w 0x72a1fbc3f70ac5 0xbac38441cb83ae 0x3d0434a44b7812e 0x3fc0ae44c589ea))) (q (q (w 0x18f405d825481ff 0x135630486b684ab 0xd4c26b80ef0e55 0xe44567816506e2) (w 0x1cd437785270266 0x139651c87c10f02 0x3b9a28ccc2509e9 0x14a6124851f8ba6)) (q (w 0x5f2094c5270251 0x30401f4217842e 0x1516576884a8a57 0xf44220834f04f1) (w 0x265c3a286930d2a 0x25e410e82e305da 0x1b245438d9d0df6 0x9e609f80a92066)))))) (q (q (q (q (q (w 0x6d61ea834f0369 0x2f144bc874507a2 0xb8e09f8b831e7a 0x341a220c2e11ee9) (w 0x6d41b845498c7a 0x1bec4bc86cb0e8a 0x4b461f81cd1e7a 0x4c60988b52836b)) (q (w 0x194388839316a5 0x82444c88348a9b 0x158e0ea8d230b06 0x2e7c2c6c5970d65) (w 0x1aca2d8c93f0c36 0x1943fd849d20f2 0x2d4c09885970422 0x2d4c2c681308b7b))) (q (q (w 0xcfc3b884be8b1b 0x19409882110356 0x16ac6b98380897f 0x26c425f825b0822) (w 0x160c35a806508ea 0x16343118b530262 0x16b41934411804a 0x3b6c33f815705a2)) (q (w 0x25c4358837d06f6 0x18fc2088d2907ae 0x844107806508ea 0x4c45a985970b06) (w 0x24fc0e5896685a3 0xe4c4a5881b107e 0x160c2a68209041e 0xb442de813116a6)))) (q (q (q (w 0x2d7c5b289a08397 0x12ac4cb840312c2 0x1f4c37d8a7b149e 0x1fdc2b18527025e) (w 0x7544a590af1036 0xe4c1088209041e 0x16f416881cb0b62 0x4c42c1854d00ca)) (q (w 0x1dc46a241cb96a6 0x72c04c80a90fbe 0x4c4108854d00ca 0x4c582413187b2) (w 0xb465d180248397 0x30321c9cded1825 0x5a40984411893a 0x191c5d241698476))) (q (q (w 0x5a60b481310bd6 0x1b8472a8b7918ad 0x163c52982871cb2 0x4c42c185370d42) (w 0xf5c5dc8be4897f 0x8e472a83631cb2 0x153609883bd047a 0x219c3708e5518ad)) (q (w 0x158e0988b8702d2 0x39541da84351739 0x9fc34286e10bca 0xf5c2b183bd17be) (w 0x1a822b1c13109d2 0x165c2cd86b70b86 0x9841088bb90d66 0x4c41de83d904fe))))) (q (q (q (q (w 0x2f9462c458d8ac6 0xccc6c280eb1772 0x29d423a81d50422 0x5a4170813109d2) (w 0x1942c6809f097e 0xc72075c24107b2 0x5a4075854d08de 0x16645e940eb8b1a)) (q (w 0x39541ec86e10d0a 0x4c42c6816901d6 0x396a075c3d70ac6 0x325202ac0eb00aa) (w 0x3cb437e8a9b1866 0x4c434283d903aa 0x2e5c470895500ca 0xc760758055013e))) (q (q (w 0xc7437083631b0d 0x15404f8b9712aa 0x3ac032847502d2 0x3ac0d0405587ae) (w 0x1914098405580aa 0x39d4470405580aa 0x7bc6fe881480cb 0x381c56b854681d7)) (q (w 0x193c4f8864a8263 0x7b20b4ccfd0c3a 0x231a0d0c1d50382 0xc9a18ec813025a) (w 0x23aa095c6b50256 0x1c82193c8070736 0x2a0c72b43338402 0xd8e12b8455050e)))) (q (q (q (w 0x172a25fc6b51365 0x353a2a6c5e70c9a 0x12fc0e584010262 0x313c2c386b51bce) (w 0x32cc2884563867e 0x1ac420086650832 0xa3a2c6c1b70d6a 0x158c1fa83ed07d2)) (q (w 0xcfc0aa8c4f0b06 0x1a64288428f8686 0xfb41f48247076e 0x12fc20045638d6a) (w 0xa3c4018563097f 0xcfc62786b502aa 0x16426c428f8686 0x42a402c821689b3))) (q (q (w 0x395435a8fb5015e 0x19a46da815b004e 0x1ad440183430b0e 0x1bdc0ad848f0a7e) (w 0x85e2c1828f004e 0x3ed40578a8d09b1 0xfb428389f902e2 0x200c29f815b042e)) (q (w 0x9c62786b50dee 0x36f2057c583051e 0x1ad400a86b3057a 0x56c2c18027036e) (w 0xfa474f89ce842f 0x56c10b89f907ea 0x2bc14781b70d6a 0x1ad4147802706c6))))))) (q (q (q (q (q (q (w 0xa1c68f40af8b06 0xa7c10b828f88aa 0x160c057888b004e 0xe2c3f942178686) (w 0xd8e488817111ee 0xd8c1338419097d 0x3ac0e689790e8a 0x56c7da8299151e)) (q (w 0x222c4888c4f0d6a 0x85c40a812d0686 0x2bc42d833f1192 0xf6408840eb8b06) (w 0x160c04f903303aa 0xa7c1474111836e 0xdc43998a490222 0x3ac37b89590722))) (q (q (w 0x85c40a8123025a 0x216c49588c91116 0x313c2c18587015e 0x2be1a1833f064a) (w 0x20e40fc853101b9 0x20540968ecb2066 0xf5c47b40dd90b6 0xdb4166838b05c2)) (q (w 0x1bec37e86cb0e3a 0x2054054812d01ba 0x216c4a2892b1192 0xc9451f903281bb) (w 0x712075c12d03c6 0x3614419817f0112 0x29245018ecb039a 0x3ac494840b0e66)))) (q (q (q (w 0x9040db8587025a 0x3ae0f186b50b9e 0x1c74167828d0d45 0x3f4c41441118dfa) (w 0x8340888d23039e 0x78c07588c3118e 0x90419f81b70b0e 0xed2075c6b50b9e)) (q (w 0xadc0fc820d9922 0x7540e740898112 0x2240e281c702fe 0x7bc69187fc8113) (w 0x203c05481110112 0x240db80eb1026 0x3741a18c4f0246 0x173c120825d02b6))) (q (q (w 0x9c04f86b5084a 0xc9419f80af1f4e 0x22608285870b06 0x1a8a057cea30d65) (w 0xecc35a8ad50536 0x17242e7828317de 0x1ad4044866f0a0a 0x64446d40898b0e)) (q (w 0x2fba06ec8551252 0x17242e782831162 0x6dc35a866f0a0a 0xa743118a6681d7) (w 0x56c1f682650692 0x13041a285cf04b6 0x1ad404480eb0a0a 0xddc61a858c8223))))) (q (q (q (q (w 0x1ad431386291d02 0x6dc33b86b30472 0xe0428585ce838b 0x1ad40e2815b04b6) (w 0x44433480eb189e 0x32f41c8894e838b 0x3e9423d86a91fda 0x24405f80e903aa)) (q (w 0x3a1c6268e6708d6 0x4142f38289050e 0x56c14481791eb2 0x172c33b8e85064a) (w 0x3a1462e84011af6 0x161c35a85cf0a02 0x2c62781b70b06 0x34f408481030022))) (q (q (w 0x19a40758089038a 0x30f424440bf8222 0x95c15386a282f3 0x35ec2c641ef8472) (w 0x2fc0bc81ef02b6 0x313c0db85870cee 0x4240088e850cd2 0x22408881c51a7a)) (q (w 0x1264606408981d6 0x13041a1866e817f 0x48c0818be881d7 0x4460c388288207) (w 0x3332091c34d0e51 0x5e64aa8959130a 0x21920e2c6cf1201 0x21e445d41ef8a8a)))) (q (q (q (w 0x23f41c68968842f 0x3acc4324265919e 0x161c5fe428390be 0xcf214ec58315ba) (w 0x161c14e816982d2 0x6dc7c4429f8d6a 0x24041a3881e856f 0x1ac21a3c8d312d2)) (q (w 0x4c40134349836e 0x1ad42c3829f0b06 0xa7c0758ef886c7 0x25a44c48b1a86db) (w 0xdde054834b039e 0x21f446181b5101d 0x2efc6c18377125a 0x6d4098809e836b))) (q (q (w 0xff410c4377873e 0x86611c86250802 0x86407283771b29 0xecc0bf86b3033a) (w 0x14aa10cc3b1051a 0xa1617f827f050a 0xf5a1bbc44f1781 0x8641ec8205050a)) (q (w 0x40c1b68a570466 0x6dc2c186b506c6 0xa7c0758587189e 0x141428383ed056e) (w 0x19941be83490cca 0xdda10cc5070692 0xd2c4aa4285989e 0x206a1a4c85b1256)))))) (q (q (q (q (q (w 0x218449888cf1fb2 0x6846c183490792 0x5a4095828d075e 0x27c2e886b30c2e) (w 0xf5c16e828b177e 0x161c0db85830d6a 0x40c15b866f064a 0xb40198039189e)) (q (w 0x8645ac836302aa 0x1aca0b4c29f01d6 0x3c28581b7050a 0x2d641b18155005a) (w 0x5a4143829f01d6 0x1ad4098402d8432 0x2eba0b4c29f0b0e 0x313c095862118be))) (q (q (w 0x1acc1f4829f0b0e 0xb4288866f036e 0x156c6f9402d8432 0x2efc1a381b51b9e) (w 0x217c57e8864836b 0x38c047819d036a 0x360c0df834915be 0x8e45df81a10516)) (q (w 0xa941eb809f004e 0x2a64095828d075e 0x145c1cf85870d6a 0x2d643348671064a) (w 0x19bc0db8089053e 0x11241fd810309f6 0x5a401385550896 0xb42c182b7189e)))) (q (q (q (w 0x1d147888d828113 0xb2c18889a50342 0xebc01f80910182 0x9c095828d175e) (w 0x328413f82e1013e 0xfd41fd844b0112 0x5a401381030aaa 0x140c280866f16b2)) (q (w 0x6dc2c1802d09f6 0xadc14f8587189e 0x226458815a805b 0xb404480af0395) (w 0xb60db8587053e 0x1ac308846b08bd 0x6dc458406b857e 0x3d72044c02d1d52))) (q (q (w 0x94c63840af9346 0xc0c1f78c4481c7 0x22646280888207 0x203c49a88af1c89) (w 0x24c20b4c92f1262 0xa720d0c8610152 0x198c5d340898112 0x6dc04486b10d66)) (q (w 0x82c798402d805a 0x6d60a481128113 0xb60db8cbf0059 0x1e320dbc8a105bd) (w 0xae430a41bf96e2 0x119c0ac41cb8c1a 0x168c35a85a50c1a 0x8662b7893082b3))))) (q (q (q (q (w 0xa16466813f10bd 0xedc61b8a1f1b5d 0x294a145c0250cee 0xedc646829d8a82) (w 0xa2c1fd80250cee 0x9433b83b71f52 0xa7e1fc85ba8517 0xade087810d1419)) (q (w 0x11ec0fd8f2b00c9 0xa2c7c44065965a 0x383c14241fb804a 0x34e427a84f31b1e) (w 0x38bc49a428b89e6 0x37ba15fc499125e 0x1e745e6434783f6 0x2edc2a143499c5e))) (q (q (w 0x23ec47e8987117a 0x370a1a5cbbf1202 0x921b1c2fb0602 0x60c64c436d8672) (w 0x161443d8bff1f7e 0xdde60084968307 0xebe204813f1651 0x921e4cbe50049)) (q (w 0xce42ee43f98062 0x2a3408d8ef88673 0x921fecc6502fa 0x1aac3138a9d0ada) (w 0xff402b844d0c96 0x1ad4170818511be 0x23d424e894b0132 0x3a7442c8929106e)))) (q (q (q (w 0x15cc2c1849d1296 0x161449485950b2e 0x102e4868a1f0af6 0xf4c1df83fd11bd) (w 0xefe41e88f5106e 0xff60e8812702f5 0x1a4047823d18c9 0xefc17080e701d2)) (q (w 0x15cc1fe89790e8a 0x21642ca85970aee 0x1fbc029857b107a 0x1a64868a1f0816) (w 0xc9419a89fd1fd9 0x9433f866d0672 0x1d144a78241144a 0xefc2c784c305be))) (q (q (w 0xc0454e801100da 0x22b415d8e6305c2 0x24405480e101ce 0x102c3f7805300d2) (w 0x24a448688f5143e 0x160c2c286b510b2 0x165c2bb85730af6 0x35c1d840698b2a)) (q (w 0x19b4012406d876a 0x2a3408d84c3011f 0x160c0be8c6506c2 0x16542cb85730af6) (w 0xac19e831e81af 0x6c04c818511b2 0x641f588ef120a 0xb841f7800f002a))))))))) (q (q (q (q (q (q (q (q (w 0x1f8c24e88e8830b 0xc7e4778a1e8577 0xce62bd8831143d 0xaea1dfc8d9143d) (w 0x236c1df844d00a6 0x287a15dc0d70b0a 0x161435a8651030a 0x61619c8e2d0aee)) (q (w 0xaee03486a90575 0x2a3482981b30345 0x640cc83b50766 0x160c0238a1f002a) (w 0x16542cb85730af6 0x1a603480d70576 0xa240c2849d1cfd 0x6448280590036))) (q (q (w 0x15cc2c2800f002a 0x35c0348a1f0aee 0x8dc11a90b28037 0x3b145458cb080b3) (w 0x348415c85af0d42 0x16542cb857719d2 0x15c0268059089a 0x35c15d801b07ea)) (q (w 0x33a40bb40698af6 0x15ec02c80690236 0xfd415d85950b2e 0x35c00d804d00ae) (w 0x3ab40ae85ae80b3 0x1a611e8ef9151a 0x1f42d782d102b9 0x4403490b30532)))) (q (q (q (w 0x15dc2cb83f5009a 0x15ec02b85830ae6 0x16406b82bb0036 0x37b461c401b94ea) (w 0x27c57e885e809b 0x15cc52180e316c6 0x219472485270aee 0x1ffc42788530a3a)) (q (w 0x160c42b801b03da 0x13da02bc57b0952 0x1ffc42b852709ca 0x29ba02cc84b0886) (w 0x34e402c40698bea 0x15c724839f16c6 0x7b42ca806910ca 0x19542bd801b0952))) (q (q (w 0x16142c1885710a6 0x1ac16040579c5a 0x188c5c8829b00f2 0x392402cc5850d6a) (w 0x160c01280571362 0x160c02c89b080af 0x2aec3084059804a 0xdf45e18157052e)) (q (w 0x16ac31186af0cc6 0xd1c214847a80d3 0x1a43388443039a 0x1ad431181590d5e) (w 0x7b42ca85970b0a 0x944d8801b0952 0x16402685831e72 0x56202cc57b00ae))))) (q (q (q (q (w 0x161435a862300d2 0x2efc2c189b10b2e 0x6c012859514a6 0x195a02cc0590952) (w 0x3d3c33640698af6 0x1ae01285730b06 0x2d2a03cc25306f5 0xd1c23d84a50a4e)) (q (w 0x16ac03c809f00fb 0x3ce403586ab02b2 0x7b42cb858500d2 0x160c2bd801b0952) (w 0x12b42ca802500ae 0x3ce2034c059118a 0x96c541406b80fa 0x16401286b516c6))) (q (q (w 0x149c097806680f3 0x1e41a3847b094a 0x1a419f8f39009a 0x6c25481ed0b06) (w 0x12b401280570af6 0x1312033c059118a 0x3c445c1852705e2 0x3fb41a3847b0d52)) (q (w 0x28cc3a28641165a 0x1bec4bc8c0d132e 0x15ec0f6804d0db2 0x12c462826f00ae) (w 0x12a400d8bbf0886 0x164529858300ce 0xac2034c595004a 0x10246eb8405111e)))) (q (q (q (w 0x16cc5928a370d2e 0x1e63e4874d0a4e 0x234c0b78bf7013d 0x1e4492890112d2) (w 0x67a03ec74d0096 0x2034404881b02de 0x2d8c2d58c3481af 0x16540128a530d6a)) (q (w 0x1f208dc059118a 0xd2a03ec1cd1e6e 0x42bc67f809f13ce 0x1d3406b807d02fe) (w 0x27a03ecbbf0096 0x734819817f19fe 0x1a408d807d1492 0x231425680670886))) (q (q (w 0x195402b805914a6 0x16542c18585004a 0x15ec00d84a903da 0x1662ff802480af) (w 0x160c012867f0ad9 0x1bac03c406780ae 0x1bec524834708f6 0x2efc724804d0db2)) (q (w 0x1a679c81ed0886 0xd1c23d8527182d 0x19b42558e49009a 0x19fc79c81ed066a) (w 0x1e40348b5c80f3 0xedc5b1858f0caa 0x15ec2c185850cfe 0x15c254801b0b2a)))))) (q (q (q (q (q (w 0xd1a00dc02500ce 0x1d6c47540578736 0x3e243388b251086 0x15c1e88a810d62) (w 0x1d1437d89970036 0x160c79c8b5712f2 0x9202bc1ed009a 0x2cb402b80678caa)) (q (w 0x2924278405788f6 0x244054816080d3 0x76c47740798d6a 0x1f60278b6b1062) (w 0x12b45b581ab1819 0x15c3a886210036 0x1e202bc01b0d66 0x1e64d882b9057a))) (q (q (w 0x6c359861b00ad 0xaf41eb40579c92 0x15a06bc01b0d66 0x3d64035411b87ae) (w 0x12b41ec81d5041e 0xbfc189827f013e 0x1acc06b89b10236 0x6c65f8e851c92)) (q (w 0x15e02b80550b06 0x16ac743825704a1 0x15c358406b8d6a 0x70202bc0250036) (w 0xfc454e86b106c2 0x1fbc0488207206e 0x2f643de81d1013e 0x231c02a88f503c2)))) (q (q (q (w 0x1ad40bf80dd0322 0x160c79c801b0b0a 0x40dc04f40d780ae 0x24445e8da30fca) (w 0x46c03c86b28237 0x309c0ea83d911e2 0x35c1628b5703a6 0x3ce42c286b5025e)) (q (w 0x6c0128cbf0b06 0xd1c23d8b0b1c92 0x160c79c801b165a 0x22c203cc05709d2) (w 0x188414e40d78036 0x321a0abc01b17b6 0x2e3c25241598036 0x2c9429387c11472))) (q (q (w 0x3ce4256878308f6 0x2fd452141618b06 0x2b9c0b041778c36 0x55c0ac8177158e) (w 0x35c4d883651d0a 0x15c274801b197e 0x160c79c80791986 0x27c4f686c882c3)) (q (w 0x20ec7ac824104ae 0x4142d58d1d00d6 0x5640bb84ad02c2 0x35c4d88157158e) (w 0x161465f84e91d0a 0x330c1b280570036 0x942c18f3900f2 0x2c2c2af82c480d7))))) (q (q (q (q (w 0x263447583270a32 0x3ce400d88d503f6 0x3c1446f884d100e 0x15c274858300d6) (w 0x351430d841080af 0x6c359858516ba 0x18843a88b6a80d7 0x1acc03580570036)) (q (w 0x1cb446340578036 0x1e63b9808680d7 0x1c92043ca530049 0x55e0128677076e) (w 0x46a0accb6b1035 0x4440e7411b8dfe 0x12c819813f0e76 0x3c7413241118152))) (q (q (w 0x157c034416187a2 0x46c0e740698aba 0xa208dc84f1122 0x27a0c2c4790aba) (w 0x6460488da30a8e 0x21840828e3110bd 0x25e454d811110ca 0x5860b087450e96)) (q (w 0x67e43081db107d 0x13c03e885316d5 0x17b44d0407d83da 0x74a0d1c403130e) (w 0x275c51984f90abe 0x20220d5c76f0ed2 0x114c3f2885d16d6 0x4fc0d58479093a)))) (q (q (q (w 0x7470d8ba9117a 0x213c2c188f30016 0x23c443988f911ea 0x23bc20084310b0a) (w 0xcfc186837c8383 0x1dac0c288bd04a3 0x1f40c3811b0dfa 0x68c0e08367105a)) (q (w 0x18840c888fd0802 0x19c435986b50c36 0x1ac433f80790cfa 0x23bc47a884f00ae) (w 0x23cc012858511e2 0x55c48085830036 0x6161888efa8237 0x241431283131d41))) (q (q (w 0x1acc2c286b5095a 0x1ac433f80790cfa 0x64600d8057004a 0x68e1d886631951) (w 0x336409f85e11461 0xf640ea8dc100aa 0x27c6c281a3051a 0x644274824f0e72)) (q (w 0x1ad402a804b030a 0x19fc03c85830b0a 0x6c02b80250d62 0x7bc07b8c1480f3) (w 0x414430885f0f66 0xcfc32b40f790ca 0x233c1248278830b 0xb3c1e582ed12d2))))))) (q (q (q (q (q (q (w 0x44437e871d0596 0x2a40c2804b02c2 0x12b42c1807d01ee 0xb8c2af802880fb) (w 0x256c4498265119e 0x44620480a91296 0x28c42e9813f11a5 0x2a408882ed13ca)) (q (w 0x172c01e83668223 0x174414282471342 0x1ad417689e51462 0x99413c88ce82c3) (w 0xe7c088816112d2 0x1fda088c0a9033a 0x34920acc91d02b2 0x145c248828b00d2))) (q (q (w 0x269451987af0b4a 0xb2c2e8871b0e3e 0x7840ac82ed13ca 0x2a408881d503ca) (w 0x12c25685850d6a 0x75456640698b06 0x218407b885f05da 0x160c0348865020a)) (q (w 0xa8404f807d0c0a 0x186c310828d054a 0x1ac433880790236 0x55c01286b30c2e) (w 0x3052034c01b00ae 0x1f4034833f08b6 0xa941508605013e 0x185c0ab8583051a)))) (q (q (q (w 0x15c01286b10ce2 0x188430d80790236 0x4aa034c01b0d66 0x161403483b10cc6) (w 0x9400d86b100ae 0x149c3ff401b81ae 0x1c2c371405790ca 0xd440208117081e)) (q (w 0x1bac0b28167099e 0x7443e986fb01fa 0x1bac0b340418a4e 0x74402086fb0042) (w 0xe44293812d197a 0x5bc150814e8083 0xffc21640698c6e 0x12ec299850e80f3))) (q (q (w 0x115c62e407d805a 0x16ac01684191c9a 0x9ac01340d78c66 0x6c2ce40f78d6a) (w 0x41621f846c81fb 0x4460a4814d10e9 0x2cb208dc6331ba9 0x1622095c8bd0706)) (q (w 0x53e05d81498036 0x23dc01384af1011 0x23d4427814f0036 0x4149414f91e6) (w 0xaac36086c30e26 0xdcc166834d04ea 0x1bf4365871d06ea 0x2b620abc1d30df6))))) (q (q (q (q (w 0x29241b981d3069a 0xeb438d871f0d96 0x55a0acc249059e 0x4fc124815913be) (w 0x2cb435481af117a 0x23b447c86550122 0x23d4427801d10e6 0xdc08d88fb11e6)) (q (w 0x25d20abc09f006a 0x396c0ab41618ac2 0xb472d414f829e 0x74a0b7c14f02af) (w 0x1aa4524815913be 0x4b41b98733165a 0x23d44768249158e 0x5bc04f812b1012))) (q (q (w 0x23ec00e86550122 0x144c29b8cd7109e 0x46c0a7802d0066 0x360a00ec035006e) (w 0x304069812b9d3a 0x4aa069c01d02de 0x20b406981c301b2 0x23d4427817f030e)) (q (w 0xc40b780c1003a 0x1d5c74e40c1829e 0x73c37e8e030e3a 0x7447b884f0122) (w 0x23ec0d788bd0492 0x27c01a80370236 0x380a060c0c102de 0x118429f88f71ed2)))) (q (q (q (w 0xcc28980c101ca 0xdc08d801d005a 0xd6596814f006a 0x129c33c8ca111f9) (w 0xd405a87e511de 0xb4289801d11ee 0x7601b8033029e 0x289a01ac9f919c9)) (q (w 0x9244808bbf1356 0x2cb401a809f0cee 0x19c445e801d11de 0x44469d81510cda) (w 0x130447d88ef024e 0x410a01bc01d10ea 0x1e9436882cf051a 0x92427585bf0802))) (q (q (w 0x27c089866d0b4e 0xd44fc80eb117a 0x120c23e8b2d17a2 0x145469f84030826) (w 0x24443a84c1006e 0x23ec016801d11de 0x18d4503896e806f 0x30603a80730162)) (q (w 0x30a447b861b1bb5 0x2f44c580750c22 0x1d631a8157003a 0x240205ec02d173d) (w 0x2f447e89bf056e 0x169c33885170806 0x2774336850f0a2a 0xdc086810f020e)))))) (q (q (q (q (q (w 0x7403a80b110ea 0xcf201bc8fb005a 0x1d6315861b185a 0xf5a058c02d0049) (w 0x79443040bd970e 0x1002069c8fd0fee 0x2ec206ccd011c9a 0x154072410d8c72)) (q (w 0x1542c280828223 0x44e02a8b2c8107 0x20c095cbd10049 0x1a6a041c113013e) (w 0x44c43a80830176 0x25c2ef408380aa 0x1546c9411385d6 0x1fdc04b8860829f))) (q (q (w 0x55e0198ab682a3 0x1f643ea84af0fe1 0x920acc7ed0fde 0x3afc012416f8236) (w 0x207c0f08864830b 0x68e2c38b388323 0x161c4f98785199d 0x75402380b50842)) (q (w 0x47c20b854e8383 0x9642388bc7007e 0x4543a9839d001a 0x53c05a80470382) (w 0x52c0fd805503aa 0x11ec4f08026807f 0x388a08fc3470736 0x34dc6428027029e)))) (q (q (q (w 0x20c2c2862f03f6 0x2fe20a7c0090016 0x53c4e141c1866a 0x47c30d88c50382) (w 0xb40c28083068e 0x240128b9f0b0a 0x43425240838016 0x20c60685d10ba6)) (q (w 0xfc088410d868e 0x149c60189e6807f 0xf41c041118736 0x129c6a280b5091a) (w 0x18d40ab8c2915ba 0x3d8201ec083181a 0x279c1ea809f05c2 0x148434b87cb0e9e))) (q (q (w 0x47c01f8add1e72 0x43401e8585005a 0x946068347165a 0x61431a808300aa) (w 0x253c2578864807b 0x20e5d08a28807f 0x436012803d04a1 0x1c3c012834106f9)) (q (w 0x10ba08fc10d007a 0x44425285d104b6 0x39423d8bd71c8a 0x161401680271e72) (w 0x2cb41a3802503f6 0x44604f8055021a 0x72c30d8c0d1306 0x434584843b0c1a))))) (q (q (q (q (w 0x47c22e8635004a 0x30344e58348829f 0x30430886170c36 0x18d41a38c9d00e6) (w 0x29ac04f84a508ba 0xd1c01e80fb15ba 0x16ac2d3811f00aa 0x1ce0868025029e)) (q (w 0xe6c72290631819 0x18d404f802708f6 0x3ce42c28add0a42 0x3061a38025005a) (w 0x184415e8c490025 0x2e481c82a305b6 0x161456e84df0182 0x53c2d584a500e6))) (q (q (w 0x94596863508ba 0x4e0868055023e 0xb841208d2f1c5d 0x10ec16d82df0b4e) (w 0x174c31a80b90546 0x237c1d28b5680e7 0x12bc0418b0b023f 0x19b423d86710d56)) (q (w 0x1c3c084810b028e 0x4c01e861700e6 0xb479c8e49068e 0x2b7426f80c1004a) (w 0x1540868b2d0b0a 0x20c2f8811e80e7 0x11ec338839b095e 0x34ec08581470cda)))) (q (q (q (w 0x9402a8b2d0e1e 0xd1c79c8add0a42 0x47e22e8cd28213 0xf403989c90212) (w 0x9401686350026 0x2b7426f80c11c92 0x1540868b2d0b0a 0x47e31a811e80e7)) (q (w 0x19b4081867f002d 0x1c3c69d810b0cde 0x34dc30d89c9023e 0x12940608073181a) (w 0x945968013007a 0x161456e84df0c6a 0x3a72039c055021a 0x16ac77a8b890bca))) (q (q (w 0x117408440c19f5a 0x4c01e89c9189a 0x137c724802d0c6a 0x303402a858515ba) (w 0x43401280730182 0x94c6408f7a8207 0x40c31189b10222 0x16ac7d680c1181a)) (q (w 0x94086802d00e6 0x2c3c27c40738c6a 0x19a417684ab0c86 0x3d642e88f39013e) (w 0x10bc6a98ced0806 0x96c640811b1506 0x49c2d58fad1386 0x9402a8b2d0026)))))))) (q (q (q (q (q (w 0x303431186170c6a 0x2b72060c10d0c36 0x304081c0fb1852 0x1cc0868347007a) (w 0x42631a8bdc8183 0x4341a3803d0205 0x34ec6db407380e6 0x16ac626845d0e1e)) (q (w 0x18d406089c900e6 0x4c086803d004a 0x2405c8d048027 0x14e42c18e26807b) (w 0x30600d835a80e7 0x40e22682890bf9 0x1682086c01b0b45 0xb435b41118036))) (q (q (w 0x193c16982a68237 0x331422c861d08d2 0x18ec47f411f8c5e 0x20547738958829f) (w 0x102479c41c19192 0x2e605c87968397 0x442123c20706ed 0x76479f42518af6)) (q (w 0x336066816684a7 0x33a12cc69d17fd 0x9f41ec4045808a 0x154150802b14fa) (w 0x96e2328618819f 0x9b2137c39106e5 0x17c0c9426d8a4e 0x9e631e8a5a8327)))) (q (q (q (w 0x9f637d8a330eb1 0x2252142c6490925 0x18cc6e9428987f6 0xa5e5dd8c048517) (w 0x14bc29a880d1971 0x139c26d866c8533 0xa8e2bd859e853b 0x12c2158c2990b39)) (q (w 0x2c545e881551d32 0x940188413153e 0xa642c1880d143e 0xa662c182b108f6) (w 0x186c6318b350aa5 0xade2e288148563 0xaee3f080991185 0xbfc17c84370bb5))) (q (q (w 0xfac01542c187ae 0xb542e342c587de 0xb141508637036e 0x52472d42d38b5a) (w 0x3484067860305a6 0xb0435782a10762 0xf5c17f85db13ee 0x33c14a835e819f)) (q (w 0xd7a067c0550582 0xf5a14dc0550536 0x2ee41eb42b5856a 0x1d02160c2390d66) (w 0x84416081b11d62 0xad41da83b107b2 0x8466b2829b019e 0x198c2c084670c25))))) (q (q (w 0xb0435781b10cfa 0xf5c6b2830b057a 0xed41ec8211019e 0x6c614d82b50762) (w 0x94322841d0179 0x28c45598b60817b 0x3e6428f87f48423 0x54404b87d50ff6)) (w 0x2a3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,14794586003383372562438),(6,98967590600839),(9,1695927),(11,98967590600851),(13,1843423),(14,1094480272164970560),(18,242),(19,123160269013145),(20,26297162157928485549760526),(21,124258371461295),(22,16309280983),(24,133605495595214),(26,73449401720558669591036038),(27,73450730012250360981348416),(30,8486434621845811880075),(31,1116958684795822105),(32,1349333934173743100870158449731975586219433998),(33,9740205157030922625030),(34,370271081194294296269087961412092477669382),(36,12550856883),(37,14362787926),(38,102265050619931),(39,105563586428961),(42,1581239),(43,1116976276444995614),(44,14362828981),(49,136905372786861),(50,1008911882130751521),(51,115),(52,11806758476516061282336),(53,837769589873172507),(54,102815746982031),(55,10552654568842296770582),(56,16376406221),(57,123709487783969),(58,132506319560910),(59,8965991420967171367046),(60,75264524601570973042974914),(62,1094492921246458006),(63,1085481323140030609),(65,4543789635498434097596882393235481),(67,2040024),(68,106114617385105),(71,16376283314),(79,1425454),(86,1582191371073917348503010435743750),(87,532375879267571227156150378632),(88,1827031),(92,74961038556363733322481784),(94,2040001),(95,131953878376527),(96,123708078497937),(97,117659959230615),(102,693273020434100506016427982865),(103,117660697714863),(104,255044967790932804961032200217),(105,1080969473349779489),(106,1035951073960067174),(107,1094501717474091146),(108,1094501717608333506),(109,14362001441),(110,113262180548635),(111,19647110820264355939172374),(113,1094477526070583465),(114,123158188458017),(117,1094498968694907027),(118,3813581253694423748267124231403134580783398918),(121,1040450275608486038),(123,569520126145240954462455267481),(125,8486502173637977514081),(126,15101296856),(127,963870385950072966),(128,133605092925618),(129,136355549880457),(130,16617236399591422518548664261655207942),(132,129757271941259),(134,15101264032),(136,15101296800),(137,8782530966338704681682979587874833),(138,123158188490785),(141,16309403863),(143,8892330556458492444810),(145,282270278373169389826809610246),(146,1035883994690215951),(148,3772827794972758805009603550765081),(149,14899699895),(152,8781668105863780753577),(161,7969754639999511502998),(162,118477903405421912725274630),(164,14967029966),(167,1040455772025577647),(168,337599989490849368190533000204597848170511),(171,1071978770997633159),(172,1008923974476890128),(173,98968060395688),(176,225331384312119664761597247502),(180,41210936217151951820151936521968410656),(181,129757540212911),(182,65287897906425678936473735),(183,15503769766),(184,8781523983528879317165),(187,8966203111041788297385),(188,7626800101776549316084055187292256),(192,240186664156269352916145717279),(193,8301967174510170022033),(194,12550856839),(200,1116976278525190177),(201,282277532887434866873424109583),(207,1080949679992610849),(208,1080977167783157775),(209,1761487),(212,958573),(213,101250895091998261088796686),(215,1094477526070321287),(216,117660697714861),(217,73449143448125039587704966),(218,64987511238522682488291475),(219,589322027769149009063056818322),(220,130856783470670),(223,1008912429671907361),(224,614085966046746482738434072614),(226,1117015865776078881),(229,963872581751529543),(245,102816149790862),(246,105563586494497),(247,1116998272918429726),(250,1121529909959033000),(252,123155504037921),(253,249),(254,108202698242195238399959087),(262,10552379876752817905678),(264,3792949261791763450687928714575886),(267,9150449853955188408377),(268,8855473096552094556231),(269,80273610948643),(272,113643491624268673533354039),(274,5030631864864080928423537819074694),(275,873792345753075846),(276,873796743799586950),(277,124804368777350),(278,8264983604474263158880),(280,14905419600110310195234),(281,873791246241448070),(282,873793445264703622),(283,873797843311214726),(287,8781460923237484789902),(290,14412967397604026600971711826637241687059987329807450839924758),(291,8302034750497094869137),(295,1974492),(296,15100805277),(297,10551749296388726538257),(298,932341891634372743),(300,596759038323855109036321407136),(301,4021840596621674741794),(303,36271648864092855810228258),(305,1040445325121503367),(306,9150666030035837517881),(307,71939609680754869359984774),(308,122609439457433),(309,71939572589096243238879400),(310,12618117929805699014681),(311,11437526291493953937430),(312,1004408831453962393),(313,12618009843414642122777),(315,846853145309220564801958363154),(316,999912930018713745),(317,72846008424622220022054944),(318,710649521827362040149130797078),(321,113648177664727395913367582),(322,72846525437937515333279914),(324,1117025214712824013),(325,8966158068998334627974),(327,1040455770481967273),(329,1342104577746755594),(331,37389040621112961057292433151171690543),(332,123709487775768),(334,133605495578802),(335,31435871780642546117820438),(337,1013431976445870237),(339,837765199746654346),(344,1117025213303406744),(347,1008889883777048600),(348,130304208887976),(349,7600878292668978028559),(351,911198830801286066893874798640),(354,13087760559),(355,68611004897670781668360230),(360,12550856874),(363,55012618834602977764950150),(364,34154552728566677006180377),(371,299605367821352953635194265625),(372,13577348635934796931113),(377,11806461178465904492561),(395,133606166577325),(397,1071978770997993614),(398,819738701105192983),(399,1013431425616576576),(400,8596943934656338837640),(401,2398324455051618361358),(404,11437274089914821189654),(407,11289920815357093109778),(408,16174932144),(409,869290946961055897),(411,596759038729228565059130023968),(412,123709890822172),(418,837769598330101906),(419,1523832),(420,36574175493948582075613232),(427,7626485626920758319577906935300162),(433,810745251450986526),(436,8891875632415135694880),(437,2398328957002448101393),(438,12550840499),(444,1035933474257379361),(447,7084207325725359611937),(457,837755294678491163),(459,113643491678320666228826199),(465,34155069282443334821085215),(470,31131869222130632009891854),(471,257522661221303457866307723295),(475,16376553667),(476,2312442301262406305528384630046738),(478,12550856870),(483,71946493708433412669367604883407241247),(484,2040044),(486,792700061917962330),(493,1094498968627798197),(494,106114617516192),(504,8117346603139205382289),(505,1121530462735114434),(507,136355616759977),(508,14832820430),(518,12027664488512367419398),(526,16712098023),(531,31132238202052500856758289),(533,136905506963666),(535,133606233923750),(538,10470252679),(544,1071952929722081295),(545,117659959230487),(547,1099011914909606109),(552,1040445325188653191),(554,1044962122311000233),(559,113263389532298),(560,999917328266371207),(566,16617236399593237087901235419493253126),(567,15101075601),(569,8117382631936224346265),(571,16174817425),(573,12483493912),(578,1017930077911449794),(579,113813011087502),(585,72846377850447738093035690),(586,1013431974969450649),(592,1445780281935847462),(594,15436562534),(599,436899197472727065),(603,19647258389713345988214801),(604,36572404367797585294180384),(606,999917329071677587),(609,117661972979858),(611,136905372664009),(612,160950038534037874867708354574),(617,8892407117098240786566),(618,15235530923),(623,105565599309857),(625,596759038729228565059130032160),(626,849263441162063704976221536281),(628,15101075613),(638,8781627578416547618958),(652,66495384587235043788128278),(658,71939646596776408078729384),(660,36574175471421784959868953),(669,1597499),(672,1121520016837673154),(675,102816082632846),(676,14430101679),(678,8892402629997194133673),(693,7158178974345475604614),(696,247616118703174372530829410332),(698,1013431425616593053),(700,19647110820264355939172366),(711,16711876789),(724,23757471843),(726,16242229475),(727,66800678679076634308558996),(736,29319808829440772280672285),(749,102816418201768),(751,71946493676246668789299004826024402958),(752,1581105),(754,98967926169768),(760,86744892178370621763682336),(765,74961998034765641493454996),(767,133605025603765),(802,16712081601),(803,16712098024),(816,1121529914053107933),(825,13872496542212319518776),(828,122059683897542),(835,134156727795883),(836,931005871429744064899861381174),(860,14351864145614343323654),(861,8781650092014221738119),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,2312442300355490579888528234397714),(866,14942159955973048975366),(867,15089733908562725388294),(868,195611453197918226425913270294),(869,3449143),(872,3547439),(875,3318025),(878,999917328870269063),(879,3481873),(882,3318037),(883,9150404801458388541468),(885,3449113),(886,3514649),(887,3547417),(889,188022327369750),(890,3416349),(897,123709823844567),(898,14647165183078376472610),(899,247606446115881701997610811420),(903,102264380407942),(905,3186987),(908,133603213631638),(910,3481903),(913,3186995),(916,282270278373146871828672757766),(922,3547447),(925,963870381855465495),(929,80273610948709),(931,9150670554528199803074),(935,3547457),(936,1597626),(938,9150512907648506642489),(942,3318099),(944,80273610948638),(945,93698650647388621143105574),(947,3383631),(949,3481935),(950,1099008066551611586),(954,1035908187906162790),(955,1080977172749623354),(956,66498483964537087903039633),(957,284755528881373903497283764246),(959,3514711),(961,16643981371),(966,123155772473377),(967,3514721),(968,1080944184179867760),(971,1116972981198831736),(975,3449191),(976,1008906376451637281),(980,9187491980682326179997),(981,102816082608270),(982,19647258430245742634549270),(984,3088753),(988,122406174417886809864421391),(989,222109201236019),(990,10551893412126692392977),(991,9150422813660022513722),(993,123709823844559),(994,27112915043),(995,74962293218733706215751874),(998,255039526444008785631066185753),(999,9150675064176080535726),(1000,68010268685079400624136345),(1006,8855405529915917942896),(1012,132505983885485),(1017,6490960391267036498490452380942368),(1024,684627416971264024),(1041,1612416774937829414),(1043,1121515617918664857),(1059,8265105217604838694970),(1060,12618090910408166268950),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1087,927821796849270862),(1088,1080966172666748955),(1089,11142342363015744405542),(1091,80273610948698),(1093,1008886590141939808),(1094,1896081970556502072),(1096,86441553801710807428620317),(1102,133605831123122),(1105,11437823592292419944470),(1114,6288141257870824840332470433357874),(1116,124259780747437),(1134,1818670),(1162,136905372786869),(1207,1080969473349263407),(1209,1117015866715603057),(1211,3383655),(1212,3383583),(1215,132504104575136),(1216,1364647868610920486),(1218,9150621011627119288416),(1222,9150422813659485626426),(1224,2941215),(1226,123709487841433),(1227,3449209),(1230,1071975473000079495),(1231,8264979067335235330075),(1233,977399330331181209),(1234,3383599),(1237,864757655955890240),(1240,1094492369276207272),(1242,3088695),(1243,1071978770998050831),(1245,1013423728632537241),(1246,36573843430029008950460454),(1249,102266662387880),(1250,465523393786755840861655188370248951742470),(1251,3481959),(1256,14508844018487257410519054),(1257,1071978770997665931),(1258,122059683897486),(1259,3547423),(1260,1071974922706886791),(1261,11142297321521979711530),(1267,11806425149669892284448),(1269,2482463),(1273,8191322754810400415879),(1275,134702725243055),(1276,8965991420966902775942),(1278,11437526296992653131814),(1279,6862891410292029530143),(1281,10551974489564368805902),(1282,1974504),(1284,247617025176151133020431597584),(1287,132507124908234),(1288,19647258394216945615552526),(1290,963850593868234838),(1292,3514703),(1295,123709890822338),(1298,3383607),(1303,1544765462205054998),(1304,14508844018487257410486286),(1305,3449175),(1307,26599578080260235488083990),(1308,3383639),(1309,15503966415),(1310,10588822942266880737311),(1311,1292563332980850710),(1315,9150593984536427307062),(1316,3514655),(1318,9150593972441799458873),(1320,14315123807345938333762),(1321,16712098008),(1324,29319845722916825407553568),(1326,122060220686486),(1331,133606502359210),(1334,8781650096414415986830),(1336,1085494517078286505),(1337,2941271),(1338,15101075609),(1339,71939277553793149130899590),(1340,69521204585161304847884436),(1341,26599578080260235488075790),(1343,132502694854686),(1346,13208413754460270542886),(1347,19647110820264355939139598),(1352,14508844000472858901004302),(1357,3481969),(1359,8966090515553747280019),(1361,11806208971939372072977),(1363,1071974922706862215),(1364,79172421296218),(1367,1035927975893524519),(1368,12550750259),(1369,12549775403),(1373,121509860958346),(1375,1693488165703065656),(1376,13872496542762679066649),(1378,36573843362457421347078166),(1379,1116998270905163831),(1380,16174817449),(1381,1013431976714576029),(1383,13872496542762075086873),(1384,13208332681418425950255),(1385,1933429),(1390,15033909344),(1394,13577794496696289124400),(1397,927843781712404495),(1400,1116999922856960055),(1403,19647258430258388293386262),(1404,8855274904080005603375),(1405,932341341543014542),(1407,132506990731465),(1408,132507124957233),(1411,1612416766616289350),(1417,8191327264457946112150),(1418,1013428127551529110),(1419,999917328870465671),(1422,9150670558927857172680),(1423,1013429227600052418),(1424,134702725243050),(1425,67103537422388229521866887),(1427,299615645646426766220475121711),(1428,31435871654542306642878486),(1430,12886425664),(1431,151046518514938761147261861910),(1432,1042418959786412277015595376678),(1433,1094477526070542490),(1435,1049462423135264928),(1436,1818831),(1442,999917328870744214),(1443,6715263390866586460175),(1444,6715398548333900587023),(1446,16107044923),(1451,10551929440923711389721),(1452,1094498968359362743),(1454,13825949774),(1455,134156727935186),(1460,9150404799260976144438),(1462,8781650092015765037195),(1463,10551947470165694996502),(1464,12953297049),(1467,1085474175374975149),(1469,9150666047630171045977),(1471,130857052004557),(1473,26296202859679909463449626),(1474,16926990841650492131721238),(1477,12618036865563303231567),(1478,1040450275608510671),(1482,26599578080272879938953242),(1487,1974494),(1498,963853886832238615),(1503,1116998272919207993),(1506,10551929453568162258970),(1509,289712427268365160154757873716),(1510,13208413754460270772294),(1513,1892574),(1515,1117015867252736089),(1517,136905507045596),(1521,1085491220154228896),(1523,1071980969685639307),(1526,1117025214578606280),(1527,98967590600871),(1528,16175169731),(1530,133606502310101),(1533,999912930488475793),(1538,299615645461891771489036132384),(1539,596759038729228549665967243296),(1540,16175128798),(1542,16107651184),(1548,122060287959235),(1550,107212048482320),(1552,71938244396500788295458962),(1556,1843407),(1557,1085498367650685073),(1560,34154552733070276633559054),(1563,121509458231453),(1567,2398346975798534291481),(1568,132504104468625),(1569,10551785325185745502233),(1574,133606502359242),(1575,133605831139541),(1576,12953264273),(1577,133605830860978),(1581,1121529911972421813),(1582,1071983720075436198),(1585,16175014089),(1587,133605830910133),(1589,8523395679932774998210),(1593,1999089),(1594,13097638680886774136866),(1597,8781668103664690380938),(1598,16711876821),(1602,132506117841041),(1605,255042247670909141905804877850),(1606,123160135016604),(1607,112736502093620529255030818),(1609,10551929453568162258958),(1616,132505715441858),(1617,1117015867454570701),(1618,86441553801713007995387935),(1619,16175186096),(1622,1581089),(1625,74962256325246109492125894),(1627,100067437764751),(1630,16926990841650492131713038),(1631,16309256373),(1632,16309387445),(1634,132505044361386),(1637,9150679567226287751366),(1640,247605539200120032794440384522),(1642,1080977172481187894),(1647,932341341542989959),(1648,1116992773347090489),(1649,927841586380193809),(1650,102816284008602),(1655,123615100291544634567647238),(1658,8302034751047253639325),(1660,819754099772031030),(1661,8302034738949739716753),(1662,130857051988138),(1663,12550791322),(1665,119311374639250),(1667,15973671119),(1672,2398328957001978265617),(1677,3579078226246335963158),(1680,12550750355),(1681,10551947455322220896270),(1685,131956428898334),(1689,4827785482278861670450123736801302),(1691,16174669997),(1692,1035941169831927838),(1696,69521425950599287017750662),(1698,12483428368),(1706,8523364152535621886146),(1708,134155452711068),(1710,9150593984536695742522),(1711,11031603344631304355874),(1712,279794095952418218034696757270),(1714,16174817453),(1716,10551947454772330766350),(1718,71939609680763667063554191),(1720,8523395679932774949014),(1724,122059683840142),(1726,1121528814205788361),(1727,927843787484307514),(1728,927847083938684992),(1729,1080987069697228864),(1733,8486511180284925698087),(1734,255042247670909129261354000398),(1735,12617969311018801094687),(1737,123158188392481),(1739,1080987069697146934),(1741,67706930240854047609593887),(1750,837768498281513018),(1753,8855094756801476567119),(1756,927843785403801658),(1759,71937986160098704962682910),(1763,188030850195478),(1764,864790096045736000),(1767,36574286124867380446691360),(1776,121510397894802),(1778,65289410570967669760229511),(1779,130857051840685),(1781,15168037037),(1784,1013431976378761369),(1785,131955220553818),(1786,1116976276981891161),(1787,927843785403482129),(1791,16175055023),(1793,1080977173152276544),(1794,131956429406352),(1795,1017926778034184330),(1803,6494015114102747308174),(1804,16174678189),(1808,788210208870621214),(1812,13208765039629923311714),(1813,932325396946477086),(1815,13577348635934797389872),(1816,111225640025577860217970735),(1817,1085466478122246174),(1821,9150670557825929183400),(1825,6494033124652764766344),(1828,1523742),(1829,7600743172038122463310),(1831,1914087023150120998),(1837,1818799),(1842,15503081502),(1844,102816485163155),(1848,7969808679346547925128),(1849,927841582420713487),(1852,118210050842771),(1853,133603213631627),(1854,122059683405963),(1856,74962256325246109491724454),(1858,133603750527158),(1862,1116991675178483832),(1865,819740354534367366),(1868,999917878961627271),(1870,1974448),(1871,16175038637),(1876,124806650757288),(1878,842273747646120104),(1882,123615100178952994481725446),(1888,842273747176325270),(1904,1008908578696323130),(1905,4827785482278861670450123669446678),(1906,878307482668359705),(1907,4464580488031405129753),(1908,102816082665619),(1912,8486430115490425069607),(1914,16175087786),(1919,1008905284121591904),(1924,123158187950113),(1927,9150620988537844391975),(1929,12322780866295170981919),(1930,100949106358957323512569887),(1931,11437373169657520111647),(1932,131956429406298),(1934,11806425149670160719904),(1936,71939794040102617791955082),(1937,7932973744041330139274),(1940,23878056036510077672480790),(1944,106114617442449),(1946,8965991420966634496134),(1948,14362820694),(1950,16926990787607296603275286),(1954,15975425339125202829350),(1957,2373324208112046637570627813646370),(1958,91284893901607603404111910),(1962,123617129618052973334986786),(1970,136905574064281),(1971,130855776919722),(1972,136355616964808),(1974,72846562317888475188551850),(1980,106114617417873),(1981,589329282504856493531709431974),(1984,131955220553787),(1985,15237276345301798739990),(1987,16174669969),(1988,16712098012),(1991,8892339555958145613857),(1992,1085495067438227601),(1996,8486322008206566809616),(1998,1094477525533655194),(2000,1022419930287661190),(2007,113652751966364216383176756),(2008,1974321),(2010,842272097640358027),(2011,86441110935733452277014553),(2016,8855446074959766757533),(2017,11142189240628413808657),(2018,11806461178467179749408),(2021,102816082534539),(2022,102816216883354),(2023,15101255855),(2027,8265145765398272155791),(2030,1292558934397468686),(2031,14206428078128464511811598),(2033,14508844000472858901004305),(2038,12483739702),(2039,8855473083357954695207),(2040,11806208971389213605905),(2041,72544035498842526474166311),(2042,932341341543014539),(2045,108202661326189092844003375),(2056,12987052816778924843040),(2057,9187527987483609186358),(2058,12550815919),(2061,1002758937318736161087940681743),(2064,1116946039942357079),(2073,10551893420373096783894),(2122,9150404794861318774800),(2123,792356585258722879859044245536),(2137,842272097908883612),(2138,123314123386407213708361757),(2144,11806208971939774726173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576210 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c3c12483911031 0x5460a88a910422 0x2184432852910bd 0x542108c7ff1096) (w 0x54602a82110bc2 0x2a6c34881a90c85 0xbbc37d86fd132e 0x233c46681d10ba6)) (q (w 0x2da45a488d30fc2 0x27c221821102a2 0x33c02583d903aa 0x228a0d4c055017a) (w 0x1bec146829b8d96 0xad612481d11fbe 0x6a4160c01b173d 0x174c0e041a988de))) (q (q (w 0x25646c5895312aa 0xb4e25788c68383 0x5460a8831107ad 0x7540a882d31009) (w 0x6c402c85db07b2 0x84422181a90382 0x12c05e80cf013e 0x154221415180aa)) (q (w 0x1b5402189da85ab 0x25c1da86bd051a 0x3cf415a817f00be 0x3c421c802110b6) (w 0x5940b384f709ea 0x1ccc38e86ed0efe 0x20541c883730e62 0x254c444890f1192)))) (q (q (q (w 0x27c0ea89591b16 0x6a405e8bd707b2 0xb5406780550096 0x17447c881588043) (w 0x54404f82491dce 0x33c02a804b0352 0x2f423b87fb0fea 0x42d42c9404382a2)) (q (w 0x3cf43998eb50f1e 0x28c41985d706e6 0xad41028ee70722 0x24d4481887d125a) (w 0x215477887eb125e 0xf6404f81d50086 0x12c0d480bd17ae 0x8416a80cf00aa))) (q (q (w 0x1bb406682cc8087 0xdcc39887330e3a 0x92415a8a7f0722 0x1bb40648166819b) (w 0x29fc1c883730e66 0x32612480cd012e 0x259404b804114f5 0x8540ce80c910be)) (q (w 0x7540d88043018e 0x2f5c1ec8151013e 0x15402581a9017a 0xda2020c2d5019e) (w 0x29fa021c9650722 0x1cd47db83730722 0x102427b878113ae 0x6c402080430492))))) (q (q (q (q (w 0xf640a8809f03aa 0x12c0d480bd17ae 0x8416a80cf00aa 0x25c23b87d48083) (w 0x10440c87ff056a 0xf640a8809f03aa 0x212a020c2d5019e 0x12c402804385a6)) (q (w 0x8602080550042 0x2f4a020c42f0049 0xa1c21740bd8036 0x17fc2ed83d704fe) (w 0x8601081b1004a 0x33c1ec82710d6d 0x18d470240c98042 0xf64107820b0192))) (q (q (w 0x86064862b0042 0x90c78b82750599 0x1bf438e86fb0d96 0x1c6c51989c48193) (w 0x33e0968298819b 0x962078c1871e79 0x19bc01241518b0a 0x6a600d86b682b3)) (q (w 0xf120d8c9eb04a5 0x2f6a102c7050e7a 0x33c5da40318062 0x82e15c864e819f) (w 0x207c4ac81830ff5 0x7540eb81dd03b2 0x1aec3cb42159086 0x1bea12cc63d13a6)))) (q (q (q (w 0x234c120806f0536 0x1be1da817f0026 0x1bc66f80b905bd 0x1e5a037c63d1a42) (w 0x2bec7fa80bb1a42 0x4fc2c389428173 0x1be690806f04b2 0x77c48083050ff5)) (q (w 0xbc0b9881f0322 0x8547e587970072 0xd74469806f03aa 0x308405c8e8d1d5a) (w 0x18f41da83b1036e 0x234a017cd21124a 0x1fec0f2806f05a2 0xbc0b882fb1202))) (q (q (w 0x18f469083b51842 0xb7a017c865124a 0x23bc060406f962e 0x2e608a804f03da) (w 0x2e40ed88310181 0x2e608a804f03da 0x13c0f688530181 0x162205cc0b9022a)) (q (w 0x6c01681718026 0x1484529890082e7 0x23cc00d88f70a2e 0x170447a4191805a) (w 0x23dc0b988bd0322 0x23cc416884f0036 0x3f5c013402d805a 0xc0417d823e82e7)))))) (q (q (q (q (q (w 0x7843ea41918d6a 0x7943ff41db8fb2 0x920edc1db03ee 0x2a448241f794ce) (w 0xcec012421590a6 0x96633f8024847f 0x92138c66b0049 0x27e401242758b56)) (q (w 0xad633180248537 0x9215cc6670049 0x19f401242d38cee 0xb6e25d802485ab) (w 0x9216fc4c10049 0xd0c01242e38cca 0xbc632a85ac85df 0x9217fcb590049))) (q (q (w 0x2fd4012430197b6 0xc2e6278024860b 0x92186c89d0049 0x332c0124311989a) (w 0xc9e54f80248627 0x9219acc530049 0x316c012433b8c8e 0xcfe6338024867b)) (q (w 0x921a0cf890049 0x1a1c0124343883a 0xc5e18b80248697 0x921a8cb5f0049) (w 0x404012435b8e32 0xd7e32a87ce8203 0x921b0cf350049 0x1dc01243679cf6)))) (q (q (q (w 0xda67ce802480ef 0x921bbcb310049 0x2ccc012437b9d0a 0xe0e4d880248703) (w 0x921cec42b0049 0x198401243b7876e 0xf161ed8024877f 0x921edc4470049)) (q (w 0x6bc01241b38366 0x7d60fa8024835f 0x920bbc1770049 0x3ac01243f5997e) (w 0x38e071802481d7 0x9208dc11b0049 0x36401240d781ae 0x7600e802481b3))) (q (q (w 0x9201ac0350049 0xdc012407d80fa 0xa2e1458024806f 0x9214ec29d0049) (w 0xc401243fd9982 0x9601680248063 0xd1a016d0950fc9 0x2512202cfed071a)) (q (w 0x28fc0e9440ba042 0x83e10780ce881f 0x1f8212fc25f0c85 0x78c42544118182) (w 0x20a40eb884a882f 0x201420b88c90af6 0x76420888c883af 0x75c42588c103ba))))) (q (q (q (q (w 0x1e841ec88bc83af 0x75c414857b03b3 0x7540ec41d783aa 0x23220ecc8c10182) (w 0x212c0f181118222 0x75c0ea81d9100a 0x169400d87d083b3 0x77c0f388051192)) (q (w 0x75c0ea88c11096 0x442208c1d90fc2 0x1f84208882903e6 0x4460ea81d703b2) (w 0x9420ebc27507b5 0x1d1c46741d9840e 0x230445e8bbf052e 0x227c1ff88cd11a6))) (q (q (w 0x7ce28b8e5b1596 0x212c02582bb1b19 0x230c0ec81110a6a 0x29ec42542078a2e) (w 0x102428b804b0222 0x81c0f98b1f0096 0x2334460857b100a 0x7ce61488c317a6)) (q (w 0x7cc04d8e5b113d 0x7643f08c291186 0x245467c409b8036 0x18c2e6865104fe) (w 0x102446690130c5a 0x18e025863f0806 0x160c29b83f90b39 0x81e2638cf483e7)))) (q (q (q (w 0x25e444f874500d1 0x1c0c22187bd1a22 0x26c5df88c30af6 0x3fb442581111852) (w 0x82445e81d90fc2 0x231a034c2510406 0x1dac23c84f90aba 0x1ef437d86fd1466)) (q (w 0x7cc031804b0886 0x212c08888c30576 0x94410181d90fc2 0x1e42a0406380d2) (w 0x18c2c282070a6e 0x338a031c8c100d2 0x1f8403188cf1852 0x18b42a6406383b2))) (q (q (w 0x193c2f28ef480d3 0x1a603482590c5a 0x6c4bf8c851b25 0x25fc6c9407983aa) (w 0xc3c74e409b83aa 0x2cdc329409b8136 0x7c460e41f39c76 0x100418f8339001e)) (q (w 0x7cc1878be30aee 0x1abc16a897f0136 0x75431382390d66 0x189c1e4407980f2) (w 0x2cb20f8c0790137 0x7ce31583370762 0xf5435483850e0d 0x1e943a790971fe2))))))) (q (q (q (q (q (q (w 0x3c3c32585d10b76 0x24044a789650ff6 0xad40f9895f1136 0x27c77a81f70b4e) (w 0xb8418782fd0bca 0x8f41b2862b1d3a 0x6740f882a90472 0x189c35786710136)) (q (w 0x1704426409b9aca 0x20ac46f88e1108e 0x31ca0f9c3650096 0x3a7c3f4858105aa) (w 0xefc1a042078136 0x94631584e28413 0xd941a38b2d080a 0x19c41cf8d6503e2))) (q (q (w 0x138a14bc6270d5e 0x85c46a862b15a6 0x94215dc62711d6 0x26ac1634251871a) (w 0x23ec124862b1bce 0x1abc3388251058f 0x2bfc69b809f0576 0x7c414b8e9f143e)) (q (w 0xd9410382090c4e 0x204149431f9aca 0x1bd438e81ad059e 0x25c12986f90dfa) (w 0x1f940f78713030e 0xe3c1c380c10d82 0x23ec124831f158e 0x23e443988f5105a)))) (q (q (q (w 0x159404d82a904a2 0x1abc3388d37013e 0xa5c74f8a1f15fe 0x7c46b282070412) (w 0x7ba040c62706ca 0x2b1c060802d084e 0x208c50241ad86ca 0x1d144bb862b1bce)) (q (w 0x259478781ad07a2 0x27c15d80811202 0x189c50f8aff1a6e 0x81c14b8e9f0412) (w 0x2fc41b281f11aca 0x189c5f840818c4e 0x24041638b2c835b 0x2bfc69b809f0ce2))) (q (q (w 0x1acc35781ad143e 0x81e6b286270792 0x3c3c1ea84a11de9 0xb842f285d112ca) (w 0x18ac70c8a0509c6 0x81c3138239047a 0x34dc04f867103e2 0x1abc0d68a1f15fe)) (q (w 0xd9431383c90d66 0xb340c381b083e3 0xf2c373894f1e1e 0x6c604b8365071a) (w 0x2404354838f0409 0x6c447c887311ea 0x2b1c060802d03de 0x34dc04f81f106aa))))) (q (q (q (q (w 0xd940d68a1f15fe 0xf246b2809b0552 0x20631380810d66 0x139c04087e90b01) (w 0x189c04d86b30d5e 0x541bf89108103 0x64057409b801e 0x6b630d83fc815f)) (q (w 0x2bfc3258d7d0bf5 0x754317807f0c36 0x46400c8d93186e 0xc3c721407f81ca) (w 0x39c26986508363 0x6c400b83150be6 0x30dc029807f035a 0x2c0ea8d9301ca))) (q (q (w 0x16ba00bc0110032 0x4640de81070032 0x1e462081f9011a 0x7542bf80170c8a) (w 0x31043c640118022 0x4400bc11503aa 0x1e65b880168023 0x1e403fc1d51f1d)) (q (w 0x474631817c80f3 0x7a474e83151b92 0x364c07280530362 0x3bfa046c1d5002e) (w 0x14c0d883151ce2 0x222a083c1d5002e 0x6ec04281750066 0x7540838d9b01ce)))) (q (q (q (w 0x364c04680e500a6 0x15fc008809b0802 0x318c03c80170afa 0x4403c809b0802) (w 0x1e600b857f0afa 0x214c2bf8c630801 0x23603c80170afa 0x38ac710816d0189)) (q (w 0x3a407381bb010a 0x3147388e32818b 0x364c0728053011a 0x214c200801103aa) (w 0x5c2be857f00f2 0x445b8807e8023 0x2ce41fc4011802e 0x8472440178162))) (q (q (w 0x546aa826680f3 0xdfc445407f8012 0x3162d18d92811b 0x23f2083c5a301c9) (w 0x16140ab416d83d2 0x4c085815d0c6a 0x337c30386ac82eb 0x121c0ba8157004e)) (q (w 0xec01c80c30c6a 0x3784009815d0066 0xee08584c309ba 0x113c77a81f50bed) (w 0x8d411b840100a6 0x55411382330456 0x27646358b6d0cf2 0x161c009810b07da)))))) (q (q (q (q (q (w 0xb6c31a850909fe 0x152453b40538076 0x53402986350b0e 0x552029c03b0a12) (w 0x4c0858053133a 0xee31a803b09fe 0x14e42681e3100d 0x100c28484f90095)) (q (w 0x59a061c4ab024e 0x4162318165020a 0x42e483813f1b8d 0x3ce5c6803b01e5) (w 0x202a0abc6a91215 0x5fc67f8269095e 0x242c6528bc511ae 0x4fc379878113ae))) (q (q (w 0x202a0aec587120e 0x78c476882f16e2 0x5760ae81e903ba 0x5740bac0b10b11) (w 0xf520aec01b121e 0x235a0d6c38d1f62 0x574604415782ae 0x3294485415d90a2)) (q (w 0xa404887ab11ae 0x55a014c3e507c2 0xc1c0a841bd8f56 0x7940f388ed121e) (w 0x7540de80b70fce 0x1cd478b82410052 0x4fc6e3878113ae 0x241c31583df10a2)))) (q (q (q (w 0x174461587e68053 0x271c23c85b90132 0x4fc6e3877d0ed6 0x241c1f383e307c2) (w 0x240c428815d122e 0x18ac08d862b0052 0x5467d882c88053 0xdbc55888d7074e)) (q (w 0x16fc3d286d10e6a 0x22941f083e70492 0x6f60ae89170052 0x1b440de828d02a1) (w 0x229412485bf0f4a 0x245c1f383e10052 0xb84198402982ba 0x16fc3d286d113b6))) (q (q (w 0x245c1f383e10492 0xd947b6415182ba 0x6f6150862b02ba 0xf7c0eec8270d41) (w 0x10020f8c2a1198a 0x209c0f885ef18fa 0xe341c589231016 0x33140de830711da)) (q (w 0x54445282a1037b 0x202a0a8c02907be 0xe341c5892303ba 0x192c183861d11da) (w 0xa431583df0ca2 0x3d9424d890e83bb 0xe2c59089231016 0x23b43f38ea9071a))))) (q (q (q (q (w 0xc1c181830902d6 0xd94249828505fa 0xa40ee82a102ba 0x1b447d889da82d7) (w 0x229412485bf0f4a 0xf840a8890302d6 0x5460ae891707ce 0xf8c0eecf1310a1)) (q (w 0x9242df87a31432 0x245c1f083e7114a 0x110c6e341f182ba 0x240c5cf80b104d2) (w 0x16fc3d1877f03e2 0xf9c1f088a50492 0x5760ae891706ca 0x5740b581bd1205))) (q (q (w 0xa41ef8151051a 0xf84568402982ae 0x2ac44fe415187ce 0x7a43d4890e82bb) (w 0x23b41ef88510172 0x3cc481416b83aa 0xf8c1f08f130216 0x54448b8a390ece)) (q (w 0xab466841bd92ee 0xf541e983850712 0x276c08580b102d6 0x1e8c3a786d10efe) (w 0xd0c48b81510f4a 0xc43b891310a2 0x246c47682ed073e 0x276a0b5c8a50052)))) (q (q (q (w 0x1e9436887350ec6 0xf9c1f08249179a 0x7c6014891b05da 0xd6432187b10d25) (w 0x90c02086c10ba2 0x246c43b89130482 0x9fc70b41f58052 0x17443f380410a4a)) (q (w 0x24454d86430196 0xd940ae82cd0e62 0x9d4014891b05da 0x245c0fb861703aa) (w 0xee20aec8a503e2 0x1b2c3d7836f05d2 0x7d40ae871b134a 0x7dc14986170e26))) (q (q (w 0x21dc489828d055a 0xbb41cf80050006 0x245c1c680291236 0x202a001c8a503e2) (w 0x58c02085250286 0x1a4c34a85d10a2e 0x49c19282710ce2 0x9d41b2837306de)) (q (w 0x16365899703aa 0x1644338876d121d 0x190c34986970c2e 0x9040208c5d0ba2) (w 0x26944cb87af000a 0xa448d83df0e36 0x58c405414384ea 0x30c192817b06e2)))))))) (q (q (q (q (q (q (q (w 0x19c428b835104e2 0x1b2c51986930d2e 0x75413a8365132e 0x32c07387e68187) (w 0x1047408103050e 0xb2416582410122 0x246c17680030286 0x245c13a838d0052)) (q (w 0x754452892303e2 0x174408180c28007 0x14120816f0082 0xbb400183cf0e92) (w 0x245c1c680291236 0xe452892303e2 0x1a5c28b81bd10a1 0x2acc1b740059246))) (q (q (w 0x174402082411106 0x26945128997000a 0xc1ea87450e92 0x248c1c681f1122e) (w 0x246c47682ed02d6 0xe03388a50052 0x772002c25d02dd 0x240c0a887a31432)) (q (w 0xf843198635122e 0xc45280c387c6 0x32e24c890e8007 0x30c073c11b0041) (w 0xe0ab8003114a 0x7ec49140c38a92 0x42c3be89c7179a 0xf9c1f080c310a2)))) (q (q (q (w 0x30e014891b122e 0xa085c10b10a1 0x2c7c2ce41439f9e 0x246c0a180ca82a3) (w 0x50e06189030052 0x5760a1877f0215 0x11e43b48a330215 0xc1f187ab0122)) (q (w 0x50c0ab80c31206 0x5743d185bf0482 0x30e48b83e107ce 0x3a02085c0b117a5) (w 0xcfc6f3828f17de 0x9d431d82a10686 0xc01481570287 0xc0c16e40038186))) (q (q (w 0x30e35488d68053 0x4c31585890d6d 0x55e1608003117e 0x55c0aec0b1173d) (w 0x55c065891a82af 0x22fc35a812a8197 0x6a406541578006 0x4c48140cb82ae)) (q (w 0x30c00188bf0196 0x11040e840039216 0x30e3a789d707aa 0x99a065c0b11cb5) (w 0x63c0e741578c66 0x18ec12b802882c7 0x5ae1fc83408053 0x6ca0d4c583048d))))) (q (q (q (q (w 0x65416881bd830a 0xe2c36441dd832e 0x49477841f183c2 0x18141858400824b) (w 0x39e40de41f58c42 0x143c16f8226837b 0xfec4d18f2308c2 0x2c426a80ea840b)) (q (w 0x3f7c65688fc840f 0xa3449881a103e2 0x35e40f8c8611036 0x54c01988cf1fde) (w 0x35c150809f024e 0x89c20d80b1040a 0xce48e82a5040e 0x3f7c31a8091154d))) (q (q (w 0x218409681e303e2 0x2554102881b051a 0x2c40198513163e 0xfec10382270836) (w 0x27c7f788cf123a 0x6f415280d70542 0xfe43594033854a 0x68c48e803303ea)) (q (w 0x3c5c02f81228067 0x1cd45e28c9306ea 0x358206bc00313ae 0x213a091c8c7155e) (w 0x76c40487e503be 0x214c772880c82a7 0x26e00c809a837b 0x76e04384e10681)))) (q (q (q (w 0x76c2a884490675 0x77e05881db810e 0xc2b485671795 0x151c23f813083e3) (w 0x1ad401588b90706 0x582015c0b1078a 0x2a40d584790aba 0x10455f82708263)) (q (w 0xdcc192824104ea 0x586365899706e2 0x297420080d91ae1 0x1a405f41ab8162) (w 0x3ac1a88add16ba 0x1884188845905be 0x9d418581ab017a 0x1094127831280d3))) (q (q (w 0x119c0188069044e 0x33f4188807b08b2 0xc2c0d583fb0c42 0x18cc13a80b114ba) (w 0x1a616d850e8063 0xc0e8901b0399 0x2fe2ad859280f7 0x33fa03ac075049d)) (q (w 0x30320d5cbc502fe 0x30341ad87dd06ce 0x81601983b083eb 0x5ba103c6351ecd) (w 0xc2c03f4209884a 0x50c0fb82750c42 0xb8c6a0407f8c66 0x5fc20786b1024e)))))) (q (q (q (q (q (w 0x2c443081a1076a 0x7d47f78325119e 0x1fc08d8637013e 0xcc0fa891d0452) (w 0x68c10282ef07f2 0x804173881a80ff 0x27c0cc81d51fde 0x233c72d83b507b2)) (q (w 0x7a4106423390c2 0x292440d80c112aa 0xdac39983230fee 0x27c45a8fef0342) (w 0xc940fa88cf123a 0xd044b48861040a 0xae436e806e841b 0x1be00486371c0e))) (q (q (w 0x8cc47e82650419 0x24c40fa834112d2 0x1bc00482ef07f2 0xcc0d1820500fe) (w 0xe410440338162 0x1fc01980318062 0xe620f8cb28067 0x239a037c9b50d29)) (q (w 0x5c2019cb4d0066 0xd4c0f8407f8162 0x265c3c486950b26 0x2e0c37d89790866) (w 0x7a40b8cbc5172a 0x233c4ad88fd04ca 0x10f40f841a392d2 0x1a5434b859306a6)))) (q (q (q (w 0x1bec4bc89970f12 0x6d20f8c1cd170a 0xc35f41b585be 0x1e0018006840b) (w 0x1b1a104c0030d89 0xc2b8420d8006 0x8d60018a508467 0x1af211bc0030d71)) (q (w 0xc67742398006 0x91e00183568487 0x1ca2128c0030f71 0xc2ef42538006) (w 0xa3e001846c850b 0x2b214bc0031411 0xc1e340ad8006 0x44e00181128553))) (q (q (w 0xe02001c0030209 0x69c2c9410583ba 0x25e4375878902ca 0x4b461f8c430df6) (w 0xf120d3c1e90716 0x6741c941dd8162 0xaee00d8be28573 0x6da160c6391ef5)) (q (w 0x148c06841b78c7a 0xb1e058834a81a3 0x454027818303d9 0x8dc11a404f83aa) (w 0x60e1b88673065a 0x42630e8109023d 0x7844aa8cfb1035 0x24740cf80d303d2))))) (q (q (q (q (w 0xa3a069c8fd10c2 0x164c21f801f0ad2 0x1bb43c7816702ca 0xdc45c2805f0e66) (w 0x47e09681e3197a 0x164c00f818f0005 0x1e3c0b381cd1406 0x4b40f186ed1492)) (q (w 0x45c37287ba8007 0x78c0b280ef09ae 0x60c129401f86a6 0x63c0118569087a) (w 0x1e4c0e68a030b26 0x7c37486ef12f2 0x2b0434b837306a6 0x47c00187c90e66))) (q (q (w 0xe29681e3025a 0x55a00fc16d10c1 0xdec11340238542 0xdd44da869081df) (w 0x297460c81270a2e 0x53c18b82a6822f 0xfac1f4822b01de 0x47e0d980ef844e)) (q (w 0x89c11583e90045 0x552011c0ef023e 0x3be52e8c190a72 0x1e9208fc2c5044d) (w 0x840fe88751e8a 0x1acc2e98017142a 0x2e7c300887f0f22 0x47c04f82491672)))) (q (q (q (w 0x21b4192839d124a 0xfb411581b302b2 0x1ad40118775044e 0x12bc50a40178e1e) (w 0x221c44588010ec2 0x13e208fc2690b0e 0x8244438139096a 0x28610d80a1014e)) (q (w 0xeb40e980f904ed 0x2843b0813f0262 0x10243bf8a490eba 0x29e10a82ce8143) (w 0x3e612487a50da2 0x1f12077c0b101dd 0x3bc50a8ffb0142 0x6cc436847501f2))) (q (q (w 0x19c11583eb18f6 0x8c3ba8017013e 0x29a050c28d044e 0x92414680a10e3e) (w 0x8c3ba81b310da 0x5c63d8475013e 0x8e11383eb0456 0xfac1158a0f1b65)) (q (w 0x89c00b80231116 0x8c00b81b88047 0x161408f4017844e 0x89c0118905002e) (w 0x8e162870e802f 0x5e00c8227002e 0xb72050cd1b0005 0x8e40a240a78322))))))) (q (q (q (q (q (q (w 0xbec17c8d9281df 0x47e023817a81f3 0x1d7a098c9ff1099 0x5346f241458472) (w 0x3a64070414f8a7a 0x3140ea80b1008e 0x41c65681d50162 0x31665681d50162)) (q (w 0x32b40ea80b1020d 0x15d40dd814e820f 0x364a0a7c00f0b4a 0x41c0a6814f023e) (w 0x31665681d5018a 0x2c406285a30229 0x254a062ccad03aa 0x4740e3410786f2))) (q (q (w 0x3a40d88315001a 0x268c04581d5008e 0x14e46c98115001e 0x70a08eccad018a) (w 0x2c00481af0336 0x45404581d501c2 0xddc38d400b9b26 0x174c124801d059a)) (q (w 0x42c083401d8122 0x34c0058111003a 0x71405883f9023a 0x27c07482e10a7e) (w 0x11c07080b50166 0x3c4d1808b03aa 0x14e46568d93022a 0x6a40a9400b818a)))) (q (q (q (w 0x2c072801d83da 0x2b72005c00f195a 0x2d14200404789be 0x2552045c0b114ba) (w 0xb6c286401f803e 0x93405640b38162 0x2d601d850c815b 0x3160588b150826)) (q (w 0x32b400ec1bd0039 0x11c0398cad00ca 0xfe40e14065995a 0x2c40cb8e7d010a) (w 0x6d2042c06503aa 0x23414d81950232 0x45407280650016 0x364a005ccad0136))) (q (q (w 0x32b408a800b010a 0x32b400e80730017 0x1884180400b8016 0x144c27e8514803b) (w 0xa1c2e640658162 0xb4c5eb407384fe 0x145c34f40858162 0x2160588bd7010a)) (q (w 0x1e0a046c5a7160d 0x6c042409b8a4e 0x34e2318232810b 0x1462070d033013d) (w 0x3a6259877b0aca 0x64a08ac39b04f5 0x2d5c0e883a5034a 0x373c3e584cb13ae))))) (q (q (q (q (w 0xd4433886950106 0x4bc1cd81290956 0x2140588e65095e 0x6340c480ac8107) (w 0x129c5e28c931dce 0x237c2f881230ba6 0x9ec257894b110a 0x20c06a8fed1c92)) (q (w 0x19c0ba844308ea 0x2c40258ce1068e 0x28ba041c08500fe 0x100c5e282730752) (w 0x9d40b08ee30df6 0x2b61c881330d6a 0x1f0439a8f8306e1 0x174c606411d8f96))) (q (q (w 0x2b3c34b867118e6 0x237c05680d5023a 0x2140588079095e 0x34ca056c3910266) (w 0x2b47f6411f84ea 0x12c0418347165a 0x1d2041c0b100fe 0x1ad408f40ad84ea)) (q (w 0x2dc1b181ea823f 0x48e1088d2b013e 0x17c460281ab013d 0x35409184af1296) (w 0x9cc02c8403023e 0xfc02184e5022a 0x19c04281750886 0x20c1cf80b10096)))) (q (q (q (w 0x213a01fc07f19c2 0x8447a40438042 0x1fc0258043095e 0xfe01f80830162) (w 0x3cf437d85b71119 0x47c4a9885b178a 0x9b427a84030abe 0xe444a286a909ca)) (q (w 0xfc4ac88c90266 0x1fc0258067010a 0x6ac070403f8162 0x2c403c80e48087) (w 0x39203cc03f03c6 0x1e40588add0042 0x15aa01fc01b007e 0x2dbc0bf8807030a))) (q (q (w 0x33843c089d7039a 0x207c40680e91092 0x346c3fe80b11022 0x1da03cc03f010a) (w 0x19c40374077830a 0xed419282c706e2 0x2efc0f8817f0766 0x1aa44038077100a)) (q (w 0x207c406881700f2 0x204c68d87fd1012 0x110a037c03f010a 0xadc2c4806f0026) (w 0x1ffc40480b1102a 0x11ea037c01b007e 0xfc058806f0042 0x30c1208372807f)))))) (q (q (q (q (q (w 0x1de058814880df 0x1dc2c281df007d 0x1de4cf8944807f 0x3da03cc1951cd1) (w 0xc1c02a86b50416 0x23aa041c03f004e 0x1eb2042c8bb03e6 0x2e0c09f81f30742)) (q (w 0xd1c00984051fda 0x2c479c8025009a 0x1cd4037402582ea 0xa42408a7080df) (w 0x115414382c08053 0x9d46f5838304ae 0x1ad403740c38162 0x363c2ac901080df))) (q (q (w 0x5c403787810f26 0x23ac10b8d5d027e 0x238445d88d511c6 0x3ce401f802700ce) (w 0x35603f86a90162 0x404421984cb01a5 0x1e043c984f71b1e 0x253c205838d00de)) (q (w 0x251c4a288c70e76 0xfc01380d511ea 0x940ce80b11e72 0x392402381fb00fe) (w 0xfd412c81d6804b 0xfc01381750186 0x8041ee838280df 0x32dc243407f8666)))) (q (q (q (w 0x138411f8a79036e 0x180c3028121053a 0xf6c1eb83fd1ab2 0x2c41fa8259191a) (w 0xfc5b88055004e 0x1bc02a837b02ea 0x2b2404140c3804a 0x1be061802500de)) (q (w 0x252c25380890fdd 0x1bc01f80270d52 0x2c40128055010a 0x2c4061807f15ba) (w 0x7ec012803f004e 0x1be13083bc804b 0xb5a02cc0b100b1 0xa5417e826300da))) (q (q (w 0xa403780592166 0x5d4012803f004e 0x1ad40b980a680b3 0x1fe01f80270162) (w 0x9c01280590285 0x9d40ee4059807e 0x2bc40b84083804a 0x221c436852102fe)) (q (w 0x3ba46df837f0e86 0x98c017836916ee 0x3ed41c1829505fa 0x12c35a80290106) (w 0x94033817500de 0x164058803f004e 0x108c0398254805f 0x50a02cc3610d6a))))) (q (q (q (q (w 0x9401f8027005e 0x1ce11d8368805f 0xcf403c8d030b1d 0x7ec01740798162) (w 0x664760803c805f 0x3394047810f0076 0x8ec11e836d13ee 0x22614a82d08077)) (q (w 0x9ac7e68ee90331 0xe0c14a8089007a 0xee01d80b10d6a 0xec150806d0a8d) (w 0x9401f802702ea 0x4052036c02f0077 0xad4357408f86da 0x9c01282950762))) (q (q (w 0x9ac15e802b007e 0xe0c14a86b50112 0x94017808f0162 0xd2053c03f004e) (w 0xfbc2a380bb1f42 0xae071803d0056 0xbc0368175014e 0xbe01f8027004a)) (q (w 0xa543f983431499 0x1bc48888f70d6a 0xbc01f8027004a 0xf5417b87f0806b) (w 0xa4526807f12aa 0xd485981fb04ae 0x22444bc87450106 0x2c449c8839009e)))) (q (q (q (w 0x232442d894511ee 0x9c012817500de 0x37a014c02f007e 0x114417083091b26) (w 0xd840bf8a4d0286 0x244447b807300f2 0x5d403788c9027e 0x24e401f8027004a)) (q (w 0xa4017885b0162 0x8b414a8262806b 0x9c01a83691dfe 0x5d40178025007e) (w 0x9c01480590052 0xbc4888025007e 0xd601d802982ea 0xc9409f8a3f1789))) (q (q (w 0xec446480f90482 0xa54044826b19be 0xda477f817f045a 0x24e442d81750d6a) (w 0x9c012808f0162 0xa401a802b007e 0x9401f802702ea 0x2c40104027805e)) (q (w 0x324a012c025004e 0x8343cd4027947a 0x6c01240298b52 0x3022012ce5b0037) (w 0x42c79c402b8036 0x287c2ce402f827e 0xee00d8bd2806b 0x36b201eca1f0f85))))))))) (q (q (q (q (q (q (q (q (w 0x357201fce9f07ea 0x3032027c51701e6 0x1aa477040598056 0xac78c8b5d00b2) (w 0xe40794059817a 0x1b600980588073 0x5840f8878b017d 0x85c470804f005e)) (q (w 0x16447188eb1176 0x13e03380bd00da 0x13a01cc6390071 0xe947e2404f8d52) (w 0x17c40b081cd0e92 0xbc01c8f390816 0x252c46f80bd04ea 0x13c463894f071a))) (q (q (w 0x2cb4015805900da 0xac05e80468057 0xbe012809e8057 0x238201cc1610e91) (w 0x742027c8eb2022 0x220c449406d8276 0xd741a2406f843a 0x6c13c407389da)) (q (w 0x38bc159825a80f3 0x1fe1ca83990796 0x5da041c2030545 0x6c246408987ee) (w 0x22ec00988da811f 0x1d3c51c81ad1716 0x357480887930f12 0xd1c2c5815d1e72)))) (q (q (q (w 0xfa053c02b094a 0x29c470857b0112 0x4c6dc403f91b2 0x14f4193870e814f) (w 0x30dc31a89d91cfa 0x2ba058c01b07f2 0x39f443881190ef2 0x126446d863513b2)) (q (w 0x11cc1f889c300a2 0x201c6a281ff0162 0x22ec10b8003094e 0x236415c817f014e) (w 0xfc440886f11c6 0x13446f855b0abe 0x22ea028c01b068e 0x236c51c80131b1e))) (q (q (w 0x357480884990f12 0xd1c2c580511e72 0x156c2af803f1102 0x37da028c04d11be) (w 0x2a6c57240a78026 0x29c10b83d50e96 0x23640d487e305ee 0x15ec01584a5068e)) (q (w 0x3c54154876e814f 0x396c46d809f05da 0x6c43788e30026 0x145c041898c815f) (w 0x22ec10b813f0a32 0x15ec0538f39015e 0xfc440805111c2 0x237c2ad855f0ac2))))) (q (q (q (q (w 0xac2528347009a 0xe8c46e403f8036 0x252c00980dd00a3 0x20e00d86a902ba) (w 0x145c2d48e290a25 0x265c12186970f36 0x1d24093813b12ee 0x10147e28af70e8a)) (q (w 0x252c2e9808300d6 0x12941a3806702ba 0x22141d283a90056 0x1322041c01b0d52) (w 0x37404f80a91f62 0x6c1d580131bfe 0x1cec2028af6815f 0x1444a5406b80d6))) (q (q (w 0x1ac00980af01ba 0x1aa41d483a50106 0x404201fc01b007e 0xc3c790406b8f12) (w 0xa243278d4508be 0x4c07d80090936 0x2600d861b0c56 0x16742dc83f90395)) (q (w 0x1f1c5028c630ba2 0x1e7c00488e1060a 0x27c57581cf0df6 0x186c03a8dff0b4e) (w 0x239447588d90c56 0x2600d801311b6 0x1edc3a2807f07a5 0x73c142857912f2)))) (q (q (q (w 0x396c04f8aeb05da 0x238c009800911ce 0x6c47288eb10de 0x20e00d8b9e8013) (w 0x2be79c8d5d02e1 0xfe4359862102a1 0x3044c640bb8036 0x4fc2048a371afe)) (q (w 0x1ddc47080bb1e72 0x22ec47288d911b6 0xa05fc8e70012 0x238c40387bf034e) (w 0x8aa001c8eb10de 0xc2c25e8b231cfa 0x162c0588581191a 0x1002058c01b1346))) (q (q (w 0x1ca061c01b14da 0xb6c16a8101097a 0x2dc4d180b10186 0x1ce00d863517f6) (w 0x279c058c3770e91 0x3514039809f0492 0x2bc039c5d3094e 0x238c46c858b0006)) (q (w 0xe45d88df11d6 0x33c61f82451885 0x2be43788e3100e 0x2bc29c80c50069) (w 0x22ec46c80a71056 0x2fc00188e10ba6 0x85c475808311ce 0x19c01f88e50012)))))) (q (q (q (q (q (w 0xf52001c01b0056 0x1d141a78faf191e 0x1bec4bc87ad132e 0x3ce45e28b83027e) (w 0x20c47385d30006 0x239400488bb042e 0xac471886f11d6 0x93a001c03f00ce)) (q (w 0x111458e400987f2 0x32840348400806b 0xc6c03281090826 0x2812032c01b0c5e) (w 0x27a01ac61b006a 0x240fa83a30196 0x2812034c01316ba 0x3032046c075011a))) (q (q (w 0x1bec3cf808d00a2 0x4c5ae8409039e 0x2372028c01b094a 0x1a479c80510152) (w 0x4e00d801316ba 0x13441dd8f4b1819 0x1a5c7e281ad0d26 0xb844cb8745079a)) (q (w 0x73c2bc86fb12f2 0x1aa44a38885068e 0x3ce404d8c8a80a3 0x2b7406080bb08f6) (w 0x27c6a28f871f02 0x24345ae80a90132 0x3fb420280510d52 0xc01584a50026)))) (q (q (q (w 0x1cea034c067007e 0x25e40e6812700ca 0x1a5a032c1ad0e8a 0xc746fa808d823a) (w 0x3fb4354890d00e6 0x1ce1a385d3080a 0xf204ccb2f0f59 0x1cc56e8b150a72)) (q (w 0xc74093890d094a 0x1aa47f684050132 0x303404c873b0026 0x144048806900ca) (w 0x1aa40098fed080a 0xac0018347094a 0x1002001c03f00ce 0x2cb2009c9a31626))) (q (q (w 0xae02380038006 0x1f8c01fc0c1100d 0x11ec67d853b11b2 0x2e4015801b1a8a) (w 0x2cb400181e103ca 0xe2417a83d48007 0x11e052806c8057 0x1f52028c25d17dd)) (q (w 0x28ec02c406596e2 0x392c49a40598036 0x1b665180d880d3 0x103c0e983a71fb9) (w 0x4c45b8805280e7 0x1347bc8aa880a7 0x26603b86a9181a 0x37cc25380791a89))))) (q (q (q (q (w 0x3ce42058b950806 0x7ec31b8c0d0236 0x1aa404c88c7128a 0x88c014407980aa) (w 0x2444ea80c28053 0x174c4c082ce8133 0x12946068347155e 0x26e09d81c90052)) (q (w 0x28c39880291c9d 0x2abc1d685d306ea 0x2962528c0d068e 0x6241d483ab0136) (w 0x26e35486a7031a 0x16ec16782910051 0x1bec37e879f0e3a 0x37cc31a8099039e))) (q (q (w 0xc7455785d300fa 0x12946068add068e 0x4d409d8f3914ba 0x1aa43538127027e) (w 0x16403c809f0136 0x3bc204cc01b00aa 0xcac01440a78932 0xdd42dd80a3013a)) (q (w 0xd1c55785d300e6 0x1b2c3cf84a5181a 0x26c04c81cd0df6 0x16403c809f00aa) (w 0x1547f686a90d4e 0x196032878c80f3 0x19404cc1d51e61 0x19603c81e303ce)))) (q (q (q (w 0x16403280a5013d 0x44400580db027e 0x1e435486a700aa 0xeac1d48189031a) (w 0x6fc0fc406580ee 0x1644a440778132 0x13dc5398a848133 0xd1c205848d0806)) (q (w 0x2a45ae8635181a 0x26412480730122 0x44400580db027e 0x27c03281fb00aa) (w 0x6c03c86a900ee 0x18ac01a851280cb 0x4240fd8ca10036 0x2a403940358036))) (q (q (w 0x1aa47f68b5d155e 0x196041806480e7 0x4ec09a81450819 0xd341294077827e) (w 0x924051837506e6 0x341c79c405f80be 0x12bc5b8880680f3 0x237c08d8f39010a)) (q (w 0x1940fd88e100aa 0x6c00940858c6e 0x1b444db82ce8027 0xa342d385bb0f4a) (w 0x4c22c820716fe 0x239c2e988d90c6a 0x27c12481fb11d6 0x1f402c88e5010a))))))) (q (q (q (q (q (q (w 0x4fc79c812d100e 0x49c02a80651176 0x19447087770036 0x268c05a80128133) (w 0x4e00d84010826 0x201c3df83910141 0x26e475886f11c6 0x18d45bf830b0025)) (q (w 0x73402f81d08143 0x13a052c9d70e6a 0x3ce46ae84f50aae 0x1e942dd85a70142) (w 0x26c05287810f26 0x238446c806711be 0x239404f824903f6 0x238404c8777009f))) (q (q (w 0x7ec47588e70ba6 0x239402a88bb010a 0x2384029805900ca 0xd479c405380ca) (w 0x22ec46c8127027e 0x164029806500aa 0x1f8c5808fe2806b 0xd402785d11f22)) (q (w 0x2394042809f0492 0x19402a88bb00b2 0x329a01ac0530c56 0x7ec178835f060e) (w 0x2479c404f8c56 0x14c02a88bb027e 0xcba04cc065006a 0x1c8c1ba82930002)))) (q (q (q (w 0x1bec36086cb0e26 0x3f7c1558387071e 0x2bac79486c92066 0x13c042809f0492) (w 0x238c01a88db0132 0x22ec02c88e510de 0x1940fd88eb00aa 0x11dc3f1400180a6)) (q (w 0x194470800103ce 0x37c479c400180a6 0x409f80cf041e 0xd600d80551176) (w 0x1bec40386cb04dd 0x1e6446f807b1376 0x2943d285bb0b52 0x19c72d809f0492))) (q (q (w 0x22ec43788d90002 0x7ec47585d300aa 0x164473803511ca 0xfc57c404f8036) (w 0x27c1248f2905ce 0xd402788db004a 0x239445d81fb11d6 0x402c805511b2)) (q (w 0xc741078994806b 0x402a8fed0e76 0x13e1c8808c807f 0x11ec027852700f1) (w 0xfc00086351376 0x1aa448680551fda 0x12941a385d3006a 0x1ca027cc0d00b2))))) (q (q (q (q (w 0x396c04f84e9009a 0xfc000805900aa 0xd4027801b0d52 0x2241fe89c2806b) (w 0x1547f6861b0102 0xfe0fd80350002 0xfc1f783eb141d 0x35fa01ac0350c56)) (q (w 0x11ec4dd80c100e6 0x9404f82491dce 0xd1c27485d3009a 0x402c84a5181a) (w 0x44400580db027e 0x2fb2012c055006a 0x164012861b0576 0x7ec01a81d50002))) (q (q (w 0x8e436d40018ea2 0x6c59c40258156 0x60008e48806b 0x12f201fc01b0915) (w 0x6c4f9404d8036 0x14e00d89d4809f 0x125202cc01b1cf9 0x6c09540658036)) (q (w 0x1e600d827c80e7 0x89200dc01b022d 0xb0c18c40858456 0x2661618524811b) (w 0x27a04dc2c304cd 0x5400b40238046 0x2c06d4017801e 0x2ae0418e04813f)))) (q (q (q (w 0x600080031c91 0x30a001c07d0025 0x15fc00e40af80a6 0xa00ec087104e) (w 0x108402740b580a6 0x1041408098809f 0x26613a86330206 0x184a01fc091007d)) (q (w 0x5e1f783eb002e 0x9c205bc61704bd 0x2fe1db822b0452 0xe7c000c1fb0001) (w 0x32e07380008187 0x2067c2a50001 0xec400040d38536 0x3661da800081ab))) (q (q (w 0xcba06dc0c30525 0x12400040dd8186 0x37e17f80008093 0x2070c0c31e99) (w 0x2f9c00040e3867e 0x1ce039800081cf 0x2074cde70001 0x30c36140f38366)) (q (w 0x3e606184e481ef 0x2075c0eb0001 0x41400040218042 0x35e06180d681f7) (w 0x17a000c0430001 0x30c05240438186 0x35c023875480bf 0x11e09f87351e2e)))))) (q (q (q (q (q (w 0x9a052c1d902a5 0x276c09240c3871a 0x35e17688830596 0x382081c7b700fd) (w 0x220c78e82ad1abe 0x21ca015c2ed0056 0x2a1a037c21f00de 0x1c5c06d40e19f62)) (q (w 0x4261ca90c0820b 0x39e31a845d01cd 0x42e7788329101d 0x21c1f9816b03b5) (w 0x106404d410f85a6 0x456017863304ea 0x2a6c08bc2bf02f1 0x279c3a4874b132e))) (q (q (w 0x100408a8d8305da 0x19c416a86170c42 0x2efc01786b10d66 0x39408783f90066) (w 0x19c430b81168233 0x265c17686b10d66 0x279c3a58a9b0e92 0xbc0728bbf1b06)) (q (w 0x43c08c803107f2 0x39cc0e841178066 0x13dc3c089d7008e 0xa2c04d82410806) (w 0xbc31982751cca 0x9a023c04b00ce 0x21840d088cf1fde 0x360c0e081690932)))) (q (q (q (w 0x24d208cc0e5177e 0x275c3e090330d2e 0x100c27b87811472 0x974020816f0ba2) (w 0x11c07180e9001a 0x46431982751cca 0x45c025844317ae 0x43c5df8067005e)) (q (w 0x34447d400d81ca 0x213c47b88f11012 0x34605480e0808f 0x34e443280f904e5) (w 0x3863ff885b1096 0x3840688c071269 0x110c5eb80ad008e 0x18ac30d80090096))) (q (q (w 0x19c01780e5001a 0x23ea004c10f177e 0x213c45e88f10f9a 0x3edc77882d8801b) (w 0x1a2403886710506 0x25e405e8517163e 0x279c3a489970e8a 0xfe407e802f0016)) (q (w 0x2f40058299001a 0xbc0878bbf0012 0x11c1278032808f 0x34404404787f2) (w 0x1b247f98a86801b 0x15c0348b690152 0x39cc054810a80af 0xbb43a28a87144a))))) (q (q (q (q (w 0x3fbc061406993ce 0x1a40d08969119e 0x217c602886480d3 0x3402b806910c2) (w 0x29405c400d977e 0x3aa4187821280af 0x43407e83fd0af6 0x22403a82b10c9e)) (q (w 0x15c006862b0c36 0x2f4023804b0886 0x1cc087802f0012 0x2a6c05b81f68013) (w 0x87414682ad06aa 0x3ca45188a110dfa 0xbb42da80a92066 0x58437d400d805e))) (q (q (w 0x22f447889010002 0x233a000c0671cca 0x1bec176896902c2 0xbc0549033150e) (w 0x24d401c89e6808f 0x402389311186 0x60338e65005e 0x254c4ac898506ed)) (q (w 0xe601788c91b16 0x22023c635015d 0x14404d4009806a 0x3a4242841518ba) (w 0xbc13a8335061a 0x12028c63500e6 0x3a4069815b0846 0x9d402880e301ce)))) (q (q (q (w 0x3f0421a40058c6a 0x354171808b1d26 0x180416a83d901b2 0xfe435986b10c42) (w 0x15406580210106 0x2ec01040518012 0x2601a80510012 0x2584649899115a1)) (q (w 0x14643081a10432 0x16a4155838518e9 0x3247ef8f290d92 0x256c028813f1926) (w 0x68444989311fde 0xbc033886111fa 0x1d141c2802a80a3 0x10e0218bc48057))) (q (q (w 0x19c0178979144a 0x18841e44055827e 0x15e0048087104e 0x10a023c091008d) (w 0x1c6c38f86cb1492 0x10e09f8067005e 0x23dc47e80051b01 0x10040678cfc80d3)) (q (w 0x3ac1858115010a 0xc631982750062 0x43aa838d0019 0x140338e65027e) (w 0x1a46cb80310096 0x2006c057000a 0x344678265027e 0x15c00280310096)))))))) (q (q (q (q (q (q (w 0x2d2000c0671cca 0x16ec3d2805f024e 0x380c05080370b4e 0x23ec12485d30012) (w 0x4042006c02f00ce 0x1e043c98d8f0aae 0x12c09f852100be 0x240447d88f5001a)) (q (w 0xbc03388bd11ee 0x24d2006c0570002 0xdca018cf0f1e52 0x1d140548a251de2) (w 0xc41c689e7150e 0x2cc009403185da 0x16fc02984031346 0x17c54887a50122))) (q (q (w 0x2401789651e1e 0x404009403780ce 0x28941b8832500a6 0x279c54387450122) (w 0x2842d38037071a 0xbc17680090062 0x17e0538c30806f 0x17c04e82510209)) (q (w 0x1bc06b82bf055e 0x1d2c4d280391536 0xe344f387450e92 0xe601782ed12e6) (w 0x23c03b809102c5 0x16fc2dd84030baa 0x1c6c38f879f1492 0x226c787894f13b6)))) (q (q (q (w 0xb2a02fc47512ca 0x279c3a289a5007e 0x1164146805f071a 0x28400185a7040e) (w 0x49c09a80390c6a 0x402b8009006e 0xde017800d05da 0x60402a80430055)) (q (w 0x226c78789591522 0xbc176895f12ca 0x156c808402b827e 0x1e3c5e289531292) (w 0x1d143a6897900aa 0xac1c689e7150e 0x401b804b027e 0xbc00682ed00ae))) (q (q (w 0x2a1c0818a108057 0x2fa01bc2ed050a 0x4c16a804d00b2 0xd22009c009009e) (w 0x296401480398566 0x156c0c582310806 0xe540e6807b011e 0x291c60280790732)) (q (w 0x27402980130096 0xdc04880a3168e 0x21ac01782ed00ce 0x18d446988c91196) (w 0x16ec12580ee8027 0x27443d2818f0316 0x240af802f050a 0x169c103828d008e))))) (q (q (q (q (w 0x13bc050807d0006 0x2334465886b0012 0x159c1234003824e 0xde3c987cb2022) (w 0xa411884030071 0x24404e8251011e 0xdc3a782851e3a 0xe641ca84a3093e)) (q (w 0x291c09b813d180a 0x18d400980030096 0x233446985d319aa 0x21ac46588c9118e) (w 0x19c00682ed0056 0xe02b8001005e 0x279c12485d30161 0x212c0f7885f10ca))) (q (q (w 0x402b8003109e 0x1540354003805e 0x12c0d180270ab6 0x255413289611fde) (w 0x233c4b48b7b1296 0xbc03388610066 0x1cc02b80010006 0x152c04340018106)) (q (w 0x3600080038012 0x186c044808d0c9d 0x24060802f0c56 0xbc01880508027) (w 0x2040094027827e 0xb8474e896e8027 0x348c37e871d059a 0x1f940328097105a)))) (q (q (q (w 0x924004802f0182 0xbc45e88fb11ea 0x9a014c001017a 0x2f405d804b0026) (w 0x4e014800d0002 0x1acc308805b1575 0x1c4c315861b01b6 0xa3403f86c1119e)) (q (w 0xf0c7e18aa305e6 0x30484b81090fc2 0x25e454d871d0e8a 0x230c4148d230dfa) (w 0x234c03188cd1ce6 0x4c43588cb118e 0x405e8009005e 0xf2009c029001a))) (q (q (w 0x9e0048539018a 0x2a1c548838d1e1d 0xb407887d68057 0xaa016c7ef1f32) (w 0x4fc016809705d6 0x30403280270096 0x4c05e8009005e 0x4e000800d0052)) (q (w 0x36c218805d0089 0x1b5c3898f690496 0x8c436088cf059a 0xe6403f86df0e3a) (w 0x1edc37e83c30782 0x35a425b857913a2 0x1f845a382eb0226 0x21ac004815f0182)))))) (q (q (w 0xbc46688d31196 0x231c0318829030e 0x3405e80290026 0x8bc06d400d8002) (w 0x814393871501ba 0x25404980f5000e 0x289416689db06e6 0x2a8c25c8745134a)) (q (w 0xbac00181ef10ca 0x400480c10fb2 0x217c124884f108a 0x3442580671cca) (w 0xc073005e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,13020692512),(2,15503843522),(4,1589400),(5,1761313),(8,132506185343009),(11,1933507),(13,532373156491054271951672852518),(14,136902218064025),(15,1080987068757049377),(16,1753281),(17,878282200948195374),(18,193128923104871765245213884422),(23,46),(26,207),(29,231),(32,15571148966),(36,1499315),(50,123708078530713),(51,115),(54,9150625515233726873794),(65,241),(76,9150666051476314464303),(79,704545),(85,15034073232),(86,16175128782),(92,12886179873),(102,412439344547089440561368749610893110755334),(103,1400971),(111,15168323767),(113,1851573),(116,15973761197),(118,3813581253694423748267124231403134580783398918),(121,824252749852000390),(123,282280554021248159845097685010),(125,12282314909),(127,963870385950072966),(131,1035951072483262497),(136,12214255649),(172,15168323762),(226,1117015865776078881),(247,1116998272918429726),(272,113643491624268673533354039),(280,14905419600110310195234),(291,930967483754975380807849967688),(296,14942074387581001416719),(314,1892579),(331,30226687643573136355033104),(335,31435871780642546117820438),(400,8596943934656338837640),(459,113643491678320666228826199),(462,16711958738),(471,257522661221303457866307723295),(475,1999043),(724,23757471843),(872,3547439),(968,1080944184179867760),(1218,9150621011627119288416),(1227,3449209),(1246,36573843430029008950460454),(1259,3547423),(1261,11142297321521979711530),(1305,3449175),(1308,3383639),(1337,2941271),(1338,15101075609),(1357,3481969),(1378,36573843362457421347078166),(1427,299615645646426766220475121711),(1428,31435871654542306642878486),(1576,12953264273),(1718,71939609680763667063554191),(1733,8486511180284925698087),(1735,12617969311018801094687),(1737,123158188392481),(1793,1080977173152276544),(1815,13577348635934797389872),(1816,111225640025577860217970735),(1842,15503081502),(1919,1008905284121591904),(1924,123158187950113),(1962,123617129618052973334986786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2576210 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x380a001c01d0011 0x1e47b8005015a 0x3dc4eb818b03a5 0x16a42dd829f0f4a) (w 0xe1c1c78f550f36 0x91c2668d8e801b 0x1c6c4cb8a33072e 0xb9416684a3093e)) (q (w 0x174c5628067001a 0x4fc290802f0492 0x16ec5398d8e801b 0x1e6c12885a9096a) (w 0xe3c0338f550462 0xbc1248ac5070e 0x28e40764013827e 0x276a00ec13f0f5e))) (q (q (w 0x38bc1578465019a 0x27400982e5003a 0x4fc2e9800d0146 0x1aca006c02f0a42) (w 0x3c22008c61b0022 0x23dc0038107001a 0x71404f887311f2 0x2e4008801f0006)) (q (w 0x35b419040078002 0x3631982750082 0x9740bd80ff02f9 0x3a40718eff001a) (w 0x18cc002806d0132 0x754004802f04ea 0x440018d930016 0xa5a002c0010172)))) (q (q (q (w 0x146c54d8e3108ca 0x2b141d784070e62 0x362c4c28b2906e6 0xe344a88005020e) (w 0x31c09f800703d2 0x71404f81111b26 0x2e4008801f0006 0x92002c02f0002)) (q (w 0x1b4416689db00c2 0x1f2c0a081390812 0x174c1108ac5137a 0x7bc17685210492) (w 0x213c732885b10be 0x4400f8005108a 0x2e40178003038a 0x4446c980c700ce))) (q (q (w 0x3ca001c001013e 0xdf400481470296 0x1602480fb019e 0x1400180650011) (w 0x2aa000c0010172 0xd4004800118a2 0xc53a80088007 0xe1f780018002)) (q (w 0x2002c00f0001 0x54000400787da 0x2e00c80008013 0x2c9c00d802111dd) (w 0x19c419289250ba6 0xedc0ac839d0492 0x37c00b88c10c2e 0x401d89190f22))))) (q (w 0x2c00480070006 0x40028023000a 0x4180090016 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h40 h59 h61 h79 h92 h94 h95 h109 h114 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576210 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3921,(R u1 Z12 1),(R u1 Z12 1)⟩,Z815,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u117 Z2730 117)⟩,⟨⟨Z249,Z3995,Z249,Z249⟩,(R u82 Z999 82),Z2002,Z3001⟩,⟨⟨(R u65 Z437 65),Z4077,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2201,Z3467⟩,⟨Z619,(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2377 u109 109),Z3724⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3940 u79 79),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R u1 Z838 1) 18),Z1790,(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨Z316,Z4018,Z316,Z316⟩,(R u117 Z1064 117),(R u40 Z2026 40),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z501,Z4098,Z501,Z501⟩,Z1233,Z2229,Z3543⟩,⟨Z678,(R u61 Z1454 61),(R (R Z2485 u104 104) u128 128),Z3789⟩⟩,⟨⟨⟨Z159,Z3958,Z159,Z159⟩,Z917,(R u34 Z1813 34),(R u40 Z2878 40)⟩,⟨⟨(R Z350 u79 79),Z4037,(R Z350 u79 79),(R Z350 u79 79)⟩,(R Z1126 u94 94),Z2106,Z3323⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,Z1277,Z2261,Z3603⟩,⟨(R Z720 u94 94),Z1512,Z2623,Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3977 u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,Z961,Z1905,Z2946⟩,⟨⟨(R Z401 u104 104),Z4056,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1182,(R u98 Z2154 98),Z3397⟩,⟨⟨Z569,Z4154,Z569,Z569⟩,(R u82 Z1334 82),(R u61 Z2296 61),Z3645⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),Z2673,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3925,(R u65 Z24 65),(R u65 Z24 65)⟩,Z819,Z1763,(R u117 Z2739 117)⟩,⟨⟨Z287,Z3999,Z287,Z287⟩,(R u82 Z1012 82),(R Z2007 u104 104),(R u126 Z3010 126)⟩,⟨⟨(R u65 Z446 65),Z4082,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1218,Z2211,Z3493⟩,⟨Z630,Z1399,(R (R Z2430 u79 79) u109 109),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3944,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z864 65) 82),Z1794,(R u126 Z2799 126)⟩,⟨⟨Z320,Z4022,Z320,Z320⟩,Z1076,(R u40 Z2033 40),(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z513,(R Z4104 u109 109),Z513,Z513⟩,Z1239,Z2235,Z3560⟩,⟨Z692,(R u61 Z1466 61),(R Z2513 u53 53),Z3800⟩⟩,⟨⟨⟨Z174,(R Z3963 u79 79),Z174,Z174⟩,Z935,(R u98 Z1839 98),Z2898⟩,⟨⟨(R u40 Z360 40),Z4041,(R u40 Z360 40),(R u40 Z360 40)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2119 34),Z3328⟩,⟨⟨Z542,(R Z4127 u109 109),Z542,Z542⟩,Z1286,Z2267,Z3616⟩,⟨Z735,Z1606,(R Z2641 u123 123),Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,Z966,(R u98 Z1937 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z405 u104 104),Z4062,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1189,(R u98 Z2161 98),Z3432⟩,⟨⟨Z592,Z4163,Z592,Z592⟩,Z1349,Z2331,Z3683⟩,⟨Z787,(R u98 (R u65 Z1689 65) 98),Z2681,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3929,(R u65 Z28 65),(R u65 Z28 65)⟩,Z823,Z1770,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z300,Z4006,Z300,Z300⟩,Z1037,(R u40 Z2013 40),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z452 65),Z4086,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1225,(R Z2220 u123 123),Z3506⟩,⟨Z634,Z1404,(R u40 Z2453 40),Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3948,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R Z900 u2 2) 18),Z1799,(R u127 Z2841 127)⟩,⟨⟨Z330,Z4026,Z330,Z330⟩,(R u18 Z1087 18),Z2068,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z521,Z4110,Z521,Z521⟩,Z1262,Z2252,Z3577⟩,⟨Z701,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3828⟩⟩,⟨⟨⟨Z184,(R Z3967 u79 79),Z184,Z184⟩,Z941,Z1852,(R (R Z2910 u104 104) u128 128)⟩,⟨⟨Z380,Z4047,Z380,Z380⟩,Z1156,(R u34 Z2131 34),Z3339⟩,⟨⟨Z554,Z4133,Z554,Z554⟩,(R u18 Z1296 18),Z2271,Z3620⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2647,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3986,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z971 18),(R u98 Z1950 98),Z2965⟩,⟨⟨(R u1 Z415 1),Z4067,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1197,Z2185,Z3445⟩,⟨Z606,(R (R Z1364 u31 31) u59 59),(R Z2354 u62 62),Z3691⟩,⟨Z791,(R u34 Z1721 34),Z2691,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3934,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z828 u79 79),Z1780,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z309,Z4012,Z309,Z309⟩,Z1057,(R u40 Z2019 40),Z3111⟩,⟨⟨Z486,Z4092,Z486,Z486⟩,Z1229,Z2224,Z3536⟩,⟨(R (R Z666 u79 79) u109 109),Z1412,Z2468,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3952,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z906 82),(R u34 Z1803 34),(R u127 Z2849 127)⟩,⟨⟨Z342,Z4032,Z342,Z342⟩,(R u82 Z1109 82),Z2089,Z3317⟩,⟨⟨Z528,Z4115,Z528,Z528⟩,Z1268,Z2256,Z3586⟩,⟨Z710,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3847⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3971 u79 79) u109 109),(R Z190 u66 66),(R Z190 u66 66)⟩,Z951,(R u117 Z1881 117),(R u61 Z2919 61)⟩,⟨⟨Z387,Z4052,Z387,Z387⟩,(R Z1177 u95 95),(R u98 Z2145 98),Z3378⟩,⟨⟨(R Z561 u79 79),Z4139,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u18 Z1306 18),Z2283,Z3639⟩,⟨Z779,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2664,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3990,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z983 18),(R (R Z1984 u47 47) u55 55),Z2994⟩,⟨⟨(R u1 Z423 1),Z4071,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1210,(R (R Z2196 u47 47) u59 59),Z3462⟩,⟨(R Z615 u92 92),(R (R Z1388 u92 92) u95 95),Z2370,Z3716⟩,⟨Z795,(R u98 Z1732 98),(R Z2696 u114 114),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3922,(R u1 Z14 1),(R u1 Z14 1)⟩,Z816,Z1746,(R u117 Z2732 117)⟩,⟨⟨(R Z270 u2 2),Z3996,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u82 Z1000 82),Z2003,(R u126 Z3003 126)⟩,⟨⟨(R u65 Z440 65),Z4079,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1215,Z2203,Z3488⟩,⟨Z620,(R (R Z1393 u95 95) u123 123),(R u127 Z2414 127),Z3741⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3941,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z840 1) 18),Z1791,(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z317,Z4019,Z317,Z317⟩,(R u117 Z1065 117),(R u40 Z2028 40),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4099,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1234,Z2230,Z3553⟩,⟨Z679,(R u61 Z1456 61),(R (R Z2486 u104 104) u128 128),Z3791⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3959,(R Z164 u2 2),(R Z164 u2 2)⟩,Z922,(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R Z351 u79 79),Z4038,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1129,(R Z2112 u109 109),Z3324⟩,⟨⟨Z534,Z4122,Z534,Z534⟩,Z1280,Z2262,Z3613⟩,⟨(R Z721 u94 94),Z1514,Z2627,Z3860⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3978 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,Z962,(R u40 (R u34 Z1916 34) 40),Z2947⟩,⟨⟨(R Z402 u104 104),Z4057,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1184,(R u98 Z2157 98),Z3412⟩,⟨⟨Z572,Z4155,Z572,Z572⟩,(R (R Z1337 u92 92) u94 94),(R Z2298 u47 47),Z3651⟩,⟨Z784,(R u34 (R u1 Z1666 1) 34),Z2678,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z820,Z1766,(R u117 Z2745 117)⟩,⟨⟨Z288,Z4000,Z288,Z288⟩,(R Z1021 u92 92),(R Z2008 u104 104),(R Z3015 u114 114)⟩,⟨⟨(R u65 Z447 65),(R Z4083 u109 109),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1222,Z2214,Z3495⟩,⟨Z631,Z1400,Z2435,Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3945,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z866 65) 82),Z1795,(R u127 (R u117 Z2834 117) 127)⟩,⟨⟨Z322,Z4023,Z322,Z322⟩,(R u18 Z1077 18),Z2064,(R u126 Z3220 126)⟩,⟨⟨Z517,Z4105,Z517,Z517⟩,Z1247,Z2240,Z3561⟩,⟨Z694,(R u61 Z1467 61),(R u117 Z2525 117),Z3813⟩⟩,⟨⟨⟨Z175,(R Z3964 u79 79),Z175,Z175⟩,Z936,(R u98 Z1840 98),(R (R Z2906 u104 104) u128 128)⟩,⟨⟨(R u40 Z362 40),Z4042,(R u40 Z362 40),(R u40 Z362 40)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2122 34),Z3333⟩,⟨⟨Z546,(R Z4129 u109 109),Z546,Z546⟩,Z1288,Z2268,Z3617⟩,⟨(R Z746 u47 47),Z1617,(R Z2642 u123 123),Z3864⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3983,(R u65 Z225 65),(R u65 Z225 65)⟩,Z967,(R u98 Z1938 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z406,Z4063,Z406,Z406⟩,Z1190,(R u98 Z2163 98),Z3434⟩,⟨⟨Z595,Z4165,Z595,Z595⟩,Z1355,Z2333,Z3684⟩,⟨Z788,(R u98 (R u65 Z1692 65) 98),Z2682,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3930 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z824 u79 79),Z1777,(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z303,Z4009,Z303,Z303⟩,(R Z1048 u53 53),(R u40 Z2014 40),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,Z1226,(R Z2221 u123 123),Z3517⟩,⟨Z643,Z1406,(R (R Z2458 u47 47) u64 64),Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3949,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z901 82),(R u40 (R u34 Z1800 34) 40),(R u127 (R u117 Z2843 117) 127)⟩,⟨⟨Z332,Z4028,Z332,Z332⟩,(R u18 Z1094 18),Z2076,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z522,Z4111,Z522,Z522⟩,Z1264,Z2253,Z3578⟩,⟨Z702,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3829⟩⟩,⟨⟨⟨Z185,(R Z3968 u79 79),Z185,Z185⟩,Z948,Z1854,(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z382,Z4048,Z382,Z382⟩,Z1158,(R u34 Z2134 34),Z3341⟩,⟨⟨Z558,Z4135,Z558,Z558⟩,(R u18 Z1297 18),Z2273,Z3632⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2652,Z3881⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3987,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z972 18),(R Z1955 u104 104),Z2968⟩,⟨⟨(R u1 Z417 1),Z4068,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1199,(R (R Z2191 u47 47) u59 59),Z3449⟩,⟨(R Z612 u92 92),(R (R Z1366 u31 31) u59 59),(R u126 Z2367 126),Z3697⟩,⟨Z792,(R u34 (R Z1729 u2 2) 34),Z2692,Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3936,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z830,Z1781,(R u126 (R u117 Z2781 117) 126)⟩,⟨⟨Z310,Z4013,Z310,Z310⟩,(R u117 Z1058 117),(R u40 Z2020 40),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z488,Z4095,Z488,Z488⟩,Z1230,Z2226,Z3539⟩,⟨(R (R Z670 u79 79) u109 109),Z1413,Z2474,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3953,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z907 82),(R u40 (R u34 Z1810 34) 40),(R u127 Z2850 127)⟩,⟨⟨Z345,Z4034,Z345,Z345⟩,(R u82 Z1114 82),Z2093,Z3318⟩,⟨⟨Z529,Z4116,Z529,Z529⟩,Z1271,Z2257,Z3591⟩,⟨Z715,Z1501,(R (R Z2616 u55 55) u59 59),Z3848⟩⟩,⟨⟨⟨Z194,(R Z3972 u79 79),Z194,Z194⟩,Z952,(R u117 Z1888 117),Z2922⟩,⟨⟨Z391,Z4053,Z391,Z391⟩,(R Z1179 u95 95),(R u98 Z2148 98),Z3384⟩,⟨⟨(R Z563 u79 79),Z4145,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u18 Z1308 18),(R u61 Z2286 61),Z3641⟩,⟨Z780,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2665,Z3898⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3992,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z984 18),Z1995,Z2995⟩,⟨⟨(R u1 Z424 1),Z4073,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1211,Z2197,Z3463⟩,⟨(R Z616 u92 92),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u126 Z2371 126),Z3719⟩,⟨Z796,(R u98 Z1735 98),(R Z2697 u114 114),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3923,(R u1 Z16 1),(R u1 Z16 1)⟩,Z817,Z1751,(R u117 Z2733 117)⟩,⟨⟨Z275,(R Z3997 u109 109),Z275,Z275⟩,(R u82 Z1008 82),(R Z2005 u104 104),(R u126 Z3004 126)⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1216,Z2207,Z3489⟩,⟨Z621,Z1395,(R u127 Z2416 127),Z3745⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3942,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 (R u65 Z859 65) 82),Z1792,(R u126 Z2793 126)⟩,⟨⟨Z318,Z4020,Z318,Z318⟩,(R u117 Z1069 117),(R u40 Z2029 40),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4100,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1235,Z2231,Z3555⟩,⟨Z681,(R u61 Z1457 61),(R (R Z2487 u104 104) u128 128),Z3792⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3961 u79 79),(R Z165 u2 2),(R Z165 u2 2)⟩,Z926,(R u98 Z1828 98),Z2889⟩,⟨⟨(R Z352 u79 79),Z4039,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1135,(R Z2115 u109 109),Z3325⟩,⟨⟨Z536,(R Z4124 u109 109),Z536,Z536⟩,Z1282,Z2265,Z3614⟩,⟨(R Z722 u94 94),(R Z1522 u62 62),Z2630,Z3861⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3979 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z963,(R u40 (R u34 Z1917 34) 40),Z2948⟩,⟨⟨(R Z403 u104 104),Z4059,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1186,(R u98 Z2158 98),Z3418⟩,⟨⟨Z588,Z4156,Z588,Z588⟩,Z1341,Z2329,Z3670⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),Z2679,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z821,Z1768,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R Z296 u66 66),Z4003,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1023,(R Z2009 u104 104),Z3071⟩,⟨⟨(R u65 Z449 65),(R Z4084 u109 109),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1223,(R Z2217 u123 123),Z3496⟩,⟨Z632,Z1401,(R u40 Z2446 40),Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3946,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z890 18),Z1796,(R u127 Z2837 127)⟩,⟨⟨Z323,(R Z4024 u109 109),Z323,Z323⟩,(R u18 Z1081 18),Z2065,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z518,Z4106,Z518,Z518⟩,Z1251,Z2242,Z3572⟩,⟨Z695,(R Z1468 u31 31),(R Z2538 u114 114),Z3823⟩⟩,⟨⟨⟨Z176,(R Z3965 u79 79),Z176,Z176⟩,Z937,(R u98 Z1841 98),(R Z2907 u128 128)⟩,⟨⟨(R u40 Z372 40),Z4044,(R u40 Z372 40),(R u40 Z372 40)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2125 34),Z3335⟩,⟨⟨Z547,(R Z4130 u109 109),Z547,Z547⟩,(R u18 Z1290 18),Z2269,Z3618⟩,⟨(R (R Z747 u31 31) u47 47),Z1623,(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3984,(R u65 Z226 65),(R u65 Z226 65)⟩,Z969,(R u98 Z1948 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z411 1),Z4065,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1191,Z2166,Z3437⟩,⟨Z598,(R Z1362 u31 31),Z2342,Z3686⟩,⟨Z789,(R u98 (R u65 Z1694 65) 98),Z2683,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3931,(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z825 u79 79),Z1778,(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z306,Z4010,Z306,Z306⟩,Z1051,(R u40 Z2016 40),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z459,Z4089,Z459,Z459⟩,Z1227,(R Z2222 u123 123),Z3521⟩,⟨Z650,Z1407,Z2462,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z902 82),(R u34 Z1801 34),(R u127 (R u117 Z2846 117) 127)⟩,⟨⟨Z333,Z4030,Z333,Z333⟩,(R u82 Z1103 82),Z2077,(R u127 Z3260 127)⟩,⟨⟨Z524,Z4112,Z524,Z524⟩,Z1265,Z2254,Z3579⟩,⟨Z704,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2594,Z3830⟩⟩,⟨⟨⟨Z186,(R Z3969 u79 79),Z186,Z186⟩,Z949,Z1867,Z2912⟩,⟨⟨Z384,Z4050,Z384,Z384⟩,Z1161,(R u34 Z2135 34),Z3352⟩,⟨⟨(R Z559 u79 79),Z4137,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u18 Z1299 18),Z2275,Z3633⟩,⟨Z777,(R (R Z1631 u31 31) u64 64),Z2653,Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3988,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z981 18),Z1958,(R Z2990 u62 62)⟩,⟨⟨(R u1 Z420 1),(R Z4069 u109 109),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1200,(R (R Z2193 u47 47) u59 59),Z3452⟩,⟨Z613,(R (R Z1367 u31 31) u59 59),Z2368,Z3704⟩,⟨Z793,(R u98 Z1730 98),Z2693,Z3912⟩⟩⟩,⟨⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R u18 (R u1 Z833 1) 18),Z1782,(R u117 Z2782 117)⟩,⟨⟨Z314,Z4014,Z314,Z314⟩,(R u117 Z1059 117),(R u40 Z2021 40),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z497,Z4096,Z497,Z497⟩,Z1231,Z2227,Z3540⟩,⟨Z671,Z1418,(R (R Z2482 u104 104) u128 128),Z3784⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z910 82),(R u40 (R u34 Z1811 34) 40),(R u127 Z2852 127)⟩,⟨⟨(R Z347 u79 79),Z4035,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1115 82),Z2094,Z3319⟩,⟨⟨Z530,Z4118,Z530,Z530⟩,Z1273,Z2258,Z3601⟩,⟨(R Z718 u94 94),Z1502,(R (R Z2619 u55 55) u59 59),Z3849⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3973 u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,Z953,(R u117 Z1894 117),(R u61 Z2930 61)⟩,⟨⟨Z396,Z4054,Z396,Z396⟩,(R Z1180 u95 95),(R u98 Z2151 98),Z3385⟩,⟨⟨(R Z564 u79 79),Z4147,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u82 Z1322 82),(R u61 Z2293 61),Z3642⟩,⟨Z781,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2670,Z3899⟩⟩,⟨⟨⟨Z244,Z3993,Z244,Z244⟩,(R u18 Z985 18),Z1997,(R u126 Z2997 126)⟩,⟨⟨(R u1 Z426 1),Z4075,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,Z2198,Z3464⟩,⟨(R Z617 u92 92),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u126 Z2374 126),Z3721⟩,⟨Z797,(R u98 Z1736 98),(R Z2699 u114 114),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3924,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z818,Z1754,(R u117 Z2736 117)⟩,⟨⟨Z282,(R Z3998 u109 109),Z282,Z282⟩,(R u82 Z1009 82),(R Z2006 u104 104),Z3007⟩,⟨⟨(R u65 Z443 65),Z4081,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1217,Z2209,Z3491⟩,⟨Z622,Z1398,(R u127 Z2425 127),Z3756⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3943,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z862 65) 82),Z1793,(R u126 Z2794 126)⟩,⟨⟨Z319,Z4021,Z319,Z319⟩,Z1070,(R u40 Z2031 40),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1236,Z2233,Z3559⟩,⟨Z690,(R u61 Z1465 61),Z2488,Z3794⟩⟩,⟨⟨⟨Z172,(R Z3962 u79 79),Z172,Z172⟩,Z934,(R u98 Z1829 98),Z2892⟩,⟨⟨Z353,(R Z4040 u109 109),Z353,Z353⟩,(R Z1150 u31 31),Z2117,Z3327⟩,⟨⟨Z541,(R Z4125 u109 109),Z541,Z541⟩,Z1285,Z2266,Z3615⟩,⟨(R Z723 u94 94),(R Z1525 u62 62),Z2636,Z3862⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3981,(R u1 Z213 1),(R u1 Z213 1)⟩,Z964,(R u98 Z1936 98),Z2958⟩,⟨⟨(R Z404 u104 104),Z4061,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1187,(R u98 Z2160 98),Z3424⟩,⟨⟨Z590,Z4162,Z590,Z590⟩,Z1343,Z2330,Z3680⟩,⟨Z786,(R u34 (R u1 Z1669 1) 34),Z2680,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,Z822,Z1769,(R (R u117 Z2748 117) u125 125)⟩,⟨⟨(R Z298 u66 66),Z4005,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1025,Z2010,Z3091⟩,⟨⟨(R u65 Z450 65),Z4085,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1224,(R Z2219 u123 123),Z3505⟩,⟨Z633,Z1403,(R u40 Z2450 40),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3947,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z894 18),Z1798,(R u127 Z2840 127)⟩,⟨⟨Z329,Z4025,Z329,Z329⟩,(R u18 Z1083 18),Z2067,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z519,Z4108,Z519,Z519⟩,Z1260,Z2250,Z3575⟩,⟨Z698,Z1490,(R u34 (R u18 Z2551 18) 34),Z3826⟩⟩,⟨⟨⟨Z177,(R Z3966 u79 79),Z177,Z177⟩,Z938,(R Z1850 u104 104),(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z374,Z4046,Z374,Z374⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2126 34),Z3337⟩,⟨⟨Z548,(R Z4131 u109 109),Z548,Z548⟩,(R u18 Z1293 18),Z2270,Z3619⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R Z2646 u123 123),Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3985,(R u65 Z227 65),(R u65 Z227 65)⟩,Z970,(R u98 Z1949 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u1 Z414 1),Z4066,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1192,Z2170,Z3439⟩,⟨Z600,(R (R Z1363 u31 31) u59 59),Z2344,Z3688⟩,⟨Z790,(R u98 (R u65 Z1695 65) 98),Z2690,(R Z3908 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3932,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z827 u79 79),Z1779,Z2753⟩,⟨⟨Z308,Z4011,Z308,Z308⟩,(R u117 Z1053 117),(R u40 Z2017 40),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R Z484 u2 2),Z4091,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1228,Z2223,Z3524⟩,⟨Z652,Z1411,Z2465,Z3771⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3951 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z903 82),(R u34 Z1802 34),(R u127 (R u117 Z2847 117) 127)⟩,⟨⟨Z336,Z4031,Z336,Z336⟩,(R u82 Z1108 82),Z2080,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z525,(R Z4114 u109 109),Z525,Z525⟩,Z1267,Z2255,Z3582⟩,⟨Z706,(R (R Z1498 u94 94) u125 125),Z2604,Z3832⟩⟩,⟨⟨⟨Z187,(R Z3970 u79 79),Z187,Z187⟩,Z950,(R Z1877 u53 53),(R u61 Z2918 61)⟩,⟨⟨Z385,Z4051,Z385,Z385⟩,(R Z1176 u95 95),(R u34 Z2137 34),Z3357⟩,⟨⟨(R Z560 u79 79),Z4138,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u18 Z1303 18),(R u61 Z2282 61),Z3635⟩,⟨Z778,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2655,Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3989,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z982 18),(R u40 Z1959 40),(R u126 Z2992 126)⟩,⟨⟨(R u1 Z421 1),Z4070,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,(R (R Z2195 u47 47) u59 59),Z3460⟩,⟨(R Z614 u92 92),Z1381,(R u126 Z2369 126),Z3706⟩,⟨Z794,(R u98 Z1731 98),(R Z2695 u114 114),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3938,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 (R u1 Z836 1) 18),Z1789,(R u117 Z2783 117)⟩,⟨⟨Z315,Z4017,Z315,Z315⟩,Z1063,(R u40 Z2025 40),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z498,Z4097,Z498,Z498⟩,Z1232,Z2228,Z3542⟩,⟨Z677,Z1447,(R Z2484 u128 128),Z3787⟩⟩,⟨⟨⟨Z139,Z3957,Z139,Z139⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),(R u40 (R u34 Z1812 34) 40),Z2859⟩,⟨⟨(R Z348 u79 79),Z4036,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1121 82),Z2100,Z3321⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1274,Z2259,Z3602⟩,⟨Z719,Z1503,(R (R Z2620 u55 55) u59 59),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3975 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,Z960,(R Z1900 u109 109),(R u61 Z2931 61)⟩,⟨⟨Z400,(R Z4055 u109 109),Z400,Z400⟩,(R Z1181 u95 95),(R u98 Z2152 98),Z3395⟩,⟨⟨Z565,Z4149,Z565,Z565⟩,(R u82 Z1323 82),(R u61 Z2295 61),Z3644⟩,⟨Z782,Z1659,Z2671,Z3900⟩⟩,⟨⟨⟨Z247,Z3994,Z247,Z247⟩,(R u82 Z997 82),Z1999,(R u126 Z2998 126)⟩,⟨⟨(R u65 Z434 65),Z4076,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1213,Z2200,Z3465⟩,⟨Z618,(R (R Z1391 u92 92) u123 123),(R u126 Z2375 126),Z3722⟩,⟨Z814,(R u98 Z1739 98),(R u117 Z2727 117),(R Z3919 u79 79)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
