import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2573777 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 12617973936) (lf 1990771) (lf 131956025983066)) (node (lf 32437539397643) (lf 50033618214931) (lf 8658067553) (lf 32437539397643)) (node (lf 129205167022219) (lf 121510733373595) (lf 3293535) (lf 129205167022219)) (node (lf 16443220149) (lf 1612345298024710182) (lf 133051108442136) (lf 16443220149))) (node (node (lf 5033517067) (lf 118210990497927) (lf 1099011914909499570) (lf 5033517067)) (node (lf 121508719730837) (lf 16443416787) (lf 3277079) (lf 121508719730837)) (node (lf 20267261994) (lf 53332555702301) (lf 3359083) (lf 20267261994)) (node (lf 3825541145) (lf 131957033582760) (lf 1687630) (lf 3825541145))) (node (node (lf 10403094675) (lf 120410416455883) (lf 1990839) (lf 10403094675)) (node (lf 56628540203047) (lf 12617996332616565440534) (lf 3424567) (lf 56628540203047)) (node (lf 16174686381) (lf 8265136760400524181660) (lf 3375481) (lf 16174686381)) (node (lf 846779546229620890) (lf 1062978719843958954) (lf 138550143057966) (lf 846779546229620890))) (node (node (lf 100615582834835) (lf 1695823) (lf 14020102025498824900668) (lf 100615582834835)) (node (lf 12416589993) (lf 119311441764505) (lf 3162439) (lf 12416589993)) (node (lf 837769598330101906) (lf 15101296800) (lf 3408255) (lf 837769598330101906)) (node (lf 16980091067) (lf 130307900154029) (lf 133053390143546) (lf 16980091067)))) (node (node (node (lf 9799024774) (lf 21743960140) (lf 1666395641519816786) (lf 133055940280416)) (node (lf 120407060603027) (lf 133605361361107) (lf 3187075) (lf 120407060603027)) (node (lf 1053944578930204810) (lf 120960977551514) (lf 3440993) (lf 1053944578930204810)) (node (lf 1396146674501828646) (lf 128108608413863) (lf 102265050841116) (lf 1396146674501828646))) (node (node (lf 11476885643) (lf 127007486173319) (lf 7852679221) (lf 11476885643)) (node (lf 15100813469) (lf 16443482325) (lf 3195173) (lf 15100813469)) (node (lf 97318524510351) (lf 139103322218715) (lf 3309933) (lf 97318524510351)) (node (lf 12416622745) (lf 59930564976683) (lf 1884262) (lf 12416622745))) (node (node (lf 12013723795) (lf 120410416439435) (lf 133056343752886) (lf 12013723795)) (node (lf 127005338443943) (lf 14430134471) (lf 3391803) (lf 127005338443943)) (node (lf 32439284441139) (lf 6510338135) (lf 3473785) (lf 32439284441139)) (node (lf 102816283967642) (lf 62129722712141) (lf 123157516910646) (lf 102816283967642))) (node (node (lf 963870385950048390) (lf 113813011087502) (lf 139104664527037) (lf 963870385950048390)) (node (lf 1400875) (lf 123709622493337) (lf 3457359) (lf 1400875)) (node (lf 1482805) (lf 194620672491619) (lf 3539327) (lf 1482805)) (node (lf 139100906021021) (lf 1135039063399416012) (lf 128656685744206) (lf 139100906021021)))) (node (node (node (lf 10134610055) (lf 14228750536) (lf 16443662563) (lf 133056342933606)) (node (lf 120409073868947) (lf 981902380739747986) (lf 3293443) (lf 120409073868947)) (node (lf 11879686315) (lf 68725987057755) (lf 3309923) (lf 11879686315)) (node (lf 12416639155) (lf 1908841) (lf 123155772080156) (lf 12416639155))) (node (node (lf 112161729912970) (lf 14564270279) (lf 134706483601589) (lf 112161729912970)) (node (lf 1417385) (lf 52232775721031) (lf 3359023) (lf 1417385)) (node (lf 96768768688270) (lf 139103053766861) (lf 3457393) (lf 96768768688270)) (node (lf 1414163272303001642) (lf 1630361895557480490) (lf 2064508) (lf 1414163272303001642))) (node (node (lf 14161436819) (lf 1053955576194228362) (lf 1693423836420964408) (lf 14161436819)) (node (lf 1035923583082487942) (lf 1777753) (lf 3522875) (lf 1035923583082487942)) (node (lf 63225610002451) (lf 6376054863) (lf 3375485) (lf 63225610002451)) (node (lf 68723570860077) (lf 68727060930637) (lf 138550679928886) (lf 68723570860077))) (node (node (lf 48932092846103) (lf 7584096335) (lf 139104597409980) (lf 48932092846103)) (node (lf 58827026554891) (lf 51133398278171) (lf 3424599) (lf 58827026554891)) (node (lf 7852204085) (lf 16242229475) (lf 102264782405656) (lf 7852204085)) (node (lf 16980091053) (lf 1974385) (lf 123159664394326) (lf 16980091053)))) (node (node (node (lf 13355901063) (lf 1468220762757849094) (lf 134706483585203) (lf 138554169589866)) (node (lf 10478164998020038606868) (lf 7852466261) (lf 3449251) (lf 10478164998020038606868)) (node (lf 15906250925) (lf 68725718605853) (lf 3424615) (lf 15906250925)) (node (lf 3825655861) (lf 1621357445551800360) (lf 138548935098396) (lf 3825655861))) (node (node (lf 113259295359110) (lf 1663051) (lf 134706416484532) (lf 113259295359110)) (node (lf 1368103) (lf 47834326425623) (lf 3522863) (lf 1368103)) (node (lf 132503030849709) (lf 123709890928797) (lf 3391859) (lf 132503030849709)) (node (lf 103916399648939) (lf 129758144512202) (lf 126455514972206) (lf 103916399648939))) (node (node (lf 1237015) (lf 14832738507) (lf 68727329366109) (lf 1237015)) (node (lf 7046897705) (lf 53332287332377) (lf 3178821) (lf 7046897705)) (node (lf 102816485367955) (lf 12987084341976450695256) (lf 3473789) (lf 102816485367955)) (node (lf 11658617006051033448476) (lf 132507057873101) (lf 123157785346106) (lf 11658617006051033448476))) (node (node (lf 972878685320454294) (lf 925793) (lf 1056863) (lf 972878685320454294)) (node (lf 129205167038635) (lf 12765570287955624935450) (lf 3359067) (lf 129205167038635)) (node (lf 16443154611) (lf 57731273252903) (lf 123155503644696) (lf 16443154611)) (node (lf 12685090977) (lf 132506990739632) (lf 133055269191766) (lf 12685090977))))) (node (node (node (node (lf 1138823) (lf 12617973920) (lf 64329148555347) (lf 126458870415456)) (node (lf 50029725442059) (lf 63227757748243) (lf 1056881) (lf 50029725442059)) (node (lf 837765199746654346) (lf 120410684874907) (lf 3318163) (lf 837765199746654346)) (node (lf 9002857885867424759956) (lf 15638257891) (lf 138548666662936) (lf 9002857885867424759956))) (node (node (lf 10403045515) (lf 127007083520135) (lf 2007157) (lf 10403045515)) (node (lf 8117414157133615939724) (lf 14832836821) (lf 3522841) (lf 8117414157133615939724)) (node (lf 20267261990) (lf 68725987057693) (lf 3391851) (lf 20267261990)) (node (lf 12416639157) (lf 128108541313192) (lf 1753174) (lf 12416639157))) (node (node (lf 12013707411) (lf 129206509478091) (lf 1892567) (lf 12013707411)) (node (lf 56628540137479) (lf 119311441748167) (lf 3506487) (lf 56628540137479)) (node (lf 16174686377) (lf 9298154428528259072156) (lf 3408249) (lf 16174686377)) (node (lf 103366643826858) (lf 129207784521898) (lf 102266795671606) (lf 103366643826858))) (node (node (lf 118207768879251) (lf 1504253957890457670) (lf 14020102025498824769596) (lf 118207768879251)) (node (lf 15637815465) (lf 123709622509769) (lf 3211591) (lf 15637815465)) (node (lf 1089973376620331187) (lf 15101264032) (lf 3441023) (lf 1089973376620331187)) (node (lf 103916399665309) (lf 139104396091597) (lf 138550948364346) (lf 103916399665309)))) (node (node (node (lf 1105927) (lf 1679561) (lf 1666395641519816754) (lf 138553498501216)) (node (lf 102814874558603) (lf 133605361377491) (lf 3195139) (lf 102814874558603)) (node (lf 1053944579064422538) (lf 990912328639266970) (lf 3490145) (lf 1053944579064422538)) (node (lf 1396146674501828630) (lf 15504007335) (lf 113260167282716) (lf 1396146674501828630))) (node (node (lf 13624369291) (lf 963883583378350214) (lf 13724936101522781667380) (lf 13624369291)) (node (lf 15100813465) (lf 14832803989) (lf 3309861) (lf 15100813465)) (node (lf 97318524477583) (lf 123709890977949) (lf 3375473) (lf 97318524477583)) (node (lf 12416524441) (lf 1630362445917470794) (lf 1917034) (lf 12416524441))) (node (node (lf 14161207443) (lf 129206509461643) (lf 7852597337) (lf 14161207443)) (node (lf 100617059360903) (lf 14430134423) (lf 3440955) (lf 100617059360903)) (node (lf 63225610018867) (lf 6510338127) (lf 3539321) (lf 63225610018867)) (node (lf 1548349) (lf 62129722712109) (lf 128655075131446) (lf 1548349))) (node (node (lf 1253401) (lf 13893189774) (lf 139104664395965) (lf 1253401)) (node (lf 32438747504683) (lf 123709622395033) (lf 3293523) (lf 32438747504683)) (node (lf 3825639475) (lf 194621209362531) (lf 85772107743256) (lf 3825639475)) (node (lf 12685058205) (lf 1080994218401956012) (lf 131955220676686) (lf 12685058205)))) (node (node (node (lf 11208351879) (lf 1630279) (lf 16443662547) (lf 138553901154406)) (node (lf 120409073868939) (lf 1089988771796639890) (lf 3326211) (lf 120409073868939)) (node (lf 12684992683) (lf 53332555816989) (lf 3342691) (lf 12684992683)) (node (lf 12416639143) (lf 7584161895) (lf 126454307012636) (lf 12416639143))) (node (node (lf 113811198697611) (lf 15638012103) (lf 139104664330421) (lf 113811198697611)) (node (lf 1482921) (lf 52232775720983) (lf 3408175) (lf 1482921)) (node (lf 96768768655502) (lf 121510733389981) (lf 3482023) (lf 96768768655502)) (node (lf 1414163272303001626) (lf 130307900334283) (lf 100067235512366) (lf 1414163272303001626))) (node (node (lf 7748434236364146507923) (lf 1053962173263995018) (lf 1693423836420833336) (lf 7748434236364146507923)) (node (lf 1035927981128999046) (lf 6510288983) (lf 3326269) (lf 1035927981128999046)) (node (lf 11289668611578937106450) (lf 12913153249393756520526) (lf 3391869) (lf 11289668611578937106450)) (node (lf 68723570860061) (lf 68727060930605) (lf 113262180548666) (lf 68723570860061))) (node (node (lf 10330573028832560988180) (lf 794703) (lf 139104597278908) (lf 10330573028832560988180)) (node (lf 10994520702001000833034) (lf 51133398212635) (lf 3473751) (lf 10994520702001000833034)) (node (lf 12416622771) (lf 16242262243) (lf 113259898847256) (lf 12416622771)) (node (lf 16980091037) (lf 1657395039200706664) (lf 126458199326806) (lf 16980091037)))) (node (node (node (lf 13356032135) (lf 118211393167559) (lf 16309313747) (lf 133057014022256)) (node (lf 103914654638235) (lf 7852499029) (lf 3482023) (lf 103914654638235)) (node (lf 15906349229) (lf 68725987057749) (lf 3457383) (lf 15906349229)) (node (lf 3825655849) (lf 132506789404873) (lf 1425454) (lf 3825655849))) (node (node (lf 3422773267) (lf 58829040082955) (lf 138554908508340) (lf 3422773267)) (node (lf 30239724216359) (lf 12617996333166656897094) (lf 3309875) (lf 30239724216359)) (node (lf 11879702697) (lf 139103322218701) (lf 3424627) (lf 11879702697)) (node (lf 103916399648923) (lf 129758144512170) (lf 128654538260526) (lf 103916399648923))) (node (node (lf 47832447000599) (lf 15906480331) (lf 68727329366077) (lf 47832447000599)) (node (lf 11879653543) (lf 5973385241) (lf 3195205) (lf 11879653543)) (node (lf 133603213615283) (lf 123709890961569) (lf 3539325) (lf 133603213615283)) (node (lf 12685107381) (lf 132507057873069) (lf 126456320278586) (lf 12685107381))) (node (node (lf 972878685320454292) (lf 1728595) (lf 25636634718) (lf 972878685320454292)) (node (lf 102816082649227) (lf 12765570287405265141786) (lf 3391835) (lf 102816082649227)) (node (lf 12685090997) (lf 1612345848116297798) (lf 126454038577176) (lf 12685090997)) (node (lf 12685025441) (lf 16175169712) (lf 138552827412566) (lf 12685025441))))) (node (node (node (node (lf 1204359) (lf 12617908384) (lf 64329148555315) (lf 128657893703776)) (node (lf 50031738724379) (lf 12470404365078758055954) (lf 1056865) (lf 50031738724379)) (node (lf 1053944579064430763) (lf 120960977617098) (lf 3375457) (lf 1053944579064430763)) (node (lf 1499191) (lf 15638257863) (lf 1277980) (lf 1499191))) (node (node (lf 11476787339) (lf 127008023109831) (lf 8389566579) (lf 11476787339)) (node (lf 10805813401) (lf 16443449557) (lf 3490077) (lf 10805813401)) (node (lf 166029410254886) (lf 123709890978005) (lf 3441003) (lf 166029410254886)) (node (lf 12416639145) (lf 1925227) (lf 1785946) (lf 12416639145))) (node (node (lf 14161191059) (lf 129207314784459) (lf 1892535) (lf 14161191059)) (node (lf 100617059377319) (lf 14564384979) (lf 3522871) (lf 100617059377319)) (node (lf 1080961229026328744) (lf 9298167940976408625308) (lf 3424633) (lf 1080961229026328744)) (node (lf 103366643826842) (lf 1941613) (lf 117659958689846) (lf 103366643826842))) (node (node (lf 100615582834823) (lf 113813078204559) (lf 14020102025498287898684) (lf 100615582834823)) (node (lf 15637881001) (lf 123709622509721) (lf 3260743) (lf 15637881001)) (node (lf 1089971177462849682) (lf 1859683) (lf 3473791) (lf 1089971177462849682)) (node (lf 139100906021045) (lf 139104396091565) (lf 123159127523406) (lf 139100906021045)))) (node (node (node (lf 4764917767) (lf 1745097) (lf 1666395641519685682) (lf 128658296356966)) (node (lf 120407060603019) (lf 120410953375891) (lf 3219847) (lf 120407060603019)) (node (lf 4094009387) (lf 120410617757850) (lf 3514795) (lf 4094009387)) (node (lf 1396146674501730326) (lf 127008828350631) (lf 117658213859356) (lf 1396146674501730326))) (node (node (lf 13624500363) (lf 1035941177416278150) (lf 139104664576213) (lf 13624500363)) (node (lf 123156108116120) (lf 1761367) (lf 3326245) (lf 123156108116120)) (node (lf 96218744414351) (lf 139103053766869) (lf 3408241) (lf 96218744414351)) (node (lf 833265998702641304) (lf 1630362445917470762) (lf 1966192) (lf 833265998702641304))) (node (node (lf 12013756563) (lf 129207314768011) (lf 7852597305) (lf 12013756563)) (node (lf 127005338427527) (lf 14430036119) (lf 3473723) (lf 127005338427527)) (node (lf 63225878454323) (lf 6376087639) (lf 3187075) (lf 63225878454323)) (node (lf 33539064504349) (lf 68726792478797) (lf 131953610063926) (lf 33539064504349))) (node (node (lf 48929945346069) (lf 13893157006) (lf 139104127525053) (lf 48929945346069)) (node (lf 58827026571307) (lf 977398781112287384) (lf 3359063) (lf 58827026571307)) (node (lf 4094074931) (lf 194621209395299) (lf 1245208) (lf 4094074931)) (node (lf 16980091061) (lf 1135037413930401964) (lf 133054732320846) (lf 16980091061)))) (node (node (node (lf 13355835527) (lf 56630687948871) (lf 16443662515) (lf 131957099724906)) (node (lf 837755303000948874) (lf 1089990970819895442) (lf 3350935) (lf 837755303000948874)) (node (lf 15906218155) (lf 68725718605909) (lf 3359079) (lf 15906218155)) (node (lf 828762948696850582) (lf 7047274537) (lf 131951865233436) (lf 828762948696850582))) (node (node (lf 113811198697607) (lf 15638143177) (lf 138554908754132) (lf 113811198697607)) (node (lf 1482925) (lf 52232641470535) (lf 3440943) (lf 1482925)) (node (lf 96218677297294) (lf 139103053766813) (lf 3539313) (lf 96218677297294)) (node (lf 1414163272302936090) (lf 130307900334251) (lf 117659421818926) (lf 1414163272302936090))) (node (node (lf 46731190542357) (lf 761933) (lf 1693423835615526968) (lf 46731190542357)) (node (lf 1384489) (lf 5973401625) (lf 3350935) (lf 1384489)) (node (lf 11289920815357093109778) (lf 1843297) (lf 3416479) (lf 11289920815357093109778)) (node (lf 68723570810909) (lf 13429734148749316948012) (lf 117660227125306) (lf 68723570810909))) (node (node (lf 828750302635278484) (lf 925775) (lf 139104060407996) (lf 828750302635278484)) (node (lf 102816082665643) (lf 12765570287955625001034) (lf 3490135) (lf 102816082665643)) (node (lf 12685058227) (lf 1892455) (lf 117657945423896) (lf 12685058227)) (node (lf 139100905971869) (lf 132507057856689) (lf 128657222615126) (lf 139100905971869)))) (node (node (node (lf 891803995751956615) (lf 127007486189767) (lf 16309313715) (lf 138554572243056)) (node (lf 121506840682651) (lf 14564368595) (lf 3547567) (lf 121506840682651)) (node (lf 1433647) (lf 53332555767837) (lf 3539303) (lf 1433647)) (node (lf 3825655833) (lf 132506789404841) (lf 1490998) (lf 3825655833))) (node (node (lf 5570453523) (lf 58829979639883) (lf 1990887) (lf 5570453523)) (node (lf 56628540153895) (lf 12617996333166656897046) (lf 3359031) (lf 56628540153895)) (node (lf 132503030849705) (lf 123709890863261) (lf 3473779) (lf 132503030849705)) (node (lf 103916399583387) (lf 1062978719843958954) (lf 131953073193006) (lf 103916399583387))) (node (node (lf 47832446984199) (lf 15906611405) (lf 68726792364093) (lf 47832446984199)) (node (lf 12416524455) (lf 6510288921) (lf 3293509) (lf 12416524455)) (node (lf 102816619585683) (lf 15101296856) (lf 3359103) (lf 102816619585683)) (node (lf 12685107373) (lf 139104127639757) (lf 128655343566906) (lf 12685107373))) (node (node (lf 1269787) (lf 63227757764691) (lf 1056893) (lf 1269787)) (node (lf 129205167055019) (lf 121510733439179) (lf 3490139) (lf 129205167055019)) (node (lf 16443187381) (lf 1612345848116297766) (lf 128653061865496) (lf 16443187381)) (node (lf 12416589985) (lf 16175136944) (lf 123159932829786) (lf 12416589985))))) (node (node (node (node (lf 1204363) (lf 12349472928) (lf 64329148424243) (lf 131956428636256)) (node (lf 102814874558611) (lf 120410953392339) (lf 3162371) (lf 102814874558611)) (node (lf 1053937981860438154) (lf 120960977617050) (lf 3408225) (lf 1053937981860438154)) (node (lf 31339772796967) (lf 15638257831) (lf 100066027552796) (lf 31339772796967))) (node (node (lf 13624270987) (lf 118211393151111) (lf 7852679253) (lf 13624270987)) (node (lf 123705863938201) (lf 14564368533) (lf 3178789) (lf 123705863938201)) (node (lf 97318524510375) (lf 123709890977997) (lf 3457387) (lf 97318524510375)) (node (lf 12416639129) (lf 59930565173291) (lf 1835104) (lf 12416639129))) (node (node (lf 10403111059) (lf 129207314800843) (lf 1761463) (lf 10403111059)) (node (lf 96218610196615) (lf 14564384967) (lf 3359035) (lf 96218610196615)) (node (lf 1466419) (lf 6510338139) (lf 3449251) (lf 1466419)) (node (lf 103366643761306) (lf 68727060930667) (lf 119858981978166) (lf 103366643761306))) (node (node (lf 963853893275631750) (lf 13893189830) (lf 139104664527069) (lf 963853893275631750)) (node (lf 1044936280432255142) (lf 119311441666201) (lf 3440975) (lf 1044936280432255142)) (node (lf 1089973376486105234) (lf 63229100089443) (lf 3506559) (lf 1089973376486105234)) (node (lf 139100906021037) (lf 139104127393965) (lf 126457662455886) (lf 139100906021037)))) (node (node (node (lf 4765048839) (lf 1745101) (lf 1666395090623021106) (lf 131956831289446)) (node (lf 120409073885339) (lf 133605361344659) (lf 3285391) (lf 120409073885339)) (node (lf 7315365933) (lf 1810525) (lf 3162467) (lf 7315365933)) (node (lf 1396146124410372118) (lf 1044962122311188646) (lf 119857237147676) (lf 1396146124410372118))) (node (node (lf 94568470126730) (lf 1035945575462789254) (lf 139104664576181) (lf 94568470126730)) (node (lf 160532187676712) (lf 52232775721043) (lf 3162411) (lf 160532187676712)) (node (lf 96768768688294) (lf 121510733455517) (lf 3441009) (lf 96768768688294)) (node (lf 1531963) (lf 1630362445917274154) (lf 1982578) (lf 1531963))) (node (node (lf 14161240211) (lf 981897982156300426) (lf 1693423836420964440) (lf 14161240211)) (node (lf 819750800968704134) (lf 972895731106496662) (lf 3506491) (lf 819750800968704134)) (node (lf 63225878470707) (lf 6376087631) (lf 3219847) (lf 63225878470707)) (node (lf 33539064438813) (lf 68726792478765) (lf 133053121708086) (lf 33539064438813))) (node (node (lf 3825410071) (lf 113813011087502) (lf 139104597410012) (lf 3825410071)) (node (lf 58827831894059) (lf 1794139) (lf 3408215) (lf 58827831894059)) (node (lf 4094107701) (lf 15705358563) (lf 95667712540696) (lf 4094107701)) (node (lf 12684992669) (lf 1135039063399170220) (lf 138552290541646) (lf 12684992669)))) (node (node (node (lf 11208417415) (lf 56630687883271) (lf 134706483716275) (lf 133056611369066)) (node (lf 981870491076804746) (lf 6241820755) (lf 3416479) (lf 981870491076804746)) (node (lf 12685025453) (lf 68725718605901) (lf 3408231) (lf 12685025453)) (node (lf 1515577) (lf 7584161833) (lf 133051376877596) (lf 1515577))) (node (node (lf 95667109314694) (lf 127557845983430) (lf 138554908754100) (lf 95667109314694)) (node (lf 12081004712) (lf 52232641470487) (lf 3457327) (lf 12081004712)) (node (lf 11879702701) (lf 139103322218709) (lf 3359091) (lf 11879702701)) (node (lf 1414162721943142426) (lf 130307900137643) (lf 123156980039726) (lf 1414162721943142426))) (node (node (lf 954862087519248530) (lf 893005) (lf 2072701) (lf 954862087519248530)) (node (lf 3825541159) (lf 6510288981) (lf 3547567) (lf 3825541159)) (node (lf 102816619602099) (lf 6510338141) (lf 3441021) (lf 102816619602099)) (node (lf 68723570745373) (lf 139104396091627) (lf 119859250413626) (lf 68723570745373))) (node (node (lf 972878684850667668) (lf 794701) (lf 1139544861982818492) (lf 972878684850667668)) (node (lf 129204361732267) (lf 12765570287955625000986) (lf 3539287) (lf 129204361732267)) (node (lf 12148170901) (lf 57731273482279) (lf 119856968712216) (lf 12148170901)) (node (lf 9298010295745849426076) (lf 16175169768) (lf 131955757547606) (lf 9298010295745849426076)))) (node (node (node (lf 335897) (lf 113812943986823) (lf 16309182643) (lf 138554706460786)) (node (lf 103914386186389) (lf 14832804051) (lf 3383707) (lf 103914386186389)) (node (lf 166029410254886) (lf 68725987057741) (lf 3342697) (lf 166029410254886)) (node (lf 3825639449) (lf 132506789159081) (lf 1523770) (lf 3825639449))) (node (node (lf 10134659219) (lf 58829174300683) (lf 1990871) (lf 10134659219)) (node (lf 30239724199943) (lf 12617996333166656798742) (lf 3408183) (lf 30239724199943)) (node (lf 16174686383) (lf 139103322218653) (lf 3309941) (lf 16174686383)) (node (lf 102816351084699) (lf 129758144315562) (lf 133052584837166) (lf 102816351084699))) (node (node (lf 10256777027746147745798) (lf 1062970472097464460) (lf 14020102025498824900700) (lf 10256777027746147745798)) (node (lf 15637749927) (lf 123709622509781) (lf 3342661) (lf 15637749927)) (node (lf 133603213598867) (lf 123709823844512) (lf 3383707) (lf 133603213598867)) (node (lf 12685107357) (lf 139104127639725) (lf 131953878499386) (lf 12685107357))) (node (node (lf 32437539397651) (lf 63228026216531) (lf 8658067569) (lf 32437539397651)) (node (lf 129204361715851) (lf 121510733439131) (lf 3539291) (lf 129204361715851)) (node (lf 12685058197) (lf 1612345848116068390) (lf 131951596797976) (lf 12685058197)) (node (lf 103366442483872) (lf 132506990739632) (lf 128657491050586) (lf 103366442483872))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12d2310c55f0a29 0x9413546238a8e 0x189e1c986028c4b 0x1512314c025006d) (w 0x151c297462b8a8e 0xb9c108452f8a8a 0x18b62a3850885cf 0xe4c22745458a8a)) (q (w 0x127c2ae847a8c5f 0x18ce2af85408c63 0x14142aec55f0ab9 0x18842a0463588f6) (w 0x18de1c9862f06f6 0x183a31cc55f098d 0x9e42d6463b84f2 0x146e24d851a8c7b))) (q (q (w 0x11ec2aec55d0a81 0x12f2320c62f0c7f 0x91c18246338c66 0x191607e81c28c87) (w 0x99a323c22504cd 0x9c0044649844e 0x157c295464b8022 0x193e011826a8c9b)) (q (w 0x4d2328c2490612 0x30408f465381fa 0x195e07481c68cab 0x9e430083130b29) (w 0x159e2b3847a8cb3 0x196e2cd80fd0b3d 0x19762d383470b49 0x167c32fc0ef0241)))) (q (q (q (w 0x22331c59b0cc3 0x193428a466582be 0x115429783f28ccf 0x11f41e383930cd3) (w 0x44c08a84708cd7 0x19be1eb83f68cdb 0xd82051c1f30145 0xf5c1dc46718156)) (q (w 0x19d60d480b68ce7 0x141a33bc2eb06c5 0x1542283c5530aaa 0x14342854679893e) (w 0x13a629984e88a17 0x130233dc143040d 0xd342d2467d8932 0x22404680088cff))) (q (q (w 0x13e62af84f8811b 0x1542340c5550991 0x125426f44f989f2 0x11ea341c4ad0412) (w 0xcec1b045638ac6 0x1a1617582e90422 0xcdc108468786c6 0x46410246898676)) (q (w 0x19d2345c1f108ea 0x90418446758356 0xb84173468d8662 0xb9e194836085c3) (w 0x48a347c49b096d 0x1a4e24f86918962 0x1a562d083510b45 0x13b234bc54709e1))))) (q (q (q (q (w 0x1a2276c5410abe 0x14cc2b24699808e 0x48c25bc47b096e 0x12e624e84b88d37) (w 0x4dc102469d8246 0x842350c1f10d3f 0x15542a946a38662 0x1a9e09b80b68d4b)) (q (w 0x4ec2e046a98b82 0x136410446a98d52 0x1ab60d580b68d57 0x125605784950959) (w 0x1a9a256c3490b4d 0x4440e146a78276 0x712357c1dd0402 0x3ec00446b183c2))) (q (q (w 0x1ad607e812e8d67 0x2235bc13f0401 0x155427d46b98492 0x16c2277c4ef09f7) (w 0x86c13646bb88fa 0x1afe34483608d7b 0xfea360c4850b4d 0x12142e446c387c6)) (q (w 0x188e31184c08b93 0x50410246c58246 0x28402b46c783e2 0xda050c17f0556) (w 0x5fe1368267004e 0x168a01fc03f0141 0x92418240a18cfe 0xfec08a812e8d93)))) (q (q (q (w 0xdfe1c9837e8d97 0x16aa256c4ad0b45 0x1b3e2d786cd86ce 0x15a368c3670c09) (w 0x121430146d382ee 0x3dc1f083bc8dab 0x4ec09943bd8486 0x121430343e1818a)) (q (w 0x55c0e146d78906 0x8d41fe46d983b6 0x126e24d85308db7 0x8da298c2d30b69) (w 0x157c29046dd8736 0x9b2370c5410dbf 0x3bc0da46e38452 0x2d40d646e583a6))) (q (q (w 0x9ec16746e78162 0x71c02681648dd3 0x151c29d46eb8386 0x193632685208ddb) (w 0x1142377c3ad07e6 0xf1c31383ad0dc2 0x157c29b46f188f2 0x1bce07283fc8abf)) (q (w 0x9b237ac22704d9 0xeb237bc227006a 0xb24137464d8c9a 0xd2c32e85a1061a) (w 0x99417082ce8df3 0xa34031830d0482 0xd2c37a85a08df7 0x1bfe36f85508dfb)))))) (q (q (q (q (q (w 0xcbc35ec6bd0421 0x904004828d060e 0x1bf404686f90492 0x12b41a585a10cba) (w 0x53c0e4859e8e03 0xec420580e9028e 0x150424f85210a6e 0x1bec2b682dd08a6)) (q (w 0x11e411c82490012 0x111c2ce834b0b42 0x5fa290c43f0b5e 0xa3400480330592) (w 0x16840468521061a 0x10fc2d784250696 0x8dc14382108e07 0x11441688391059e))) (q (q (w 0x1a4424f854108a6 0x99c348c4790482 0xd4008859b0182 0x19743808703044e) (w 0x111c2ce834b0b42 0x16bc21284430b52 0xda380c4ad087e 0x1c0e25680230c92)) (q (w 0x1c1613382c90619 0x102c23186790a6d 0x19e623c814f03a6 0x8c00480350e05) (w 0x161433c859f0122 0x111c2ce843f0b5e 0x1c0e32e85b1095a 0x24c004822704dd)))) (q (q (q (w 0x197438280910e06 0x10942c286790b3e 0x111c2ce843f0b5e 0x1682381c5b1095a) (w 0x1c1e2d3834b04da 0x1c261e283f70b59 0x114422f83910726 0x14dc24f85410aa2)) (q (w 0xb3402981470816 0xc1c1a282ab0e0e 0x1bf4004828d0122 0x109433c859f08f2) (w 0x924223859d0b5e 0x161419187030482 0x10fc36785b10e02 0x16ac25684430b52))) (q (q (w 0x169c1a585a1032e 0x24429042ab8cba 0x30434842cd800a 0x192c01a859b068b) (w 0xaac13282cd0012 0x19e42cf87030492 0x109438085850646 0x16742d486cf0b5e)) (q (w 0x16842238443087e 0x12b432e85b10b56 0xaae2d3834b032e 0x1152290c1070385) (w 0x9e42fb464b8a82 0xfec10583ec8d23 0x9b2383c3fd0746 0x5ec0e240198032))))) (q (q (q (q (w 0x1a942a1470b82e6 0x1c3e228845f0e1b 0x494388c6230311 0x188e31181248e27) (w 0x1c4e0a780ef0e25 0x72438ac113020d 0x9438a4717838a 0x121a38ac1c50392)) (q (w 0x2bc00084a70a9a 0x3b607680f10e33 0x1504073839108a1 0x12c4303849f0286) (w 0x35407681250de2 0x41c0e181db016e 0x2400580130d5e 0x1c54011865d0122))) (q (q (w 0x5440a585d9084a 0x182c30483670e26 0x4741ba82ab08f2 0x109c22940d5828e) (w 0xec411d820905b2 0x1284000805f01e2 0x123424784d90916 0x138427184e50912)) (q (w 0x6341c0800d0432 0x150429184c10a32 0x12d424f84970932 0xd2c23c84b10966) (w 0x54409183670692 0x362d580d50b5e 0x12b202fc2dd08a5 0x622006c00d087e)))) (q (q (q (w 0x3600680d58d8a 0x19e438182cd0b3d 0x109400485850646 0x16bc01a80330e02) (w 0x16842d885ab0b36 0x12b421f865d0696 0x5462aa853881e3 0x10fc36780f10b4d)) (q (w 0x3600680f1895a 0x3600680c101e1 0x12fc22982b30315 0x14e424f84970a82) (w 0x114a078c4790a6e 0xadc157818b0c66 0x3c623c80f1081a 0x12b411dc4430b51))) (q (q (w 0x17ea006c00d0567 0x111c2ce42b7884a 0x492006c00d059b 0x3425642d981de) (w 0x14e42aa8516801b 0x15b437d80088917 0x19e42cf448d8066 0x1614048848f8646)) (q (w 0x1974246808d0012 0xd2c2d080350066 0x12860118036891b 0x294101809f00e9) (w 0x76c1538056813f 0xa9e101807500f2 0x127c1c8851506f9 0x118c05b855101ce))))))) (q (q (q (q (q (q (w 0x72c0ee81db03f6 0x1abc29044c188f2 0x125c29c840b028e 0xa9c26081230966) (w 0x27c04a85850646 0x442cd856d0182 0xaac25080050026 0x6141ba8449091a)) (q (w 0x169c006819d0802 0x1bec35c409f8046 0x19742d0856d0e0a 0x161438a848e854f) (w 0x1dc14380a50da6 0x90417082cf00f2 0x19742d0856d0e0a 0xdd4224848d0696))) (q (q (w 0x441b38401030a 0x27c1538005002a 0x6742d3834b0556 0xdd42248367001a) (w 0xacc2d88401030a 0x27e21285b0801b 0x16ba006c5ab001a 0x3425682a7887e)) (q (w 0x171422085f8801b 0x111c21f85ce8557 0xb3425642ab8556 0x121c000400d801a) (w 0x92413542b38912 0x7740888200859b 0x632085c10b020e 0x4dc0844487833a)))) (q (q (q (w 0xff2244c133026a 0x6c136448d827e 0x1286212840c891f 0x13060c6863308a9) (w 0x132426cc5550965 0x50c0fb820089c3 0x145605880b309cb 0x3a423186ff0761)) (q (w 0x11e40e281c90396 0xec40e586568a43 0x12642a8852508c6 0x102c29b853b093e) (w 0xc3c11c8521028e 0x148623c8307061a 0x9ba29bc2c904d9 0xb1c13645c58482))) (q (q (w 0x118a2e7c34b0b42 0x70c2c281cb0646 0x53c2cf8521011e 0x166a319c479028e) (w 0x195e05c80c1026a 0xe0402c8213059d 0x195c25f8517031e 0x18cc2058539092e)) (q (w 0x16bc21284470b3a 0x74c2cf4517887e 0x2423185850122 0x89c014830f011a) (w 0x8e413786f9060a 0x155c28b80e90762 0x16a432e84790a4a 0x10941a585a10886))))) (q (q (q (q (w 0x145e2e7843f0b5e 0x24404986fd0011 0x102c0a7859f0a42 0x197428b84990a76) (w 0x16bc21284470b3a 0x16c42d58537087e 0x1b3c2d3834b0b42 0x12b4221843f0b52)) (q (w 0xd5c22f400d801a 0x16c421284790aa2 0x91c1dc83c50b5e 0xdc41a585a10cba) (w 0x342568443087e 0x12660a781b686af 0x126428bc6550cb5 0xd5c24f84b1098e))) (q (q (w 0x16bc2d484470b3a 0xf0c382807d01d2 0x91c221843f06e2 0x19741a585a1001a) (w 0x1274268400d895a 0x1276212846286af 0x154202fc19d00bd 0x18e42a844b18d26)) (q (w 0xa401583c2898f 0x14861e2846089a3 0x169a29dc24704d5 0x9d4303400d801a) (w 0x53c21280f08b9f 0x18e613c85ea8c67 0x1152325c3930c95 0xf5c1dd46578726)))) (q (q (q (w 0x169c1a585a08cf3 0x1a4e32e82470697 0x35235cc42308dd 0x72c23946c5829e) (w 0x17c0d986d38846 0x127c24b85410992 0x1bc623c84bd097e 0x15fa37cc3d708dd)) (q (w 0x11141b846fd84f2 0xcb435147018882 0x1792381c3050d47 0xa3418647058c72) (w 0xcb4108471b8122 0xb2410d83dd060a 0x10fc1b8826f0772 0x34256834b0886))) (q (q (w 0xd2a38ec65d0d26 0x192634984ad0c92 0x84438fc21b04cd 0xa34182832d0e43) (w 0x941ee86490012 0x10fc1b883c30772 0x1c74256834b0886 0x192600686930cba)) (q (w 0x1a4e05a84390cd9 0xc14048832d0212 0xa9421c471d861a 0xb3c05a866d0e47) (w 0x10fc04880470212 0xfac2384725851a 0xb3c02986db0372 0x1c9e0f0800c80a7)))))) (q (q (q (q (q (w 0x10c0ac843900a5 0x4a439381c50092 0x8443498109020e 0x9943928307065a) (w 0x1924006871d0482 0x1974146843f0696 0x7840e34043895a 0x10c006809100a7)) (q (w 0xc1a38ec65d0012 0xb3a046c335011a 0x8da031c2e100c6 0x127c2a084550722) (w 0xb740a7818b097a 0x16742d7859f033a 0xc1c19682110b4e 0x11e41678059008e))) (q (q (w 0x15b421f8447001a 0x12b432e828d00c6 0xeac13c8708893f 0x12f625f84970a46) (w 0x1c2613c813f0b59 0x12f40c480b9025e 0xc1c1968211046a 0x111c2ce814f0472)) (q (w 0x11d225ec43f0b5e 0x4fc0f6872587d6 0x2e4345812f0d4e 0x1f418086f10312) (w 0x167c0ce814f097a 0x111c2d5859d0b5e 0x192422185a90d9e 0x90400684ad087e)))) (q (q (q (w 0x169c056834b0cba 0x3432e808d0ada 0x12f60608712811b 0x12f42cd808d093d) (w 0x16742d7859f033a 0x1c74031856d0b56 0xd2c324824104ca 0x110c2d4843f088e)) (q (w 0x24256828d0086 0xcc439040438cba 0xa340218305065a 0x1974256800d0012) (w 0x67425e40438696 0x16742d7859f0b36 0x41c0e340638b56 0x1c5c0b280b502ea))) (q (q (w 0x1974324830100c6 0x110c2d4843f088e 0x5e42394063895a 0x127e0e186eb011b) (w 0x11d424f8115020d 0x10fc223864903c2 0x904170856d00c6 0xd4006822704ce)) (q (w 0x12b402180050696 0x6741a244bd8cba 0x11cc211859d0b36 0x4422185a9088e) (w 0x904170856d00c6 0xd4006822704ce 0x12b402180050696 0x12f404a81f30cba))))) (q (q (q (q (w 0xb842b68063060e 0x3416282670482 0x12b411380050cba 0x18e1a58043006a) (w 0x103c32a84d90a71 0x167c2cd814f01de 0x1b3c2d5859d0b5e 0xd16349810685c3)) (q (w 0xd1424f82ff038d 0x9ec14382e103c2 0xd40088063059e 0x19240068043044e) (w 0x10fc223834b0cba 0x10e25684430b52 0x71c031c1e502c9 0xc3413d82e10e2a))) (q (q (w 0x8c0128033004e 0x19240068043000e 0x10fc223834b0cba 0x10e25684430b52) (w 0x1c5c1a28063093d 0x9bc124830305fa 0x111c164828d050e 0xcb435e4063887e)) (q (w 0xd16346830705c3 0xd1404886f50011 0xd2c0218063068b 0x3432484ad0cba) (w 0xc3c2118472893f 0x14e60488306897b 0x197425683450019 0xc321a2c0430696)))) (q (q (q (w 0x18c24f80930492 0x19742568649001a 0x1b22031c0430696 0x9bc164821b0d46) (w 0x86c351449f8492 0xb82345c26f060a 0x12b4021868b0482 0x1a4e1a5865d001a)) (q (w 0x1334293c5330a4d 0x167c07784990762 0x1a4c183807d0b5e 0x1974006868b0472) (w 0x110c2d486cf0696 0x111c2ce8043087e 0x166c32485ab095a 0xd2c021853700c6))) (q (q (w 0x6042374063895a 0x464098449988ea 0x45c09844cd822a 0x133423a85338226) (w 0x1a4e06d8130899b 0x89c244810901a6 0x111c266826d068a 0x18c29b849f0886)) (q (w 0x12b432e834b0086 0x904170800d0c92 0x12b432e834b0086 0xb243454063801a) (w 0xd2c021806304de 0x3600684ad0cba 0xeba021c14f0365 0x1554291406381de)))))))) (q (q (q (q (q (q (q (w 0x5860ba816085c3 0x8021a2c2a10525 0x784238434b834a 0x12b61ab81b0893f) (w 0x148a266c39b07ed 0xec409084d989b2 0x14de15484748a47 0x192632a80c10e21)) (q (w 0x482291c2390a45 0x17ba24bc4970966 0x91c186465d884a 0x1af60f084728d17) (w 0x1152073c23301cd 0x11e432b46f185aa 0x1c461e384648caf 0xd72389c29d06b9))) (q (q (w 0xc3238ac29d053e 0x151c28c471d8516 0x1c8619382108a33 0xc12393c2a30421) (w 0xb1c1ae4729864e 0xfec07183a28e57 0xb8c108472d87ee 0x125c264472f85be)) (q (w 0x132612c8306892f 0x152a398c3250e41 0xb5422947338d3a 0x1cde397835c8e6b) (w 0xeba39cc0ff0269 0x1cf62ac873b8a4e 0x1cce06087330cad 0x1cfe103817b0409)))) (q (q (q (w 0x1d0605980b5028a 0x10ee23581810875 0x81410180e10359 0x83c176836288d7) (w 0x7740e347438416 0x1a0e34180ae8e8b 0x125e07784970369 0x63a3a3c2a508dd)) (q (w 0x8ba311c0c10c46 0x91c13340e781ce 0x1d2e19484728e93 0x252264c4c90619) (w 0xdc20ddc04d0376 0x1574229474d871a 0x1d3e212855d88f6 0x158231ac63506b1))) (q (q (w 0x11ec17a875189f6 0x10fc22183708ea7 0xc1401582508eab 0x106421c4757860e) (w 0x9741f6441982f2 0x1d6e0a183f88eb3 0x80a3aec3c70755 0xba4108475f814a)) (q (w 0x4643ac476185d6 0xfca3b1c3fd07ee 0x6040e147658a56 0x1a4c09a476782f2) (w 0x1da6015864e8d27 0x13c42a384e704c5 0x13c4316835889cf 0x137e26f820889e3))))) (q (q (q (q (w 0x11ea2a3c0db01a1 0xc8c31a462d8ac2 0x1db618886348ed7 0x15823b7c1df0ebd) (w 0x11ec2a9c5530aaa 0x1a1a2b0c45f0aab 0x143427a46878156 0x11ec2a9846489eb)) (q (w 0x1dc61ab85688aa7 0x13123b9c47b036e 0x62c2b484c589ae 0x16c0ce877588f6) (w 0x9ac00a82668eef 0x1dee0e981b28ef3 0x1df60a186f30401 0xd8a3bfc0ab0405))) (q (q (w 0xb441ae47818156 0x99c3bc822e8f07 0x1d961c987648f0b 0x1e1e2de82790b6d) (w 0xdea3c4c25d06b9 0x90c3c2478b8726 0x1ca612287288f1b 0x11ea26ec4dd0411)) (q (w 0x4441fd45658aca 0x1e461c883f68f1f 0xc3227ec50d09f9 0x1dc423d47938126) (w 0x1e3e3c783be8ee3 0xeec1dc802d049d 0x6ce3b881b28f2b 0xbda3b8c2d106c5)))) (q (q (q (w 0xd8a3a8c47b0ea2 0x7123cbc3610546 0xaa421d479983be 0x18be241862e8877) (w 0x17a36ec21d0db9 0x120c31b405f890a 0x1db61a3876c8c6f 0x2248c4910001)) (q (w 0x129c05740018926 0x129e25480ae8927 0x822057c4ab015d 0x14041a9420989b6) (w 0x11ee2b4847a86a7 0x128a252c50d0949 0x153428744a389ae 0x12ae2a684ae8953))) (q (q (w 0x822253c54f094d 0x140c27542098a9e 0x12462818490895f 0xd4a26bc50309b9) (w 0x135426943538a06 0x626a800089a7 0x1db220cc2a10831 0xe8c1fe44d58902)) (q (w 0x136e1f681190162 0x2143bd44dd8e5a 0x140624d83f289d7 0x1d4a281c30f06c1) (w 0x9741fd450d847a 0x15361ca86828a1f 0x41a257c4af0975 0xa404b454f8052)))))) (q (q (q (q (q (w 0x13c38b4569838a 0x124425d4717800e 0x114c27682bc8923 0x13b612087848977) (w 0xbea3a9c3e30e59 0x9c12944ef89de 0x1dee13682670edb 0xfdc1fe811907d9)) (q (w 0x1e760f084748f37 0x12ea27cc4f905ed 0x13e423144bb80b6 0x9b227cc1d3010a) (w 0x1e7e0138003045e 0xf6c1fd47a184a6 0x1e9615084728f47 0xf0c3d3c11507dd))) (q (q (w 0x4c00447a98772 0x12ee0ce84ba8f57 0x14a23d6c7970421 0x13ca3d7c3d509ae) (w 0xd9c15d83ab0a4e 0x1ec613f823d042a 0x1d723d9c2470611 0x10941b3862f0dc2)) (q (w 0x1ed63bc80088dc3 0x13e2181c3030ed2 0xf4434144f98632 0x51c20547b787a6) (w 0x5040ee82048f73 0x1ef611c83048f77 0x11d23d4c2470f51 0x60421c47bf8302)))) (q (q (q (w 0x1d1a0c0c46f08ea 0x1f060c087478546 0xf523e1c3c708bd 0x43e22f8463021e) (w 0xfda1eac4430e59 0x5c421547c58466 0x9420b8c44f08aa 0xf4142442b84b6)) (q (w 0x43a142c40b0812 0x1f0a087c4d70a52 0xc040e24529884a 0x1f1e19183588f87) (w 0x71c3e4c17502c9 0x8d433747cb8392 0xc2402782928f9b 0xc9c12287290f9f))) (q (q (w 0xa4c1824245841e 0x1f4e05483608fa3 0xaea3eac2350f35 0x14438b47d7842a) (w 0x1e401f807a8e2f 0xb8c1ae403f8406 0x82c1cd879a80f7 0x1f6e1f181808fb3)) (q (w 0x13c3eec2510611 0x1f7e3ab8293000e 0x19bc3ca839b06e1 0xcbc108479587ae) (w 0x9743d3432f8666 0x11ba199c3b90786 0xf641dc47a787c6 0x1f8e1ec83f68fc3))))) (q (q (q (q (w 0x11d23e7c7cf0609 0x12ac07947e583e6 0x1bb420440f38926 0xca41ae44ab8ac6) (w 0x1fa6187835c8fcf 0x11ca3ebc27f0fad 0xf1423847eb8236 0x97412d83048fdb)) (q (w 0x1fc61f284708fdf 0x1f3a3f9c1dd0401 0x1fd63d48333041e 0x1fde321829d0f9d) (w 0x1fe613382310f09 0x1f3a3fdc29d0c85 0x45408147fd8482 0x20061ef84708fff))) (q (q (w 0xc223fac2470fe9 0xf740c04803865e 0x95c08743dd8422 0x18941e1410f88be) (w 0xa8c3fd424b8496 0x189610e826684af 0x1f823fdc2470c8d 0x13c18147e18486)) (q (w 0xc0e12386430612 0x138a2a2c54506b1 0x7b405b42098412 0xd02403c1f1100b) (w 0x2f41be4809841a 0x7840e14395872a 0x20360f984729017 0xc32393c2590e4d)))) (q (q (q (w 0xfda407c28f0122 0x82c3c6481184b6 0x1f343a382108f1b 0x1db4136481387ae) (w 0x1dea112c2250c8e 0x96c26d476d8436 0x2046408879a89b7 0x1d6a26dc4db0e59)) (q (w 0x57c0e4475b873a 0x14fe26b853e902b 0x1f6a40bc30f0605 0x36c06747db841e) (w 0x1d4e3a98210819f 0x9b240cc20f07d5 0x9fc15e481b843e 0x192e318864a903b))) (q (q (w 0x140088295059d 0xc9c3fe481f82fe 0xf7634483dc8ffb 0x1dea410c2310ef5) (w 0x208e10582310f9a 0x11ca22ac63f08a9 0x10bc238463f885e 0x209e262818c904b)) (q (w 0x20a6108825d07ed 0x11c2415c0510525 0x2d40a2482d8232 0x21417b482f8166) (w 0xf0620b83c09063 0x135220bc0fd0391 0xf1c377483385ba 0x20d60e984648ddf))))))) (q (q (q (q (q (q (w 0x2da41bc3970f6d 0xce4108483982b6 0x20ee1ae8339867a 0x20f60e381750391) (w 0x33a41fc08f038d 0x71a067c0130256 0x4e4098484181fa 0x1a4c06981349087)) (q (w 0x211e00d8134908b 0x1fda3a6c4010e99 0xa8c3904849848e 0xc2402783048e43) (w 0x2136084812e9097 0x213e151829d060d 0x21461b784210891 0x139e10a84e70fad))) (q (q (w 0x13be13f84ef0fad 0x93a429c15b0385 0x93e1e183bb04b6 0x81a0b8c53f02e1) (w 0x6a4101453f8356 0x71242bc1eb10ab 0x46423a415f82be 0x37c0694859822e)) (q (w 0x2176064812e90b7 0x217e0e3804d0385 0x218627b84b90241 0xa8620982a10871) (w 0x169a431c13f07f5 0x219e2d6886584f2 0x136a434c6a3060d 0x53c205486b8faa)))) (q (q (q (w 0x122e245840890db 0xfea437c17902c9 0x11e428048718272 0xeb426c811e8a03) (w 0x21d6280855890e7 0x114243bc0490011 0x3ec3e548798c56 0x21f627081b090f7)) (q (w 0x1ffe1e187ff0771 0x48426cc4d9075d 0x2206109838090ff 0x1032441c3670811) (w 0x82410c4885829e 0x221e0a8840c8413 0x1fca444c14f0311 0x1c34228488b8282))) (q (q (w 0x21f643e8124911b 0x1e4c149829f0611 0x224608c83ea911f 0xa4a386c70d08c1) (w 0xa244344893853e 0x8cc13648958422 0x1e9443448978f36 0x11d2196c20d065a)) (q (w 0x87434443e787ce 0x208641086888f4b 0x8ba378c4790de1 0xf1c23048998466) (w 0x59e0ba81669137 0x102a44ec231045d 0x96c1e1489f86ce 0x12dc08f48a18776))))) (q (q (q (q (w 0x1a6e060869a896f 0x11ea31dc63b0c05 0x8c3d544ad895a 0x217c3d5c131025e) (w 0x9d42d048a3838e 0xbfc14f8294914b 0x11c41548438852b 0x22942d648a788ea)) (q (w 0x155c1c988789153 0x22ae08a83fa90f3 0x13e613f842509f1 0xc322a2c54508a5) (w 0x46c0e148ad80a2 0x3e438081910776 0x22be0bd81c281f3 0x22c607080dd025d))) (q (q (w 0x4540c8c1910385 0x22d60f386ea9167 0x10e245bc29f0521 0x19b408a85378a6e) (w 0x1fae3f5846e8cdb 0x21c245cc2730bdd 0x14cc0e3487187ca 0x5cc457453381ea)) (q (w 0x10de29b8436915f 0x15aa29bc2730c71 0xf5c1fc463985ba 0xd8c17186be87f3) (w 0xc3426482508d7f 0x1c1429b85ce8993 0x1c2c0b281c48b9f 0x17b632e85ec8e0b)))) (q (q (q (w 0x207232ec4250c2d 0x76c10144f189e2 0x22f612e83ea9177 0x22fe239847101fa) (w 0x702460c17d115e 0x4ec05b81db02b2 0x93a0e0c129026e 0x22bc101424f81fa)) (q (w 0x3f41e148c383b6 0x231e21e8850918b 0xd0a464c38f0891 0xd84465c20b041a) (w 0x233e1e385aa919b 0x22f623888bd08e5 0x230410148d182fa 0xbfc45b48c183b6))) (q (q (w 0x4ca17fc421087e 0x2da45bc011002e 0xfca469c13d0272 0x9408448d588fe) (w 0x37405888b10266 0xe4c1f948d781c2 0x20fe0f4883e91b3 0x1be246dc1e10401)) (q (w 0x2523dfc3d70f7e 0x9cc2d048dd8056 0x238609e83fc91bf 0x11c2471c14311b5) (w 0x12e427b48e587ae 0x23a611e85a491cf 0xd72475c23d05f1 0x23c18348ed9196)))))) (q (q (q (q (q (w 0x122e245837a91df 0x1692478c0ef0759 0x9d42d648f38622 0x12ee16a84ba91eb) (w 0x23de23e84850c15 0x15c2298c5310b6d 0xb542da45b785aa 0x16ce2d9856f088e)) (q (w 0x15e247cc11b07f5 0x15d247dc2d305aa 0x15b22bac5f105ba 0x69410348fd85ba) (w 0x23ec2ba48ff8276 0x4dc0f882008aeb 0x2406012812e91f7 0x240e22382d30b45))) (q (q (w 0x7bc0f5c1eb016d 0x24064808132920b 0x2da483c76106c5 0x242e0a189098282) (w 0x4ca486c43d0b5d 0x225a487c0e301be 0x94c13548978416 0x4b40e449118416)) (q (w 0x245607e87669227 0x84248bc72f06c5 0x13c14a49198866 0x215e0528856852b) (w 0x1c4224ec47d0939 0xd3440e471188fe 0x1f5e1a787d6869b 0x230240ec48311b1)))) (q (q (q (w 0x120c32048c1816a 0x1d3e23e874e8c83 0x13ba276c20b09d9 0x120c29444ef869e) (w 0x21ee003887a8a53 0x1e52286c34f0a19 0xd4427347958416 0xd461a887b089cf)) (q (w 0xdc23d8c11507d5 0x1fca46cc38b083a 0xc0412947f38dce 0x1404a42538056) (w 0xc3c18340958006 0x24761b3837c9237 0xf261e583c90d05 0x216a341c6e70401))) (q (q (w 0x8021c4c01b0712 0x2dc48fc1a303da 0x162e139858a9243 0x4bc48081150211) (w 0x24960d182009247 0x68c05b4927816e 0x23b63a488ec9253 0xfea273c23d09cd)) (q (w 0x11040b3492b9246 0x59e0028011032a 0x184a496c02d04d5 0xb4081492f8726) (w 0x11c2081c3bb0772 0xcc00449318872 0x6249ac0351267 0x74c24e4937806a))))) (q (q (q (q (w 0xeec45083ee9273 0x24ee1c9861087df 0x17e249ec1a30d4d 0x8f41d842b7856e) (w 0x8b6106822c927f 0x25061eb83010771 0x6b24a1c2470ef1 0xf941fd46f38de6)) (q (w 0x251e0238096928b 0xe24a4c09d0159 0x76c05b494b8046 0x7124a7c1dd129b) (w 0x153c0e24951808e 0x76c05a86d912a7 0x11c068819492ab 0x237c2d340d1800a))) (q (q (w 0x2566194879c92af 0xf5c3ce495b87ae 0xd2e0a1834a92bb 0xd724afc3d707f5) (w 0xf9423a49618db6 0x16cc055853092c7 0x25961cf83fc8a63 0x259e1f284370fe1)) (q (w 0x1cba459c8b307f5 0x3f41dd433d867a 0x25ae0ab80b692d3 0x25b630e84250c35) (w 0x76c36c81270401 0x3ce08680f292df 0x25a4b8c09f0b5d 0xae42f81c70056)))) (q (q (q (w 0x7124b9c39308a1 0x228a456c091115a 0xe34134497581fa 0xe36220897084d3) (w 0x23523c9c24d0f25 0x169a46ac6df0a56 0x2d4468497784e6 0x25e646983fa91a3)) (q (w 0x10e24bdc2d50699 0x206645e88a71032 0x80a4bec3010055 0x46445349499292) (w 0x4641dd497f9032 0x11142d4498187de 0x261622185a29307 0x246a4c3c2390619))) (q (q (w 0x155424e491b84f6 0x141c24e498988fa 0x50c1fd450786b2 0x263609d885c9317) (w 0x16824c7c0910f55 0xf142a94991842a 0x120400681cb07f6 0x16140f085b10646)) (q (w 0x76c05b814303be 0x154e43385a703ba 0xfe055803f06bd 0x10941c9887508c1) (w 0x81a43ac3c708fe 0x13024c9c1ab0156 0x13060ce82d500b6 0x7124cac14f0315))))))))) (q (q (q (q (q (q (q (q (w 0x12e432f499783ca 0x266e347865e9333 0x136607784d90cbd 0x175243ec0ef10f9) (w 0x17842ed85d709ce 0x3a409744e78bba 0x424098499d8172 0x16124cfc0030026)) (q (w 0xd3c2d049a1810a 0x267e4cf80d29347 0xeba4d2c1ed0405 0x11ea4d3c3c50472) (w 0x30425b49999332 0x221613f8884896f 0x197c2e580c10c19 0xa9417649a98246))) (q (q (w 0x31e0638132854b 0x135a4d5c2790be1 0x9341e149ad8636 0x26b618f89ac849b) (w 0x12524d5c9ab0bed 0x1eca0ccc19b0332 0xa3c29c47b3811e 0x26c629383ac935f)) (q (w 0x11824d9c2471095 0x28237fc3ad0dfe 0xbe24dac695048e 0x1ab21d4c4650752) (w 0x215c102820703de 0x2ac48346ad814a 0x1ab442b86a6920f 0x1ff610787fc8d5b)))) (q (q (q (w 0x2da4dbc39b07f9 0x5cc35b49b982e6 0x11b41fd49bb82ea 0x216e009885a937b) (w 0x8424dfc5750ab9 0x2e40c449c192ca 0x2360ba808c9387 0x271600683290141)) (q (w 0x6ca4dfc00d137d 0x73c24941b3829e 0x124e0d4877e839f 0x235a4e3c17d08e5) (w 0x8421fcc0e507f2 0x235e1fd86db04ba 0x27260cd80bb0311 0x102a1b6c36d06f9))) (q (q (w 0x144405783690852 0x144623682008853 0xbfa46bc2a311ad 0x242217fc421009e) (w 0x80c24982050356 0x3bc0d844938156 0x27360bd84709397 0x27321fcc13d07f1)) (q (w 0x240442649cd82fa 0x11ca4e7c0c5109b 0xec24e8c1cb061e 0x274e1b3862d05c2) (w 0x1a22031c23d00c5 0x1c8c1ae49d58f2a 0x16624ecc74b13af 0x5522cbc597084a))))) (q (q (q (q (w 0xb4c1ac41558922 0x276e08a81c68923 0x5524eec0350265 0xb4403b403b8076) (w 0x277e01a813482ab 0x22e24f0c90b0c79 0x12442c5c58b0646 0x278e0ab89e09173)) (q (w 0x217a4f2c05b0ad9 0x279e0b28007020e 0x276a4a9c9530385 0x79c4b149db83ce) (w 0xb41db810692c7 0x11d420c89db0616 0x7a40478473038a 0x10aa185c83f066a))) (q (q (w 0x1802215c02d076e 0x16c241fc61d0622 0x8c04b48f391e6 0xc8418e84de93b7) (w 0xc0028096863b 0x27a60bc80b68643 0xff21b6c4a906d9 0x21c00449eb873a)) (q (w 0x56c0e249ed8116 0x198e33185aa93df 0x2da4f8c04f0389 0x1f5c30649f38222) (w 0x7c44b347d78bd2 0x174c32f85e893eb 0x17a60f688548ba7 0x202a42ac14312bd)))) (q (q (q (w 0x50410049f7828e 0x1d6e1eb875a93f3 0x15ca4fdc1411289 0x15ce1ac827305ba) (w 0x16524fec2dd0b05 0x20fa4ffc61d0646 0x69433d483f84f2 0x17ec15b84628cf7)) (q (w 0x1ffe12387fe9403 0x15341fb81d10a41 0x16ba290c44f0722 0x5c2501c4410e9e) (w 0x190412a862b0536 0x5c631a85630726 0x40a12ac0b513e9 0x9541b8829b87ae))) (q (q (w 0x25243df49f5888a 0x71405b81a312aa 0x25260f0825512d6 0x23bc0e2832d1055) (w 0x1902196c08f066a 0x15d42fb85f3056e 0x18743a7861a9057 0x164a502c27911df)) (q (w 0x25522cbc5970c5e 0x7c44fc415782ae 0xf940a083fe92ab 0x25240d288e293f3) (w 0x20b641688bc91c7 0x10dc400c1f11001 0x27aa21bc1f107be 0x27c29049498286)))))) (q (q (q (q (q (w 0x110450185af033e 0xc7c18d85410aa2 0x11142d486350c62 0xc7e16e859f0b62) (w 0x1edc23081d1015d 0x67c18d8551135a 0x1d3c31a86310342 0x67e16e85b1013e)) (q (w 0x18d431884590ec9 0x16bc21e85a90c82 0x16b416e85b1033e 0x2da0cfc59f063e) (w 0x262c4aa831f8932 0x16ac36788f1078a 0x16a42cf811d13ea 0x18d4187863d0933))) (q (q (w 0x18b417082dd033e 0x16b2290c4450882 0xe4c21181f10fe2 0x69422a855d016e) (w 0x16a429081970346 0x67e0cf82dd088a 0x23c10089e30389 0x169419185850aa6)) (q (w 0x14861aa84d50c6a 0x14823b2c09f0c81 0x16c40cf85219206 0x65c16e8a028f6f) (w 0x18f23dbc5b10f6e 0x67c3db844111c6 0x1ae08e835500d6 0xd320cfc1190289)))) (q (q (q (w 0xf1c32e47b789ea 0x1834212889a8cbb 0x183630786130c22 0x29442b89e1040d) (w 0x2622307c06b0ada 0x183c2c2832303a6 0x167c2d884410b5e 0xd5422389be8c1f)) (q (w 0x11042c08425032e 0x183c03581a70b06 0x18460a087a28c1f 0x11044fa89990af9) (w 0x183c035811d0ae2 0x198237ec06b0dfa 0xc3c24c46618972 0xb840d389030c6a))) (q (q (w 0x1bf422284410c5a 0x158224cc63d0c1e 0x9e44ff460f878e 0xb4c4d546fd8c6a) (w 0x25a37ec3550dfa 0xa40ab87bf1282 0x202c0e280b701a2 0x1e8e0f0888b12d6)) (q (w 0x1ac2b681a70a41 0x1e8a290c5b10932 0x236c222814306e2 0x14843b7863d10af) (w 0x12642b681a70882 0x1392035c11d00d6 0xf1408144998162 0x27f4191863889cb))))) (q (q (q (q (w 0x18e621286408a43 0x2342129c25904a5 0x2d421b489b82f6 0x59e0098166886f) (w 0xfa024c04912a1 0x2d44b3403f8356 0x34602680d091a3 0x13c2248c3490921)) (q (w 0x7a41964347868e 0xcb64be81c683d3 0x23aa1a4c3491171 0x68c4b7434f869e) (w 0x22e636c80b689e3 0x18ba07cc0f9016d 0x179e2f585e70bda 0xa4c14f820f0fb9))) (q (q (w 0x25b439a429f8992 0x18d22f6c57f0bee 0x45405b46598cb2 0x11cc3ed8918822b) (w 0x20bc49247358d46 0x44408347dd83da 0x23ae0d189a491c7 0x1532481c65f0c09)) (q (w 0xf341e7827d029a 0xd9c47884ab0816 0x1bb42b28527084a 0x1ac2d3414d8ac6) (w 0x16b41c98982879b 0x18c404f8541089e 0xb542b6454d8b5e 0x15344a0c5a31233)))) (q (q (q (w 0x55c48583fc8a9b 0x4742d5814d0b3e 0x16820a6c5b10722 0x84c10a85a50e92) (w 0x53403782bf069a 0x1a5c2b684450b52 0x18c42a0844f0ac6 0x16bc2a6809f0aba)) (q (w 0x2ac037c5a31232 0x16a20a6c441079a 0xb542c143cd9322 0x108c3a585a48a9b) (w 0x51c207840b04fe 0x7841d680e91016 0x2544367898292a3 0x7840ab88a7078a))) (q (q (w 0x25462d585af023a 0x25442cf89990b55 0x158c37685650a4e 0x168c03585a7029a) (w 0xca432185a092a3 0xaf42d2821504f6 0x20721a6c34d057e 0x1f742d688a7078a)) (q (w 0x3e23eec1e1023a 0x3e642b81a50346 0x3e43ee86310a55 0x2a408e84450b52) (w 0x207207cc06b0b4e 0x111438085a909ca 0x27d42d686310a56 0x4744a8843701f2))))))) (q (q (q (q (q (q (w 0x276207cc441029a 0x55c0f0814d8652 0x1ff4448879c89cb 0x68c45d47dd8652) (w 0xd8c3cb82ec90af 0x140e28189889123 0x22ee22a874f125d 0x140e2d785030b61)) (q (w 0x40a497c1a5016d 0x169a4a8c0b10e02 0x80c0e5806b0a06 0x1be07c806f034e) (w 0x20741e289511205 0x1594301852b0d1e 0x176405b84450c62 0x140e035811d0c0e))) (q (q (w 0x20861f588210f81 0xd8a481c46d06c1 0x1f5c2ff48219042 0x174c3b884e70cbe) (w 0x168c48189511042 0x158c2b286970d1e 0x16bc3a1811d088a 0x23ac0f8850305ce)) (q (w 0x1bc07c820303c2 0x139c342803e89cf 0x80c0f081f10a06 0x201c07c806f11d6) (w 0xfe07c806f0406 0xf7c08a896b1015 0x1812273c8a712fe 0x2dc21b85651336)))) (q (q (q (w 0x10e441645038bb2 0x4740a28437066e 0x139c035850306c2 0x23ac01f81a5040a) (w 0x694403806f01f2 0x2da01fc06f007e 0x23ac01f867b0d8e 0x207201fc0f900de)) (q (w 0x189c22a406b878e 0x46c1f7406f8aea 0x17d416a857c81f3 0xfe220803e8873) (w 0x139e40e852f0c5d 0x16e421283c70a62 0x1aa42df85bd0b76 0x22281c0b30276))) (q (q (w 0x65445b80ad00c2 0x4bc08481b903be 0x2c43c380c51202 0xfc22285030402) (w 0x18ba297c1a5030a 0x16cc21283c70e1a 0x16f42dd85c10b72 0xd9c37f45318b7e)) (q (w 0x17dc2fa85f3078e 0x15f615b85fb0bf2 0x16942d7897b0ad9 0x1c422d9c5630d2e) (w 0x186c30b83c70e7a 0x274c2d545d38c3e 0xc3c11c85d30b52 0x15f42d98539061a))))) (q (q (q (q (w 0x16445b80670096 0x3a40dc81bd032a 0x7dc29880c5025e 0x72c29789930152) (w 0x61422285030402 0x69405880b3007e 0x14be09d859a8a07 0xc441a34531807e)) (q (w 0x16bc2d285a70b62 0x6540a384ac8afb 0x20ac2be80590b3e 0xe43fa85750396) (w 0x3f40fb8167014a 0x4cc097890101d2 0x2c40598787018a 0x12b61b881a50402))) (q (q (w 0x166c2bec0c50d69 0xfc25680a903ee 0x80428180b10166 0x7de22281a50a62) (w 0x180c1e3842509cd 0x182c30486070c0a 0x1a42256c5750c7a 0x14ac035450385a6)) (q (w 0x182c30386050c06 0x1d7c035c6fd0c62 0x65c50244ad895a 0x1822298c1a70aea) (w 0x14c42d9c60b0e9e 0x12b40d38575032e 0x3f445c44ad888a 0x15d441f86348a63)))) (q (q (q (w 0x181c31c86028ba7 0x15d42e9860b0c12 0x176427c85908beb 0x182c2f886090bfa) (w 0x17d43af84f98dfa 0x17d63fa85ce8be3 0x4dc29883710be2 0x1fd429b45f18402)) (q (w 0x65c2d983710ba6 0x7dc2f881a70aea 0x111401f8787095a 0xf1c16a84e6895b) (w 0x16e42b785b3884a 0x16f42dd85c10b6a 0x11c0ca456f8b7e 0x71409380fb012e))) (q (q (w 0x193440e45b58386 0x160c2dcc367078e 0x17ca2ddc57b0b02 0xb542fd85f90b72) (w 0xb542bf45bb8b76 0x1d942d6457f8bee 0x1a9a2dec5a90b5e 0x15fc2dd80e90db2)) (q (w 0x24ea2bfc5bd0872 0x15ea2ddc4551176 0x160a2bdc5f305aa 0xadc16a8581084a) (w 0x16ec2bd839308a2 0x15fc10081970bda 0x2ac2b786310a82 0x176a2b7c03f095a)))))) (q (q (q (q (q (w 0x178c2f085df0b66 0x15c62ee85710baa 0x15fe40e83c70b61 0x16ce30981d30c19) (w 0x19042bf865d0c31 0x15fe2cb85b3103a 0x20741e3854d0bf5 0x16b42bf84390af6)) (q (w 0x18c429585410aa2 0x2ac054856f0ae2 0x4dc4ba4439895a 0x160a2a6c59b0a62) (w 0x15be2b585811272 0x17ec2c681d31401 0xd74187856f05aa 0x15be16886310aa2))) (q (q (w 0x15342b8c59f0b7a 0x2a40fb803f0872 0x10e622284ad0156 0xfba035c90500d5) (w 0x13e21f7c1dd01fa 0xfbc48283710bea 0x1e1c222837100d6 0x1ae21c81f7007e)) (q (w 0x11141f7c94f0ae1 0x10e403580a90156 0x1adc2cd406b83ee 0x2dc07a819083ef) (w 0x4fc1a586b7124a 0xe426d82668873 0x6e40ca88b701ce 0xff40978901073e)))) (q (q (q (w 0x11142be80c507c2 0x4fc21c81f9129e 0x2dc0c986ca8873 0xd2c35b8925095b) (w 0x1ac01f859b027e 0x15444b8846089f3 0xfec1e285b10c62 0x166c09f84f90396)) (q (w 0x80a035c03f00d6 0x253c09b813b1252 0x77449744f98276 0x153639f8205040e) (w 0x169a2b8c1a30405 0x16ec477457b8dfa 0x24f40f582028aff 0x7ae09b813b0af6))) (q (q (w 0x81410381ef125d 0x1e1c2bd81eb0e7e 0x166a0f5c06b007e 0x1ac27c857b807e) (w 0xfba27cc06b0a9a 0x111449e82030276 0x1ac0f5803f0b36 0x15bc2db8a0087df)) (q (w 0x1554168835f061e 0x80c48283ee8a9b 0xfc2cd813b127a 0xbac39343ef80d6) (w 0x179c1b083630ff2 0x16b4318854104ea 0x11140f5836305a2 0x15fa13ac06b07de))))) (q (q (q (q (w 0x24bc0f781cb0a9a 0x81439f84f903d6 0x9d410381a7032e 0x2da0f5c44500d6) (w 0x19ec2cd813f0e7e 0x50447c820484eb 0x1ac0f5827507df 0x1a7a01fc441007e)) (q (w 0x23e4383406b83de 0x7ae09f86b70a2a 0x3e1be800f0411 0x18ea0f7c3670c31) (w 0xc6449c42098152 0x2cc0d2849884eb 0xfe223803e8933 0x1e8a27cc4470af5))) (q (q (w 0x55c0d1895d013a 0x2dc4b588eb132e 0x7841a5837111a2 0x17ac1a886008a2b) (w 0x139c30d85f70c2a 0x11d41e289370412 0x15d405681e9013a 0x784416842300ce)) (q (w 0x1940044067808e 0x11c36c80fb00ce 0x265c0fe84f1032a 0x4ec09b896b12fe) (w 0x19601f81e109f2 0xca43ef87ef08e9 0x19405485b50fba 0x10cc0ca8047068a)))) (q (q (q (w 0x20b44b5899709e2 0x7f409b813b12fe 0x19601f84f903c2 0x69445381150321) (w 0x78403288db124a 0x4ec2be4065807e 0x25fa033c4370a62 0x111c032820510ae)) (q (w 0xfc27c806703c2 0x4fc438892680cb 0x110403240678696 0xfc0f084f900ce) (w 0x1814313891c80cb 0x45630386090c06 0x20720c8c33f06c1 0x6c20f4c1fb0fda))) (q (q (w 0x273a104c1cb01d2 0x109c1e443518276 0x1bc320881d0342 0x182430186050af2) (w 0x15d42b2849b04f2 0xd4405b81690b5a 0x19427c803f11f6 0xc3c276872480df)) (q (w 0x142c1ac86590a6e 0x35c1e441a18ace 0x1904325881d084e 0x181c30185650936) (w 0x6843048605022a 0x146405b816903da 0xfc47d83510ac6 0x169a06bc06509f2)))))))) (q (q (q (q (q (q (q (w 0x1bc05280d70a06 0x108c0fd882c80df 0x8042b1862b0c5e 0x16b447d8351100e) (w 0x1bc05589410b52 0x1be03284f9007e 0x35e2d6864b0b51 0x1bc0cb81a71282)) (q (w 0x4561e284e680df 0x16ba0d0c42308ea 0x51c0ca8059069a 0x4bc074859f0362) (w 0x8040e58807018a 0x18bc0cb842303d2 0x18ac24d80d70b52 0x158c2b284f506ae))) (q (q (w 0x16b42d1856708f6 0xfc03784f900ca 0x219c055894110ce 0x4ec103406f8882) (w 0x1a8447f80b681af 0xfc03788eb09f2 0x69e4d085a480df 0xd42037c44700dd)) (q (w 0x21c448f80b712be 0x19403784f9027e 0x93201fc445007e 0xcc166406581fe) (w 0x19e408988d080df 0x96c39640ff8536 0x9363bd82670416 0x44e33c81130535)))) (q (q (q (w 0x16821a6c23100ed 0x24fa1a7c5ab069e 0x268c2d2442786ce 0x6860d084728937) (w 0x1de20c8c0a90321 0x16a407783670a46 0x166c222859f0b5e 0x1ffc2d586950882)) (q (w 0x13c638086950006 0x32c01a853b0911 0x122634a800309e2 0x122a272c4e50019) (w 0x113c157c2af0562 0x27c1e385010a92 0x16bc36784e50b62 0x16a41c985ab08f2))) (q (q (w 0x139a158c5ad088a 0xac4244448b855e 0x139424442b18882 0x12bc0a944e78882) (w 0x5ac14b803d050a 0x1144204889f0a52 0x14042a4853d0ab2 0x139c2d882b7078e)) (q (w 0x17cc2fb83670726 0x61423c82b10556 0x16ac24481af05de 0x22ca0a9c4450882) (w 0x2dc44581dd0282 0x1374408839f02ae 0x12240a987790a2a 0x1a5422284ed0882))))) (q (q (q (q (w 0xa84106886882a7 0x11bc0c081bd03ca 0x122a142c9c508ea 0xe341e383930d9e) (w 0x11042d685a90b5e 0xe4c3774297888a 0xaac2f985f706ce 0x1ec414285b1052e)) (q (w 0x11042d5818508f2 0x277c074844509da 0x1a540a984890196 0x2dc0f28734852f) (w 0xa5c40d813d09ba 0xd44ef813301ea 0x111427681530196 0x250c24486950882))) (q (q (w 0x14042a440cb8d2a 0x28422380ca82a7 0x45412f40cb888e 0x167c4d08496822b) (w 0x16b212fc5a50b56 0xa5e2d485af0dc2 0xa5a155c6e10bf1 0x15b42d885a305aa)) (q (w 0xc3418382390652 0x34023804b00c2 0x32c00480a10882 0x157c44140478b56) (w 0x18bc31b8541056a 0x1b3c04f8061855e 0x113a157c3930b5e 0x7c431583eb0d72)))) (q (q (q (w 0xb541d881a10a4a 0x1b3c2cf856d01de 0x241c2d1839308f2 0x3434a87fd09ca) (w 0x166c2d585ad0142 0x27144258239138a 0x68606580090142 0x16bc367838d0915)) (q (w 0x151c10042b18726 0x227c0cb8147032a 0x72c2a4853d08a2 0x17e415b88750a02) (w 0x6842d883c70562 0xe4c2d5844108f2 0x16a42d680cb008e 0x64e0c98922808f))) (q (q (w 0x6561f588fb026e 0x7c40d0c351016d 0x11bc23a81810866 0x1ec41424195832a) (w 0x1ff4048815d0392 0x654050800d0d2a 0x110434a87fd138a 0x32c00480a1001a)) (q (w 0xe340304047808e 0x1861c985af0d9e 0x5761c988d50eb9 0x154410986210f15) (w 0x212c187852904ce 0x8e40ae419586ce 0x1842fc8367032a 0x16ac02385b1078e)))))) (q (q (q (q (q (w 0x16a405084410d2a 0x11e06580090b5a 0x91c3fa89c51095 0xdc40658009008e) (w 0x11e34a80a10882 0x1860038093111d 0xa4a0aec2af0b55 0x341868309064a)) (q (w 0x1c1248769032b 0x1a5402384410142 0xe8411b4047888e 0xdfc333881c83e3) (w 0x46c391874a850b 0xabe19487c1016a 0x1f04157884907d5 0xac600687fd0652))) (q (q (w 0xad6107825b0f9d 0x9243b484410329 0x65605080cb0012 0x19c0f081ed0341) (w 0x1104157889d02fe 0x32c194835d1026 0x284023800d09da 0x1fe44da886a80cf)) (q (w 0x225a15bc0a109da 0x26d43ea4351806e 0xd8c1b087f90e42 0xe36050800d09da) (w 0xd7419283510421 0x28400684ed056e 0xd4401b853a86a3 0x19c0ca80070196)))) (q (q (q (w 0xfea0cac0a1008e 0x10e409f81eb0326 0xe3415b835d0656 0x3402380a100ce) (w 0x4a41fe4067832a 0x14ec3a483c31132 0x6543808067136a 0x11e05080470196)) (q (w 0x19e16f82e30ea5 0x32e13382c30609 0x86c396825d09b9 0x111c0234193849a) (w 0x136c11a8810808f 0x1a520cac7f9048e 0x14e2023c447008e 0x111402341eb851a))) (q (q (w 0xc12161c59d008f 0x157c441827b09b6 0x16c421284530a82 0xb8c16884790fb6) (w 0xb942b6819d0e5e 0xb0c34a800d06ba 0xd462d485af0b56 0xe360ce80ab0ad9)) (q (w 0x1b821d0c2c3001a 0xb4416285ad0f7a 0x16bc006835d06a2 0x16ac34a84430b52) (w 0x1f0416287ee86a3 0x16c41ae800d0e5e 0xd4634a800d06a2 0xd7439782c50e51))))) (q (q (q (q (w 0xd46006869506a2 0x18ca21cc2410e5d 0x11c2ce800d071a 0x3421c80ca871b) (w 0x32e006835d06a2 0x11be00680a90129 0x3b4057828306a5 0x59425089c902d2)) (q (w 0x3a408681c3028e 0x11e423083af0396 0x1094023800d06aa 0x70c1d387b8815f) (w 0x7f40fd81210216 0x1a9405783c507f6 0x12e426286df0abe 0x113c2a585410a86))) (q (q (w 0x166c2d78479084a 0x1e6c3718391006a 0xb441618261056e 0x2400585ab0b62) (w 0x1a94057858081db 0x67426286df0abe 0x19a429a852b0a5a 0x166c1c7839107e6)) (q (w 0x1b8c11480350026 0xdcc161826108f2 0x16ac2d683c70016 0x16a40ae82aa815f) (w 0x11bc07685ad015e 0x1d8416882ef0012 0x32c2d585b10ffa 0xd44364800d06c2)))) (q (q (q (w 0x2be1828239060e 0x168c2cf838d0b5d 0x3b429c80ae81db 0x32c00685b106c2) (w 0x9b44898716815f 0x8d40278051071e 0x65414b404f8462 0x1f3c1768239009e)) (q (w 0x3b4057829d0526 0x1ff43b082d106c2 0xdcc2d8800d06a2 0x1fda027c0cb0b56) (w 0x252057c351136a 0x2dc39a81f503ca 0x4c1c7839b073a 0x11c22486e30452))) (q (q (w 0x13c15882af06e6 0xd44065800d015e 0x72c021410d860e 0x108c25f84730d02) (w 0x53c0ce80f10316 0x167c4f285af0ada 0x43400485390b46 0x1d84161830700fa)) (q (w 0x1ff4057804f0ca2 0x3c61a880cb001a 0x1b6c13680cf1191 0xa7417682350462) (w 0xdcc02782b101e2 0x1ff40238761015e 0xd7400683510196 0x304079404f801a))))))) (q (q (q (q (q (q (w 0xe0423083ab0042 0xe541d6814f0296 0xd9c44f8213078a 0x110c2d4824d0e5a) (w 0x188436f855f0d4a 0x67422985410a86 0xb4417282e30ada 0x284006847906ba)) (q (w 0x16bc21282c30936 0x18ba010c04f0b56 0xe4c1e3842502a6 0x1e0c2d785a90b5a) (w 0x28400680210886 0x1cba010c04f0b56 0xf6439740af8486 0xb8c05786470e5a))) (q (q (w 0xbc08a40cb86ba 0x341b0800d0152 0x166c1358033077a 0x1884397837f0182) (w 0x18bc13385410426 0x28400682d1015e 0xdc41ae849b0586 0x32c2d684430b52)) (q (w 0x109424d80a1001a 0x13c2d880210b5e 0xbe033800c8043 0x138c05b8169094d) (w 0x4bc10c81370276 0xeac1d883cb01d2 0x84c2cd82670472 0xe5405c80c10186)))) (q (q (q (w 0x188436f837d0f16 0x16b432b83930a82 0x110c2d48367005e 0xd741b082d10742) (w 0x9842d780a10cfe 0x3401082c30936 0xf72017c04f0b56 0x341ae82df05c6)) (q (w 0x13c0508021005e 0x82017c43f0043 0x19ac2d6404f887a 0xe8402785a9032a) (w 0x16ac34a800d06c2 0x13e168802f0b62 0x1a54328884b0f69 0x34027835c80cf))) (q (q (w 0x3c64f285a2809f 0x50c0fd88390385 0x166c08384d90b3e 0x21641e2813f0b56) (w 0x1d4c11a86db07ee 0x19c11c865106c2 0x840178695087a 0x3ce006804f06ba)) (q (w 0x11cc428809b0375 0x10f4144842d109e 0x16b439982c28137 0xf2423c8668821b) (w 0x62c039814900aa 0x27942c2856d003e 0x244d785a30b3e 0x2a4086859b006a))))) (q (q (q (q (w 0xb0c34a8021001a 0x195c2a584c50946 0x9b42d683930742 0x26c10880f30462) (w 0x19442d484ed0ec2 0xd741b082d1087a 0x340278021008e 0x7e01785ab0d2a)) (q (w 0x7c01789b500cd 0x8421f80a0803f 0xe841b1401f803e 0x166a017c00d0043) (w 0x117c06083c510c6 0x150c31086a506fa 0x1d8c1c884510a82 0xb0c00f830f08f2))) (q (q (w 0x21e4294404f8b62 0x16a41b3804f0b5a 0xc3c23c84250886 0x7c2d583290b62) (w 0x1cbc01785af001a 0x13e00f800d064e 0x7c193872f0041 0x12c422f4021801a)) (q (w 0xc3c23c83f7078a 0x1644134055803e 0x8cc22882cf0a96 0x11e406080550722) (w 0x72c32240678586 0x265423181470b3e 0x16426286a50316 0x1144167854b0a86)))) (q (q (q (w 0x166c24683910466 0x7c187847900ce 0x166a033c4250586 0xddc1c88055091a) (w 0x157c315840908a2 0xf1422f85510aae 0x19c13d82fd0772 0xc94108830f08f2)) (q (w 0x16c421283270e5e 0x15600f800d0652 0x1612033c6550585 0x166c07e859f03a6) (w 0xf141dd80e900ce 0x12e4352846308be 0xe4c228854b0a86 0x110c2d480550b5a))) (q (q (w 0xc3c23c84250eaa 0xca42d885af0656 0x3400f8021009e 0xcac2c24021887e) (w 0x15b2027c01f001a 0xb443b08453033a 0x270a02ac00d08f2 0xe440e4838f028e)) (q (w 0xbc1b1845101da 0x18ac1d780e900aa 0x15442ab84c50dbe 0x16b41e3845f0ab6) (w 0x16ac3ec82390602 0x8743a4826706e6 0x11c23c844912e2 0xca42d882c3061e)))))) (q (q (q (q (w 0xc9419382110d2a 0x156010800d003e 0x92c1e18129006d 0x61c440826680cf) (w 0x157c3ae840b0472 0x117c2a886210dbe 0x1ce1e3836708f2 0x26e0a380f10315)) (q (w 0x67401787610ad9 0xb0c00f800d064e 0x166c0608284805f 0x84c10f800900de) (w 0xc9c10886950586 0x16a4006801f064a 0x167a076c0210b5a 0x11e40768835101e))) (q (q (w 0x3419485b1061e 0x3ce02a804f003e 0x241c01a81ad0215 0x10840e3866502b6) (w 0x1194211859f0396 0x11c23c845f106a 0xdbc02785b1061e 0xe7c44b8055087a)) (q (w 0x99c124830105fa 0x84419487630466 0x3400f8325064e 0x1082023c0210d2a) (w 0x114421189070136 0x156c2ab84c50c56 0x34161832708f2 0x840178055003e)))) (q (q (q (w 0x7140ad89088137 0x16c40e581d30b3e 0x13c00f800d0652 0x3bc2cf410d80aa) (w 0x166c0ad8623022b 0x50409f80f1016e 0x16ac2d482c3120e 0x118c2118421028e)) (q (w 0x11c1e283fb021a 0x16c4187839f0602 0xbf423c83910136 0xca43b1823304ce) (w 0x3419283270422 0xdbc00f80210d2a 0x167a023c055087a 0x20d40e5830102be))) (q (w 0xa3c04d871101e6 0x13c187847901da 0x10f42d4839306de 0x11c2d683c700aa) (w 0x3419485b10b56 0xed803e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(6,1835103),(7,7261360160768925175141195976376391),(12,113809588076679),(15,1802335),(16,14698602591),(21,8043694750228364476572),(23,14697619513),(29,34456525915544701768908806),(31,12281970782),(33,11585073225236054728730),(35,132506856415327),(36,103366643605651),(39,14697619484),(41,139100771664026),(42,16242139231),(47,1693417238075727897),(48,8929210537655118815371),(49,109411771653779054783848495),(50,1058470171944280203),(51,71032730763036966150856838),(53,96218878574749),(55,120410416210059),(57,281774571351015461446920174847971532677175),(61,123709823836361),(70,139102986346675),(74,102265051635847),(77,14057436918093081018463),(79,16912392307),(80,14631485535),(81,9335043381186522202252),(87,8670983143871089336523),(99,792729753027199111),(101,8892389113150259781839),(103,100067437764751),(104,69520023853914703256576147),(106,252231819058339878),(107,101166815191200),(115,569517102945257209550647640198),(118,128657558921311),(120,117657945169943),(124,76171182140359338062487722),(127,76473487400253688703828142),(129,8707921672960638042284),(133,1053943479552794762),(135,940873120095325174620853338196),(137,76473450479738993235148974),(138,102261762416683),(166,9335142496116613284020),(168,3416435),(170,828746454143238233),(171,1053945129424298158),(176,851282596369686674),(179,6973707030560253272199),(184,316950130963832016073621487704),(191,113812742455430),(192,1139543762471190740),(200,16980385949),(201,623994626214575615877966389455),(204,224853953536044),(207,1080994214576505000),(208,8633913996644156039340),(211,119857236893723),(217,38689869402176441069002778),(224,6899879516919020281999),(231,14314948153214964662301),(244,111230510556022807768997991),(245,990912328974688403),(247,9298212923639857995875),(248,8855473102055626293416),(251,132503769120814),(260,1414234198319259698),(274,8634116677871190270156),(278,1035945026109628550),(285,1761382),(290,8929282601297611768013),(293,129207784562827),(294,8892384612299277197510),(295,71032730812578761746538634),(297,128657693171867),(298,139104463233197),(299,1058466323519676623),(303,8634058113479887781935),(308,8523418192982236782734),(314,14020088509200706527261),(330,133055739748507),(333,76473450479738993033724076),(335,599233709255209296722970951818),(336,16443400372),(338,1103501220080320664),(339,1761394),(345,213856219643910),(346,8929291605748087439565),(353,778294),(358,120410415939723),(364,1360145915297783846),(368,3416427),(371,139103322202272),(383,9003105606939358675099),(385,129207382008015),(389,1139531114798760093),(398,224306882387997),(399,1139540462862172328),(400,119857237680263),(406,8154375214670621786268),(407,121510733349021),(409,9298240006267967611082),(412,123709890822301),(414,1013431426757615773),(418,1103514963975757970),(419,316947410253454002462005059606),(420,106394770212927810724175959),(421,132503769112745),(422,7416487435122425118868),(423,12766200854575686836250),(427,3547451),(438,117581244339748101895807014),(447,1612350795918393382),(452,128106460790951),(458,1612345298024587305),(464,10805305401),(468,517286689427102108695301729244003095109658),(480,74055672631994578025996458),(486,126457662332999),(490,132506990600392),(494,9335142501614574272712),(496,100617059377294),(499,1139531665762648237),(503,16174653600),(508,9335137971074227364009),(523,1058448728716075162),(524,16443400371),(531,109412029908202684592807978),(532,1000367381624130189909299658792),(533,130305953980587),(539,139104463184045),(540,8302021240799134081227),(541,16443482301),(554,576517933217022008),(565,846776797584687256),(573,28992077918),(579,1396146123604959254),(582,16175136943),(583,113810661818503),(584,1585337444088905815),(585,132506252181657),(586,224853617901608),(587,481918149437284378),(588,9298244482926673993884),(589,14631419999),(590,1711436585595797564),(591,139104597409979),(592,1666400589322010674),(594,3514653),(596,3187043),(597,4722888963654916227154),(598,72844606751346379978039464),(603,4722830405312002252842),(604,3547439),(605,38689906295679433438584857),(606,139100838338653),(608,4722834905063338852377),(610,3547447),(611,3121467),(612,8634062630277010899082),(614,132506990731465),(616,129207784136843),(617,3350845),(618,68725987041368),(619,27179778124),(620,486447588594638895),(621,9298244509318107455688),(622,9298244509318107463880),(623,27381104716),(624,2580783),(628,3481935),(629,11585118278274758623261),(630,1035948325181448397),(631,284757342233196325944452268058),(634,3514711),(637,3416411),(638,3514715),(643,316950433232108345336158421052),(645,3514721),(646,4722848418613416312911),(647,132505983885488),(648,1139541012685193392),(651,91282570120791311201525802),(652,3449191),(653,3481959),(656,9297861658260877844569),(659,3481963),(660,14020088509202183315548),(663,11879653422),(665,842269349196808334),(668,990912328639144083),(669,129207314800782),(671,96768365953177),(674,38689906309194081282752568),(679,1053937981860438171),(681,15033934011),(686,576524530286788664),(687,3383667),(688,4722929496601989464156),(689,28186771550),(690,28455207006),(691,28723642462),(692,65893393987040003142942866),(696,103366375415968),(697,106393072869263254324232284),(698,123159664853081),(702,8670811988390934077609),(709,1135020366264803421),(732,4612203994514123972650),(738,986402131606552718),(740,123157517180982),(743,16107962574),(756,139100368928921),(775,38690238436166247341867100),(776,16175161517),(784,3383655),(785,3800277004654618165270),(786,127007486197961),(788,95668988403846),(789,3449209),(790,27918336094),(792,27717009502),(794,576514084926357592),(798,1966177),(799,1139544311153000629),(800,522479686094930008),(801,1058466873409683663),(803,127008023109834),(804,3800281511003225972778),(805,4722875446258695864376),(807,113813010735243),(809,1058448728514674830),(810,1360143716006092842),(811,13872460506818700574776),(813,129204092354606),(815,166033436925999),(816,238056750538799),(817,166041960792238),(818,1094477525801844870),(822,9335142475773030801579),(823,139104396075240),(824,15101296793),(825,1139543212648317130),(826,12416549017),(827,123708548317337),(828,1139543212648317098),(829,132503433453728),(830,3449143),(832,3416379),(833,846776797316358296),(835,16980385945),(836,139103322218696),(837,1058466323049865370),(838,1139531116141191322),(839,3481903),(841,96218677321870),(842,14362984543),(843,3449175),(844,963870386218524806),(845,576517383460937775),(846,29058523174),(848,139099966382240),(849,139103053766856),(850,3416445),(851,12081045679),(853,26038927436),(854,11745337497),(855,102816686686381),(856,139100771729562),(857,842269349062525062),(859,132503769120943),(861,2064513),(862,139104597278907),(863,139103322169504),(864,1835137),(865,139104395829424),(866,4243016880121228681254),(870,128650578813027),(872,8634085096041432768608),(873,139102985822269),(874,126458870636646),(875,16107962497),(876,102816619602090),(877,132505715417264),(878,1085494518286508233),(881,127007485706375),(882,94905289007684416478355482),(883,101717040799896),(884,972895730300797011),(885,8929070911221921120426),(886,3449203),(888,13872419970023470596121),(889,8892163909526706585752),(890,118211392684167),(891,118211392954503),(892,1139544862318485724),(893,66196621656182437952249999),(896,1859767),(897,1139531116342493384),(898,73146948904731627220058258),(899,76171219020333934464827560),(900,11879702625),(901,102816753819802),(903,38690238436163498361454648),(904,14020088508102268911676),(905,123709823819987),(906,15101239507),(908,1918659564040838266886),(909,986406529451647123),(910,1094495120404332698),(911,118211393175753),(915,121510599155912),(916,1058469622188753101),(917,123709823836359),(918,132506990723272),(919,123709622509772),(920,123709890977992),(922,76473487400244890865991861),(923,123709823836364),(924,1058442130840731787),(925,1914089222441615402),(927,12148146336),(928,131953543463072),(930,102815948423322),(931,139104060383445),(932,129207314800838),(933,1139544861244612796),(934,124807925784691),(935,563013181648863288),(936,4722789871818260496410),(938,1859799),(939,8634067138824709456076),(940,1135037413930541228),(941,1139543212648358057),(943,103366442328217),(944,123709622419609),(945,1135039612953886941),(947,134702725243050),(948,13892804747),(949,4722929486155689426973),(950,8634058129426230116553),(951,102816686514329),(953,4722789853673566847002),(954,4722789852024635015190),(955,4722789869067065245721),(956,13893189767),(957,1053962173465329862),(958,16174776489),(959,123707676098713),(960,15101264025),(962,1035945575932575944),(964,130307229155533),(966,1058472370632253645),(967,1085497268340605101),(968,16175169641),(969,1058466323049701515),(970,76473487400253688167121097),(971,15101239456),(972,102816283861146),(973,1135039612953886924),(974,139104060407995),(975,8486466158039729242251),(976,579425459663930110101102878920),(978,9335092956520846581959),(979,1139544862318362829),(980,76171182131347190535807180),(981,792729753094414482),(982,123708749971616),(983,4132561623150076985388),(984,1080994218401956011),(985,8670960626971927077021),(987,15827824379233628250134),(989,132503701921952),(991,1139543212648267957),(993,8154447280511064170674),(994,132506990485703),(995,106390195055573523063570461),(996,1089975025887764626),(997,8929066404872709161106),(998,1139543212648243401),(999,8929215044004330766538),(1000,73148129640483477639479442),(1001,15101296797),(1004,1135039612953878729),(1005,1139543762806735053),(1007,599233709292125307270466224332),(1008,1085496717980852429),(1009,132506923630797),(1010,139104060407965),(1011,139103322202328),(1012,15101263965),(1013,139104597278893),(1016,1139544862318100653),(1017,842273197688987800),(1020,1035947225669820618),(1021,1058472920723677391),(1024,139104597401773),(1025,986399382491603098),(1026,139100905898152),(1027,16980091048),(1028,8265136760399987286172),(1029,139100771729578),(1030,139104597278877),(1031,1094495119531794579),(1034,1094477525197996179),(1035,129207314800733),(1036,76473487395749536770457772),(1037,113812943519879),(1038,202317723697255),(1039,4908882931230759982413695115706511),(1041,9335137988668561154249),(1042,1139544312226742453),(1043,1950089428668301334),(1044,1085495068377907400),(1046,9335151511563211866289),(1047,131953543487662),(1048,104575551798932480008347677),(1049,68725987041305),(1050,114852675792881974466011165),(1051,4612194985115711602740),(1053,123709555277981),(1054,102816485294234),(1056,1058449279075868826),(1057,1085463729074946190),(1058,8486322025257252274310),(1059,896312544523829383),(1062,8633913992795529773222),(1063,120411087610010),(1064,73753109108664451860971698),(1065,1094478076094881962),(1066,139104396075177),(1068,139102986313901),(1069,1049465169229701263),(1070,1040428282691272873),(1071,103366643761299),(1072,23018725418),(1073,16175169711),(1074,1835121),(1075,1966304),(1078,13651113095330338922551),(1079,1103514961828012178),(1081,3984978658960616013862),(1083,98416425255046),(1085,8929066404873044705419),(1086,3947873480190435123238),(1087,486447588594540586),(1089,13651113095330943262802),(1090,111829918476942290041921591),(1091,1878064824006098994),(1092,11437499272096421175334),(1093,132503702012077),(1094,1715941834557816888),(1096,1013427577325617304),(1097,1089992620221554834),(1098,9335146996416699236506),(1099,9298244509316563935374),(1100,1049465171377447046),(1101,1139542662825058485),(1104,129207784546474),(1105,846779546095444138),(1106,1687665),(1107,1139543762470928564),(1108,1966286),(1109,132502963724459),(1110,986399381686542483),(1111,102816753819818),(1112,101716571013289),(1113,72844717449827969993670829),(1114,76473487157030168680571050),(1115,96768768532615),(1118,9335151511563211866284),(1119,626471413208682846405227020459),(1120,9335133468024087371936),(1121,102816485294240),(1122,1058470170803527855),(1123,73753441168072177142382770),(1125,1135028616763613340),(1126,9298172442926029996188),(1127,128651249983597),(1128,1139543762806472877),(1129,132503232192687),(1131,132505983983792),(1132,15235178663),(1133,139100771778736),(1134,914332989407846546),(1135,1687649),(1136,132506721837225),(1137,1053939631262097546),(1138,1139544862318485692),(1139,2810159),(1140,119853948723275),(1141,139100503318688),(1142,623992812493741742514926829724),(1144,13355929156955920621615),(1145,138553095626845),(1146,1966159),(1147,16913268865),(1148,132503836164269),(1149,139100570378413),(1150,10201342041),(1152,96768768655499),(1155,15101165721),(1156,132503232192680),(1157,16174710961),(1158,1892466),(1159,128104850071694),(1160,8634058125027780444298),(1162,1103511113872875695),(1163,123709488201888),(1164,10201276503),(1165,120406858768467),(1166,13208386729564038815782),(1167,139100503318704),(1168,1139511322851246248),(1169,8744810635517526139046),(1173,8892384588107202551974),(1174,113810930253963),(1176,9335142502163457474740),(1177,932341339932188806),(1178,113811198722191),(1184,14362542169),(1185,129207314800775),(1186,139104395591853),(1187,981870491076845706),(1188,16175128745),(1189,113260100706438),(1190,103916399591592),(1191,12685107368),(1193,8633923006042299809964),(1195,1835214),(1196,1139540463198101691),(1197,9335137998014946959547),(1198,1139543212648267963),(1199,139104396075184),(1200,1085491220020011184),(1201,1139543211641364653),(1202,132504641470633),(1204,1062978719843836079),(1205,842273747646120104),(1209,13872528067961144795192),(1210,1058449279075877039),(1211,1835087),(1212,132506990313647),(1213,12618090910408098652182),(1216,9298240006267967250602),(1218,1892438),(1219,120410617364555),(1220,563013181648896060),(1221,16175169705),(1222,127005338452137),(1223,8080516174183870578843),(1225,123706870669465),(1226,11437499272096421175318),(1227,1139513522210095258),(1230,96768767647783),(1231,4746653355894328173782950527434919),(1232,85768014356507),(1235,1630433370859986986),(1236,11142887389289425362991),(1240,1914089222441812010),(1241,1058466873409659027),(1243,132506654941360),(1244,101716839465128),(1245,132503299317935),(1246,1139543211708489904),(1248,1085484072120484009),(1251,1139531664621772981),(1253,11585037196439035723823),(1254,139104060121269),(1256,139104596238397),(1258,626470808782878217314353496270),(1259,1103514964714029236),(1261,981870491076804751),(1262,932341891634348167),(1263,932341341542989959),(1266,83568722632727),(1267,4908922536848503224489126426689708),(1268,134702188298408),(1269,132506654736553),(1270,102814874558598),(1271,1094478076094881946),(1272,950362888019001491),(1273,98967926169768),(1274,76473487400253686019449006),(1275,139100771663923),(1276,139104396050605),(1277,16980517037)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573777,get4 s2573777 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573777 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c401a86230b35 0x241c0a3866501d2 0x108c2cf8421038e 0x1c4422f88350396) (w 0xbf418082490136 0xf1c076826704da 0xdbc02385ad0726 0xc9c18784790b56)) (q (w 0x7c19485b10586 0x16a4027800d0d2a 0x11e0108055087a 0xc343b4813f006d) (w 0x14ec1fe80670836 0x8443a482330ef2 0x11c1238325064e 0x8434a801f00aa))) (q (q (w 0x1bc42b6404f801a 0x18842a085a3120e 0x1ea41c9836506f6 0x1d24109804f0b5a) (w 0xbc21e85a9008e 0x1a5400f8329064e 0x8602a800d0042 0x64c32382590449)) (q (w 0x8424d80a1003e 0x11e10d8688805f 0x7c006802f049a 0x8405084430936) (w 0x14a4039888c805f 0x7c1878479084a 0xe4c01082c30936 0x1a2419d876c809f)))) (q (q (q (w 0x7c006804f0b62 0x842d5849b0142 0x16a42d7802f0b5a 0xbe01080a10886) (w 0x167c027c02b0785 0x47c44480e903f6 0xff4246859b0182 0x131431584510722)) (q (w 0x117c2ad85570972 0x20ec2d883c5084a 0xc3c23c868907aa 0x110c2d482c3003e) (w 0x1f8439783630742 0x3424d80a10eaa 0x2a446540558042 0x1cbc033c363003e))) (q (q (w 0x1ce01080a1001a 0x257c33c8129103d 0x83410d826d00e6 0x343f0872f00aa) (w 0x2843aa85af0936 0x26842c740558042 0x145c0a781b703a6 0x117c1e283bb01d2)) (q (w 0x12e41ab86a5093a 0xe84228854b0a86 0x109439383631076 0x11e434485b10666) (w 0xb0c00f830f001a 0x1ce01085ad0726 0x3405082e300cd 0x27dc2cf40678042))))) (q (q (q (q (w 0x1954444818901d2 0x131425c82c30182 0x103402c86e88137 0xb0c050814f132a) (w 0x11b401540ed8042 0x167c079c0fd0776 0x157c04d859b01da 0x11442a58541098a)) (q (w 0xe4c01085af08f2 0x3b600f800d067e 0x43616180c10d89 0x47e1dd88b10a21) (w 0x16942c289a10131 0x129433e899500da 0x72c0d884cf0996 0x47c07483b708e2))) (q (q (w 0x1a1c0f4856d03e2 0x108c00f833f061e 0x53c133806701da 0x86c086859b0586) (w 0x152c32b85350936 0xb8c1b183a10b5a 0x1d54017805500e6 0x110c2d4800d0b5e)) (q (w 0x6da036c0210142 0x47c2d280e91342 0x1b41ab81f10276 0x167c0a7810d0b36) (w 0xb8c1b183a10586 0x19c19f849b0436 0x15422185a900e6 0x16bc0508755005e)))) (q (q (q (w 0x1b600f800d0042 0x14741be840501a9 0x26616180c10136 0x1b404c80f30b35) (w 0xe84033833f01da 0xb8c10d836304ce 0x126c00f800d00e6 0x16b41c987550b5e)) (q (w 0x110c2d4802f00aa 0x28421f80210142 0xa2c394400d8042 0x7e16f83dd0e5e) (w 0x8610782890ead 0x2da017c2c70499 0xe7c0e2899703ce 0x132202ac66f01fe))) (q (q (w 0x3ec4224067851a 0x86398802080db 0x1ce241847d0c39 0x16942d0850d0b55) (w 0x26e00684b68133 0x18c2050c25d0e59 0x233c2d640d5801a 0x3ce006863481db)) (q (w 0x202206bc1ab01ad 0x12142f240ff8416 0x47e24185ac821b 0x3bc0a4c4850c09) (w 0x12142fe41538b36 0x57e34e84fe82bb 0x2da0b4c00d06b1 0x71c0e2815b01ea)))))) (q (q (q (q (q (w 0x64e1728362830f 0x1fca0cac33d06c5 0x6ae0f088bd105a 0x202a0dbc74108d5) (w 0x1d420ddc1e10ad2 0x23a42d541e9801a 0x7d61eb886283e3 0x83e13a84c709d5)) (q (w 0xaea10cc00d0a89 0x3417c421f801a 0x90e00682f6844b 0xafa13ac00d05e9) (w 0x341604283801a 0xa4e00682bc850b 0x98a14bc00d05f5 0x343a74263801a))) (q (q (w 0xabe00687748557 0x1572158c00d0eed 0x3423d42b7801a 0xaf600685628577) (w 0x159a15fc00d0c59 0x342b242c1801a 0xb1e00684ba8587 0x20c217ac00d0ee5)) (q (w 0x3425542f7801a 0xbee006864085f3 0x262217ec00d0ac1 0x341d44327801a) (w 0xd46006869a867b 0x6ca1a9c00d0ae5 0x340b841b3801a 0xd56006864a82e3)))) (q (q (q (w 0x1f1a1acc00d0c1d 0x3422a4381801a 0xe86006876a871b 0x141a01fc00d007d) (w 0x8f4131400d801a 0x1e1412d87a0874f 0x13d414143a987f6 0x3c6078859c875b)) (q (w 0xef632f84e11395 0xffa1e4c3db0f1d 0xf2e05880e10eb2 0xa14060882709ed) (w 0xf662d483cd0b3a 0x13cc27482630b41 0x4c06942638506 0xfce01c813287b7))) (q (q (w 0x1016097885b0261 0xafa204c0fd009d 0x3bc17a440d8d4a 0x115616e8168885b) (w 0xefa22fc2310e91 0x277c49943bf865a 0x11e64b283a888df 0x7a223dc2ed0f11)) (q (w 0x5ec23941e984fe 0x1226473828482f7 0x41408480331259 0x126e3d2877a8917) (w 0x1dea251c8af0dd5 0xb403044a58466 0x1c04463402d820e 0xca43ef40618842))))) (q (q (q (q (w 0x129e19d87da820f 0x1d5a255c14f031d 0x1a22257c3e307ae 0x12c61ae8467099a) (w 0x41225bc32913a9 0xd442e1402d805a 0xb02082c9a90bb6 0x103423044bb89ea)) (q (w 0xf9e0f383e688c3 0xe225fc887057d 0x3161f080c51202 0xb0a263c53f129d) (w 0xce41b044cb8e76 0xc440b444cf8cee 0x77409b88a289c3 0x149c16144e381ea))) (q (q (w 0xf1c23f846089cb 0x4c41ed812e88c3 0x139e028816487b7 0xd7a275c66d0945) (w 0x3344ef435f867e 0x13ce187867089e3 0x13e645e81791031 0x1d9c238450181ea)) (q (w 0x26dc344450383ca 0x29e05384ce8a0f 0xada267c0d50a81 0xcbc3d9450d833a) (w 0xe3c067826c865f 0x1446219849e819f 0x14561f687590569 0x22bc38583d70a9d)))) (q (q (q (w 0x8f42654517939a 0x147609f859a8997 0xa5a291c1a90d6d 0x16ac2d7827f047a) (w 0x15214bc5a10b4a 0x1560bf83710642 0x1292292c90b07f5 0x110c01744a58416)) (q (w 0x1e1412c87a0805f 0x14c612c82668a5b 0xdbc39683b30f09 0x3844f945358eaa) (w 0x8da29bc2050406 0xd8211bc68906b6 0xeb4160453d91ae 0x109417e4215842a))) (q (q (w 0x14fe13b86aa875b 0x9ac13682310e4d 0x7e171801e8a87 0x7122a2c27b1105) (w 0x78435e83070832 0x237418344198652 0xf044004547860a 0xb5415b43c187be)) (q (w 0x152644d881887bf 0xc1a1d8c4e50761 0x105420981c50876 0x46c23687588827) (w 0x139609c859a8877 0xe3a17ac14f05e9 0x11fc16042238446 0x153609e885c8a97))))))) (q (q (q (q (q (q (w 0xdbc24f83b51015 0x107621e8411083a 0x257a2a7c3510b35 0x155633c829b0222) (w 0x194a2abc3290e6d 0x156607e813101b6 0x1d7a2adc04d13b5 0x5cc29b455d8cea)) (q (w 0xbac1ee45378406 0x1b4430142e985d2 0x3cc48d829287bb 0xf9a2afc2bd0d2e) (w 0x4041df43e78676 0xefe47985a68203 0x176210cc4850431 0x54e0a98561890a))) (q (q (w 0x158e06e870b016d 0xff22b2c05b0505 0x27419643898712 0x7844058053011a) (w 0x1e7412d87b08acf 0x5e40e2826b04a6 0x3f445e81330d4e 0xfa129c1e109c6)) (q (w 0x1aec01f4569823e 0x15ce47b803e8adf 0x27d22bcc8eb016d 0x1b0401f457b8882) (w 0xfec1f280b68aff 0xbb22c0c1a50346 0xb9c3cb802f1046 0x1a1c2c081fd06c6)))) (q (q (q (w 0xd8441186888b03 0x11ca2c1c36305ce 0x163e0fd8447054a 0x37c04a80e702fd) (w 0x8441d183a9109e 0xfec1f184450e5e 0x1a241ae858f07fa 0x15ec2c086870322)) (q (w 0xd142a340958b06 0x7ec0bf8473000a 0x208c36d82e30462 0x12e433140e786b6) (w 0x268427f82428a8f 0x167c2d1827f0a8e 0x13fe2d285af0487 0x13662cf84d90b55))) (q (q (w 0x86c27f45478472 0xd743f3830f0ef6 0x160c04a820b01ce 0x11042bd857f0322) (w 0x2562d085690ade 0x312073c47d007d 0x247c05b83e102ce 0x1adc07385ef11f6)) (q (w 0x3162b48095027e 0x39c05b89450bdd 0x4fc06281a3034a 0x12b2062c569012a) (w 0x59e09f81a3034a 0x15cc1f0c8fb1241 0x23da256c13f02ce 0x2c40d0803f12be))))) (q (q (q (q (w 0x12b609f84ad0166 0x2cc24c83d70341 0x1b6c11988ec8343 0xf8438383fd0746) (w 0x2a41fd811b0342 0x1adc1038445095a 0x25409f80c502ce 0xc041a040958ad2)) (q (w 0xf5c1dc809d0552 0x42c4ae87e111ca 0x2dc01481a30d6e 0xdc44b5880b038a) (w 0x78422282550696 0x15a404a810d0ae6 0x34404b40c5807e 0x2dc080896b132e))) (q (q (w 0x256c4ae83d70696 0xfc35d888b03c2 0x111404a80c50152 0x14541d440978ad2) (w 0xff41fd8447073e 0x2dc0a180e70bde 0x254a062c569088a 0x3140f0834b12d6)) (q (w 0x254445809702ae 0x15f406240978ad2 0x1adc46d81db129a 0x2544458097027e) (w 0x7e445940978ad2 0x6940d180b703fa 0x25e2b48095012e 0x1eec05b894d0ae1)))) (q (q (q (w 0x15a404a80970cf6 0x4f44f540958882 0x31605a88b4812f 0x1f6a068c9610421) (w 0x3141f540e78662 0x89c2e241018f62 0x12041c0410b806a 0x59e24084e0821b)) (q (w 0x15720d0c25d0569 0x1e7c3c241a383be 0x28610580a0834b 0x145a0fcc0e50795) (w 0x4041f441fd816a 0x5fe001817e8203 0xe8215ac47f06b1 0x11f400643318902))) (q (q (w 0x79e0f384ea801b 0xd521acc0fd0a01 0x11f41d643558906 0x79e05a81e68703) (w 0x108208dc11b07d9 0xd406343a18826 0x3041c984c08753 0x1af420e82fe875b)) (q (w 0x86217fc1e1038a 0x108c35e43cb85a6 0xfa61cf83fe87c3 0xca43ab8713020d) (w 0x155c04a826101ce 0xd2c05b43ff81ce 0x78422088d08827 0xfc19486ba8903)))))) (q (q (q (q (q (w 0x111c3e844998afe 0x10cc36c842f0856 0x1e7435e809504c2 0x12b4220814c895b) (w 0x15bc0f084190122 0x15ea24cc4990afe 0x15bc24c83d710c6 0x15fc2b7856907fe)) (q (w 0xb5427743ff8882 0x11042d784470b46 0x8f42d48085012a 0x111404a83ff0b4a) (w 0x254c09f891e8933 0x12041a5896b016e 0xe9424c859f03c2 0x15ea1a5c03f0d76))) (q (q (w 0x1efc1eb895d12f2 0xfc35d834b0b56 0x2ac2b680a90b0a 0x8f426c434b8afe) (w 0xf141eb85ab02ae 0x55e2cd85a5012a 0x16bc4a984470485 0x11c42178179096e)) (q (w 0x1694054826102ae 0xfc35d830f07fe 0x242c0a081fb0696 0x55e2bf8095027e) (w 0xf94209424387f6 0x55c48f824308da 0x23d41a5803f0d76 0x7b431f403f812a)))) (q (q (q (w 0x16a41e6837e82af 0x178a121c5a30b5a 0xfc1f7434b88fa 0x19ec2bc856e87df) (w 0x177a01fc03f07de 0xfc47a43ef8906 0x162c079403f812a 0x169c3608454812b)) (q (w 0x104e04680b687ff 0x16942d388330b61 0x29403544558ada 0x3de07b83da80d7) (w 0x11f600280070071 0x63c0c6816b0075 0x5ae4b985a88077 0x11bc09a4481899e))) (q (q (w 0xc24449830c826b 0x166c074809a88df 0x1cb224cc8c50786 0xa8c414407b80f6) (w 0x87e1e6821e895b 0x168c07882d50429 0x53c10742158ada 0x71403e81e8841f)) (q (w 0x167c23f83270396 0x13040a384be8983 0x83c22185a304fe 0x1cc42d2830f013e) (w 0x16bc2ce83390b0a 0x16c423f803f087a 0x16ba260c5ad0d12 0x16c421e830f064e))))) (q (q (q (q (w 0x76c48544d98d12 0x15b405582070406 0x13862ce8197033a 0x15b415582d51309) (w 0x80c102890b0352 0xf1438741a989c2 0x13ae1fe83fb0722 0x2614163c27f058d)) (q (w 0x72c0d480ab0ada 0x27c107859f09b2 0x10f42d784c10d76 0x1cc42d2803f0b3a) (w 0xce42c286890b62 0x13ac09f854e8353 0x6a42d485b1061e 0x16bc344809f0d76))) (q (q (w 0x13062ce856d033a 0x67426084810b59 0x27c35d81a90ada 0x12062ce85af0d12) (w 0x72c22881970efd 0xe4c06a83270a82 0x264c05b44c18b5e 0x1eec24981db1216)) (q (w 0x120426085ad0156 0xc3c2ce820f0b3e 0x16142d887310b4a 0x1aec0d485a90672) (w 0xfc2d78689013e 0x124e24c85a88903 0x2860d480a10f59 0x14d402783b70925)))) (q (q (q (w 0x167c0e584410b3a 0x1cc4187883508ca 0x1aec19c85850b62 0x97426e83c50902) (w 0x103434481a90e5a 0x852027c6890d76 0x2842d484410156 0x1aec027843f0b42)) (q (w 0x13e0d484810d12 0x4d2050c43f0901 0x20543328935091e 0x167c2cd865b082e) (w 0x85c15c803a84bb 0x167412e80c106fe 0x1f44d080830882 0x69411c8275044a))) (q (q (w 0x1cc42d2830f0f0a 0x13f420083390b0a 0x13140d485a90a96 0x11fc161851b0576) (w 0x13c34485b10b5a 0x229405085a30902 0x1c6201dc04f0b5a 0x2f406182810106)) (q (w 0x90c2d18099069e 0x75c2ce843f0a5a 0x16ac388803f03aa 0x1cc42d2830f0076) (w 0x152c27e83390b0a 0x3542a881a90b52 0x16b423f82c30a36 0x120402786890b62)))))))) (q (q (q (q (q (q (q (w 0x2d421f89308077 0x216419b81170232 0x71c2ad81c28107 0xb0427e82968133) (w 0x10c36988848143 0x1f2a021c1510d02 0x164a05ec0050642 0x1432061c59505f6)) (q (w 0x2ac33b4151823e 0x6a63f1872e834b 0x161a007c00f06f5 0x5ea0eac19d007e) (w 0x7542b5417b82fa 0x85e077865483ab 0x84200fc01f06b9 0x105a121c25708be))) (q (q (w 0x76c4f742578cca 0x9d60ed885284bb 0xa061d1823506c5 0x6215cc09f02d5) (w 0x13d414940198022 0xc019806c8673 0xdfe13c859080db 0x74401f81990b0d)) (q (w 0x5b421441d18b12 0x11444b98397106e 0x5b61e984250906 0x5bc0e881af03b1) (w 0x137c26b84d302da 0xe0437683d307a2 0xad424182bd064e 0x110c2c6416d884a)))) (q (q (q (w 0x144c1b482f904fa 0x5bc1e98837092a 0xad424183270702 0x114c22780d9084a) (w 0x133c21282fb0906 0x109424183f10186 0xb6c3c0856a8187 0xb4406a854102da)) (q (w 0x30e1bf84830186 0x30a06cc37f09e6 0x75415582d10fd2 0xeea061c37f01b2) (w 0x27c40dd40d981f2 0xf8c1ea40f983c2 0x2da0b6c72f05c6 0x8120b7c94f0a46))) (q (q (w 0x26442141af898e 0x6bc05280f503ba 0x154c35b41bb85de 0xff40dd816f01ca) (w 0x5bc177845482df 0x39405b416f88ae 0x6ee103873f0f76 0x25d20e8c8ab0809)) (q (w 0x75607e80d91302 0x1352086c2d30219 0x1cc41b041d985a6 0xd8a0eec0ab0cee) (w 0xd4371427d8a7a 0x1bac2b388c085b7 0xbbe01f80fd118a 0x194a0b7c13f02dd))))) (q (q (q (q (w 0x9b2008c0170022 0x159200bc1330712 0x150c1b142fb85aa 0x2c406f884c86d3) (w 0x35e05280d681bf 0x1012177c1e105dd 0x116c205437f87ea 0x12c415484348703)) (q (w 0x74c193438986ba 0xeee2128460872f 0xbb206fc0df07f9 0xf4e1eb87cd0e8e) (w 0xd5c444899d0361 0x28a0d8c14f098a 0x25c40c40a3866a 0x1bca1eac1e7035a))) (q (q (w 0x80401f82ff02fa 0x10360f088a3037e 0x10a61f5820b08f5 0x65c2d1811f07bd) (w 0x103445e84230402 0x15b40f084e312ea 0x10f41e643df887e 0x62c26184f50506)) (q (w 0x27742b6859d05aa 0xf7c35881470cca 0x228c07d8197025a 0x3c40f082010b46) (w 0xbfa096c43f007e 0x3740df80b7085e 0x4b409940dd8ac6 0x80427188a301ba)))) (q (q (q (w 0x804271867503c2 0x10bc45f40dd83c2 0x4ec09b80b704ea 0x3760f080dd027e) (w 0x3f409a812b04d1 0x236439c412b86e2 0x3f40e188410046 0xca42e7402383c2)) (q (w 0x4ac0118009017a 0x27442f82ef0766 0x1af445e884101fa 0x3740f0803f093e) (w 0x4fc09d80b71182 0x2f609f85ce8047 0x10a44ac811f0141 0x168c06e80bd0156))) (q (q (w 0x10cc48a813f1182 0x8c0bc81c500fa 0x94c0f0813b016e 0x8c3b38129024e) (w 0x8e09f813b016e 0x3ca050c5070d79 0x28405640bd890a 0x1c2c0be86bd013a)) (q (w 0x152433a820507aa 0x80401f84a301fa 0x11240f080dd0046 0x312011c0dd007e) (w 0xfc06e802301ea 0x31405a866c8047 0x1a0a050c1e1007e 0x3760f0803f0222)))))) (q (q (q (q (q (w 0xb542b681510b39 0x6ac2d184230ada 0xfc2354111807e 0x1a0a095c0b503c2) (w 0x78401f879d033e 0xcb41e0412d8162 0x4ac096809d0222 0x78406e87450386)) (q (w 0x241a06ec0a10046 0x1b9c445411187ce 0x37601f811101ba 0x18f2088c3cb0b4d) (w 0x169c088830f12c6 0x4460cb80dd0b46 0x44421187f110cd 0x11c206ec0dd03c2))) (q (q (w 0x1abc46d8119082a 0x28605081e101ba 0x1bac251882f11b5 0x6da06ec1e1007e) (w 0xeb42d44111807e 0x15b42ce85ad023e 0xfc01185a30b36 0x10bc0ad82fe8233)) (q (w 0x4b620a84488257 0x1124095877d016d 0x54605081e1007e 0x4620cfc30f07c1) (w 0xfc2ce411982a2 0x6de27c895282a3 0x159a088c1fd0221 0x1f0c1a04253876e)))) (q (q (q (w 0x11c4288825902f2 0x94e0f082530f3a 0x1694163819f068d 0xc2c2b686c10b4e) (w 0x54401185a3015a 0x67e09585af0aea 0x67c134c949016d 0xfc07881190142)) (q (w 0xf4c1c488e4833f 0x4640cf843d03c2 0xc2e194849a85df 0xd1e26284e10315) (w 0xa1413f82d50aed 0x84c11b42838506 0xfd41a384f70506 0x104c0bc8329093e))) (q (q (w 0x168c05981fd11b6 0x16bc01f80f102a2 0x51c0cf8119087a 0x8c05082ef12a6) (w 0xbbc4a989e703c2 0x8c0f0803f087a 0x4620cfc1190142 0x78401181b7087a)) (q (w 0xa0a0fec0a1033e 0xed41c7821310c2 0x51406d80e3114e 0x36e07485af105e) (w 0x246426187b70b49 0x36c10081970316 0x106406e85af03c2 0x7f421e80dd037e))))) (q (q (q (q (w 0x46405085a3028e 0x8c2cd8151033e 0x1f3a06dc03f01e2 0x25640a68433076e) (w 0x5360f083290e96 0x47c2d284bb12f5 0x10f42d7814d0ada 0x3c406d89530386)) (q (w 0x28401181e10b46 0x219c0cf8119007e 0x8c08840db833e 0x36c101803f08d6) (w 0x1b0416140db83c2 0xee2088c1230d1e 0x44208cc3d704a6 0x80c055859b0172))) (q (q (w 0x8c0f080a10cea 0x88c39a411181b6 0x12b403b41238642 0xe3c0918699069a) (w 0x2340bb850307ea 0x112408c8953037e 0xfc0a180b70256 0x44405588db0346)) (q (w 0x78405086750406 0x8aa08cc0db0046 0xe3c1db862904d6 0x48e22481b70dd6) (w 0x134401b826d0b9d 0x254c09688bc829b 0x48c21e822f029a 0xd3413785ce8247)))) (q (q (q (w 0x2442f8041076e 0x82c1f584d1006e 0x38c41786990246 0xd1435e4041828a) (w 0x112411186a30e06 0xc12091c005007e 0x48c17f82a108ce 0x38c41781bf076e)) (q (w 0x4440208321028a 0xfc0d188db0156 0x28433a82030232 0x10606d802303c2) (w 0xf0c20a832d0d79 0xfc02081c30dd6 0x8c08c882f0346 0x784050867511b6))) (q (q (w 0x10540db404181b6 0x2840208953117a 0x10608c802303c2 0x38e026841510dd) (w 0xc0412c80ff0421 0xaa407189530772 0xfc020879d08e2 0x19d410180ab0346)) (q (w 0x36c01181e10142 0x229c337882e8083 0x784050867511b6 0x37207fc0db0046) (w 0xe0c07f83d7076a 0x10420e837306e2 0xa8c03b40418046 0xb4001834100d2))))))) (q (q (q (q (q (q (w 0x127c47283e311c6 0x4ac0bc815902ee 0x219c0a1890b0826 0x2ac02080530d62) (w 0x68c33a88db0406 0x78401180a101b6 0x4740a9402d807e 0x28608a85aa8083)) (q (w 0x56c0708083016d 0x202c10182050946 0xfc05081e1005a 0x7e4103408381d2) (w 0x1eec46180b70286 0xd8404180e900e6 0x16ac07780830696 0x22bc07080b68107))) (q (q (w 0x23dc0f08203040a 0x20c02086d70f76 0x38c029404181d2 0x2ac03981ab1016) (w 0x104074803f0dae 0x20e2d580ef07de 0x78401f843f0945 0x3040af40a1805a)) (q (w 0x1c7c2d485a5069e 0x1204221830f0652 0x242c21f84130ace 0x28444588db0286) (w 0xb4405805300fa 0x20c0a8859f0d76 0x3a42d580ef0082 0x8ec07840418d82)))) (q (q (q (w 0x6740c4818b0182 0x12d42ce856d0cfa 0x51c055803f0242 0x14c4dc820280a7) (w 0x50c0a086c10082 0x79c4f34053823e 0x20e0b9803f02c6 0x10f42ce86490b51)) (q (w 0xfc10081970106 0x14c0a38041023a 0xca418340538d76 0x7cc0e5825e8107) (w 0x58402680510106 0x1aec01f805303c2 0x1b54060887c809b 0x58c2e48561087a))) (q (q (w 0x72c0a3803f03c2 0x1340a488f702ea 0x9ec244404d80a6 0x16a42ce88510caa) (w 0x1f1407885a308ce 0x1dec18582130436 0xca40268041007e 0x1aec19d89070d12)) (q (w 0x151c13340538b42 0x11cc39782a50462 0x7ec1e283e312a6 0xd741fe83f713f2) (w 0x13408e85830d0e 0x28602985a10d76 0x2da06dc16d06b9 0x1fac0f68449073a))))) (q (q (q (q (w 0xa9414e806108e6 0xd7411a80db05da 0xfc02980a10d0e 0x1122029c6bb009a) (w 0x33c1fe40a18802 0x1b02067c39b043a 0x10fc016405380a6 0x3041b3887281b7)) (q (w 0x38611e887e81bb 0x81410080ab0359 0x242441280e3807e 0x10f41ec40ff904a) (w 0x1140c180f1032e 0x18413d8291120e 0x1d2c19b843f0b46 0xfc05b842f02ae))) (q (q (w 0x3fc1f183e5009a 0x1aec02982610d82 0x16ac03185a480c3 0x10409084b305c2) (w 0x41a07fc3c500a6 0x1d2c1ae872f0866 0x3842eb41078652 0x2dc08380ff0bba)) (q (w 0xf141f283e312a6 0x1aec0268041023a 0x184360805304c2 0x9544a9859e81c3) (w 0x18435d804d023a 0x16944d0834e80c3 0xca409084b309f6 0x10423a8191061e)))) (q (q (q (w 0x1aec360805304c2 0x1aec40380e100c2 0x10ec1f4868880c3 0x1aec03081430d82) (w 0x7c41e6826281c3 0xb4416f85a301e2 0xfc4a4890706ba 0x1b0402980d104c2)) (q (w 0x3843d380610286 0x11a44c540d18d76 0x34635d806101a2 0x38606089eb0b51) (w 0x16bc0c6843f01e1 0x21f425a814f0cfa 0x15b40ce80e1024a 0xfc2ce85ab0b3e))) (q (q (w 0x7840e581430082 0x18406882e70156 0x16ba068c6c10d76 0x37410685a50042) (w 0x167c1e289c100c6 0x4744a983fb0d86 0x16ac0588261009a 0x30409284b305c2)) (q (w 0x1aec02989490b52 0x1840a180d10b3a 0x47c020803f0d82 0x844af811e8043) (w 0xe6c3e280548083 0x1a244f4866f0f2a 0x23944128329067e 0x2d408e83d70f7e)))))) (q (q (q (q (q (w 0x20bc35d81ed0042 0x10635d8041023a 0x257a026c4430059 0x8408f80b70282) (w 0x184405b40538082 0x84020805300e6 0x10e18780428083 0x10435d8855023d)) (q (w 0xe0c33940418042 0xaa4337821104b2 0x201c1eb847511ca 0x23dc01086d70eb6) (w 0x23dc1eb84cd0082 0x14e02086d70042 0x1f4180822502b9 0x40c25986b109f6))) (q (q (w 0x5040a1865513d2 0x11d44af88e5061e 0xf5c01f85c9023a 0x19e407480530daa) (w 0x23dc36b86730472 0x44a02ac0210082 0x8408e805503c2 0x15602088f70dae)) (q (w 0x23dc030c855100d 0x18e02086d70042 0x18c4af88251215 0xf5c029805506e2) (w 0x8402086d711ee 0xfc4cf89228043 0xb3a020c0210b36 0xfc06988b70036)))) (q (q (q (w 0x6e010859b027e 0x1af40be80db13ad 0x47a029c2010d82 0x166c10080e307f2) (w 0x271c02986c10042 0x12941f940538402 0xe8c00d80290642 0x110c07c870b115e)) (q (w 0x842cd80e50046 0xe1c020401b82e6 0x39405b801b1256 0x2a44af83fd07f6) (w 0x80401f80ab0dce 0x842cd820506b6 0x47c36080530652 0x6c09f811e8037))) (q (q (w 0x16ba00dc0210b36 0x18400d40238822 0x4ec4034029823e 0x10600d80210b36) (w 0x47a029c8070035 0xa400d81e101be 0x104010859b00a6 0x860dd83fc8037)) (q (w 0x99a014c02f0f11 0x14e1f6804184b6 0x16ba00dc01b0d75 0x4fc0104055902a) (w 0x9fc21282f88043 0xf4417e40618036 0x3ca031c01b062e 0x6c16e850d097a))))) (q (q (q (q (w 0x2d614585ae80e7 0x16ba068c4410b5d 0x10bc2d740d38862 0x37621085ae81b7) (w 0xdca06fc6650b5d 0x106c2d740e18802 0x3ce200816481c7 0x113a07cc01b02d1)) (q (w 0x6c22840ff8036 0x41e14485ae8207 0x16ba088c28f0b5d 0x6c2314113883e) (w 0x46638e85ae822b 0xaba08fc40106e1 0x6c15841218036 0x49620081808247))) (q (q (w 0xada06ac01b01a9 0x6c15d412b8036 0x4ee00d82bc825b 0xb020a0c01b057d) (w 0x6c16141458036 0x53620087ce8293 0x9120a8c80f0b5d 0x22542d741538802)) (q (w 0x57620087ca82b7 0xa520afc40110f5 0x100438241618802 0x59600d82f882c7) (w 0x20620b4c401114d 0x6c19e416d8802 0x5d600d835082e7 0x1242087c01b021d)))) (q (q (q (w 0x6c1a441798036 0x60600d835282fb 0x6ca0c1c4010dd5 0x6c0b841898036) (w 0x62e200843682e3 0x9520cfc4010e69 0x6c1c641a38802 0x6b600d88348357)) (q (w 0x39a0d0c4010341 0x6c04d40e78802 0x61e0c385ae8137 0x129a0d9c4010f91) (w 0x6c0f441b78802 0x79e200829e8377 0x4120f4c4010945 0x100425b41058036))) (q (q (w 0x7ee200886e83f3 0xec20fec01b05e9 0x6c26542038036 0x83620082968417) (w 0x157a112c40106b1 0x1004080422b8036 0x8be20082e88203 0x12fa04ac01b0129)) (q (w 0xe842d742318036 0x31620080c4846f 0x16ba11dc40108dd 0x6c10a415782ae) (w 0x8f600d842c842b 0x14320b5c01b02d5 0x6c16342458036 0x956200848084a7))))))))) (q (q (q (q (q (q (q (q (w 0x16ba12cc25d0b5d 0x6c15c425b84ea 0x95e12b85ae8037 0x152212ec40109cd) (w 0x20942d7425f8802 0x9d627d814084c7 0xc640e981730369 0xd9c4d84085810a)) (q (w 0x1b3447841738292 0x24720dac5a90b56 0xc3c05e42838726 0x8f60a7823c850b) (w 0xa261678161054d 0x3c2145c323072d 0x1a5c09d428f8156 0x2a40ca87d28523))) (q (q (w 0xa5622180f0832b 0xf6a14bc2a701e1 0x1d214ec0b101ea 0x67415540758cea) (w 0xa8613f8230853f 0x168c16982910525 0x12c00c80688527 0x166a00cc2cb007e)) (q (w 0xce019804b82ea 0x12aa034c4b90209 0x16a42ce859f0182 0x2da082c13b0cfa) (w 0x7340e7406b80d6 0x20403f83bd0566 0x2ec05f823d029e 0x2fe02d84868177)))) (q (q (q (w 0x6ac1bc890d0b51 0x67405f82fb12f6 0x13140c2856d01e2 0x2fe0a284f5025a) (w 0x257a078c1790b4d 0x18f418787bf11a6 0xb4c08680f90b62 0x168c48c80be81f3)) (q (w 0x61638485a6817f 0x1ba20e6c73106b9 0x73e1bd840f0426 0x2da046c08d01e5) (w 0x3f42ac8533107a 0xa8e1ff856c8427 0x492058c0b101ed 0x13a41d340f78856))) (q (q (w 0x147c1cc42a58292 0x3fe07f81990336 0x666097820903fd 0x1aa0cdc03f051d) (w 0x784112406b81ae 0x5fe10e817e81af 0x1c15687690475 0x168a0ffc0d10492)) (q (w 0x1cc20ffc1ff088e 0xc220bfc06f02fe 0xcc2d442098492 0x8240bf81ff0b3a) (w 0x5d42d44033859a 0x574034812c82eb 0x1c323811f0496 0x94037859b03fe))))) (q (q (q (q (w 0x1e1248119059a 0x168c0a2850b01e1 0xc2418780070066 0x1e124864f0492) (w 0x9600389b30011 0xce2019c0b5060d 0x9140908145080e 0x1bca02dc19d00b6)) (q (w 0x1a609f82070e7e 0x1be1878475077d 0x102a039c0730ad9 0x6740d540b586ee) (w 0x50c32382808233 0x9f417184ad0e4e 0x30a0a1c36306c2 0x30c2ca417f841e))) (q (q (w 0x1d6c08f40c38b32 0x6c2d641ff8536 0x81e0d381888037 0x122a0b7c16f0b35) (w 0xff40e8c40503a2 0x876271859a8413 0x166a07ac0f50b35 0x15642cd42258a66)) (q (w 0x25e04b859a8477 0x1692109c2130b35 0x2c2124c59d017e 0x166a058c03f026e) (w 0x4e414e4137918a 0x5c616981708273 0x1dea098c1310b35 0xb4c4c2424b8a62)))) (q (q (q (w 0x73631281cc8503 0xc0c147c6250e61 0xa760bc89848537 0xc4426a82d7021d) (w 0x1da087c0d50aa2 0x1bdc2cd42a98ec2 0xabe40b8178855b 0x9ae44b84db04d5)) (q (w 0x190a158c2eb0e61 0x2e40cc428f851e 0x19f4090818f032e 0x63e09683570276) (w 0xc220ccc3350fc9 0x66619a8199134e 0xace13788471089 0xda104c13f0411))) (q (q (w 0xc0c3988233091a 0x1c4a1853b0e92 0x2a4034804a8467 0x13b41214069807e) (w 0x8d43b142b786c6 0xd8c17383611122 0x1fe211ac1dd0286 0xd84125836904ca)) (q (w 0x2792125c14306c6 0x53c2d1818f00ea 0x4441468045027e 0x250c1e48009006e) (w 0x1a2c29d80190c7a 0x66123859f000e 0x191c01bc2af0b45 0x7f407483c3023e)))))) (q (q (q (q (q (w 0x91c2cf81450a16 0x1141538036808b 0x514285801900fa 0xf14431863c8033) (w 0x9ec18682390756 0xb8409d86ed081e 0x17a42b640378282 0x26342d180b70246)) (q (w 0xdc36685a90886 0x1c2cd86a10212 0xb6201bc59f029e 0x3bc0cc85850176) (w 0xb8409684b9006e 0xde2cf807d0282 0x17c2c286ad0ad9 0x1162d8809f0516))) (q (q (w 0x3542a0805f8b36 0xe0203ac59f0b4e 0x4262d481b506ce 0xdc03a86610259) (w 0x201bc5ab0b4e 0x8ac040807f00ba 0x5e41698585063a 0xa9c01885a30146)) (q (w 0x514285859b0d42 0x1f4346859f000e 0x1d610b85a88063 0xb4436e40a38b3e) (w 0xa4a05ec0bd0c7a 0x413d85a300ba 0xc3c18e83070066 0x20403f80a3017a)))) (q (q (q (w 0xc407781990b0a 0x4b425c868d02b6 0x1f42cf814105c2 0x4fc0e8879a8003) (w 0x2434153863d09da 0x1d2018c03f0b36 0xce096859f0972 0x1760a2850b0539)) (q (w 0x90410887d90c79 0xc3c1838309020e 0x2434019407580ba 0x16ac01b80010062) (w 0x812000c5a70032 0x6242cd81cb0e12 0x8242d64037847a 0xa9c2d485a302e2))) (q (q (w 0x1fe01f859b121a 0x115c03f890d0145 0x99a03fc12d0972 0xebc00482390452) (w 0x17403a845d0112 0x3bc003814105c2 0xcc2c285b10b3e 0x16c401884970dca)) (q (w 0x16ac000803700fe 0xd5c2cf85a70032 0x7d431e4001825a 0x15042cd80450b36) (w 0x17200cc59f01aa 0x7fc08f880700de 0x18f41eb85550346 0x15b2037c11d0b4e))))) (q (q (q (q (w 0x22240cb807100f2 0x16a408280c100b2 0x174168859f007e 0x1bc2d883bf02ce) (w 0x13140a2850b0032 0x42d285a7025a 0x161439f806a8033 0x219c07c813f017e)) (q (w 0x169c2cd82a70b46 0x1e441be406b8b4a 0x18f41eb855506ca 0x30408e813b0a32) (w 0x14fa037c90d0b52 0x43c16b844b06da 0x59c13c813b0a32 0x1bc2d881450a16))) (q (q (w 0x24342d4806b0182 0x51428583a50032 0x6600085a50b4e 0x812035c3c508ed) (w 0x1142cd81f3030a 0x1162d3859f0b36 0x1be077809b0b51 0x8c41d7842300d5)) (q (w 0xb8418782f105e6 0x3bc037805d0282 0xd5c0a789cb0396 0x422035c59f025a) (w 0x1ac2d883bf00ba 0xdc0d380451396 0x15040968357029e 0xb8409d86ed01aa)))) (q (q (q (w 0x16942d3859f0282 0x82443340378b56 0x1162cd803f121a 0x174187815704d1) (w 0x12e431e89fb0146 0x1742d4406b825a 0x11403583bf042e 0x169c00c85ab006e)) (q (w 0x409684b90b3e 0x64ab803f0b3a 0x53c21282a11309 0x7cc13185248033) (w 0x110c09185a2806f 0x1d619181ac80e3 0x1552022c06b0089 0x1be2035c11f03ea))) (q (q (w 0x3e418785550046 0xa9c2c285a301e2 0x514285806b006e 0x1efa011c86707ae) (w 0x168c05b82d3050a 0x27ec01184430eb6 0x23f414f402390ce 0x8c2d880378ada)) (q (w 0x294145858480d7 0xc0c2d0406b80d6 0x11541518273061e 0x1e601181450a16) (w 0x1ebc2cd80eb0ca9 0x4541fd8299027e 0x74c1988277078a 0x2942c280750646))))))) (q (q (q (q (q (q (w 0xe941f885a900f2 0x154409684b90b62 0x219c2cf802301aa 0x1ac48640758002) (w 0x401185b100ea 0x14840c040238b3e 0x1134444406b812a 0x4fc42680b9123a)) (q (w 0x1b340a7859b0816 0x13142d4859f00de 0x4ec3768519025a 0x7cc039407593f6) (w 0x1d40224073814a 0x11643380230b56 0x3542a0806f00bd 0x85c01885a480bf))) (q (q (w 0x40528585010a 0x51427e859f0b56 0x154409683570972 0x1be2d8802301aa) (w 0x1bc22a80330061 0x1142d5859f00be 0x80a019c0230b52 0x1bb4207827b130e)) (q (w 0xcc46f40458276 0x17e03980008067 0x55c0cf80e1019d 0x16944a480b703da) (w 0xfc02e830f0626 0x27ec019802311be 0x17e02f858510ce 0x914018845911e1)))) (q (q (q (w 0x12a42b6803706d6 0xc6c2c2853f014a 0x17414083bf0646 0x16c41ba85ab0002) (w 0xcc0a082e100be 0x646f859f0046 0x109444480b50205 0x42d34023829e)) (q (w 0x15b416881188003 0x16a41c9868706c6 0x274417b40318b5a 0xce2c285a5040e) (w 0x73c21184030fce 0xb442d1805902d6 0x150427e85190dda 0x4ec1aa81230242))) (q (q (w 0x167c0a780d5028a 0x6742d685a90726 0x168c16a81aa806f 0x16a402cc393054e) (w 0x2a42b68037033a 0xc62d680310156 0x201bc2d500b5 0x10c0dd405b8062)) (q (w 0x15b439489068087 0x6c250819d04f6 0x15042cf85b1029e 0x17609d86ed01aa) (w 0x16202fc2a7056d 0x17c055856d033a 0x16b402e88a90b52 0x168c0c9856c80b3))))) (q (q (q (q (w 0x6c0548885033a 0x16c42cf817f013e 0x4ec37680d50a82 0x2ac466401b8b5a) (w 0x2fc05386710076 0x6c02ec5a5054e 0x16c00080590b4a 0x1b3404f886c8037)) (q (w 0x207202cc59f0b52 0x16b42d485b101da 0x1be06a852b00bf 0x1ba039c2b10ce1) (w 0x12a00dc05b0036 0x16e2d4895f027e 0x3042cd851d1255 0xa5c0ce818d0172))) (q (q (w 0x16a434380750ada 0x16c09684c50b56 0x1d6000801b007e 0x1e343b080690685) (w 0x50c1b1879706c2 0x1614107805c80d3 0x8cc2d280690152 0x16a42cf801b0002)) (q (w 0x9f202ec0750b62 0x12e2d4804b027e 0x8540ce8023054d 0x1bb402580ab0ada) (w 0x35409d84c50a82 0x16c402e85a1025a 0x401f859f0b52 0x92a011c0750036)))) (q (q (q (w 0xe440d5404b846a 0x13b42d1879b1232 0x67404285a5054e 0x2ac054856d0b0a) (w 0x51427e859f0096 0x4b41ab85ab0b62 0x1bb402c80d50aa2 0xa9c10a404b8276)) (q (w 0x1a601f81dd00bb 0x2142c280a700b9 0x12c2d080690b4a 0xd5c2a886ed00b2) (w 0x4b406a813b09fa 0x16a42d885ab028a 0x4011803f0b3e 0x69a00dc0750036))) (q (q (w 0x2fc021822f06be 0x16940a086bf0b46 0x8e486859f05ce 0xc3c19583970b09) (w 0x10e2cf890d06c2 0x6542b682530b45 0x10c2d2817f014e 0x167c01185b1013e)) (q (w 0x1c2011c90d0b5a 0x15b42cf890d029e 0x401180438156 0xaac48640238036) (w 0xb44039856d033a 0x12e17383630b62 0x16634386bf017d 0x16140538195017d)))))) (q (q (q (q (q (w 0x16602c85b1010a 0x13f41068191034d 0x169202ec90d028a 0x3542a8804b00b2) (w 0x51427e812d06ae 0x2652025c59f0b56 0x12a02cc90d052a 0x401180438086)) (q (w 0x3f42cd40238036 0xd601a859a8097 0x166a034c0cd0b35 0x4cc2cd4073825e) (w 0x1e609e859a80eb 0x166a03fc0fb0b35 0x3242cd40818252 0x26e093859a8113))) (q (q (w 0x166a051c6930b35 0x57c2cd40a5908a 0x2f6353859a816b 0x166a060c8a30b35) (w 0x93c2cd40c98f56 0x33e329859a819b 0x166a075c1c10b35 0x243c2cd40ef916e)) (q (w 0x31e063859a81e3 0x166a07cc98f0b35 0x277c2cd40fb9376 0x196032859a81fb) (w 0x166a082c1870b35 0x10242cd4109880a 0x456420859a821f 0x166a08cc4170b35)))) (q (q (q (w 0x35c2cd411d92d2 0x48e2a6859a81af 0x166a093c4f10b35 0xea42cd410b8216) (w 0x4be09a859a8253 0x166a099c8d30b35 0x95c2cd413585b6 0x1b6036859a827b)) (q (w 0x166a09fc1d50b35 0xdfc2cd40118022 0x50e0d8859a8283 0x166a00bc0170b35) (w 0x4e42cd41578d66 0x86010859a8273 0x166a0adc1850b35 0x26342cd415f91c2))) (q (q (w 0x2c6058859a82cf 0x22120b5c2b30b35 0x42ce4171813e 0x91c14d4001807e) (w 0x10c00041798002 0x2032021c01b02f2 0x51427e8033067e 0x221413f842302e2)) (q (w 0x167c2d284430b46 0x4486813b0dda 0xc2019c0430036 0xc7a018c00100b6) (w 0x8c1eb875b03f2 0x4018890d0316 0x1c42b640318066 0x53c00c85a503ba))))) (q (q (q (q (w 0xc42d8801b121a 0x1ca00cc59f0002 0x1742d140318a3a 0x6c00086bf05ce) (w 0xce01980190b3e 0xfc09684c500b1 0x15b40ce859f0036 0xce00080330156)) (q (w 0x8c3ec803b0ce1 0x6c00c80330002 0x2ec28e81428077 0x74c48684c51112) (w 0x6741b080a90b0a 0x4b42d585b10ada 0x401187d90e62 0x167c00d80190066))) (q (q (w 0x1f4c2c2403b8076 0x16c402785a5010a 0x13f406a85510b56 0xec0968357028a) (w 0x6401187d90b3e 0x1674019801b0002 0xccc0124001807e 0x73200cc2471286)) (q (w 0x110c0a982470486 0x8e07385568037 0x9600082a70059 0x5ac0a880350011) (w 0x4025806d048e 0x91c09b811f01a2 0x7ec45e402d8002 0x40418081248067)))) (q (q (q (w 0x89c01a810b04de 0x22f40b680090866 0x1fc07a81bd0122 0x974264403b8002) (w 0x441e81c9016a 0x13e2dc85b08087 0x202cc1590001 0x794000405b83b6)) (q (w 0x1c60f1800080bb 0x2025c04b0001 0x24c000408581be 0x24604880008127) (w 0x2047c08f0001 0x22c00040a9837e 0x2ee0ef80008117 0x2043c0870001))) (q (q (w 0x71c00040d18386 0x42e0e2800081bf 0x2092c1c90001 0x1fc00040f581ea) (w 0x4b60f0800080ff 0x209bc1b90001 0x14e40004143837a 0x15602a8000829f)) (q (w 0x20a8c85f0001 0x236c00040b5816a 0x306060800082b3 0x20b1c1630001) (w 0x33c00040cd819a 0x5ae1128000819f 0x2075c0eb0001 0x12400041718f26)))))))) (q (q (q (q (q (q (q (w 0xae01580008093 0x20bcc94f0001 0x202c000417f915a 0x3e607c8000830b) (w 0x20c3c76f0001 0x414000418993da 0x62e0f48000820b 0x20c1c1830001)) (q (w 0x454000410f821e 0x46608c8000822b 0x20c6c7990001 0x474000418f865e) (w 0x64611d8000823b 0x206bc0d70001 0x4040004193843a 0x6560f580008203))) (q (q (w 0x20aec15d0001 0x3140004199846e 0x26604c8000818b 0x20cec2590001) (w 0x6bc00041a384b6 0x6ae3588000834f 0x20b7c16f0001 0x1b4000413d827a)) (q (w 0x4fe09f800080db 0x2008c0110001 0x55c00041ad907a 0x4e609c800082af) (w 0x2010c0210001 0x1c6c000404d809a 0x61098000835f 0x28e0b580a3016d)))) (q (q (q (w 0x55c04281110331 0x2b437d80f082d7 0x6340bc83fd0142 0x55c085851d0042) (w 0x1e4094402190ce 0xd437a80a0815b 0x87a010c02101e3 0xc22094c5a305a6)) (q (w 0x2dc1288079137a 0x1fc025805d01ce 0xe7c26d880280bb 0x1c405b807907fa) (w 0x4e4085805d0096 0x39e02d80b680e3 0x254035867502a9 0x2cc03c805701de))) (q (q (w 0x2402e807101ce 0x13d4094828d050e 0x9ec06a81450a0a 0x42c2d380210992) (w 0x12c03f88670272 0x15e28e87068043 0x3bc36d828902f5 0x67c110851d03ee)) (q (w 0x50c03f80910012 0x16aa02ec8670142 0x5a41e285a902e6 0x12c0a180e900ba) (w 0x27c2a285aa80bb 0x168c16882cf0b52 0x3bc0be8095002a 0x3542828079018e))))) (q (q (q (q (w 0x17402b813b0dda 0x2407888670272 0x12c047807f0122 0x84200ac0210b4e) (w 0x8601a881b09da 0x2401082910251 0x9ec08881070b4e 0x54153807f0332)) (q (w 0x37202bc04b06de 0x8405b810701a6 0x12ba02ec2a7015a 0x2dc03c83fb08ce) (w 0x9ec06e817d01b6 0x23c15385a30252 0x51427a80d50a0a 0x15c048800900ba))) (q (q (w 0x4e41b7801500fe 0x562d3804b10ce 0x235c1678265002d 0x53c26481330142) (w 0x21dc028805902fe 0x2a403f886702ae 0x5e0258015026e 0xf74022405781e2)) (q (w 0x1dc0c040458c0a 0x104c16282cb061e 0x5dc059813702c6 0x140f384c901e6) (w 0x35428280a900fe 0x7bc309406b8096 0x1bb4207806b084a 0x132413d813b0462)))) (q (q (q (w 0x4e400b804500ae 0x1fc02580e910ce 0x5e00a80a9028e 0x41405681130991) (w 0x2a409b8017010a 0x219c025807f002a 0x2dc084815e802b 0x5e09c81ad0266)) (q (w 0x5c022c51d01f1 0x5601f801510ce 0x6b400480350145 0xab40ab401780aa) (w 0x1ae26880cc80af 0x1c603580b50199 0x147403bc10907f9 0x216433804b00f3))) (q (q (w 0x16a2038c11f00e1 0x3041e280e902e6 0x4b401285ab07f6 0x21643380850a3a) (w 0x219c2d2816f0b61 0x5601f8015010a 0x1240e583270b61 0xc3c398821b059e)) (q (w 0x6bc0ca80830872 0x55c0508015051a 0xc3c24e85b08093 0x35418380830aa2) (w 0x60c09281cb04ba 0x3c400a8049035a 0x12c03381568093 0x10c01c800080cf)))))) (q (q (q (q (q (w 0x12405080b500ce 0xca407b83088087 0x2dc05e80c680cf 0x21602488a88107) (w 0xfec040809b0039 0xb24042835d0eb2 0x19c07a82cb058a 0x12c0f384c9050e)) (q (w 0x10c002815d016a 0xc1a00ec0150092 0x5aa021c325020e 0x5c1b782a70042) (w 0x540218007005a 0x5c40718064800f 0x4c05e80728043 0x40d68021027a))) (q (q (w 0x1fc0b540018096 0x860d680a28027 0x4c016c1130249 0x10e00e800106de) (w 0x10c18680270041 0xdbc00980550012 0x20a009c01d0002 0x7400980f5033a)) (q (w 0x250405581a6804f 0x9c0408291043e 0x4c00184c904f6 0x1c15385a30002) (w 0x13240168015003a 0x1c00080130006 0x2bc0504001803a 0x1da001c46d06ba)))) (q (q (q (w 0xc09f80078266 0x4541e1811d035a 0x4e08f804b00e2 0x2dc0fb80e502bd) (w 0x4b40d5805901ae 0x1a24395401d81ea 0x5b2013c91104da 0x1dea016c059026e)) (q (w 0x10e0db8737008e 0x76050801d00ad 0x2702016c02d0355 0x2dc09982cf045a) (w 0x6ac02c805110ee 0xb40db80a10e5e 0x3d400a801302ae 0x6cc019402d80fe))) (q (q (w 0x3ec07940338356 0xb400280330356 0x540008013003a 0x13c2d5401d81ea) (w 0x3a4016c5ad0b52 0x400a8013003a 0x226401483ec8067 0xd404083fd07f6)) (q (w 0x4c019826b049a 0x7407a80150002 0x168421385a4803b 0x52429385a90b56) (w 0x4c074801d0053 0x16aa00ec0150002 0x2e42d685a90506 0xce0a4851b00e6))))) (q (q (q (q (w 0x29401980eb0011 0x123c07e403380da 0xe2019c033006a 0x572010c021016a) (w 0x740198021000a 0x1e400080150026 0xa9c1244013803a 0x67405b852f1326)) (q (w 0x3d40098001002a 0x1694076820a8003 0x762d585b10b42 0x16842d283cd0549) (w 0x1c1c23c80218b56 0x1b400b40338b46 0x1c00980011152 0x402000c001035a))) (q (q (w 0xca423a803b0342 0x5401681430096 0x1e02580e90002 0x4e03f804b004d) (w 0x284009808102b1 0x50c07a801504be 0xb4003804b0002 0x1372003c04b01d2)) (q (w 0x86c1ae80810a1e 0x10c126802f04d6 0x28415681570122 0x40258015000e) (w 0x4e122856c800f 0x1e24168859d05ca 0x11d421181010342 0x5e0168329117a)))) (q (q (q (w 0xf40a5823f0e31 0x102c1018395079e 0x1684366817302ca 0x16742d585b1013e) (w 0x5c05080230b52 0x5404881570016 0x40a180f501d2 0x4ec37681490a36)) (q (w 0x1c014804b000e 0x282003c0e90096 0xd72005c015003e 0x4fc0a080a10352) (w 0xf0c08e83010016 0x612005c11f002a 0x24400a8329011a 0x1ba00bc001000e))) (q (q (w 0x1c00580f90a3a 0x43a005c0170002 0x2bc001835d067e 0x4741e1813f0142) (w 0x251c1674003823e 0x2940b0809d04ca 0x245c15681a90196 0x47400181410142)) (q (w 0x47c00a83c31142 0x1bd4052400380da 0x240968150802f 0x1b40508017006a) (w 0x18418a800e802f 0x1b341c9852900c6 0x16c404f85ad0b4a 0x146c00b85a90b56))))))) (q (q (q (q (w 0x98406a81490aa2 0x1c000800300f2 0x1e45480038016 0xc3c00a807b0141) (w 0x51427e85a5069e 0x7c41d583c500fa 0x149c2d486cd0b42 0x1c03885ab0292)) (q (w 0xe000800b0006 0x14bc05b4007804a 0x2e405881a300e6 0xe4c0a4851b06fa) (w 0x4fc1b285a90b5a 0x1e40258003000e 0x9402f40078096 0x1c00180d50a56))) (q (q (w 0x24402e81568017 0xca007c0a901ea 0x3c012826b0102 0x407a800b054e) (w 0x6003836f0006 0x600080790015 0xa9a005c94b0321 0x11f4064400f8006)) (q (w 0x16840ee8214802f 0xc00082a70b52 0x842d14003802a 0x40038003001e) (w 0xeec2d84001807e 0x46408581cb0b56 0x2434000804d0b5a 0x1b8c0ab40038002)))) (q (q (w 0x80404080bd00b2 0x14dc0cd8121032e 0xc09b814710ce 0x171a003c0010886) (w 0xc3c13d827f060e 0x172c2e885290942 0x1c2a886ed0b9a 0xc0a380d50276)) (w 0x422185a3009a 0x78096 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1884206),(1,131953341972526),(3,72543186948673416998051886),(5,8670897549085863100462),(6,4612203985717024194620),(8,129202750808110),(9,83570669060151),(11,7600851285371643879470),(12,9298240006267967594703),(13,8671010169867168505971),(14,9298240005717674803242),(21,981896331814846620),(24,132502561013806),(27,63227757518873),(31,183),(32,130306021105862),(34,1085487918129307694),(37,15771983918),(38,2072807),(41,9298226494918054428844),(44,12148170899),(45,1548469),(52,127004801294382),(53,8670987648019868114990),(57,96768433111086),(58,96768164479022),(63,11476754478),(67,10537361555),(68,127004935774254),(69,10537361547),(72,14698111123),(73,14698111115),(75,132506654679086),(76,981888084269564047),(79,16912392307),(83,15100780697),(93,1548445),(94,12081045550),(95,117657945464887),(96,103365905563694),(97,1135039057962623004),(98,1139510772894089331),(103,129203757498414),(104,12617924778),(106,413),(108,9298240006267967348906),(111,12617859226),(112,15705333875),(115,12684984488),(122,11611234350),(124,986385086827159598),(125,132503299317806),(127,930965972523904879025476526124),(129,206715971502136),(133,12617924762),(134,1585335794821423133),(135,8670987648018660163630),(141,1135037413930401981),(145,1085494515199189038),(147,1040445324785672238),(149,7785349176),(151,932338592495321134),(152,96768432914478),(154,127007485648942),(161,12684976283),(162,428),(164,424),(166,8117553798412569755763),(168,12617859219),(169,8670983144970533838963),(171,94018043166766),(173,15033835566),(178,63779392733266),(179,127005002899502),(186,15435489327),(188,1548456),(193,846776797584769139),(195,12349317273),(196,10537361542),(197,846778446986428531),(199,1058466322848481437),(201,1417262),(207,76473450407667105478910067),(210,15101141145),(214,12148097178),(221,517964540790104090),(236,68725987041367),(243,579422134970316159343226077299),(251,132503769120814),(262,104580717454789895864901658),(268,522470889263661112),(273,8560329705973458714759),(297,4280162589091381567513),(298,123709890822259),(314,347),(327,71032915311551844602994890),(336,522480784801194034),(340,8301953668658620448916),(343,12987566294214371975255),(346,563013732679901276),(400,119857237680263),(626,132503030833198),(638,3514715),(645,3514721),(654,16174686254),(659,3481963),(660,14020088509202183315548),(663,11879653422),(786,127007486197961),(789,3449209),(824,15101296793),(906,15101239507),(934,124807925784691),(1004,1135039612953878729),(1021,1058472920723677391),(1026,139100905898152),(1074,1835121),(1108,1966286),(1126,9298172442926029996188),(1148,132503836164269),(1158,1892466),(1164,10201276503),(1188,16175128745),(1189,113260100706438),(1211,1835087)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573777 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x3a422181e70039 0x1c000804d00fe 0xe403a400f8096 0x16405b80890a5e) (w 0x3d4003800f000a 0x2434000800300fe 0x64c05b40038002 0xc0008167035a)) (q (w 0x5e407d810a8007 0xc0008949016e 0x10408d400581ea 0x1e1fe83fb070a) (w 0x23e2007c39b0445 0x37c0d680b709ca 0x1400080030246 0x1602680008007))) (q (q (w 0x16942d883190375 0x24400ac0050186 0x168c09a8157010e 0xc03e80010886) (w 0xc1438a814c803b 0xebc2d3830f0472 0x16c41e382710a52 0x16b42d585a1009a)) (q (w 0x154407480010886 0x740a4852701aa 0x110c000401f8096 0x8410685a28043) (w 0x740a284fd003e 0x76025800300fa 0x109408180d50a81 0xff40cb83910b62)))) (q (q (q (w 0x2dc0cf851d03ee 0x3c0a180f5012e 0xc048815700d2 0x400e804b01c2) (w 0xfec1c28052801f 0x14000851d07fa 0x7600e804b01ea 0x110c2d182750419)) (q (w 0xc03e8001003f 0x243400e800f0096 0x24c004400f8002 0x1d34137401d8122) (w 0x54404c802b025e 0x59c0734021821e 0x3641c58073022e 0x740c48021000a))) (q (q (w 0x3c0018001024e 0x9600e80028047 0x4a013c05b0179 0xaa42ce809f1232) (w 0x62c0bb815b02a6 0x168c013818301a2 0x9400880050886 0x3c001800101f2)) (q (w 0x461c580ce800b 0x64c07340138132 0x4c00180230016 0x1ac00780010312) (w 0x2e0018023000a 0x51c2d2809f0541 0x168c02680bb01a2 0x1400583210886))))) (q (q (q (q (w 0x1600780030002 0x22a4004c1270011 0xc00080910126 0x22c004400b801e) (w 0x168c00a8009810e 0xc03e80010886 0x2c00f800b001e 0xc03e8001000a)) (q (w 0x260048000800b 0x7400481790041 0x140918003024e 0xa004c001001e) (w 0x2e0078005008a 0x2c035894b0021 0x2600080030012 0x1400480690061))) (q (q (w 0x302004c001001e 0x48c062851d100a 0x1c060400b8002 0x3c002800b0012) (w 0x1e002851d0002 0x3c00180170261 0x2434002851d000e 0x600084450002)) (q (w 0x134001c59d02ea 0x1e2218002800b 0x2633881a504a9 0x168c01b856d12ee) (w 0x2e00185a10886 0xabc13d828f0b4d 0x641b2809f02ca 0x168c0a2850b048e)))) (q (q (q (w 0xc00580050886 0x29c4668254801f 0x7642d380ab0ce2 0x168c00785a5017e) (w 0xc00285b10886 0x8640eb80fe801f 0x1424191862b001a 0x63c16982af0b0a)) (q (w 0x18942d185a7013e 0xdd412387fb0036 0xc00285b10016 0x169a005c00f07e2) (w 0x168c00285b103b2 0x3600585a5000e 0x15b2007c2550ce1 0x3404f82530012))) (q (q (w 0x2c2d280070b46 0x19c42b64007800a 0xad41878865006e 0x168c2d685b1013e) (w 0x1c2d580030886 0x65c0c34009800a 0xb4c086812b0b0a 0x169c3ec800e8017)) (q (w 0x27c01b856d0016 0x3542d185050012 0xc2d880070886 0x243401f859d000a) (w 0xfc000859d02ea 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h6 h7 h8 h15 h16 h24 h31 h55 h59 h60 h61 h79 h95 h96 h123 h124 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2573777 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2912,Z4129⟩,⟨Z626,Z2077,(R u63 Z3267 63),Z626⟩,⟨Z1069,Z2311,Z3755,Z1069⟩,⟨(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3937,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1781,(R Z2963 u125 125),(R u1 Z213 1)⟩,⟨Z716,(R u98 Z2151 98),Z3427,Z716⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2344,Z3801,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u60 Z1414 60),(R (R Z2695 u114 114) u124 124),(R (R Z3969 u15 15) u79 79),(R u60 Z1414 60)⟩⟩,⟨⟨(R u65 Z437 65),Z1880,(R u127 (R u123 Z3057 123) 127),(R u65 Z437 65)⟩,⟨Z935,(R Z2196 u59 59),Z3575,Z935⟩,⟨(R u96 Z1223 96),Z2377,Z3858,(R u96 Z1223 96)⟩,⟨(R Z1494 u95 95),(R Z2751 u125 125),Z4033,(R Z1494 u95 95)⟩⟩,⟨⟨Z541,Z1958,(R Z3199 u61 61),Z541⟩,⟨(R u82 Z1007 82),Z2253,Z3642,(R u82 Z1007 82)⟩,⟨(R Z1282 u81 81),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3882,(R Z1282 u81 81)⟩,⟨(R u96 Z1530 96),Z2789,Z4062,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R (R Z2933 u59 59) u61 61),Z4138⟩,⟨Z651,Z2096,Z3318,Z651⟩,⟨(R Z1074 u81 81),(R (R Z2326 u111 111) u125 125),Z3760,(R Z1074 u81 81)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2630,Z3945,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),Z1791,(R u60 Z2969 60),(R u65 Z237 65)⟩,⟨(R u96 Z819 96),(R u98 Z2160 98),Z3489,(R u96 Z819 96)⟩,⟨Z1158,Z2358,Z3816,Z1158⟩,⟨(R u96 Z1432 96),Z2710,(R (R Z3975 u15 15) u79 79),(R u96 Z1432 96)⟩⟩,⟨⟨(R u65 Z446 65),Z1893,(R (R u123 Z3068 123) u124 124),(R u65 Z446 65)⟩,⟨Z950,(R u123 Z2210 123),Z3591,Z950⟩,⟨Z1236,(R u63 Z2388 63),Z3862,Z1236⟩,⟨(R (R Z1499 u95 95) u125 125),Z2756,Z4041,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z2006 u104 104) u111 111),Z3221,(R Z564 u79 79)⟩,⟨Z1023,Z2262,Z3684,Z1023⟩,⟨Z1288,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3886,Z1288⟩,⟨Z1536,(R Z2800 u114 114),Z4109,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u123 Z2940 123),Z4155⟩,⟨Z663,(R Z2112 u97 97),Z3325,Z663⟩,⟨(R u82 Z1103 82),Z2332,Z3773,(R u82 Z1103 82)⟩,⟨(R u123 Z1371 123),Z2647,Z3952,(R u123 Z1371 123)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u98 Z1827 98),Z3001,(R (R Z296 u66 66) u72 72)⟩,⟨(R u82 Z906 82),Z2175,Z3536,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2363,Z3829,(R (R Z1179 u95 95) u119 119)⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z2726 u55 55) u61 61),(R (R Z3980 u15 15) u79 79),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z452 65),(R Z1901 u97 97),(R u60 (R Z3093 u59 59) 60),(R u65 Z452 65)⟩,⟨(R Z966 u81 81),Z2223,Z3596,(R Z966 u81 81)⟩,⟨Z1251,(R u63 Z2399 63),Z3873,Z1251⟩,⟨Z1509,Z2767,Z4049,Z1509⟩⟩,⟨⟨Z575,(R u40 Z2019 40),(R (R Z3225 u125 125) u128 128),Z575⟩,⟨Z1039,Z2283,Z3719,Z1039⟩,⟨(R u18 Z1303 18),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3924,(R u18 Z1303 18)⟩,⟨(R u96 Z1541 96),Z2859,Z4115,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1768 u33 33) u36 36),Z2948,Z4161⟩,⟨(R Z694 u16 16),(R u34 Z2131 34),Z3333,(R Z694 u16 16)⟩,⟨(R u82 Z1115 82),Z2339,Z3787,(R u82 Z1115 82)⟩,⟨(R u60 Z1398 60),(R (R Z2670 u36 36) u50 50),Z3960,(R u60 Z1398 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1852,(R (R Z3015 u114 114) u124 124),(R (R Z348 u72 72) u79 79)⟩,⟨Z917,Z2185,Z3543,Z917⟩,⟨Z1212,Z2368,Z3835,Z1212⟩,⟨Z1478,(R (R Z2747 u119 119) u125 125),Z4028,Z1478⟩⟩,⟨⟨Z512,(R u98 Z1936 98),Z3194,Z512⟩,⟨(R u18 Z985 18),Z2236,Z3632,(R u18 Z985 18)⟩,⟨Z1267,(R Z2458 u16 16),Z3877,Z1267⟩,⟨(R Z1521 u32 32),Z2782,Z4056,(R Z1521 u32 32)⟩⟩,⟨⟨(R Z616 u68 68),(R u40 (R u8 Z2031 8) 40),(R u63 Z3235 63),(R Z616 u68 68)⟩,⟨Z1058,(R Z2300 u61 61),Z3733,Z1058⟩,⟨(R u82 Z1323 82),Z2604,Z3931,(R u82 Z1323 82)⟩,⟨(R u96 Z1644 96),(R (R Z2907 u119 119) u128 128),Z4121,(R u96 Z1644 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2920,Z4135⟩,⟨Z627,Z2080,(R u63 (R u60 Z3269 60) 63),Z627⟩,⟨(R Z1070 u81 81),Z2320,Z3756,(R Z1070 u81 81)⟩,⟨Z1337,(R u123 Z2622 123),Z3939,Z1337⟩⟩,⟨⟨(R u65 Z231 65),Z1782,Z2965,(R u65 Z231 65)⟩,⟨Z721,(R u98 Z2154 98),Z3439,Z721⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2345,Z3803,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u96 Z1421 96),(R (R Z2697 u114 114) u124 124),(R (R Z3970 u15 15) u79 79),(R u96 Z1421 96)⟩⟩,⟨⟨(R u65 Z440 65),Z1881,(R u127 (R u123 Z3061 123) 127),(R u65 Z440 65)⟩,⟨Z937,Z2198,Z3578,Z937⟩,⟨(R u96 Z1226 96),Z2380,Z3859,(R u96 Z1226 96)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),Z4034,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z542,(R (R Z1984 u7 7) u55 55),(R Z3200 u61 61),Z542⟩,⟨(R u82 Z1009 82),Z2254,Z3644,(R u82 Z1009 82)⟩,⟨(R Z1283 u81 81),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3883,(R Z1283 u81 81)⟩,⟨Z1532,Z2793,Z4064,Z1532⟩⟩⟩,⟨⟨⟨Z88,(R u98 Z1735 98),(R (R Z2934 u59 59) u61 61),Z4140⟩,⟨Z652,Z2102,Z3319,Z652⟩,⟨(R Z1075 u81 81),(R Z2327 u125 125),Z3762,(R Z1075 u81 81)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u123 Z2635 123),Z3949,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1794 u97 97),(R Z2990 u50 50),(R u65 Z238 65)⟩,⟨(R u96 Z822 96),(R u98 Z2161 98),Z3495,(R u96 Z822 96)⟩,⟨Z1161,Z2359,Z3826,Z1161⟩,⟨(R u96 Z1437 96),(R (R Z2721 u55 55) u61 61),(R (R Z3976 u15 15) u79 79),(R u96 Z1437 96)⟩⟩,⟨⟨(R u65 Z447 65),Z1894,(R u60 Z3085 60),(R u65 Z447 65)⟩,⟨Z960,(R u123 Z2212 123),Z3593,Z960⟩,⟨Z1239,(R u63 Z2390 63),Z3864,Z1239⟩,⟨Z1500,Z2757,Z4045,Z1500⟩⟩,⟨⟨Z565,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3222,Z565⟩,⟨Z1025,Z2267,Z3704,Z1025⟩,⟨(R u18 Z1290 18),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3918,(R u18 Z1290 18)⟩,⟨(R u96 Z1538 96),(R Z2802 u114 114),Z4110,(R u96 Z1538 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1746,(R u123 Z2941 123),Z4157⟩,⟨Z664,(R Z2114 u97 97),Z3327,Z664⟩,⟨(R u82 Z1107 82),Z2333,Z3774,(R u82 Z1107 82)⟩,⟨(R u123 Z1376 123),(R u60 Z2652 60),Z3955,(R u123 Z1376 123)⟩⟩,⟨⟨Z342,(R u98 Z1828 98),Z3010,Z342⟩,⟨(R u82 Z907 82),Z2177,Z3538,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2364,Z3830,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2732,Z4017,(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z455,(R Z1903 u97 97),(R u60 (R Z3094 u59 59) 60),Z455⟩,⟨(R Z967 u81 81),(R u60 Z2229 60),Z3604,(R Z967 u81 81)⟩,⟨(R Z1256 u17 17),(R Z2404 u15 15),Z3874,(R Z1256 u17 17)⟩,⟨Z1510,Z2768,Z4053,Z1510⟩⟩,⟨⟨(R Z588 u16 16),(R u40 (R u8 Z2020 8) 40),(R (R Z3226 u125 125) u128 128),(R Z588 u16 16)⟩,⟨(R Z1044 u17 17),Z2285,Z3721,(R Z1044 u17 17)⟩,⟨(R u82 Z1316 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3928,(R u82 Z1316 82)⟩,⟨(R u96 Z1542 96),(R (R Z2881 u24 24) u55 55),Z4118,(R u96 Z1542 96)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1777,(R u123 Z2952 123),Z4162⟩,⟨Z700,(R u34 Z2134 34),Z3335,Z700⟩,⟨(R u82 Z1120 82),Z2341,Z3789,(R u82 Z1120 82)⟩,⟨(R u60 Z1403 60),Z2679,(R (R Z3963 u15 15) u79 79),(R u60 Z1403 60)⟩⟩,⟨⟨(R u1 Z423 1),Z1862,(R (R Z3017 u114 114) u124 124),(R u1 Z423 1)⟩,⟨Z922,(R Z2191 u59 59),Z3560,Z922⟩,⟨(R u96 Z1213 96),Z2369,Z3837,(R u96 Z1213 96)⟩,⟨Z1479,(R (R Z2748 u119 119) u125 125),Z4029,Z1479⟩⟩,⟨⟨Z522,(R u98 Z1937 98),Z3195,Z522⟩,⟨(R u82 Z997 82),(R u60 Z2239 60),Z3633,(R u82 Z997 82)⟩,⟨Z1268,Z2474,Z3879,Z1268⟩,⟨(R u96 Z1527 96),Z2783,Z4059,(R u96 Z1527 96)⟩⟩,⟨⟨(R Z617 u68 68),Z2064,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z617 u68 68)⟩,⟨Z1063,(R Z2302 u61 61),Z3735,Z1063⟩,⟨(R u82 Z1325 82),(R (R Z2615 u55 55) u59 59),Z3934,(R u82 Z1325 82)⟩,⟨(R u96 Z1646 96),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4123,(R u96 Z1646 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2921,Z4136⟩,⟨Z628,(R Z2086 u33 33),(R u63 (R u60 Z3270 60) 63),Z628⟩,⟨(R Z1071 u81 81),(R (R Z2323 u111 111) u125 125),Z3758,(R Z1071 u81 81)⟩,⟨Z1341,(R u123 Z2628 123),(R (R Z3940 u15 15) u79 79),Z1341⟩⟩,⟨⟨(R u65 Z232 65),Z1789,(R u60 Z2966 60),(R u65 Z232 65)⟩,⟨(R u96 Z815 96),(R u98 Z2157 98),Z3456,(R u96 Z815 96)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2356,Z3805,(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u96 Z1425 96),Z2700,(R (R Z3971 u15 15) u79 79),(R u96 Z1425 96)⟩⟩,⟨⟨(R u65 Z441 65),Z1886,(R u127 (R u123 Z3062 123) 127),(R u65 Z441 65)⟩,⟨Z948,(R u123 Z2199 123),Z3579,Z948⟩,⟨(R Z1231 u72 72),Z2381,Z3860,(R Z1231 u72 72)⟩,⟨(R (R Z1496 u95 95) u125 125),Z2753,Z4039,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z546,Z1997,(R Z3201 u61 61),Z546⟩,⟨(R u82 Z1011 82),Z2256,Z3647,(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),Z2488,Z3884,(R Z1285 u81 81)⟩,⟨Z1533,Z2794,Z4105,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u98 Z1736 98),(R (R Z2935 u59 59) u61 61),Z4153⟩,⟨Z653,Z2103,Z3320,Z653⟩,⟨(R u18 Z1081 18),(R (R Z2328 u111 111) u125 125),Z3763,(R u18 Z1081 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2636,Z3950,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1795 u97 97),Z2997,(R u65 Z239 65)⟩,⟨(R (R Z825 u72 72) u79 79),Z2170,Z3496,(R (R Z825 u72 72) u79 79)⟩,⟨Z1167,Z2361,Z3827,Z1167⟩,⟨(R Z1444 u124 124),(R (R Z2722 u55 55) u61 61),(R (R Z3977 u15 15) u79 79),(R Z1444 u124 124)⟩⟩,⟨⟨(R u65 Z449 65),Z1898,(R u60 Z3086 60),(R u65 Z449 65)⟩,⟨Z962,(R u123 Z2216 123),Z3594,Z962⟩,⟨Z1242,(R u63 Z2394 63),Z3866,Z1242⟩,⟨Z1506,Z2761,Z4046,Z1506⟩⟩,⟨⟨Z569,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3223,Z569⟩,⟨Z1027,(R Z2273 u124 124),Z3716,Z1027⟩,⟨(R u18 Z1293 18),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R Z3919 u15 15) u79 79),(R u18 Z1293 18)⟩,⟨(R u96 Z1539 96),(R Z2804 u114 114),Z4111,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1763,(R u123 Z2942 123),Z4158⟩,⟨(R Z665 u79 79),(R Z2115 u97 97),Z3328,(R Z665 u79 79)⟩,⟨(R u82 Z1109 82),Z2335,Z3784,(R u82 Z1109 82)⟩,⟨(R Z1388 u95 95),(R u60 Z2656 60),Z3957,(R Z1388 u95 95)⟩⟩,⟨⟨Z345,(R u98 Z1839 98),(R (R Z3012 u114 114) u124 124),Z345⟩,⟨(R u82 Z910 82),Z2181,Z3539,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2365,Z3832,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2733,Z4023,(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z472,(R u40 (R u34 Z1916 34) 40),(R u60 (R Z3096 u59 59) 60),Z472⟩,⟨Z970,(R u60 Z2233 60),Z3613,Z970⟩,⟨(R Z1260 u17 17),Z2435,Z3875,(R Z1260 u17 17)⟩,⟨Z1519,(R Z2776 u50 50),Z4054,Z1519⟩⟩,⟨⟨(R Z612 u68 68),(R u40 (R u8 Z2021 8) 40),(R (R Z3227 u125 125) u128 128),(R Z612 u68 68)⟩,⟨Z1051,(R Z2297 u61 61),Z3722,Z1051⟩,⟨(R u82 Z1319 82),Z2594,Z3929,(R u82 Z1319 82)⟩,⟨Z1545,Z2898,Z4119,Z1545⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z1778,(R u123 Z2953 123),Z4164⟩,⟨Z701,(R u98 Z2145 98),Z3339,Z701⟩,⟨Z1129,Z2342,Z3792,Z1129⟩,⟨(R u60 Z1404 60),Z2680,(R (R Z3964 u15 15) u79 79),(R u60 Z1404 60)⟩⟩,⟨⟨(R u1 Z426 1),Z1866,(R u127 (R u123 Z3055 123) 127),(R u1 Z426 1)⟩,⟨Z926,(R Z2193 u59 59),Z3572,Z926⟩,⟨Z1215,Z2370,Z3839,Z1215⟩,⟨Z1481,(R Z2749 u119 119),Z4030,Z1481⟩⟩,⟨⟨Z532,(R u98 Z1948 98),Z3197,Z532⟩,⟨(R u82 Z998 82),(R u60 Z2242 60),Z3639,(R u82 Z998 82)⟩,⟨Z1273,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3880,Z1273⟩,⟨(R u96 Z1528 96),Z2787,Z4060,(R u96 Z1528 96)⟩⟩,⟨⟨Z618,Z2067,(R u63 (R u60 Z3265 60) 63),Z618⟩,⟨Z1064,Z2307,Z3739,Z1064⟩,⟨(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z3935,(R u82 Z1329 82)⟩,⟨(R u96 Z1649 96),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4124,(R u96 Z1649 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2922,Z4137⟩,⟨Z650,Z2091,Z3317,Z650⟩,⟨(R Z1072 u81 81),(R (R Z2325 u111 111) u125 125),Z3759,(R Z1072 u81 81)⟩,⟨Z1343,(R u123 Z2629 123),Z3944,Z1343⟩⟩,⟨⟨(R u65 Z233 65),Z1790,(R u60 Z2968 60),(R u65 Z233 65)⟩,⟨Z816,(R u98 Z2158 98),Z3488,Z816⟩,⟨Z1156,Z2357,Z3806,Z1156⟩,⟨(R u96 Z1426 96),Z2707,(R (R Z3972 u15 15) u79 79),(R u96 Z1426 96)⟩⟩,⟨⟨(R u65 Z443 65),Z1892,(R u127 (R u123 Z3063 123) 127),(R u65 Z443 65)⟩,⟨Z949,(R u123 Z2204 123),Z3589,Z949⟩,⟨Z1235,(R u63 Z2385 63),Z3861,Z1235⟩,⟨(R (R Z1497 u95 95) u125 125),Z2755,Z4040,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z560 u79 79),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3220,(R Z560 u79 79)⟩,⟨(R Z1021 u68 68),Z2258,Z3683,(R Z1021 u68 68)⟩,⟨(R Z1286 u81 81),Z2499,Z3885,(R Z1286 u81 81)⟩,⟨Z1535,Z2799,Z4108,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u98 Z1739 98),(R (R Z2938 u59 59) u61 61),Z4154⟩,⟨Z654,Z2109,Z3324,Z654⟩,⟨(R u18 Z1094 18),Z2329,Z3765,(R u18 Z1094 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2643 u119 119),Z3951,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R Z1796 u97 97),Z2998,(R (R Z294 u66 66) u72 72)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2171,Z3517,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2362,Z3828,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1447,(R (R Z2724 u55 55) u61 61),(R (R Z3978 u15 15) u79 79),Z1447⟩⟩,⟨⟨(R u65 Z450 65),(R Z1900 u97 97),(R u60 (R Z3092 u59 59) 60),(R u65 Z450 65)⟩,⟨(R Z964 u81 81),(R Z2218 u111 111),Z3595,(R Z964 u81 81)⟩,⟨Z1248,(R u63 Z2396 63),Z3868,Z1248⟩,⟨Z1508,Z2762,Z4047,Z1508⟩⟩,⟨⟨(R u4 Z573 4),(R (R Z2010 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R u4 Z573 4)⟩,⟨Z1038,Z2276,Z3718,Z1038⟩,⟨(R u18 Z1299 18),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3922,(R u18 Z1299 18)⟩,⟨(R u96 Z1540 96),(R Z2805 u114 114),Z4113,(R u96 Z1540 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1766,Z2947,Z4159⟩,⟨(R Z666 u79 79),(R u34 Z2122 34),Z3331,(R Z666 u79 79)⟩,⟨(R u82 Z1113 82),Z2337,Z3786,(R u82 Z1113 82)⟩,⟨Z1394,(R u60 Z2665 60),Z3958,Z1394⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z1850 u68 68) u104 104),(R (R Z3013 u114 114) u124 124),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2183,Z3540,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1210 96),Z2367,Z3833,(R u96 Z1210 96)⟩,⟨(R (R Z1473 u31 31) u61 61),Z2736,Z4025,(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R Z510 u66 66),(R u40 (R u34 Z1917 34) 40),Z3177,(R Z510 u66 66)⟩,⟨(R u18 Z972 18),(R u60 Z2235 60),Z3620,(R u18 Z972 18)⟩,⟨Z1262,(R u40 Z2437 40),Z3876,Z1262⟩,⟨Z1520,Z2781,Z4055,Z1520⟩⟩,⟨⟨(R Z615 u68 68),(R u40 (R u8 Z2026 8) 40),(R Z3229 u128 128),(R Z615 u68 68)⟩,⟨Z1053,(R Z2299 u61 61),Z3724,Z1053⟩,⟨(R u82 Z1322 82),Z2598,Z3930,(R u82 Z1322 82)⟩,⟨Z1551,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4120,Z1551⟩⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z1779,(R u123 Z2954 123),Z4166⟩,⟨Z703,(R u98 Z2148 98),Z3341,Z703⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2343,Z3800,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R u60 Z1410 60),Z2692,(R (R Z3965 u15 15) u79 79),(R u60 Z1410 60)⟩⟩,⟨⟨(R u65 Z434 65),Z1868,(R u127 (R u123 Z3056 123) 127),(R u65 Z434 65)⟩,⟨Z934,(R Z2195 u59 59),Z3574,Z934⟩,⟨(R u96 Z1217 96),Z2371,Z3848,(R u96 Z1217 96)⟩,⟨Z1490,(R (R Z2750 u119 119) u125 125),Z4031,Z1490⟩⟩,⟨⟨(R Z534 u15 15),(R Z1955 u104 104),(R Z3198 u61 61),(R Z534 u15 15)⟩,⟨(R u82 Z1000 82),Z2250,Z3641,(R u82 Z1000 82)⟩,⟨Z1280,(R (R Z2484 u111 111) u128 128),Z3881,Z1280⟩,⟨(R u96 Z1529 96),Z2788,Z4061,(R u96 Z1529 96)⟩⟩,⟨⟨Z624,Z2076,(R u63 Z3266 63),Z624⟩,⟨Z1065,Z2309,Z3741,Z1065⟩,⟨(R u82 Z1331 82),(R (R Z2619 u55 55) u59 59),Z3936,(R u82 Z1331 82)⟩,⟨(R u96 (R Z1653 u95 95) 96),(R (R Z2911 u104 104) u128 128),Z4128,(R u96 (R Z1653 u95 95) 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
