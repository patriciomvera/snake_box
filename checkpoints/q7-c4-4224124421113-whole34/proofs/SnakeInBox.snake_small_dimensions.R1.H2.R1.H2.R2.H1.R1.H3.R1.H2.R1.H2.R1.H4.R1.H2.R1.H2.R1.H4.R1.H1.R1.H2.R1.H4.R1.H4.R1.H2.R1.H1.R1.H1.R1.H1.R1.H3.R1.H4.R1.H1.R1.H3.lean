import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094124085) (lf 57731273252903) (lf 3342697)) (node (lf 1499271) (lf 7047028807) (lf 9298240007367613317292) (lf 85772107743256)) (node (lf 8486322021408760414342) (lf 16174948559) (lf 1693423836756607080) (lf 11677491246)) (node (lf 3288719377) (lf 16711885015) (lf 3440943) (lf 138552827412566))) (node (node (lf 13356032135) (lf 139100906021021) (lf 66528037642281) (lf 3539313)) (node (lf 1794235) (lf 58829979639883) (lf 1085497268139327664) (lf 136349643374616)) (node (lf 58827831894059) (lf 50033618214931) (lf 139104127525053) (lf 119858981978166)) (node (lf 1466419) (lf 14698569931) (lf 3506491) (lf 16643981413))) (node (node (lf 1663115) (lf 1441222253663977504) (lf 1630362445917470762) (lf 3187075)) (node (lf 811043) (lf 6241755211) (lf 68727597867123) (lf 133051376877596)) (node (lf 8633913990596238000266) (lf 7852466261) (lf 1056881) (lf 128655343566906)) (node (lf 4094074931) (lf 14832738461) (lf 3391821) (lf 136355683172466))) (node (node (lf 114910844559501) (lf 1630279) (lf 68727060930637) (lf 85771570872336)) (node (lf 1368103) (lf 114912858300615) (lf 9298276040563618513076) (lf 1335397)) (node (lf 15906218125) (lf 1540279456911474758) (lf 3391773) (lf 119860592590926)) (node (lf 101717107875993) (lf 106994141352965631956762658) (lf 3440987) (lf 101717107875993)))) (node (node (node (lf 1138823) (lf 68723570860085) (lf 1612345298024710182) (lf 3457387)) (node (lf 1253401) (lf 14027399367) (lf 13577380161132188991568) (lf 100065759117336)) (node (lf 10920940892388331929608) (lf 14027432081) (lf 16712114393) (lf 11677769774)) (node (lf 3288670225) (lf 16711885001) (lf 3162419) (lf 128657491050586))) (node (node (lf 40133852274697) (lf 1135011022429913260) (lf 136905372803303) (lf 3506547)) (node (lf 10478164998020239958036) (lf 120410416455883) (lf 64329148424243) (lf 95667980976156)) (node (lf 90068884478223274941366282) (lf 102158438020455122562727954) (lf 139104060407996) (lf 128655075131446)) (node (lf 63225475784723) (lf 68725718605901) (lf 3375425) (lf 128658296356966))) (node (node (lf 95118293082253) (lf 581699) (lf 130307900334251) (lf 3416479)) (node (lf 1859747) (lf 100344827939109294114947084) (lf 68727329415221) (lf 11678277678)) (node (lf 3020251149) (lf 16443416787) (lf 3285391) (lf 138550948364346)) (node (lf 12685090997) (lf 9298154428528259072156) (lf 3457359) (lf 12685090997))) (node (node (lf 936845489248239752) (lf 56630151012359) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 30239724199943) (lf 13960339654) (lf 2040023) (lf 15704342563)) (node (lf 3288719399) (lf 14564384967) (lf 3227941) (lf 131955220676686)) (node (lf 1116994424628740264) (lf 1089997568963535010) (lf 3318163) (lf 1116994424628740264)))) (node (node (node (lf 1105927) (lf 4094009373) (lf 1044962122311188646) (lf 3244397)) (node (lf 14563877001) (lf 14564335817) (lf 132507057856721) (lf 117657945423896)) (node (lf 12416589993) (lf 132505178546321) (lf 2072701) (lf 131953073193006)) (node (lf 97318524526737) (lf 1794139) (lf 3408183) (lf 138553095848026))) (node (node (lf 900812294652502150) (lf 516143) (lf 136905372803241) (lf 3252619)) (node (lf 18143888220177) (lf 129207314800843) (lf 1666395090623021106) (lf 113260167282716)) (node (lf 102815948431499) (lf 133605361377491) (lf 1056831) (lf 138550679928886)) (node (lf 63225878437907) (lf 14832853197) (lf 3506497) (lf 138553901154406))) (node (node (lf 5301739531) (lf 11953940565911115726914) (lf 129758144512170) (lf 3359103)) (node (lf 1482915) (lf 14832771277) (lf 112434676543674628493180980) (lf 12483584058)) (node (lf 7315365933) (lf 16443482325) (lf 3449251) (lf 1876035)) (node (lf 16443154581) (lf 14832836817) (lf 3359063) (lf 16443154581))) (node (node (lf 15944596496403) (lf 127007486189767) (lf 139104127639757) (lf 119856431841296)) (node (lf 88858040197222780681601030) (lf 44535523155985) (lf 1990839) (lf 16241279011)) (node (lf 96768768688294) (lf 66526426882133) (lf 3162407) (lf 119861129461846)) (node (lf 1414164371881812018) (lf 860261) (lf 3342691) (lf 1414164371881812018)))) (node (node (node (lf 1122439) (lf 68723570745373) (lf 62129454243881) (lf 3408241)) (node (lf 1794205) (lf 14564270217) (lf 132506990739664) (lf 126454038577176)) (node (lf 1400875) (lf 50033618231379) (lf 14020102025498824769596) (lf 102266795671606)) (node (lf 132503030849681) (lf 1558297154291458122) (lf 3522871) (lf 16107044965))) (node (node (lf 614411) (lf 4094042145) (lf 1925227) (lf 3449251)) (node (lf 1335331) (lf 981897982156300426) (lf 16309313747) (lf 15369207836)) (node (lf 129204361715851) (lf 5973385299) (lf 8658067569) (lf 119859250413626)) (node (lf 133603213631667) (lf 139103053766861) (lf 3227973) (lf 138554169589866))) (node (node (lf 5301985287) (lf 1745101) (lf 68727060930667) (lf 3473791)) (node (lf 1482925) (lf 14832738445) (lf 139104664576181) (lf 14362632278)) (node (lf 12685025453) (lf 48934106587207) (lf 3383707) (lf 16241279043)) (node (lf 170428463505446) (lf 1769680) (lf 3490135) (lf 170428463505446))) (node (node (lf 116560313417877) (lf 127007486173319) (lf 139104127393965) (lf 131951059927056)) (node (lf 100617059360903) (lf 14027448525) (lf 1117025763931635894) (lf 16912449571)) (node (lf 1450033) (lf 66526426882073) (lf 3244331) (lf 128657222615126)) (node (lf 12685107371) (lf 1908965) (lf 3457383) (lf 12685107371))))) (node (node (node (node (lf 548871) (lf 4094124077) (lf 1612345848116297798) (lf 3359083)) (node (lf 1761415) (lf 7047094345) (lf 1974385) (lf 10200834072)) (node (lf 1384489) (lf 14027448465) (lf 1693423836756607064) (lf 113261375242286)) (node (lf 7583703087) (lf 14564384921) (lf 3457327) (lf 14630559834))) (node (node (lf 13745036271623) (lf 139100905971869) (lf 108807456308923179341512744) (lf 3359091)) (node (lf 14698373259) (lf 50033081278475) (lf 1990771) (lf 138548666662936)) (node (lf 58827026554891) (lf 63227757748243) (lf 139104597410012) (lf 12214640694)) (node (lf 32439284441139) (lf 120960977617098) (lf 3522875) (lf 16644874360))) (node (node (lf 13624500363) (lf 11806492702015303843872) (lf 1630362445917274154) (lf 3219847)) (node (lf 1368227) (lf 7315497035) (lf 66528306159701) (lf 136349911810076)) (node (lf 1417261) (lf 7852499029) (lf 3162371) (lf 131953878499386)) (node (lf 7852171315) (lf 16980353181) (lf 3359055) (lf 138554706460786))) (node (node (lf 114910844559497) (lf 56630151028807) (lf 68727060930605) (lf 10939924496)) (node (lf 30239724216359) (lf 114363102478534) (lf 9150688575524852891828) (lf 1876131)) (node (lf 1433647) (lf 1540282755513507910) (lf 3522845) (lf 15369617486)) (node (lf 136901614280857) (lf 106994141370980030466244642) (lf 3473755) (lf 136901614280857)))) (node (node (node (lf 1335431) (lf 68723570860061) (lf 15638257831) (lf 3506539)) (node (lf 1261056276323049492) (lf 14564270279) (lf 13577380161132188991536) (lf 102264782405656)) (node (lf 11879653543) (lf 132505178579089) (lf 16712016089) (lf 15369355310)) (node (lf 7583703081) (lf 14564270233) (lf 3195187) (lf 131956025983066))) (node (node (lf 92918464454791) (lf 1135011022027194524) (lf 132506789404873) (lf 3539315)) (node (lf 10478164998020239958028) (lf 129206509478091) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 102816082665643) (lf 120410953392339) (lf 1139544861982818492) (lf 131953610063926)) (node (lf 32439284424723) (lf 51133398229021) (lf 3408193) (lf 131956831289446))) (node (node (lf 918828891648401546) (lf 614467) (lf 130307900137643) (lf 3441021)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 68727597867093) (lf 12214255651)) (node (lf 7315234859) (lf 14832836821) (lf 3293443) (lf 13825065027)) (node (lf 16443187381) (lf 6376087639) (lf 3490127) (lf 16443187381))) (node (node (lf 114361021636748) (lf 56630687883271) (lf 139104396091627) (lf 9664225296)) (node (lf 56628540203047) (lf 13893189830) (lf 2039991) (lf 15704809578)) (node (lf 3154468903) (lf 1777879) (lf 3260709) (lf 133054732320846)) (node (lf 1531963) (lf 1089999767986790562) (lf 3514795) (lf 1531963)))) (node (node (node (lf 319495) (lf 8389107757) (lf 1908841) (lf 3342701)) (node (lf 972878684850651272) (lf 15638077641) (lf 132507057856689) (lf 119856968712216)) (node (lf 11879653513) (lf 16174948497) (lf 68727329366077) (lf 133052584837166)) (node (lf 132503030849709) (lf 52233044189267) (lf 3424567) (lf 15435874405))) (node (node (lf 1138699) (lf 4228341815) (lf 132506789159081) (lf 3375481)) (node (lf 2214830105) (lf 120410416439435) (lf 16443662563) (lf 117658213859356)) (node (lf 129205167038635) (lf 119861130461395) (lf 778303) (lf 12482797626)) (node (lf 92484965266054652776169490) (lf 16980353243) (lf 3522881) (lf 131957099724906))) (node (node (lf 5301739527) (lf 1679561) (lf 129758144315562) (lf 3383707)) (node (lf 1417385) (lf 15906513101) (lf 112434676557187076642734132) (lf 1335363)) (node (lf 11879686315) (lf 14832803989) (lf 3482023) (lf 15435874371)) (node (lf 1499191) (lf 14765719760) (lf 3408215) (lf 1499191))) (node (node (lf 29139004497941) (lf 113812943986823) (lf 139104127639725) (lf 15369109520)) (node (lf 88859811084653856798556166) (lf 62127843434569) (lf 1892567) (lf 16241680498)) (node (lf 11812593834) (lf 48934106603545) (lf 3211559) (lf 14362124374)) (node (lf 1414164371881812010) (lf 893029) (lf 3359079) (lf 1414164371881812010)))) (node (node (node (lf 13355786375) (lf 95509714816837451367415836) (lf 66527500755017) (lf 3441009)) (node (lf 14698373277) (lf 1663051) (lf 132506990739632) (lf 128653061865496)) (node (lf 58827026571307) (lf 63228026200147) (lf 14020102025498287898684) (lf 12214362166)) (node (lf 132503030800529) (lf 1558297154224275530) (lf 3359035) (lf 16108003440))) (node (node (lf 5033517067) (lf 8657444897) (lf 59930565173323) (lf 3473785)) (node (lf 319523) (lf 1053955576194228362) (lf 16309313715) (lf 126454307012636)) (node (lf 129205167022219) (lf 6241820755) (lf 1056893) (lf 12483076154)) (node (lf 837769598330101922) (lf 16980353237) (lf 3293509) (lf 133057014022256))) (node (node (lf 1187857) (lf 1876173) (lf 62129722712141) (lf 3506559)) (node (lf 1876141) (lf 1695823) (lf 139104933028053) (lf 14630469667)) (node (lf 11879686285) (lf 52232775721031) (lf 3424537) (lf 16643981379)) (node (lf 1396149973036711974) (lf 1859683) (lf 3539287) (lf 1396149973036711974))) (node (node (lf 1253511) (lf 1035945575462789254) (lf 9298240007368016167116) (lf 133050571571216)) (node (lf 127005875364007) (lf 132505178595533) (lf 2039929) (lf 16912769148)) (node (lf 3288719405) (lf 66526426865689) (lf 3309867) (lf 131955757547606)) (node (lf 12550824107) (lf 1941733) (lf 3506535) (lf 12550824107))))) (node (node (node (node (lf 548883) (lf 4094124061) (lf 1612345848116297766) (lf 3391851)) (node (lf 1761463) (lf 7047159881) (lf 62129722695761) (lf 10939990040)) (node (lf 7046766631) (lf 132505178595473) (lf 1693423836756508760) (lf 117659421818926)) (node (lf 62125695688721) (lf 16711885013) (lf 3522863) (lf 15369715802))) (node (node (lf 22541129293831) (lf 139100905906333) (lf 108807751456828358694338600) (lf 3391859)) (node (lf 119859250954378) (lf 58829174300683) (lf 64329148555347) (lf 10469269532)) (node (lf 58827831861259) (lf 63228026183699) (lf 139104597409980) (lf 15369420854)) (node (lf 63225610018867) (lf 1810525) (lf 3277117) (lf 16912449637))) (node (node (lf 42333143965709) (lf 1441222253663879200) (lf 1630361895557480490) (lf 3375485)) (node (lf 1400995) (lf 6241787981) (lf 66528306159669) (lf 138548935098396)) (node (lf 3288703019) (lf 14564368595) (lf 3187075) (lf 133053390143546)) (node (lf 12685058227) (lf 139103053717661) (lf 3408207) (lf 138555109113976))) (node (node (lf 96766755176584) (lf 56630687948871) (lf 62129722466349) (lf 95667175669776)) (node (lf 56628003282983) (lf 114363102478534) (lf 2040051) (lf 15435874339)) (node (lf 26941189349415) (lf 1540282755446358086) (lf 3178789) (lf 126457662455886)) (node (lf 136901614182553) (lf 133606435250403) (lf 3490139) (lf 136901614182553)))) (node (node (node (lf 1335435) (lf 4094074909) (lf 15504007335) (lf 3539307)) (node (lf 1261056276323049480) (lf 15638012103) (lf 13577380161132188794928) (lf 10201096216)) (node (lf 12416524455) (lf 16174948553) (lf 136905641238745) (lf 126455514972206)) (node (lf 7583703057) (lf 16711884953) (lf 3277107) (lf 133055537627226))) (node (node (lf 110512261243017) (lf 516155) (lf 132506789404841) (lf 3309941)) (node (lf 14832345229) (lf 113813212455051) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 96218878664843) (lf 133605092925651) (lf 1139544861982818492) (lf 133053121708086)) (node (lf 63225878470707) (lf 68725718605853) (lf 3440961) (lf 133056342933606))) (node (node (lf 918828892453707914) (lf 680003) (lf 129207851638955) (lf 3506557)) (node (lf 1384611) (lf 14832738507) (lf 68727597867061) (lf 12215148598)) (node (lf 4094042157) (lf 16443449557) (lf 3326211) (lf 14362001475)) (node (lf 12685058197) (lf 6376087631) (lf 3162451) (lf 12685058197))) (node (node (lf 114361021636744) (lf 98531217785703672605851654) (lf 132507057873101) (lf 113259361976336)) (node (lf 56628003266567) (lf 1712209) (lf 1990887) (lf 16107044899)) (node (lf 11142112670088899674150) (lf 14430134471) (lf 3309861) (lf 136353267253326)) (node (lf 33539064487979) (lf 1876069) (lf 3162467) (lf 33539064487979)))) (node (node (node (lf 581639) (lf 8389107741) (lf 66528037642343) (lf 3285391)) (node (lf 1286283) (lf 14027399305) (lf 132507057660081) (lf 10201374744)) (node (lf 15637815465) (lf 8855378520966094717072) (lf 14020102025498824900700) (lf 136351119769646)) (node (lf 97318524493969) (lf 12765570287955625001034) (lf 3473719) (lf 15436914790))) (node (node (lf 2885787659) (lf 4228341807) (lf 9150634525732254580904) (lf 3408249)) (node (lf 2214830097) (lf 129206509461643) (lf 16443662547) (lf 119857237147676)) (node (lf 102816082649227) (lf 133055269994707) (lf 210015311609918) (lf 113262180548666)) (node (lf 92487031319405306755432466) (lf 14832853149) (lf 3547567) (lf 133056611369066))) (node (node (lf 5301985297) (lf 1745097) (lf 129207784521898) (lf 3408255)) (node (lf 1482921) (lf 14027432077) (lf 139104933028083) (lf 13825761358)) (node (lf 12684992683) (lf 1761367) (lf 3514795) (lf 15704342595)) (node (lf 1396149973036711974) (lf 1802456) (lf 3424599) (lf 1396149973036711974))) (node (node (lf 46731190542357) (lf 127008023109831) (lf 139104396091597) (lf 126453501706256)) (node (lf 96218610196615) (lf 62127843434513) (lf 1892535) (lf 16643981347)) (node (lf 11812593830) (lf 66526426882121) (lf 3424553) (lf 15369683030)) (node (lf 1414164371814629418) (lf 958565) (lf 3408231) (lf 1414164371814629418)))) (node (node (node (lf 1368199) (lf 139100906021045) (lf 66527500754985) (lf 3457393)) (node (lf 1532043) (lf 50033081294923) (lf 132506990543024) (lf 131951596797976)) (node (lf 58827831877675) (lf 63227623530515) (lf 139104664527069) (lf 113261912113206)) (node (lf 797232803100295312) (lf 14832853203) (lf 3391803) (lf 16241279077))) (node (node (lf 1155211) (lf 1441185969645944864) (lf 59930565173291) (lf 3506553)) (node (lf 352291) (lf 1053962173263995018) (lf 1099011914909499570) (lf 128653330300956)) (node (lf 6862972516324592599178) (lf 7852433491) (lf 8658034801) (lf 15369453626)) (node (lf 1089971177462849698) (lf 14832803997) (lf 3342661) (lf 136355548954736))) (node (node (lf 3288604689) (lf 1876181) (lf 62129722712109) (lf 3539327)) (node (lf 1876149) (lf 5436465227) (lf 139104933028021) (lf 14631067738)) (node (lf 15906250925) (lf 12617996333166656897094) (lf 3490073) (lf 16912449603)) (node (lf 1499315) (lf 63229100089443) (lf 3359067) (lf 1499315))) (node (node (lf 1499289) (lf 1646665) (lf 8855504637150434525356) (lf 136349106503696)) (node (lf 127005338427527) (lf 14027448521) (lf 66528306077785) (lf 100067235512366)) (node (lf 3288719401) (lf 14564384981) (lf 3326251) (lf 133055269191766)) (node (lf 103366643826858) (lf 2007269) (lf 3178857) (lf 103366643826858))))) (node (node (node (node (lf 9518817198302440800262) (lf 8389107771) (lf 1612345848116068390) (lf 3441003)) (node (lf 117659959230598) (lf 7047028745) (lf 62129722695729) (lf 95667712540696)) (node (lf 7046832169) (lf 16174948557) (lf 16712114409) (lf 119858445107246)) (node (lf 7583703085) (lf 14564368537) (lf 3211569) (lf 126458467762266))) (node (node (lf 22541666230281) (lf 851282596235411612) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 51131384602653) (lf 58829979607051) (lf 64329148555315) (lf 10940022812)) (node (lf 90067113590792198824411146) (lf 102157552558725185994768402) (lf 139104597278908) (lf 126456051843126)) (node (lf 63225878454323) (lf 68725718605909) (lf 3350935) (lf 16913309820))) (node (node (lf 112709673787531) (lf 1441222253529661472) (lf 130307900334283) (lf 3391869)) (node (lf 1466531) (lf 7315628109) (lf 68727329415253) (lf 11677319203)) (node (lf 4094009387) (lf 14832804051) (lf 3227907) (lf 136351925076026)) (node (lf 16443154611) (lf 139103053652125) (lf 3440975) (lf 16443154611))) (node (node (lf 114358941221000) (lf 47834057990151) (lf 110016824868412175078228012) (lf 100065222246416)) (node (lf 56628540153895) (lf 13960339658) (lf 2040039) (lf 15436374118)) (node (lf 3288719403) (lf 14564384979) (lf 3195173) (lf 128656685744206)) (node (lf 833265998702641304) (lf 1053968771944571042) (lf 3539291) (lf 833265998702641304)))) (node (node (node (lf 10872766598) (lf 8389107765) (lf 15503777959) (lf 3178861)) (node (lf 12416393353) (lf 13490512009) (lf 13577380161131920359472) (lf 113259898847256)) (node (lf 15637749927) (lf 14027399313) (lf 1121530463204868280) (lf 128654538260526)) (node (lf 91882494582086001678942224) (lf 9150562459341049888920) (lf 3359031) (lf 136354072559706))) (node (node (lf 900812294115631238) (lf 516151) (lf 136905372803273) (lf 3342709)) (node (lf 990895282651824268) (lf 129207314784459) (lf 1666395641519685682) (lf 10469531676)) (node (lf 129204361732267) (lf 133605361361107) (lf 1056863) (lf 136351656640566)) (node (lf 63225610002451) (lf 14832853205) (lf 3473729) (lf 136354877866086))) (node (node (lf 3154255883) (lf 811075) (lf 129758144512202) (lf 3539325)) (node (lf 1417379) (lf 15906480331) (lf 112434528969722038816768052) (lf 12482723875)) (node (lf 7315267629) (lf 14564368533) (lf 3350935) (lf 14630469699)) (node (lf 16443220149) (lf 6376054863) (lf 3342675) (lf 16443220149))) (node (node (lf 5570453523) (lf 118211393167559) (lf 132507057873069) (lf 117657408552976)) (node (lf 56628540137479) (lf 62127843434573) (lf 1990871) (lf 16107462768)) (node (lf 97318524510375) (lf 1777753) (lf 3326245) (lf 138552290541646)) (node (lf 11584834534455804051498) (lf 827491) (lf 3309923) (lf 11584834534455804051498)))) (node (node (node (lf 4765048839) (lf 68723570810909) (lf 62129454243913) (lf 3375473)) (node (lf 1532061) (lf 15638143177) (lf 132506789224625) (lf 15369175064)) (node (lf 15637749897) (lf 1728595) (lf 14020102025498824900668) (lf 138550143057966)) (node (lf 132503030849705) (lf 1558297154291458130) (lf 3506487) (lf 15705350250))) (node (node (lf 352267) (lf 4228309039) (lf 9150666052578913616040) (lf 3424633)) (node (lf 2214797329) (lf 129207314768011) (lf 134706483716307) (lf 10469810204)) (node (lf 129205167055019) (lf 1744981) (lf 8658067577) (lf 117660227125306)) (node (lf 133603213615283) (lf 139103053766869) (lf 3178821) (lf 136355146301546))) (node (node (lf 5301985291) (lf 1876169) (lf 1941613) (lf 3441023)) (node (lf 1876137) (lf 15906611405) (lf 139104664576213) (lf 14362001443)) (node (lf 15906218155) (lf 52232775721043) (lf 3547567) (lf 16107044931)) (node (lf 170428463505458) (lf 1802448) (lf 3473751) (lf 170428463505458))) (node (node (lf 116560313385109) (lf 118211393151111) (lf 139104396091565) (lf 128652524994576)) (node (lf 127005338443943) (lf 62127843418129) (lf 1761463) (lf 16644333688)) (node (lf 11745444006) (lf 48934106505241) (lf 3162411) (lf 126458199326806)) (node (lf 103916399648939) (lf 1876195) (lf 3424615) (lf 103916399648939)))) (node (node (node (lf 1630343) (lf 139100906021037) (lf 66528037642313) (lf 3482023)) (node (lf 1794187) (lf 58829174317131) (lf 132506722107568) (lf 133051108442136)) (node (lf 32438747488267) (lf 63228026216531) (lf 139104664527037) (lf 117659958689846)) (node (lf 1080961228892078224) (lf 14832853195) (lf 3440955) (lf 16242221170))) (node (node (lf 1400971) (lf 1441222253663977520) (lf 1630362445917470794) (lf 3539321)) (node (lf 417827) (lf 1679437) (lf 2007157) (lf 131951865233436)) (node (lf 8633859947400709554314) (lf 6241853525) (lf 1056889) (lf 126456320278586)) (node (lf 1482805) (lf 16980353229) (lf 3342663) (lf 138554572243056))) (node (node (lf 5436088337) (lf 125358554317000) (lf 68726792478765) (lf 83572547584016)) (node (lf 1026919682631073954) (lf 12322848423588720623686) (lf 139104664330421) (lf 1876003)) (node (lf 15906349229) (lf 1540282755513507922) (lf 3522841) (lf 117661569302606)) (node (lf 1499303) (lf 106993846205060452603936802) (lf 3391835) (lf 1499303))) (node (node (lf 1761433) (lf 5973286983) (lf 9298226494919463764140) (lf 138548129792016)) (node (lf 6715398561535624495238) (lf 132505178595529) (lf 13872528070710125199448) (lf 102266258800686)) (node (lf 62125695688745) (lf 14564384969) (lf 3359023) (lf 136353804124246)) (node (lf 1548349) (lf 1892455) (lf 3309929) (lf 1548349))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1992233c3f308cd 0x100a3e3c18d0306 0x97a3e4c249049e 0xa2417347cb8522) (w 0x1f1c24747cd85d6 0x1f4632985f28f9f 0x16a23e9c6390b01 0x155c2d947d58ca6)) (q (w 0x1f5e31c86368b67 0x1f6e28087d98b5a 0x18e430d47dd848a 0x9123f0c6370fbf) (w 0x194c2bf47e3831a 0x8c411786fc8fcb 0x1fa620a84fe8fcf 0x1fae2ac86510a69))) (q (q (w 0x19423f6c6530c65 0x1f4431947ef8ca6 0x1fce329859a8fe3 0x32c2dd85e90ad9) (w 0x154c2fc47f584a2 0x18ca3fcc4090fef 0x1fee29a87ef8fde 0x18cc28047fd8fd2)) (q (w 0x15fe3ea857e8fff 0xe8a400c7ed0b1d 0xb2c3e548038562 0x185a403c2e9100b) (w 0x202e32888098ca6 0x97a406c535091e 0x155431e480f855a 0x204609b81768c7b)))) (q (q (q (w 0x912409c0eb02d9 0x196c29a48158306 0x14d42ab865c902f 0x206e10286be9033) (w 0x1c6240ec26105d1 0xbaa40fc22d045e 0x10543e74807900e 0x8c411686fe8f9f)) (q (w 0x208e063800e9043 0x1622412c30305d1 0x81c11f45898c82 0x60c0b6857f104f) (w 0x10842454829846a 0x20242f9417f82fe 0x20ae0c981729013 0x20b60aa81570a49))) (q (q (w 0x1262417c7f30b51 0xe2c1ec483188d6 0x20d618083d89067 0x90a41bc6d9001d) (w 0x187c2e44839845a 0x20f618683d89077 0x164a2e5c5eb0b95 0x19242d5483f8aa2)) (q (w 0x194c2ee48418c8e 0x16862aa85a09087 0x17922cec6490b39 0x1b7400745a18b42) (w 0x211642186448dbb 0x211e3c883cb0f01 0x3a424c6fb001d 0x212e04a86d18da2))))) (q (q (q (q (w 0xeec426c2fd04bd 0x213e1ea83d9077e 0x14d2426c3b11099 0xbe41eb48518cae) (w 0xe2c1c3825f077e 0x20642cc4853909e 0xefc1dd825e9033 0xf341e7877090ab)) (q (w 0x2166429875e90af 0x216e1e583cd0eea 0x97a2c1c5530b05 0xf2c390485d85f2) (w 0xf2c3c2485f8e3e 0x1b8c00748618eea 0x3a431c25f0dc7 0xf3c36c8771013e))) (q (q (w 0x194c2c74865879a 0x18f631e850290cf 0x16a2434c7d90a05 0x21b60ec886b90ce) (w 0x148a2aac5550b2d 0x2014437c3fb07fa 0x21c61d983d70746 0x1742439c6390ba9)) (q (w 0x21de31988758ca6 0x97c27182d30a45 0x1b36366800e90f3 0x161243dc61f0cb1) (w 0x18f42ec45858aae 0x21f643985c68c7b 0x97a096c12d02e5 0x192432343b98772)))) (q (q (q (w 0x6d42a4858c90ff 0x1b6406f41b58ad6 0xff429245498eea 0x1bec06f458d87f6) (w 0x153c2b746d98f4e 0x27436e454f8196 0x8bc366456f8142 0x27400746fb813a)) (q (w 0x220e2ce85909103 0xf94228488583e2 0x177e32485de910f 0x9d417448898ba6) (w 0x9be13782e89117 0x14fc3bf488d90aa 0x1dbc18087be911f 0x1dec21487769123))) (q (q (w 0x22563fb85d69127 0xf5a3e9c7d30b25 0x225e17c82e7059a 0xe8a44cc42b10a9) (w 0x3ec0bb42b38566 0x1eb418f878681f7 0x81c10286c49137 0x90c3ea8650913b)) (q (w 0x81435d47d58a6a 0x8143a2489f8e7e 0x85438b48a18d82 0x8543dc48a38d52) (w 0x105420348a58d7a 0x2026404848e914f 0x3a454c6c9001d 0x4d40b946d58daa)))))) (q (q (q (q (q (w 0x126c14984349157 0x17ac32d48ad893a 0xa4414b849e8cb7 0x22c62a9861c915f) (w 0x22ce0aa815f08a5 0x18cc301c6530c05 0x12243f08504916b 0x22e613c82e8916f)) (q (w 0x166e2ac859b03e5 0x22ee105812103e5 0x5d245ec1810489 0x18e431348bf82f2) (w 0x188a460c59f0c4f 0x230e2d486238ca6 0x231606980d903d1 0x902463c1110339))) (q (q (w 0x232628c88419082 0x232e31286490b21 0x18ca466c6330a09 0x154432548cf8fe6) (w 0x11fa468c6370a32 0x13bc3d648d387f6 0x13b43be48d589e6 0x22da46ac8d50eee)) (q (w 0x22de2978459082a 0x145446bc87f0c69 0x16a412048d98a02 0x237641781f091b7) (w 0x19042a148df8482 0x32c003856511c3 0x48e08d812311c7 0x140a472c4130a01)))) (q (q (q (w 0x192431244c38986 0x14cc46581d691cf 0x75c40085029197 0x14bc46584af06ae) (w 0x19242fa48018a66 0x13cc3bf46258c4a 0x13a43bb48cb8f5e 0x1df2465c8cb09ce)) (q (w 0x1dfa474c4e509d2 0x23a647487c109de 0x1c7c475c4f10ef9 0x13dc277872c91db) (w 0x150c00348ed91da 0x6b446a45438a8a 0x23be144827a8a8b 0xba2478c87f0c31))) (q (q (w 0x130440048f3803e 0x23bc17348f5835a 0x54c0a048ef85d6 0x90247bc17702ea) (w 0x3140bb48f983fe 0x23de47b88fb8186 0x90447ec82f03e5 0x23fe299852f040e)) (q (w 0x97a480c1790489 0x155c2d1490385fe 0x241626085188aaf 0xfa2483c0eb0811) (w 0x1912484c0c907ee 0x154c2ca490b8fe6 0x243e15a82ea921b 0x244601f804108a9))))) (q (q (q (q (w 0xbaa489c11903e5 0x105428249158562 0x24662358450922f 0x148a48dc5530b5d) (w 0x4640bb491d897e 0x81446f491f81c2 0x5ca46fc5330a5e 0x246c30e4921826e)) (q (w 0x149a48dc2450c3b 0x237a491c4bf03fe 0x16a412248df835a 0x249e2358522924b) (w 0xfa2494c1ad0961 0xfa2495c4e709ca 0xee2496c4f109ea 0x24be1d183b9876e))) (q (q (w 0x75a498c34d09c5 0x115c48e493390d6 0x24d630f8608923b 0x24de29481cf0a45) (w 0x40249cc10b02e5 0x5cc0bb810b003a 0x23dc01f81768217 0x243648685f89277)) (q (w 0x22a249ec1ad03e1 0x181249fc00f11f6 0xcbc1d146058c92 0x125423e4941876e) (w 0x232c1ee88e89287 0x251e2ab81ee928b 0x12624a4c42b0931 0xd44294494b88ae)))) (q (q (q (w 0x173632085cc929b 0x253e12883270b6e 0x21324a8c4c10edd 0xf541ec884d875e) (w 0x255618083d292a7 0x14bc3f149578766 0x60433c47e38a66 0x58c0c189598e22)) (q (w 0x1f1e3e3895892b7 0x146a4acc52f122d 0x9c4174495d88b2 0x257e22c848c84e3) (w 0x97a4b0c6390bed 0xd2c12f49638762 0x140c3f685c292cb 0x101421e848a8b87))) (q (q (w 0x45421a443d82da 0x97a3f6c499093a 0xd341ea4967869a 0xdf41bf825e92d3) (w 0x1f4e3e9816c92d7 0x97a4b6c38904bd 0xebc4b1496f8516 0x25ce1bc850292e3)) (q (w 0xb9a4bac8670c2d 0x24340ec49778082 0x17e421e490d880e 0x15442a986170b02) (w 0x163c2c985950ab2 0x14cc297841503b2 0x5da21ec18501d6 0x24d422145518272))))))) (q (q (q (q (q (q (w 0x163e14582e88aa7 0xbf442e459387b2 0x25e618182e490bb 0x25ee36e83cb106d) (w 0x1e12342c685001d 0x146a4bec763079a 0x16da2acc5590c8a 0x2386128800711c2)) (q (w 0x1d403880290046 0xa6058808b011a 0x1d60d181ab11c5 0x105407588090809) (w 0x1db41e6878e9013 0x2026297880892ff 0x3a4c0c34707a9 0xf3436a40cd819a))) (q (q (w 0xc3412f49838dba 0x1c841e6871c930b 0x1a3c1e68692930f 0xf6416883d49313) (w 0x94c12c838f1317 0x1d841e5875e931b 0xf3c3b1498f90ae 0xf3c41b49918eea)) (q (w 0x233c4ac49938daa 0xf5c14883d4919f 0x148a4cbc3b3132b 0xf3c3bc4999869a) (w 0xf3c336499b8ece 0xf3c382499d8cde 0xf3c3b4499f8e06 0xf2c39c49a18ef6)))) (q (q (q (w 0xf2c3c349a38e6e 0xf2c38349a58eee 0xf2c34949a78e0a 0xf2c3c549a98d22) (w 0xfdc1f349ab8ef6 0x217415882e287cf 0xf9438682650e06 0x149a4d6c2610e16)) (q (w 0x21ac12249af8766 0x6d4065486b83ae 0x14d43f78502836b 0x19524d8c4c10fdf) (w 0x14d41ca89b38bbe 0x13bc27983e8936b 0xa7415188e087d3 0x26e60af8522936f))) (q (q (w 0xaee1d180410575 0x26ee29d82150481 0x21a629f88690481 0x177223fc2d708fd) (w 0x10fa2acc3950ab2 0xa3c01849bd88b2 0x10a424f428f8036 0xc8418c88e0937f)) (q (w 0xe2c1c3825e8633 0x5e4209849e8643 0x25b24e0c2450a0a 0xc1c4c2496d870a) (w 0x12640ae847e930b 0x187c2f149c3893e 0x182622283950c12 0x27160e381cf03f9))))) (q (q (q (q (w 0x18a249cc93902ed 0x271e2f284ab0bd6 0x75a4e4c471089d 0x15542ec48199032) (w 0x11ac38b455583ae 0x14f429b87111397 0x14d432d85d8939b 0x14d24e7c3630cb7)) (q (w 0x191c32489d18caa 0x19524eac51513a7 0x94232ac6470c92 0x58405745bd8b7a) (w 0x14d443d85f882c3 0x17e638884150806 0x141243dc2ed07a5 0x1c4420a84030fe2))) (q (q (w 0xc0417347f18e1a 0x13bc13d82ea93af 0x276e2f585d893b3 0x195629a86550a35) (w 0x1bfa09dc13b1045 0xf62440c2331102 0x185c24489dd85da 0x105420185f30ca6)) (q (w 0xd441ea45f386de 0x7dc0dd49df869a 0x120442a8527038a 0x278625e845502ae) (w 0x1b244f083db0fe1 0x4f23f8c2590e16 0x12f422a813b1222 0x273e13289ce8277)))) (q (q (q (w 0x1c1444089e3879a 0x1c1c4ec870309de 0x1b2427886fd0e1a 0x27841ed85f29103) (w 0x115c38586c90e22 0x155c32e45f384b2 0x279629a81f513c3 0x100a09dc6c90275)) (q (w 0x19142fb851509fa 0x194432b86530c72 0x279c3f3853493cf 0x17cc237813b07b6) (w 0xe941dd83510e2e 0x13c4440836f07aa 0x1c1413284e50e2a 0x276438183cd09de))) (q (q (w 0x4ee38684570e0e 0x4ec2f9c3af0745 0x1fa43f084888277 0x1c3438884150fc3) (w 0x16662da85989103 0x12224ecc30105d1 0x206437e49e785da 0x13bc4d384f10fce)) (q (w 0x111c4ef84bd0342 0x277416f49e98276 0x27ae42a83d493bb 0x3a4f6c36f07a9) (w 0x1b2409d89e9056e 0xade10581f08277 0x98413282eb0e05 0x1c14278870d0fe2)))))) (q (q (q (q (q (w 0x13bc4ef84e50e2a 0x12f40fd84548fe3 0x27be2e9836293d3 0xeb432486470a35) (w 0x7fc04b86a913de 0x27a425d844903fa 0x11ac38b826508ae 0x278a224c4ef0e0a)) (q (w 0x1c0c22486ff0466 0x1bf438687f113ae 0x1c1c4ef870509e2 0x1a1a224c4ef134e) (w 0x1124323c37900f6 0x4ec27287150e0a 0x194c466444989de 0xeb41cc85dd0fe3))) (q (q (w 0x177638380970d52 0x1f1c176802b00d1 0x186c11f848902f2 0x141431b86390b5a) (w 0x7fc110804d0fce 0x11cc42a80df0a4e 0x1b240db85dd0e2e 0x1c4400484570e16)) (q (w 0x120442a85268057 0xac0dd80d9038a 0x1c2c3648711082a 0xc04479402b8e1a) (w 0x1c5427882590056 0x191c27789a709ca 0xa6c22382b9097a 0x1c1400482590892)))) (q (q (q (w 0x277c272871509de 0x1a62f9802b8276 0x206209dc2ed07ad 0x28437f84498466) (w 0xac425e899f0342 0x277c0158069088e 0x13b427884ef0dfa 0x273427287148057)) (q (w 0xb5c1eb402b8056 0x1c2c015825f05a6 0xb5c16983d28057 0x177605086fe80d3) (w 0x16da2f9c80b0a69 0xf8c12885ed0c82 0x1fa420182f30996 0x185c31985fb0912))) (q (q (w 0x17442ec86530bd6 0xbce132841506ba 0x12222dbc4150805 0xd7417785d50fbe) (w 0xbce20a826505e6 0x14522dcc5b904a1 0xbca2e8c48911e2 0x1c5c381899f13da)) (q (w 0x11c416b82d305ce 0x1c243638701059e 0x1c1438684570872 0xbce3888715139a) (w 0x97c2ecc3451301 0x128c38582f30c8f 0x13bc276802b062e 0x243c00742f389ca))))) (q (q (q (q (w 0x11b432347c784f6 0xae385802b05e6 0x1772179c4d50a45 0xaac17345dd8466) (w 0x2154179464790ba 0x1f7e38585390e2e 0x97a405c31906c9 0xec41d146478c8e)) (q (w 0x16ec128490f855e 0x16ee32c853484a3 0xbec17349818c3e 0x17924e6c25f0556) (w 0x278429a45e58bd6 0x1ff63fe871093bf 0x1c322fcc5f90e19 0x185c3e747fd8ffa))) (q (q (w 0x1c3429a86510ca6 0xc043f646538e22 0xede1db852293c3 0x6e641081b90fcd) (w 0x114422780430571 0x277e4ef81f093c7 0x200a4f4c0a11041 0x27c64d389ef875e)) (q (w 0x135c4f9c3bb0a45 0x27de29b871713eb 0x278c1ed87e70bf1 0x1c0c13282590722) (w 0x6840f749f98e1a 0x114425e85a30232 0x17e432e83db0b6a 0x1aa437f820b0a6a)))) (q (q (q (w 0x1c1c2ee80990142 0x1c5427886fd13f2 0xac4f9871709ca 0x13bc382870304ca) (w 0xa7440545a38e1a 0xb7c20d80ef0546 0x17dc2e484030812 0x196431c861f0baa)) (q (w 0xf6c3f385350cae 0x1b1c380839113c6 0x1c5427886fd0e12 0x1c0c132825909ca) (w 0x17222eac4ef0e0a 0xa6c2ee82df1302 0x175438383af0746 0x9942d187ed05da))) (q (q (w 0x1bf4386870b0e06 0x1394277870509e2 0x1ec3e345a38056 0x1c1436483790d0e) (w 0x13bc27287150b46 0x175627887e68b93 0x17de29a87f10ca1 0x1c4420a85c90baa)) (q (w 0x172627287150e1a 0x187e29a89b3072d 0xf5c328c34b07b1 0x168c4f085c88caf) (w 0x168e272802b0e16 0xdbc4f682d107b1 0x19664e7870c8b93 0x1962364c8550a45)))))))) (q (q (q (q (q (q (q (w 0x1c0c2e486598fce 0x1f1e4c287ec8b93 0x1c1427886470b91 0x1c2c2d1825f09de) (w 0x172613285f88b47 0x1c2c4cf89f10c8d 0x202e18187ce8fe3 0x260617687110e1a)) (q (w 0x1c0c4d9c26505bd 0x18e42e3861b1302 0xf4c17685010c6e 0x105425f834d06a2) (w 0xf5a31bc70d0e22 0x18dc12f82cd0596 0x139438a87050e16 0x168c259844f0536))) (q (q (w 0x18de01584ef0fe2 0x9944f685c305bd 0x261418083510e06 0x1c2c31b87ed05da) (w 0x139438a87050e1a 0x12cc227829b097e 0xac27787f10b46 0x27dc3e387108967)) (q (w 0x139438a84b30a7a 0x1262259c02b0e16 0x13b425945a38852 0x170e43b835c8967) (w 0x1c5231bc8a30a31 0x202a3e3c7df0a7a 0x3241f347df85da 0x3fe06180fe87cf)))) (q (q (q (w 0xfaa271c3fd09c5 0x31c0de43eb8192 0x4f6062813c837b 0x4fa0a0c0c50281) (w 0x30c080413f818a 0x13861fe84e08203 0x11f2063c0c70375 0xfe421b41bb87f6)) (q (w 0x11f61fd8480886f 0x10d223dc3fb08f5 0xff4498443587f2 0x1fc6064892a8903) (w 0xfa2405c0c91259 0x8dc2ee43e98192 0x4a605e81288bbb 0x108a3f4c53d0fd1))) (q (q (w 0xfd4268442387e2 0x10961f8842489a3 0x134a213c3f1084d 0xfd426744d387ea) (w 0x6ce05f81b2899f 0x11a2078c0bb01e1 0x934194446987e6 0xc9e12683268653)) (q (w 0x3ca093c0bd024d 0x92413640f38176 0xf8606083e084db 0xf8a1efc0c107bd) (w 0xfec4a143e38182 0x5fe29e817e9257 0x752413c22d104d 0x23ec085492d845e))))) (q (q (q (q (w 0x1bde37b800e8217 0x20a247dc3bd07a9 0x2f409148298a82 0x24c612589b68247) (w 0x21e218cc24d0631 0x152c003487990de 0x15362a680068a97 0x32a003c547000d)) (q (w 0x159c06545478aca 0x159e2b480ca8acb 0x32a2b4c56b0195 0x15d408440cb8ada) (w 0xb262e082c88213 0x158229ac65d0a69 0x192416445618c92 0x156e31c855a8593))) (q (q (w 0x1572084c6390211 0x16d42af455d8bd6 0x158e2da85628abf 0x15c22b5c6410bd9) (w 0x19042bb456d8c82 0x15d6321858a8ae3 0x1a2b2c6430ac9 0x18c42b340078c62)) (q (w 0x15de31885b88acf 0x152a2b4c6150ad1 0x17a4128454b8bd2 0x15f62d3857c84a3) (w 0x3a2a6c5a70a99 0x34400740c38186 0x326064800e81a3 0x3a05cc0b9001d)))) (q (q (q (w 0x33c00740c5818a 0x162e369800e819f 0x3a2d3c6e1001d 0x1bcc00745b58dce) (w 0x1706377800e8b73 0x3a2f4c6a7001d 0x198c00745eb8dd6 0x2e00580de801f)) (q (w 0xf82006c00d01bd 0x93c1ef40df849e 0xf8612783e287bf 0xf7a06fc3ef01bd) (w 0xfbc1f043df87de 0xf8e1fb83ea87c3 0x209a1f5c2d31255 0x8d445d45ed8a76))) (q (q (w 0x185629e87ce846b 0x194a318c8950805 0x14dc18189550fce 0xf4c38a89e305da) (w 0x1c5c27884e50972 0xd141a489a70d92 0x97c1978347065a 0xcb6259802b0e16)) (q (w 0x18e61ba837104a1 0x1fa2320c36f0a09 0x27b432c45c38b86 0x267c3818537059a) (w 0x191c38a844f0e2e 0x139425c86c90e0a 0x96427884b509de 0x12cc015870b065a)))))) (q (q (q (q (q (w 0xa844d9402b89da 0x1c5a259c703065b 0x122422b84590d92 0xac387870b082a) (w 0x190e2ef85c48973 0x192617683010965 0xc1c329c4b90e21 0x814120465985da)) (q (w 0xbb417c84b28cbb 0x198e15089b48967 0x1fd2353c8d70fd1 0x4fa20dc41b083a) (w 0x1fac2d4413f807e 0x1b862f9848c8da7 0xd7a373c61d0919 0xb9a375c50310ee))) (q (q (w 0x1f1c38846ef8552 0x194a379c2d3060e 0xac38782ed0c92 0x1c1c27287150e0a) (w 0x195c329c4ef134e 0x1fac2dd86171076 0xd1c1a884bd0372 0x1c2c12f870d07ce)) (q (w 0x6e601584ef134e 0xd1425e81a11031 0x20ec4b4865307a6 0x17543f585bb0c2e) (w 0x1bf438683e70372 0x269c385825f09e2 0x1c5429f802b09de 0x16640eb41b989ca)))) (q (q (q (w 0x12f425c81a10c42 0xc043888953069a 0xf9c386870b05da 0x1c5427886fd0056) (w 0xaec32b832f09ca 0xebc19785dd0056 0x1bf40dc870b04be 0x139438a853f09e2)) (q (w 0x205c2f283988373 0x1c0c15085d50973 0xe9416682d105ce 0x1c1c27789a70372) (w 0xf5a2eac02b0e1e 0x1f9c2dd883b0966 0x1c14278870d0baa 0x1c1c27789a70372))) (q (q (w 0x1fb2015c02b0e1e 0x1c5c38884b388ea 0x1c2c37985370a7a 0x17560dc84e50e2a) (w 0x267c25a85f30cb1 0x13bc16582f90746 0xec43f384e50e2a 0xac1d883d709e2)) (q (w 0xae38681b90baa 0x12e20dcc8890735 0x57446944b58542 0x16ea25cc499093e) (w 0x1c3c38889bd126a 0x17760af81ba8bab 0x194e4f985f38a4e 0x322109c2130a9d))))) (q (q (q (q (w 0xb3417346598102 0xf0418483d68de7 0x1f3e36982448f8f 0x209e12287d90a09) (w 0x127424c81790826 0x1c4422c8654912b 0x116438846558e1e 0x1b8622c86e09177)) (q (w 0x14a421681590339 0x235e23a8499093a 0x1aa4103809b0dfd 0x1aa204dc9bb0482) (w 0x26c495c0b30132 0x250e16583a28137 0xf5a015c4ed0055 0xa6c1cc49818602))) (q (q (w 0x14624d9c707089e 0x1f7c451861910fe 0x1164387845713c6 0xe9438884150ba2) (w 0x1c4c26083af077a 0x1c2c12f83bb0e2e 0xbb401589090e1a 0x26d619289308c33)) (q (w 0xe5a321c6430729 0x1f9c27b8705063e 0x146432288430fd6 0xc0438183cd1146) (w 0x1c1c1de83a50c32 0x1c4c38a84c1075e 0x97c1dd87170056 0x21141cb46198e16)))) (q (q (q (w 0x1c2c328825e936f 0x274c28c46198c32 0xe9427a88a30fce 0x1c4c38a84c1077a) (w 0x97c1dd87170056 0x269a328c6190e16 0xebc30c865109e6 0x26ca30cc70b04be)) (q (w 0x19544e884570bbe 0x1c5c45187e70a36 0xc7c1d289b709d6 0x1c4c38384e90e0a) (w 0xebc1de83bb1212 0x1864015870b04be 0x116415085588ca3 0x186427386509367))) (q (q (w 0x26de27489a68ca3 0x1c2c12f83af0ca2 0x17942fd46518c32 0xa841328403072a) (w 0x27863698240939f 0x199445180b50fce 0x13ac32b86a90626 0x97c32883bd0776)) (q (w 0x18644db86190e16 0x1866385825f075e 0xe54255843b0a29 0x18d4421862310fe) (w 0x91a21dc4c10c66 0xba2327c64f0b66 0xaf4328c00904f6 0xe5a4f8c2e7136f))))))) (q (q (q (q (q (q (w 0xade28c82b70952 0x11f24fbc0811151 0x27ee22a89f982ae 0x18641ea49fd889e) (w 0x280622b848893ff 0x175c38b88b10a46 0x9942e1835d0982 0x116444045c3882a)) (q (w 0x276c1af48818982 0x1f7a501c31f102e 0x1414381863b1162 0x13d438684150b86) (w 0xbb418f87110fce 0x1c5430c86571406 0xdf4382834d06de 0x1c4c385825f13fe))) (q (q (w 0x234428145c38056 0x149c0ff89e08fbf 0x272c4f148d18e2e 0x1924281870f0982) (w 0x175c43a883b0c66 0x1c0c386826506ba 0xf5c18084f51016 0xdbc1c886190fce)) (q (w 0x97c1be8705063e 0x192601587130e16 0x199405b89b111a1 0x1a1c32486570626) (w 0x27fc1b78387069a 0x1c5430c870b04be 0x170e2e1802b0e26 0x140a324c46b13c5)))) (q (q (q (w 0x16cc31982411246 0x175a468c5db10ea 0xd7421f89cb926a 0xc7c150826507ba) (w 0x220644087109407 0xf743f488b51379 0x27a438348b58982 0x1b4c04d49e98b86)) (q (w 0x1b4e227870e8137 0x26bc0ff892b13c1 0xd34343809b0e2e 0x1c1c4f489ff070e) (w 0x26e385825f0b86 0x2c446f80810df9 0x1c4c1eb83030cca 0x1bfc354899f0056))) (q (q (w 0x1a1c05080991152 0xe1c4d3899f0566 0x26c1ea837d068a 0x26e30c870b04be) (w 0xd7a159c2070481 0x1fd22e1c5e110e6 0x21a230cc46308c2 0xe144ff4687842a)) (q (w 0x26e385825f0136 0x148a136c5bf04d9 0x17ce26d85bf8be6 0x27f2454c4db0a45) (w 0x81c3ea492b8562 0xade1d682b693d3 0x9144ffc61d091d 0x27fe4ff8242940b))))) (q (q (q (q (w 0x21e2503c1cf0a51 0x73c2714879926e 0x282e4c5809a9413 0x20824e3c9c70729) (w 0x202c3f34a0d812e 0x1452507c70b089e 0x104c32689c31176 0x10ec1ca84ff0bca)) (q (w 0xc7c507870f0542 0x1304288870b0e0a 0xe9438a802b0e26 0x26c16882cd05ae) (w 0x1c3c15088b48877 0x1c343f6844f0e22 0xb4421d84f307d2 0x1c4c38582d7059a))) (q (q (w 0x10ee38a809b0056 0x1c3c15085c30729 0x283435483ad141e 0xb2c1b78705063e) (w 0x1b4a2e1c3d705a6 0x170c27983e91102 0xbb416582d3060e 0x1c4c385843b07ae)) (q (w 0xdbc38a809b0056 0xf5c16988788877 0xac21d8717077e 0x1c1c381809b04b2) (w 0x1fec27f443b9416 0x130423684990826 0x13041b787ee8b87 0x1c5401587130c9b)))) (q (q (q (w 0x148c50485288da7 0xefc1eb82d30ff7 0xac21d86d30e2e 0x10ee505809b04b2) (w 0x10fa369c2cd089d 0x11ac38782a107ba 0xf1c12f487988ae 0x220629483c7878a)) (q (w 0x2662309c54f0c25 0x26663fd88bb8696 0x1452504c4210a01 0x104c4a54a0f88b2) (w 0xa3414484989297 0x1274149849a8513 0x284e13383629423 0x1c3250ac3e5089d))) (q (q (w 0xabc2274a1789da 0xb0421f4a1988da 0x153c30042c1858e 0x283e2608a0e858f) (w 0x286e14882971061 0x166450ec1a103ad 0x96419a890e943f 0x288e32683d29443)) (q (w 0x95438a870b130a 0x282c1b785c2944b 0x170e04d8715060e 0x187a505c98507ad) (w 0x62c2f64a27874a 0x17262e4870c9453 0x28ae12a870b1415 0x21cc1ec836f06c5)))))) (q (q (q (q (q (w 0x13b4386826510a2 0x95438589850e0a 0xa841cc4a2d8056 0x170e2e18712945f) (w 0x1c52518c4570941 0x26c1838a339446 0x1c1c18f8662946b 0x1c3c51a83a50762)) (q (w 0x1c4c382809b0b86 0x289651287128b87 0xed44e8887f0c6d 0x13045128a35874a) (w 0x1c5c2e187150e26 0xc7c5138a2a944b 0x1c4c3828a250e0e 0x18da2e1c7170b86))) (q (q (w 0xd7231bc3a5076a 0x28b42e14a2584ca 0x289e19a83a28b87 0xec41eb8a2b8596) (w 0xb6c21d809b04b2 0x21fc31b8a22945b 0x18de38b84c113a2 0x32c30c86390985)) (q (w 0x1aa40a8821708c2 0xe941da85190a2a 0x1c043848a09132a 0x1f5c38887050d8e) (w 0x13044e8887f10a2 0x130e13e87170e26 0xc7c4ca83a5072d 0x1c1451684c30e0e)))) (q (q (q (w 0x1c4c2e189d10bbe 0x105450b44c38e2a 0x1c541b78a238a0a 0x28b638888510fae) (w 0xbb41878615142d 0x22c438a8a2d07b2 0x170c01587110b76 0x62c11f44c38986)) (q (w 0x146426684cb0c32 0x118424445c38a36 0xdf41ea461585de 0xc1c04d4a179416) (w 0xf52516c3d3061a 0x1c5438b87130c9a 0x1c4c2608a350c9b 0x20f251ac7150e2e))) (q (q (w 0xb6c21dc43b06fe 0x24244f14a378986 0x228c22b83c109e6 0x283c28c85150e1e) (w 0x28dc38889d110fe 0x130451a864d074a 0x1c5c38a82db0e26 0x130e26184ef0986)) (q (w 0x1936129842b0971 0x26c16982590ff5 0x20f2451c99507ae 0xc7c30f4a359436) (w 0x1c3c50089e2946f 0x10542dd84b51162 0x1c44386890905da 0xdfc21d84f307b2))))) (q (q (q (q (w 0xecc3838a370e0a 0x228c1d28855077e 0x1c4c26182db0e16 0xcd415d443b8e2a) (w 0xbd40c6848e9147 0x28d425a870e9403 0x26541d98707074a 0x28de261843b0056)) (q (w 0x15ac14e860f08cd 0x172413283e105be 0x128c26185110e2a 0x1c1214ec70d0876) (w 0x123c0a7829d09de 0x13b438684150912 0x1c541ec82ed096a 0x26541d98707074a))) (q (q (w 0x20ec261843b0056 0x28dc38885bb1162 0x10ec5118714853b 0xdbc38888510fae) (w 0x24a14eca37053a 0x248c120407980f2 0x14d42d987ef0877 0x12d6273870c88cf)) (q (w 0x113c22a82d713f1 0x172627487048987 0x1f2a491c4e70539 0x12623e5c34b05a2) (w 0x22cc29449f988da 0x81c41c48b388e6 0x13240d384ac9447 0x1c242be854f024e)))) (q (q (q (w 0xabc4e444c98d8e 0x137410e8526855f 0x28de0de81fc8afb 0xb7c12a829b144d) (w 0x1c1451082650136 0x205c2e584e91473 0xf4c17689230e1a 0x12aa51dc707053a)) (q (w 0x132418b85bd098e 0xe8c20b8419028a 0xa7c24684890882 0x189c302829b054a) (w 0x21444e885d50c2e 0x248c38683dd0fd6 0xbb438987010e12 0x28ec387845907a6))) (q (q (w 0x1c1c51687110e2e 0x130c14d89dc828b 0x13a43828265107a 0x1c3440b85cb1212) (w 0x5141d8809b09ce 0x49a20bc29d0e0e 0x1104263c5470ae2 0x85c1058219054a)) (q (w 0x1c4432a85d508b2 0x100c2048105107a 0x1c5c363870904ca 0x25841da86a9074a) (w 0xf744e8860510a2 0x139c38687130e1e 0x1c1c0a283b10136 0x105c14e85c9053a))))))))) (q (q (q (q (q (q (q (q (w 0x172c51c84b4828b 0xecc1e982ed102e 0x13a4383829d028a 0x13a45134217853a) (w 0xa741e982590596 0x86638381450766 0xa9642886270955 0x26c12a84e91145)) (q (w 0x5141d982170432 0x516383829d05b6 0x85e513880507ad 0x1c2c4b683b1070a) (w 0xa740a283810e0e 0x11cc1128528828b 0x105e0a9819c8433 0x11ce12a82590135))) (q (q (w 0x99440b89db06c9 0x51418f84e70e1a 0xa742e4829d0e26 0x12d64c28830828b) (w 0x2892264c31b1369 0x26144fc4571863e 0x1c2623b85248b93 0x51614e84e50289)) (q (w 0x289a14ec20b056d 0xade49584c304b2 0x289a491c2b105cd 0x97a4dac803068a) (w 0xaa451349dd88da 0x28960ab813c93f3 0x63e0c785650b0d 0x12ac25881c309a5)))) (q (q (q (w 0xd441a488028acb 0x17ce2f9825e8b0f 0x200e1dc88a904bd 0x1fea15bc2b1056d) (w 0x153a454c25f08e2 0x1012516c1870316 0xba251cc41d01ce 0xb344b24a3b851a)) (q (w 0x28f6167849892cb 0x12e2481c2fb1205 0x28fe12f82ff085e 0x11ac50d88bb04bd) (w 0x290e14588069483 0x31a522c04105d5 0x28f425c4a47838a 0xa0e14184028973))) (q (q (w 0x1756173829b0ba9 0x292612c84750ff5 0x1772092c12511c5 0x1776293852305a6) (w 0x97a525c2590375 0xc7c1af427184e2 0x293e18f835c949b 0x21a23fec4c10ff9)) (q (w 0x21741eb4a518982 0x1c2c0a2870308e6 0x11cc42e859294a7 0x26c38581450e06) (w 0xd922c9ca530782 0x293a529c3951112 0x196e17482610cb6 0x51438184731485))))) (q (q (q (q (w 0x1ff252ac02b0e16 0xe0413a87150fda 0x514381847310ba 0xf2213ac36f0e16) (w 0x115c4ea46f38de6 0x1c5426082e904ea 0x11cc42e838106fe 0xeb438581450e06)) (q (w 0x164c35487170e0e 0x9d432d870484eb 0x1c0c239885d06de 0x9d6383870b028a) (w 0xf4a2d0c5a103e5 0x11cc42e82750de6 0x164c0a287030e16 0x18de31b871484eb))) (q (q (w 0x11cc42e83b112da 0x9d438581450e06 0x2174377896c8cb7 0x1c2c0a2870308e6) (w 0x11cc42e865b1466 0x9d438581450e06 0x2174137465b8e2e 0x1c2c0a2870308e6)) (q (w 0x1752379c3b10136 0x242415b870f07ba 0xf4c37984a30e1a 0x1c0c385847310ba) (w 0x1c5c13a865b028a 0x175427386368bab 0x1c0c385847310ba 0x28fa2eac275028a)))) (q (q (q (w 0x1ff638586379246 0x1c2c239885d1245 0x12ac1ac84fe9467 0x258431387d70806) (w 0x1c3420983dd10a2 0x28cc387864d1386 0x1c143fe87150982 0xec404d85d50de6)) (q (w 0x217413a865b07a6 0x1c2c0a2870308e6 0x163c1e942758e2e 0x1c0c239885d0792) (w 0x94c2c9870b028a 0xd6613a87130056 0x175613a8a550e25 0x17541e986f306b1))) (q (q (w 0x1c0c385847310ba 0x1394389465b828a 0x26b42fc46f384ea 0x94c276892b07b6) (w 0x9d438983590056 0x1c140a2870308e6 0x17e637987150cb6 0x1c5c2fc82150ca9)) (q (w 0xf4c1d285930d52 0x1754385847310ba 0xb9a2c9c1450e06 0x17e6385847310ba) (w 0x17e41588a3b1385 0x1c4c1ac802b0b26 0x21742ea83d304ea 0x514381870b08e6)))))) (q (q (q (q (q (w 0xe041d88a2684eb 0x2154454435992da 0x175642a83d68b27 0x1c2c239885d04ea) (w 0x21742c781450e06 0x1c2c0a2870308e6 0x17561c485d484eb 0x11cc42e827507b1)) (q (w 0x51638581450e06 0x9d60a2853b0e2d 0x148a239c5d507b1 0x190c19645d58a12) (w 0x150438845f98542 0x11ca32ac1450c87 0x1364293465b8e16 0x1ff626c85248de7))) (q (q (w 0x196c454c53f0e29 0x182a32dc275028a 0x21e4387832d0b96 0x13a429189270e0a) (w 0x1c0c26d84e70e1a 0x1c2c4c283bb05da 0x22a4186802b0e26 0x1c1c13a86550cb6)) (q (w 0x155c0f94879828a 0x12642868522935b 0x150438889c388ea 0xe244b6885505f2) (w 0x9d443c81450e16 0x21e2519c1451152 0x9d4519870b109e 0x190e180864290f3)))) (q (q (q (w 0x11ac12f83450575 0xecc1eb4a3388ea 0xac51989989477 0x28aa519c3b30e16) (w 0x28ae4b68381070a 0x1c54519853d0e21 0x196c148802b1456 0x1c2c29d87170766)) (q (w 0x25b2515c879028a 0x1c2c32d8a3385f2 0x28ae0a288a91456 0x6bc028854b0c59) (w 0x239c0eb80530aca 0xd942ed85d30b32 0x9941ee83170dfa 0x1c3438782bb09d6))) (q (q (w 0x139c49387050e26 0x136c27486650056 0xc1c189830d066e 0x14441d98655130a) (w 0x1c0438584fb04ea 0x196c38188790d8e 0x1c4213ac1451152 0xec438b85390c6e)) (q (w 0x1c2c1e983b3075e 0x255c38845658c86 0x1c5429b853d0e2e 0x21e451582750aca) (w 0x5742924145828a 0x11602282c884eb 0xb2629884c10fbd 0x159614b8115086d))))) (q (q (q (q (w 0x18b626684cb0c31 0x6f231bc4f10e25 0x15437e464389ca 0x196e01f80c48cab) (w 0x5ca332c20b0a35 0x1c3e0f986c78232 0x186620f84210c31 0x151a388c0950d99)) (q (w 0x288a38ac17b02fa 0x97a3efc20711fa 0x12aa43cc3c1077a 0x6640b948a98982) (w 0x102c24b817492af 0x288e1a283328817 0x28ae49c810102ed 0x26d251fc1c50a4d))) (q (q (w 0xd2c4b149b58562 0x295615e82e692c7 0x18f252bc0a1103d 0x99425e8363097e) (w 0x18f639383e709f2 0x29661f384bd09f1 0x104c466c8751199 0xf8c18f841106be)) (q (w 0xaf252dc4ed0e5a 0x297617482eb0596 0xf742b889cb0889 0x1394273872d0e4e) (w 0x18f24e5c2a106de 0x1c744e5872f14b6 0x7ec09b872914ba 0x7400f81770232)))) (q (q (q (w 0x14c41b7809d0d9a 0x1c843f3881f0a66 0x7ee52b8a230e3e 0x15c231ec995071d) (w 0xd720dcc31f0372 0x1b324e5c39b1112 0xb3c15c4a57813a 0x7ea52dc45508a2)) (q (w 0xc0c1eb41fb86d6 0xba4166896e94bf 0x297c4b7c65705ce 0x44c1474a5f87b2) (w 0x209a530c06700d6 0x402413c183082a 0x5742944a63881e 0xf944fd4a6582b2))) (q (q (w 0x56424e43e5942a 0x2856070817693f7 0x82c11a890b12b9 0x189631284aa846b) (w 0x1232485c1c70379 0x64c4564a6788ae 0x21b41224a6981a6 0x404069814094d7)) (q (w 0x28ac01f88f71456 0x814436824094db 0x21aa537c5330a5e 0x23da435c5330a5e) (w 0x30c0bb4a7181f2 0xc143384a73818a 0x29d60c181810f16 0x20e2537c0b314dd))))))) (q (q (q (q (q (q (w 0x1f8a53bc205016a 0x28942274a79816e 0x6044354a2588aa 0x3b407288e294f7) (w 0x3b61ee84aa81cb 0x12ba460c8c1095d 0x115c2294a7d835a 0x2a0647384ae94ff)) (q (w 0x5b2404c1851011 0x6b40ea4a838b0a 0x15fe2bf816c950b 0x238e12783ef11c5) (w 0xfe41fd84990f35 0x2a260408836950f 0x7ba545c009010d 0x82611981a30412))) (q (q (w 0x2dc299852f14d5 0xf641de885c8467 0x1ec36e4a8d87aa 0x8cc548c693151f) (w 0x23cc36e42338796 0x8cc3388303131e 0xa3a119c3cb131e 0x127c03682e9022e)) (q (w 0x29d433889ab151e 0x8cc0bc81810306 0xd8208bc3cb131e 0x12a4143854d04da) (w 0x140c282808d009e 0x16b443a87d70ab6 0x29ec12281af0b52 0xde4299852f0302)))) (q (q (q (w 0x8ce1818a5e809f 0x215c547804f1351 0x1e34074874f0db6 0x263c119867109da) (w 0x2694273878f10c2 0x13e1e5811701d6 0x19c402780b71521 0xf2c430898f0466)) (q (w 0x213c5198472809f 0x13e027885e81d3 0x13e027808112f5 0x45e3c684c10f21) (w 0x2772136c58f10a9 0xf5a143c49d115e 0x151a147c3d51466 0x1c4246854308ca))) (q (q (w 0x22c17b802300e6 0x8e2978029011a 0x1ce00482b511dd 0xe24156827b05c9) (w 0x263c004886112da 0xa36146827a8117 0x257c3c484e700e5 0x1e3c3c883d905da)) (q (w 0x14bc1b78379109e 0x263c02783cb10c2 0x15742d887e2855b 0x1b6c3c182ad0046) (w 0xf2c02780330e9e 0x1f8a011c1850162 0x8c17bc6210b66 0x22c1ec40238162))))) (q (q (q (q (w 0xbf413d8a448117 0x263c00484e70116 0xd2c145880e8117 0xba41ec83d705ce) (w 0xab404643618602 0x16b42d7855b1162 0x15bc4d1852f14ee 0x9c0c280b10012)) (q (w 0x13c1b089ab0046 0x8e430898f0796 0x19c41818a6112f1 0x224020803d0046) (w 0x8e4c7804f0796 0x1e3a013c28b04f5 0x1fcc32289050116 0x13b43c681ad03e2))) (q (q (w 0x82c11a878900e6 0x1f42b7885f1346 0x14cc29783d5074a 0x26ac42987910012) (w 0x263c17c832106c2 0x1a4c02082e710c2 0x263c02783cb0046 0x8c04a86b48047)) (q (w 0x5da011c3cb009e 0xfc13d804f881e 0x269c547807b148a 0x263c17e83cb0046) (w 0x2a2c07d827a8117 0x2360048a45007e 0x7fc4d288cf03e5 0x15943c780af0822)))) (q (q (q (w 0xf54147836f069e 0x268c052804b077a 0x46409b812f089a 0x5dc0ba82eb14ba) (w 0x23436e801d003e 0x8c4d385330116 0xf2c42e82f90606 0xc044d582fd10c2)) (q (w 0x7c36e4023931e 0xf2c01182e912ee 0x1f644ac4023931e 0x14cc2978379048a) (w 0x1c603880a88117 0x1262046c3dd0959 0xb3c22a40a9885e 0x15433c412f88a2))) (q (q (w 0x11bc22842358ed2 0xd862a087be855b 0x81c207c9470a69 0x49c2a5857a88cb) (w 0x3400585b88a97 0xa843a0455b8f3e 0xeb429487308abb 0x193c4ae4565874a)) (q (w 0x15ee10a80b5075a 0x14a4292835109c5 0x127c16988d28b63 0x87c51b47d98936) (w 0xcce1a38332901f 0x29a242bc94d09c5 0x1ec52b485f88ee 0x21d6117822d0e32)))))) (q (q (q (q (q (w 0x21d2270c85709c1 0x11bc456485780fa 0x261424f487581b6 0x251e02a8734919f) (w 0xb7a4a6c46b0935 0xfc08549798542 0x190632083d492f7 0xf041eb82d5015d)) (q (w 0x1bee04186fa85ab 0x12ba4d1c22f0e51 0x10c06249a58c46 0x25464a8876a934f) (w 0x277633f84c10cf5 0x29161ea898b0791 0x297e38f82370e09 0x1c9a53ac4d50a49))) (q (q (w 0xb5c0dd4a7b87ba 0x2a4610e81fc951f 0x2a4e117807b0d11 0x5da07ac0f502e9) (w 0x2a4c52b4a9581fa 0x4dc52d4a93845e 0x1cb41bc8a4c952f 0x1c9c27384ed0e5e)) (q (w 0xbb441d8873065a 0xe641ec85e30bc2 0x29740fd871d0542 0x268c00f809d0a66) (w 0x284390801d1022 0x295c54986fb0e3e 0x7ec1ea45e38fce 0x7ee11785e3074a)))) (q (q (q (w 0x29622f1c01d1021 0x8bc33346fb89da 0x94c12a83c89347 0x13b41f34a93932a) (w 0x149454785269533 0xcce1ce8332951f 0x5d21cec4bd09de 0xe341ea4a9b81fa)) (q (w 0xc24187825e953b 0x2a8600e8174953f 0x60c551c4150915 0xd7443e82de954b) (w 0x9544c2864c90fb 0x11ac50389268c9b 0x2a9e42a8528940f 0x2aa626e821d0a49))) (q (q (w 0x1492555c98507a5 0xc4412f4aad88d6 0x18963128402955f 0x10da558c2230a4d) (w 0x4842cd4ab3852e 0x2ad609084408b37 0x151a375c3790dd5 0xe9429445898b12)) (q (w 0x2ae618182e6956f 0x1fe61ee87f90b75 0x1a2a55dc31f14a5 0x1a2255ec74706f2) (w 0x10da55fc72f06f2 0xde437b44378526 0x96418a4ac18d0a 0x4640b84ac384aa))))) (q (q (q (q (w 0xeec0dd852c958b 0xa540174ac784b2 0x2b2609c8172805f 0x2b2e12983211079) (w 0x43e08a810f02e9 0x2b3612982bd0f99 0xf62567c22f0e3d 0x137c12f4ad192d6)) (q (w 0x2b5603d86cc95a7 0x202a3f8c3f70fe1 0xfdc1f4480b87ee 0x8e1aa802287d3) (w 0x11fa1f5c15d07d5 0x214544447f87f6 0x298e0108a629513 0xeda56ac07d15a9))) (q (q (w 0x14e44af43b789ae 0xbfe17f80a892bf 0x2572482c5371209 0xf2c526495d8a72) (w 0x217e06d885e949b 0x15c2196c3cd0659 0xa442c74571879a 0x238e06088e28523)) (q (w 0x1f7a552c53d1549 0x2f42a547df845a 0x2b5e05988de8a97 0x26c243ac0d310e9) (w 0x14e42e849b18a6e 0x284e1e78a128ba3 0x2322504c53d1411 0xf340dc48c98a76)))) (q (q (q (w 0x272e1e589ca8373 0x1862529c3cb14a5 0xfcc316461987e2 0x27a611689e88c5b) (w 0x1192535c22f14d5 0x2ec0724465845a 0x106e1f8841a81cb 0x21f22bdc5410af5)) (q (w 0xe141ac487d879e 0x209e118882686b3 0x22524e7c3cf139d 0x14fc46848958a7e) (w 0x270629f89c091a3 0x293a30ac5390c29 0x14f45074a4f8796 0x1f7e29d87de941f))) (q (q (w 0x198a534c0db14d1 0xf3c2fc4663879a 0x27a629d89e88bf3 0x15ea232c53b08c9) (w 0xf2c55d457b831a 0x280e1e78a028797 0x6ea413c541104d 0x12ec4844abb82ae)) (q (w 0xe7c15e44bb881a 0x6644674ad98082 0x2b761588ab895b7 0x1d2456fc2151191) (w 0x1cbc273872695c3 0x2b961ee840495c7 0x502573c0090149 0x2ba6225804302ae)))))))) (q (q (q (q (q (q (q (w 0x5ca469c25311a5 0x9942034aeb8282 0x2bbe16582b895db 0x2bc61fc83fb0935) (w 0x2bce3b782650f61 0x9ea469c8d30869 0x23ba13dca5d159a 0x23341b14af58086)) (q (w 0x14cc2988265082a 0x2bde1d2813a919b 0x1f1257cc96507ad 0x4f257dc7b1082a) (w 0x4f6228844f0086 0x29ca212c2c70849 0xac447b4afd8102 0x1f3615887cc95ff))) (q (q (w 0x11f6228812f08f9 0x1bda580c00d14e5 0x2c0e3d1800b001a 0x2c163be84c10f01) (w 0x20aa583c2a10889 0x13dc382482b8256 0x2c2e18f84aa9613 0x2c3623b84e10e11)) (q (w 0x1e9a587c3c112d5 0x2c463d1879f0982 0x1bdc42484c10ab5 0x2c4e588800b001a) (w 0x32258ac13708a1 0x2c5e1fb800b001a 0x2c663df84c10f75 0x16920a3c147098d)))) (q (q (q (w 0x2a6425e45698ad2 0x2a6655f871e8b4b 0x1402321c64303f9 0x23c44af4b1b882a) (w 0x22c44af48f192ba 0x2c7e1bc8a4c963b 0x2a3c2d88a4b09c5 0x292c0ae85b09497)) (q (w 0x11f40ae84509497 0x273e18f89ce9643 0xb9a469c8d30fb1 0x274c48240438086) (w 0x6b40eb49d38a6e 0x2c964b282e69647 0x1a5c4c489a906fe 0xba43474b2787a2))) (q (q (w 0x26a2594c691079e 0x2cae34b884d09e6 0xec4138488b9116 0x2cac44589a9075e) (w 0xa2c59442718d2e 0x1a5c1d7825f07b2 0xebc12f826f0762 0xf62445c3b10d2e)) (q (w 0x27fa445c88b164e 0x14bc05a8215031a 0x1a0435084150a66 0x197c4d486a309d2) (w 0x213442a869d077a 0xbf4180885d0606 0x9c434c888b05da 0x27c34242718d2e))))) (q (q (q (q (w 0xf3c4c486910106 0x1a12138c2710d1e 0x204342488b8106 0x26e64dc852693ff) (w 0xe8c18b88c103e9 0x2c2f548c1845a 0x312593c797001a 0x3ac38e4b298016)) (q (w 0x20840a24b2b8eca 0x273e1ee89ce965b 0x1e1a4a3c9470cd1 0x3845624b2f87ba) (w 0x2436075890c958b 0x2cc638c81210e51 0x2baa542c22d1509 0x340074aeb8012))) (q (q (w 0x3400585b49667 0x2a0c29a4b358f2a 0x1cbc07587ae9507 0x2ce6182849e966f) (w 0x2cee11685390b75 0x2a924efc22d13bd 0x8fa59ec1831236 0x6ac0ed4b3f8afe)) (q (w 0x2c86590817283b7 0x140c28082850845 0x29f618f8a7c9683 0x1ef25a1c5ed0f71) (w 0xe3a5a2c5410a7e 0x16841cc4b47869a 0x84e10782128b43 0x2d2603d8095106d)))) (q (q (q (w 0x1522203c81d080d 0x253a5a5c21f043a 0x6ca1c9c3930676 0x3d441b45898b12) (w 0x2d3649a8440929f 0x27825a7c22d0fd5 0x2d3459d49e1845a 0x26b429a4b5188b2)) (q (w 0x65c0c98548935b 0x1fb414482e896a7 0x2d560bc81728513 0x97a5abc30307b1) (w 0x1bbe3ba86ef1486 0xf54521c3bd153d 0xc845adc3d916b3 0x219c5914b5d8f8e))) (q (q (w 0x2d7e11682410b52 0x29725b0c5a90bd9 0x5dc51580090042 0x2d960f9811916c7) (w 0x244e11689130215 0x20dc2f681791541 0x1fcc08585a90272 0x244e39b82071226)) (q (w 0x745b3c03f106d 0x13b4489893b0216 0x81c29d8b5e9227 0x8b44428b2296d3) (w 0x1df4442c1ad040e 0x244e39b871f1226 0x1fcc3f58b65131d 0x2a845b34b65845a)))))) (q (q (q (q (q (w 0x2d243594b6782e6 0x2dae05b80b50d22 0x5d2387c22d0e1d 0xc844a94b6d81ee) (w 0x9641d889f896df 0x2dc6169892293f3 0x2dce11182250a91 0x2532387c7f30e1d)) (q (w 0x12fc472494d885a 0xbcc291849b0efe 0x2dde116853496eb 0x12343ba82f510b1) (w 0x6542d7866f1162 0x115c0ae8549048a 0x5e4293852909b2 0xc841ea48598a82))) (q (q (w 0x2dee276877696f3 0x1c3e120870f0b51 0x1054280891d0915 0x2df61698320923b) (w 0x1bce5b986f30a91 0x1dfa5b9c22d0fa9 0x134a54ec53f153a 0x10bc46744d3867a)) (q (w 0x6440ca86f296ff 0x216c5bb87368323 0x244c3c080990ee2 0x2dde2d982408de7) (w 0x1bce39b822d0de6 0x10542d289270ef5 0xe3c28284d7068a 0x13941b787770efe)))) (q (q (q (w 0x1f5c1ea899509da 0x1df437982410b5a 0x1cdc11681a1035a 0x1bce48987810e3e) (w 0x1c7c39b822d03ad 0x1bcc12085a910ce 0xf52379c737045a 0x2e0e5058b81870a)) (q (w 0x14fc2a0877f0ef6 0x237411f4b858eea 0x6443be88dd835a 0x19bc5c2822d02f2) (w 0x2e143798b6716d6 0x1cdc38f89130f02 0x135c4c6825e8323 0x1dd4293899509aa))) (q (q (w 0x2c8c3be46f38f02 0x16a443386f3170f 0x2e141168179048a 0x18f631e83d48de7) (w 0x1c7c5a486f316cd 0x1cdc0c881ff1226 0x2d261a780ae8de7 0xf541eb8a9f00c2)) (q (w 0x2d9c5b5866f0eea 0x6460c881ff0de6 0x1acc379c20516e5 0x2dce0bc87370322) (w 0x2a8c3bd849507ad 0x13943bb84570efe 0x244c3c084ed0a46 0x81441c85af1162))))) (q (q (q (q (w 0x73c0bc87370d66 0x2e160ac8191044e 0x1df249ec22d1279 0x16a43f9893d170a) (w 0x1acc10281791072 0x2e1639b871f0322 0x15245c4c1970ef5 0x14a426c815d10b2)) (q (w 0x24f43be8b850a4e 0x244c3c0871f045a 0x81441c85a90fe6 0x5e439b81910d66) (w 0xe1c54f4859953a 0x19bc54ec3d507ae 0x21663ba885916d6 0x440d5811d0249))) (q (q (w 0x1d7c43281f103e6 0xdbc28286ef083a 0x16941e9834516ca 0x11ac24a8b730ef2) (w 0x1dfc22b8aa30ef6 0x13b427285230eee 0x1e0436b87730e9a 0x1f5c2d487f31226)) (q (w 0x8f42d788b10b5a 0x1a44059822d0e3e 0x1cdc359820510b2 0x7140e781bf02f2) (w 0x4760ac8191044e 0x474092c93d0ef9 0x1c7c11e85a90fe6 0x216434880b3045a)))) (q (q (q (w 0x1cdc0c886b3040a 0x2a8c5c4411d82f2 0x115c0ae877f0a92 0x14a43bb84d509b2) (w 0x4940bc84ed0a4e 0x1fcc4898781023a 0x8f42d788b10b52 0x1a44059822d0e3e)) (q (w 0x644359820510b2 0x49208ec1790e6e 0x14fc3bf87f309ca 0x16a408e86b3040a) (w 0x2cc116871f047a 0x1acc10288590d22 0x4760bc87370322 0x2bac11380d50201))) (q (q (w 0x11ac092c15f02ea 0x644489878116ea 0x2ddc31f41c5823a 0x1acc102822d038a) (w 0x71627687370322 0x9042d687d70c81 0x1dec272877f082a 0x8b42768777038a)) (q (w 0x1cdc0c886b3040a 0x6b446f89de838b 0x81438f81c50efa 0x71639b81910d66) (w 0x140420a8aab0ef5 0x9041b785ad0fae 0x135c26a877f10d2 0x13b42938777097e))))))) (q (q (q (q (q (q (w 0x244c3c0822d0eea 0x1cdc0c886b3040a 0x2d7c3be41c5838a 0x1acc102871f038a) (w 0x126a0e2c7370322 0x4920e7c51f0a0e 0x139c0e78523124e 0x136c2848aaa824b)) (q (w 0x1dfc3bd81250a4e 0x1e043ba853f0a82 0x47608e81911226 0x2cc3378a9d0d21) (w 0x1dd408e81c516d6 0x277a08ec1910d66 0x2a2c0524125835a 0xecc18788330323))) (q (q (w 0x244c3c0877510aa 0xf0c3c041c5823a 0x4220e7c11d1226 0x1c01280e7083a) (w 0x10e45b240078ace 0x1dfc00385790252 0x52427684e50eee 0x1df40d181ab006a)) (q (w 0x24f40f981f10156 0x16ac2d687f30ac2 0x19bc05a8a770b52 0x1d340bc83b3038a) (w 0x1c7c11686d70ee6 0xe94489878102c6 0x73c3598205023a 0x2d438740078e6e)))) (q (q (q (w 0x81411681c50cde 0x1c39b81cf0d66 0x21541c4883c800f 0x15043bf877b004b) (w 0x1e043ba80070a7e 0x2c6a003c11d1226 0x3ac46540358a7a 0x102414084268157)) (q (w 0x60c2f64109880a 0x8b443685ec823b 0xa1c1ec412981d6 0x1dec33783130cae) (w 0x1dd40bc81830302 0x2dec1168b868293 0x4a42f685a910ce 0x1c38287810292))) (q (q (w 0x17b2094c7370e3e 0x97a0a4c22d0afe 0x127445781a385ae 0x195c50583d90357) (w 0x6040e2c66f0626 0x20a43bd814902f2 0x4843c0877501d6 0x166c2d441498ef2)) (q (w 0x73e103822d0bda 0x127432b81a31415 0x1dec337864d0626 0x73c0bc81830302) (w 0x4a43bc81490eee 0x1e04382871f0eea 0x1aa094c737000e 0xf641eb896d05b2))))) (q (q (q (q (w 0x6043bd866f0626 0x5263ba81790306 0x2d5c0d1caf905cd 0x8b4090840e839f) (w 0x103e4b6883c850f 0x25b2284c96d07b1 0xf061eb83d90782 0x12c228fc31307b1)) (q (w 0x18bc1ef84ad09a6 0x134e2a3854f0ad6 0x3ac55289751259 0x159e3e9892c8ac3) (w 0x32c1ef84c50959 0x135c293457f8bde 0x1696235849c8b37 0x6043bd866f0626))) (q (q (w 0x8fa31fc1790306 0x8b43bc863f10da 0x2152320c0eb0a7e 0xf641eb806d0532) (w 0x1dec33783130eea 0x2cfc0bc81830302 0x14fc11686410242 0x282c3bd464181d6)) (q (w 0x1bbe3ba81830c9b 0x1f5c30b891d0c99 0x1bbc0b685810fca 0x7b43be852709ae) (w 0x14fc1168775035a 0x1acc1e181ff01d6 0x1dea0f6c641040a 0x14a422b846b0ac2)))) (q (q (q (w 0x160618983d68ac3 0x60c0c0877b0cde 0x1de4090816d0c9b 0x24b42ca85830ac2) (w 0x81435983c303da 0x8b4075864103fe 0x4a43bf854503db 0x1cdc38f80070e0a)) (q (w 0x18fc499823e8a8b 0x158629f822d0ef2 0xc4c24f889907ad 0x60c0c0877b0cde) (w 0x1fcc2d4823f02f2 0x15142b0812103de 0x1ddc29f822d0eea 0x1c14094877f03da))) (q (q (w 0x158639b871f000e 0x1232320c9ed0a05 0x75c2ca88b10276 0x14a422b846b0ef6) (w 0x14fc11687790c7e 0x19342b345958786 0x181c3eb86408acf 0x149c22b84bf156a)) (q (w 0x14fc25180df0a52 0x19064c0898e8c7f 0x110c30387d71681 0x12fc22b88c10536) (w 0x1dec32089af0a52 0xf0c29444438786 0xd3c0b081ba8c83 0xf541698321071e)))))) (q (q (q (q (q (w 0x120c32083d7132a 0x1dd431f877d0886 0x38c21c81ed0a7e 0x1dfc1e181210ace) (w 0x1804224871f045a 0x38c2a3854f0ad6 0x15142ca81210ace 0x81410086b30786)) (q (w 0x14fc2b081ff0406 0x1cdc11686d70ee6 0x4a400387050e3e 0xd2c0d541618efe) (w 0xf545be89988357 0x19ba0f6c3b307ae 0x1dd405b84730626 0x112627281608887))) (q (q (w 0x1da2a2c22d11b9 0xb54169852d09ba 0xf544b6838d070a 0x81435983c30782) (w 0x27aa03bc77503fe 0x2a1216ac38d1596 0x8f42d488670156 0x1dec16a86910886)) (q (w 0x8b43ba85450a82 0x1c7c382814909f6 0x1cdc224877d00ee 0x1e0b08129000e) (w 0x152203bc03f08a9 0xc2c55740ab8862 0x72c0e485248253 0x5865088aa68293)))) (q (q (q (w 0x134211ec3111291 0xb5628085050682 0x127a185c61308d1 0x2032188c42b0622) (w 0x8f44404341882a 0x153c3008108847b 0x81c29d89e08213 0x1f7a221c7370f02)) (q (w 0x242439b84510232 0x126a224c00709e2 0x115c224817911ca 0x16b443f87d70a2e) (w 0x1cdc103853b0b56 0x14ec11682410efe 0x1f6a224c737040e 0x11243bd8241082a))) (q (q (w 0x14ec11684f1160a 0x1dfc39b8781040e 0x13fa224c777000e 0x106c1c9840304fe) (w 0x1bc0d382c108be 0x23448285170676 0x188c43f87d701da 0x16ac2d687d10c06)) (q (w 0x2c1412083dd0b52 0x1dcc3a684f10efa 0x81c29d822d0dae 0x1c3bf87370f02) (w 0x11243bc87770886 0x21d213fc00709ea 0xb0609e845102a6 0x9fa19dc4f50eed))))) (q (q (q (q (w 0xa2213fc00709d6 0x8b412242898602 0x2d9a20dc53f0727 0x16a420d844382f2) (w 0x1dfc29f822d0fd6 0x29041ea441b8e6e 0x1cdc29f8b4e8893 0x1346219825e88bf)) (q (w 0xe4e29f83930e6d 0x60c0c081c50ef5 0x117c2d4839302f2 0x106c382877f0eea) (w 0xe4e2758006838b 0xabc22441c5838a 0x1dd4144898f0766 0x106e003880b09ea))) (q (q (w 0xa263ba8289131d 0x2554224c3490575 0x26642918a490ff6 0x13d420d82890766) (w 0x1012144c00709e2 0x1fcc3e881f3123e 0x106e11682410b52 0xf0c31e89690a59)) (q (w 0x117e0ff82050d66 0x7c428084a70835 0x16a42d687f30fae 0x8b403e845f0482) (w 0x13c43be852f0e6e 0x1c27a8777082a 0x9fc0e282890ef6 0x26641ea41f18efe)))) (q (w 0x8b447e88388513 0x14b6090852f0837 0x1de427a880b0581 0xc0424e81790a5a) (w 0x1c4c781f10e0a 0x7143b8885b08be 0x160c73704fe 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,117660227911766),(5,1026919682631073927),(6,1026919682631073931),(7,79174099320848),(17,14630510679),(18,1139547611097497821),(19,1035947225669755014),(20,46525008311332839658598604233093816330),(21,133604085973038),(23,941344690761965702),(26,1693419988130340967),(33,114363102224523),(34,1032474637155697984122497769489),(39,127006949105834),(52,15906570445),(56,85837127663781805736271891),(57,1058472370632253579),(58,16616688732438838669006218255830958086),(59,129207784521867),(60,65289816507438526236926088),(69,299615645461923308780518637593),(70,13651113095330943262770),(77,918844286824349742),(84,1121528814205796553),(85,75264524651110567131840598),(92,9262120995),(97,11208310918),(98,11476746374),(99,102266796671155),(100,15234842758),(101,14905419600110310195234),(102,11342528646),(103,11610964102),(104,12147835014),(111,194621209362531),(114,2089335797133173826439968242941962),(116,139104932888783),(118,13651113095330943262802),(120,10846928735012546469894),(121,10847144907794660253702),(122,96768768680071),(125,127005875364010),(127,819750800968704134),(128,1035927981128999046),(132,487304290122605574901487157182466651111458),(133,126456052441258),(135,15637799081),(139,9298249004114326233178),(142,1441220607819079727),(145,2170465435547780508135207559380998),(146,4722884448507866341431),(147,10994520702001000833034),(148,1085492868750647441),(150,96768768712843),(151,129207784546474),(157,1802321),(158,8707921672960638042284),(159,128654538801323),(160,1053944578930204810),(162,95663820357678),(163,2028392006581302911773276692037642),(164,139104060121269),(176,9335137998564903846064),(191,13577348635934796931113),(199,2271877479334687806636249575604240),(200,8043744288724418265240),(209,1026940026012426440),(213,8892357585753643548848),(217,11289668611578937106450),(218,2312442300355490579888528234397714),(220,34760417753075723381891146),(221,1080994218401956012),(222,133053122248883),(226,963872581147607072),(231,1026935078142935185),(237,11437260581316103290899),(246,9335169527060830576793),(248,74962108643182386323570720),(253,12550848575),(260,11585118260682304167978),(265,15089999657227509891106),(267,73148424792895005734387924),(268,1139539913106366621),(281,15302516881),(282,1080977169931173935),(286,626470506366937860168507170961),(296,14942313105852063088706),(310,9335079443522672787663),(311,118211460325577),(312,121506236194840),(314,1139544858761240749),(317,70730646931632093517660294),(319,1135024766324490272),(321,13208332681419164295238),(323,38689574254271261716135983),(324,1139547061408858332),(326,1049465171377447046),(327,136904500281551),(328,14564319433),(334,517286693199637728055689100903967705489437),(338,38689906390261073732845630),(342,1085496717980573866),(343,1139539913509396685),(345,11806492736650054426656),(347,623994928667413969166757707983),(349,8634067138824709456076),(352,614091105974025502927643918368),(355,13318999609771288756258),(356,37783396492987540009639996),(362,931043344366755122988932988980),(377,1139547611231781084),(379,1661890391282286609),(383,1121528814205788361),(389,2515296122368525333366585419956258),(392,1085494517279621265),(396,2028466291749516060052333485178886),(400,125358889861273),(403,12470404365078758055954),(404,12470512453668838203410),(406,100949254004974105169363023),(409,14832812243),(413,117660025929814),(416,316949224232528776009104212016),(428,9187568545176204550346),(432,138554572284028),(457,136903560478806),(462,1099011914909589682),(475,1139544312226996437),(476,1139536064883155144),(480,136904500183197),(483,1139536064882999453),(485,4243165518152533098566),(495,194620672491619),(496,194621209395299),(497,16242262243),(498,76171292834334579537576138),(499,15705358563),(500,1859799),(501,130307833077937),(515,13208805619304965660710),(517,1085495618804785327),(519,1121528813668892873),(523,797232803033186448),(525,4722636731286102032416),(529,13282160193960348811304),(530,2434149150677748454006948261855266),(531,13282196226605859799080),(538,1117020816129196200),(539,1117024664621293736),(541,96723400612533925627543584),(542,299615645609533294565730410513),(545,117659488927793),(548,74055340518534861861535948),(559,626472621987045582787609862203),(562,563001634427650090),(563,626464155521392693811075334176),(564,13429788193594314162220),(569,139104932888784),(573,1135039063399416012),(574,9298240006267967209642),(575,1135037413930541228),(576,1117027414004408500),(601,626472622171585122908373622984),(602,9335137998015416795348),(604,9298244509318241714379),(605,15235178663),(609,9298240006267967611082),(611,2028384577127457100133599765872650),(612,2332724719933924086383570313297926),(615,13724918087124272185396),(616,8892380107599735521449),(617,4125806661722910743014263376384913609589063714),(624,9150688575525389566132),(625,1117027414004367540),(644,136904500183244),(655,16175005841),(662,32342270826313751695056928),(666,237503102304318),(673,14351864145614343323654),(675,14315123789751604543522),(676,963869287847886934),(677,163425616307353245215308726278),(678,15089733908562725388294),(679,15089887040847405711394),(680,129204361674891),(681,1914089222441615402),(682,188570405363762),(683,3547451),(684,2596457946921700691196017059119164),(685,1089970077414260850),(686,8633913946059842347066),(687,3547417),(689,3547421),(690,71333560152741101678542877),(692,11695686131284848214050),(693,3187043),(694,3186983),(695,12550455386),(696,103367400792108542938767439),(698,3219763),(699,14647165200672710262850),(701,4612194984015260000273),(702,1139547609687875765),(703,549957784193497929607120731413282958934050),(704,16175038609),(705,3481903),(706,3547439),(707,1103511116020621519),(708,2028384577732141402395546015252498),(709,9262121027),(710,16980418748),(711,119310971953353),(713,76473708765686172980248776),(716,3547447),(717,1139544311153205436),(718,3416379),(720,232760536037143350028504883242),(721,1121528814205984976),(722,1139543212648169648),(723,9262121061),(728,9335169527061367193780),(729,3547457),(730,126453099315302),(731,13208413754460270772294),(732,133050169081970),(733,233105055793214),(734,15052993570294320398402),(735,9335151511563212128460),(736,131950657454192),(737,34714232180086052712446159812967899255549307879458),(740,8892389116999087325389),(741,3514703),(742,3187027),(744,37783212016548400826384464),(746,1139547610761887961),(748,1745107),(750,9335151511563212128465),(751,3416411),(753,129205167054983),(754,3514715),(756,85771169087516),(757,128652122570858),(758,175930249535536),(761,626472924366164552817562976456),(763,4722911475605470642238),(764,264950301641537240492568870991),(770,3416427),(772,264948790558054204299589271594),(778,13577366650333038239821),(780,2535600816102142132265419658395682),(782,3023169),(783,4722789871818260496446),(785,3383667),(786,35063091988392191936053318),(787,3449203),(790,2535600817311215543840439949131810),(792,1544791853705740358),(795,100616991817774),(796,122408203798455938494070850),(801,9187325328253854843050),(803,1058471270986408136),(804,76473450479738995181469900),(807,1715941830799261728),(808,8486466158589753491595),(809,76473561182725833756418252),(810,819750794995089425),(811,1745104),(812,15235211402),(813,1400966),(814,11806492702015236603933),(817,38689574245281106435366974),(818,114852675792881974466011165),(834,83572145831960),(835,37783396497488938868670493),(851,14056963983500848717912),(867,11812593707),(868,1139544861982884040),(870,100064820248630),(872,102263843504186),(873,1062978719844114637),(874,113258959781966),(876,1135006073687965820),(878,119856029548634),(880,316950433158366405036788400176),(881,15369060486),(883,11843386218203490943024),(885,38690090862203210962714649),(889,4722789853673432547357),(891,136348703965304),(893,614092012926716688527107997874),(900,1139544862318100653),(904,100066095317046),(906,14315123789751940145186),(995,13758603409),(996,196819561537603),(997,125359158403281),(998,129207314800841),(999,576512433511071776),(1002,4722789855323505426464),(1003,3449209),(1004,9298244509318241452204),(1006,38690090862208706842853408),(1008,2596448045819939095722619451408464),(1009,1441214009541132305),(1011,12215238719),(1012,13872496542763753201752),(1013,227057741840446),(1014,74962293209726508034818248),(1015,4722911482202540408894),(1016,2040035),(1018,2028448957264014187371642338213922),(1019,3481959),(1020,316947410622438425180156444710),(1021,9335169527061367455956),(1022,1139544312226742453),(1023,1855553423341944936),(1024,36574286205933822939684914),(1025,76473745632148873740386504),(1026,1026940026280878283),(1027,1026940026280861894),(1028,2454451367624186462040841685164049),(1029,1859767),(1031,76473487157030168680571050),(1032,129205167055014),(1033,91277699689437103546294314),(1034,11806492730052984561696),(1035,235304079048766),(1036,576512433511129138),(1037,1080949679992578107),(1038,13960339527),(1039,12483739711),(1040,12483674175),(1041,12013617286),(1042,13893157009),(1043,4464621029226359152672),(1045,132503701938349),(1046,139104596893867),(1047,2629947),(1048,1139543212648366288),(1049,13960290457),(1050,16175005903),(1051,117657006293078),(1053,3481935),(1054,16175005897),(1055,3449143),(1056,1715941830933577760),(1057,3383643),(1058,3121499),(1059,1135026967227105375),(1060,138547727220860),(1061,102265118572602),(1062,1026942225773895887),(1063,139103523504335),(1064,230906032537662),(1065,139103523430553),(1066,139103523545288),(1067,1253439),(1069,1139528363737342043),(1070,125358554357967),(1071,9335169526511208620205),(1072,125908712865887),(1073,954875284611481734),(1075,3383607),(1076,4464634531777159331872),(1077,427872204525797408),(1079,16980418780),(1080,1139531116812337362),(1081,3449175),(1083,3088727),(1084,125359158263965),(1085,14765719633),(1086,26599578134329822517215302),(1087,3416445),(1089,2580791),(1090,68727194738743),(1091,1094504467595583658),(1092,2842967),(1093,118207701663768),(1094,9335079443522538569935),(1095,136353804197974),(1096,1135022013384884302),(1097,9187528005075795230806),(1098,72846488431799447537041440),(1099,1695949),(1101,8929260079443331440723),(1102,138548934582331),(1103,1035930179346415677),(1104,1089973374874959933),(1105,599233709292125307270466224332),(1106,1135035759427665981),(1107,13208413754460270542886),(1108,13651153631026661310546),(1109,102816149790859),(1110,74962293209726508034556072),(1111,132505715417264),(1112,3481969),(1113,1139539913106604205),(1114,309521584070648513799190675530),(1115,309521583996834513707028119632),(1116,127007553347719),(1117,139104060383445),(1118,11806492702014431297553),(1119,11745411121),(1121,3039553),(1122,136351858475181),(1123,833263249520951440),(1124,4612208486565859000352),(1125,8053899350),(1126,36574175471422336863428671),(1127,1085495068847669424),(1128,103674724075314193145249824),(1129,5111781311226231937892171847663784),(1130,7651246166),(1131,626470506182420868841535291536),(1132,38690238458685894813352028),(1133,1855553419382063136),(1135,4243179011357081337885),(1136,2028448957264014187361744988487686),(1137,29922832695026112912244742),(1139,3416435),(1140,8053997654),(1141,117660026028118),(1142,7651115062),(1143,1035945575932575878),(1144,37783101309053563100954672),(1145,13960339591),(1146,37783396492989189209940023),(1147,1053944579131490442),(1148,1441255793197826080),(1149,14497259677),(1151,563002184183398432),(1152,1441249196128059424),(1153,1085492868750647503),(1154,14020088512500852293692),(1155,13208332681418425950255),(1156,16242229475),(1157,134706416238771),(1158,3837386676580274069551),(1159,129207314825421),(1160,15772434571),(1162,129207314800838),(1163,13872528070709923864664),(1164,1139543212648317098),(1165,1661898635405033504),(1168,129205167063215),(1169,129207314809039),(1170,1855553419381964832),(1171,1139544862318485724),(1172,13651108582383788974135),(1173,76171182131347190535807180),(1174,170427993702438),(1175,9335079442422691348680),(1176,2028466290842674116885172300431366),(1178,3481963),(1179,139104060407989),(1180,11745444009),(1181,128655344132262),(1182,1414193508939948087),(1183,9262121006),(1184,1139544311086096586),(1185,990912328639324365),(1186,65977879126102),(1187,927843787483856943),(1189,132505110683753),(1190,9335137998015349260457),(1191,7895999193300715257942),(1192,9298248997517256466510),(1193,125359024177359),(1194,132505916866767),(1195,132502896590993),(1196,13872496541113814605912),(1197,131951059410991),(1198,14020088508102268911676),(1199,13577366650333239574576),(1200,3449191),(1201,1026942225773961416),(1202,1026942225639629000),(1203,1103507267595632840),(1204,16443474133),(1205,125358889951436),(1206,136904500256972),(1207,1026942225639669967),(1208,125359158419656),(1209,13872528070710125060121),(1211,13960339595),(1212,100949253964441708053258310),(1213,126456052441227),(1214,125908712800351),(1215,1117012568180719711),(1217,981897977726550111),(1218,132506453704913),(1219,981897980679020598),(1220,981897978665754648),(1221,1769677),(1222,136353804820632),(1223,119861130412127),(1224,125908444364895),(1225,963883579217068127),(1226,1802441),(1227,16980336841),(1228,9335169527061367455961),(1229,1053959974374162527),(1230,963883579619401744),(1231,963883581632667694),(1232,1080981572138434655),(1233,100065222320144),(1234,1860050425496617010),(1235,13624500358),(1236,981902376712265752),(1237,1080983771698561119),(1238,4722789855323505516586),(1239,139104597270716),(1240,4612231017210527285310),(1241,21270183513565901537836806884918157372),(1242,73148683047312037668110543),(1243,4746653365566915466453483746058440),(1244,139104597278893),(1245,1441220604396306461),(1246,13356005721448725102666),(1247,1121528813870252208),(1248,931027632500442595834974421024),(1249,76473745654662473696542925),(1250,134702725243050),(1251,287236849347507371761057022026),(1252,1139539913509281994),(1253,3357703786016606339142),(1254,8892389114798990287048),(1255,284758551638698843234070356047),(1256,228707009282110),(1257,37783396492988639789695036),(1258,38690238436163497690366014),(1259,16174932170),(1260,16174932166),(1261,3514711),(1262,9298248963432396005392),(1265,8707921672962785788108),(1266,4722789855323438333994),(1267,13577744960948678787176),(1268,563001634427633696),(1269,139103523504328),(1270,1802329),(1271,1058466323251216591),(1272,579425459663930110651060027592),(1273,139104597410005),(1274,139104530301141),(1275,100616992014382),(1276,1089991520709894349),(1277,1085497266528559277),(1278,9298240006267967471818),(1279,100615515619352),(1280,13577380161131920351249),(1281,284758853980834210783664201807),(1282,38689795660247137822048288),(1283,1139543212648267957),(1284,1693419988130340905),(1285,132506453770452),(1286,11678228543),(1287,114852565094406983399596124),(1288,132506990485680),(1289,1540279456911450119),(1290,11745443879),(1291,132506453770455),(1292,1085496717980950733),(1293,1139543212648243401),(1294,170436315299895),(1295,238056280408119),(1296,1090000317138518221),(1297,119861331804371),(1298,8670987639222433071242),(1299,8929215044004330766538),(1300,1441220607819079721),(1301,1035927981598785670),(1302,15089945614031377539106),(1303,12765628835850359627855),(1304,1085495067505197165),(1305,1121521666105155791),(1306,139104396075209),(1307,8929070911221921120426),(1308,13208413748962376736809),(1309,16980336848),(1310,1085495067505434827),(1311,1139544860908757171),(1312,9335137998015148269772),(1313,1026942225102381201),(1314,1135026967362044060),(1315,103916332564659),(1316,9335169527061703000269),(1317,626472622208523650349258932401),(1318,1540294300586934359),(1319,12618090910408166268998),(1320,37783396492985339241529376),(1321,3394610784962907553862),(1322,8634058125577939419274),(1323,102816552108086),(1324,614092012594657280801826586802),(1325,8670987648019868237962),(1326,1053962173465280650),(1327,963870387493060671),(1328,936858134101762188),(1329,109413622153383),(1330,139102986313901),(1331,13577871061738244931632),(1332,9150670557827942441133),(1333,576490992094724128),(1334,8634112156677162000518),(1335,3505147116621949804569),(1336,8633913996643820191879),(1337,11745181830),(1338,1139547611231781052),(1340,1441214009541074961),(1341,8486321992267675230262),(1342,111829918476942290041921591),(1343,129206173646957),(1344,1878064824006098994),(1345,38689094494803559316799526),(1346,1396179110363324454),(1347,15369633904),(1348,12282052694),(1350,125358822776989),(1351,9335151511563211866284),(1352,1139513522210095274),(1353,138553096478876),(1354,127005338452103),(1355,71032730812578761746538634),(1356,9150548930945954291766),(1357,127005405601927),(1358,125359090770065),(1359,125358554357905),(1360,11812593799),(1361,111225898316026438285582384),(1362,13577348635934797389871),(1363,1139540463399272636),(1364,1139547610761617589),(1365,1085492869287575764),(1366,1139544862318485692),(1368,1139544860908757149),(1369,1117024664621359272),(1370,13355929156955920621615),(1371,139104060145757),(1372,13893189777),(1373,1080994218401956011),(1374,9150422813659485626426),(1375,9150404799260976144438),(1376,9150269683578593550423),(1377,1080981022584717456),(1378,96768767647783),(1379,76473561182725833286451372),(1380,129204428857483),(1381,132506453614745),(1382,1053962173465305226),(1383,117659958689855),(1384,125358755676364),(1385,9335156008563756302517),(1386,10268786742),(1387,4243179011357081313305),(1388,128657693180107),(1389,8892375604000107913361),(1390,129207314800785),(1391,4612208486565858770973),(1392,623977999130502729160869543965),(1393,100063612026934),(1394,13208386729564038815782),(1395,119859250954375),(1396,130305752514731),(1397,8633913992795529773191),(1398,13208337187767973437478),(1399,981899631557959818),(1400,16175112368),(1401,9298194954321929101383),(1402,8486466158037581258886),(1403,761937),(1405,9298276032309361516649),(1406,12282355850),(1407,66196326490280453752537226),(1408,8412526041763293757574),(1409,1116991675178483832),(1410,9298249001915302977622),(1411,13355924648408021327914),(1412,100616991588398),(1413,13651113095330339184727),(1414,76473708765689468830515373),(1415,1026942225639727261),(1416,1135043461781430389),(1417,76171477310752275358351477),(1418,1062978719843836079),(1419,124806650757288),(1420,9298249016208954138736),(1421,13872528070710125273191),(1422,15680295474736128458800),(1423,12618117945200271351833),(1424,9298240006267967234218),(1425,1396179110564683831),(1426,8412710712440176369864),(1427,1053941280395296874),(1428,8412526040113959207050),(1429,8486430115490425069607),(1430,102266259095598),(1431,8486484121854260568154),(1432,8633913996085943459883),(1433,68915413320611902946066448),(1434,1035926881885814886),(1435,9150620988537844391975),(1436,1085495067438088337),(1437,1909594969065898043),(1438,316949224232551298953835307040),(1441,11807051242930184871984),(1442,16644964481),(1443,9150688561780017922200),(1444,8117544790661948219532),(1445,9335016375533689962582),(1446,1914089222441812010),(1447,227057741840443),(1448,37783101309056862575353898),(1449,8892294512816187367510),(1450,11745443889),(1451,14497210513),(1452,1026939476323311761),(1453,125358822367377),(1454,125354862911633),(1456,226507784413232),(1457,70730646931628243549544618),(1459,117659556765782),(1460,563013179299782688),(1461,117653515804689),(1462,127005405601961),(1463,1026941125456920729),(1464,1067482319001608397),(1467,1950129011556843552),(1468,125359091187865),(1471,9187564041576107286704),(1472,16711909589),(1473,136905372762332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3640aa84e11059 0x1de4405813d08a2 0xb043bd81830a5a 0x1dc4278885b08be) (w 0x71413f80070e6e 0xa220f8c1f10e0a 0x1c0f883b309e2 0x25dc15e41f184fe)) (q (w 0x11ac23a830105ce 0x1f8c30e8aa28513 0x19ba160c52f031a 0xa243bd82c10466) (w 0x1c3ba84f50eee 0x7144c781f108ae 0x2702119c77f04fe 0x183430385b30fae))) (q (q (w 0xdbc173829b087e 0x5d2144c30112aa 0xd141e9849503be 0xf7414482bb1146) (w 0x8b423584750ef2 0x7c422b877f0e6e 0x1ddc278877d0766 0x1c13f823309ea)) (q (w 0x110c48d8aa28583 0x13d43bb82c10ef6 0x14bc0038737045a 0x7c422b877f038a) (w 0x1ddc1ee82888583 0x26bc2d988f88513 0x228c55a83490c1a 0x1ddc14483dd0576)))) (q (q (q (w 0x1de427884f50efa 0x1cdc116846b08ea 0x1dfc0e2852f000e 0x8cc1d981f108ae) (w 0x8ce160870504fe 0x1cdc19d822d1679 0x1dfc0e2852f000e 0x8cc3bd81f108ae)) (q (w 0x1c27582c10e0a 0x7c64b683d4838b 0x19bc1c380b70d21 0x1dd42c083d51416) (w 0x8b44e988ea8467 0x9fe0038737040e 0xa261de89850781 0xe9413f83930efd))) (q (q (w 0x9fe3c081c50466 0xc3405988330d21 0x8cc1e188550d66 0x8ce0e2827f0eea) (w 0x1a4404a80b30d65 0x19bc54e827f9512 0x1c0e2877516d6 0x13c4482877c8583)) (q (w 0x81c2f685ab10fe 0xcee1d280070e6e 0x1a443378a9f1065 0x1acc12f80b3016a) (w 0x1dd41da83af0762 0x60c5b387048693 0x13ac3bf833b02f2 0x8cc3bd80070582))))) (q (q (q (q (w 0x24403342338f02 0xe4e58e85ae8677 0x19bc221c30f1065 0x1acc05980b50d22) (w 0x8cc16083c310aa 0x1aca119c1c50eea 0xbe405a898f0132 0x1dd454e83210cde)) (q (w 0x9fe13f83d507ae 0xef40568a61100d 0x19bc359830316ae 0x1f434880b70166) (w 0x8cc13f8349131e 0x2b60e280070eea 0x71636084c10d89 0x8ce124824d06c9))) (q (q (w 0x3840b481750289 0x15a410d416982f2 0x9fe10a86b08437 0x5ca160c265120d) (w 0x16a445e41f783ee 0x3459443498fd6 0x97c23a852888bf 0x8543df43c7878e)) (q (w 0x150c307452d8d7e 0xb7616e83988a8b 0x13fa2b0c0550d61 0x14b227fc3f507e2) (w 0x2cca2b3c241102a 0x81433045698016 0x14fc0c187ce8b2b 0x181e0758aec8c07)))) (q (q (q (w 0x1da2306c2650811 0x19fa309c76708b2 0x17a231ec76f00aa 0x1fd231fc00d0016) (w 0x19063c186db0e9e 0x117a326c4590ba1 0x1bbe08a86db82a6 0x1d1a387c0eb15c9)) (q (w 0x1f4639f87431636 0x1f4e3a381210f6d 0x1f6e3b481850cd9 0x1f7e006800b0db9) (w 0x1f7a3f2c2650f55 0x19cc2b447df8f0a 0x1dfc58285188ad3 0x11ac09e47f38f02))) (q (q (w 0x1d2409087b8827b 0x9d613a8a8e901b 0x1122414c4150bed 0x149c29484e308f2) (w 0x11e61588a248893 0x18fa416c45913a9 0x13ac2d8463f8d72 0x20e602088ee8b63)) (q (w 0x170420a822d0bed 0x21662da86f70da2 0x219633e80550ed9 0x222a436c2cd15b1) (w 0x1f44ff487580fe 0x7ce11681f29103 0x7ba0fac22d03e9 0xf344bc41ef845a)))))) (q (q (q (q (q (w 0x22662a08a009117 0x20522e4c25b0b91 0x14f455148158a82 0x22f611888bc9183) (w 0x194a456caf11159 0xfc421246538776 0x109606c8b0c87e3 0x51a263c0bd098d)) (q (w 0x8b42d04147817a 0x237612a8b7e8b43 0xc2a301c2370c05 0x8b44f2430b87e6) (w 0x239611b890c87e7 0x1d23e7c22f0f9d 0x8b44d64075817e 0xa76116829c91d7))) (q (q (w 0x170a16ec3cd05b9 0x95c56545c38a82 0x23e61168b2291df 0x28ba40ac2311029) (w 0x135c32948fd879a 0x243629f88bc8ca7 0x1b823e7c53f0f9d 0x2bc40d546e18a72)) (q (w 0x244e04080c48357 0x2b4a48dc15708bd 0x3741dc85271492 0xf6432b838e923b) (w 0x24ce4c68315123f 0x1ab239bcabd0e6d 0xf524a4c739075a 0x282a4bac3bd1692)))) (q (q (q (w 0x247a4bcc3d5070e 0x9943c3458f8b1e 0xf624c0c363149a 0x8cc3a6458f8b1e) (w 0x27060af847c935b 0x277e3bb83790d31 0x24a469c8d31159 0x1fd2017c3d9005e)) (q (w 0x117a3fac6e50ea6 0x31423e49e18256 0x16d441385c088fb 0x27fe0c1816c93cb) (w 0x14aa500c1371641 0x25c2f4452b88ae 0x25403e8680945f 0x29de04e86f694c3))) (q (q (w 0x1daa545c0950ded 0x8c41a44aa384ca 0xd8c55187ac8693 0x12cc12f4aa3949a) (w 0xbee12c82fb0967 0x4f2237c46f14d1 0x28fa0aac91902aa 0x240c17441c7838e)) (q (w 0x28fe1ee8b069207 0x2422534c2a912d9 0xac448a8a2504f2 0xd6c3124a258012) (w 0x9e448a435786ae 0x5dc08889e086b7 0xf343b2462582ea 0x11c436449e18f0e))))) (q (q (q (q (w 0xf343b44aaf84a6 0xf343384ab58f16 0x25441e681169597 0x14cc57086ac822f) (w 0x2b4e04f86e292a3 0x25464a8889d1191 0x14cc29784151409 0x2b8642a83d295b3)) (q (w 0x9043f185950cd1 0x3640af84488b2b 0xaec19587fb0376 0x14cc4a844498766) (w 0xb9c45889e68fc7 0x22d43f4829b0c76 0x105422c852f06de 0x2c4422c87e08fd3))) (q (q (w 0x105429787970f4e 0x57c24089ae8fc3 0x22d61d9899901b2 0x266445a89b50375) (w 0x13c44a989f90766 0x13ac27b83b310de 0x9641678a26916b 0x26d604f899292a3)) (q (w 0x26d2045c08b0d1d 0x1db245ac081116a 0x22d24f3c77f079e 0x13043f448b589ee) (w 0x1bdc2f585b50b72 0xadc04088490b82 0x27c2788909116a 0xd5c35347e987aa)))) (q (q (q (w 0x116428a841507ba 0x17ac2da85b90982 0x21242e088370dee 0xadc040809f0a5e) (w 0xe942788909116a 0x2044da84f70fd2 0x1d94045876c856f 0x13dc15b408b879e)) (q (w 0x20441c42b789d6 0xd5c0118a8886af 0x16521abc4f7056e 0x263a2cac5330a5e) (w 0xade15b835709ee 0x12ca013c02705d1 0xc041c0837d06fe 0x1a9e09b819c86af))) (q (q (w 0xc0404080271069 0xfec24c4027856e 0x13dc01342b787f2 0x263c04089b4804f) (w 0xf3439c4027804e 0xf343b747e98e6a 0x13dc01348b58f22 0x1c0c1e68706804f)) (q (w 0x26d6565866c8e07 0x27e635883cd0d69 0xe044b582d31331 0x9a576c3d51597) (w 0x210428b402789ea 0x2692420c5330a5e 0x140c4878633062e 0x243e297836f12d6))))))) (q (q (q (q (q (q (w 0x11224a1c9430575 0x1a64c287fb00d2 0x16cc3eb843b0a01 0x14cc29786210c36) (w 0x1e543f0879a8877 0xbe4329885c8893 0x1e8c12f461b8602 0x1932310c38106fe)) (q (w 0x2c443ca8797082a 0x19363cd87a70f46 0x1f86297836f0a05 0x23623fdc21512b9) (w 0x45c34348d98a5e 0x1d22343c533116a 0x269644e82150142 0x1a1a57cc0b50cbd))) (q (q (w 0x2544c146878166 0xdbc041868713f2 0x21a2343c3831312 0x2c4435c82150166) (w 0x1e22586c5330f4e 0x184c22c8b1d879a 0x2c743b34613956a 0xdae1b583d8963b)) (q (w 0x2c8612c832f0575 0x263c591c97107ad 0x264a1b5c36b1322 0x634045499380f6) (w 0x2c8e4c88b228117 0x1a3a594c3cf0edd 0x2dc3304b3386f2 0x15ec3c64b3d8166)))) (q (q (q (w 0x13044ee8b190f6a 0x105446c41c5838a 0x14b435e86bb08b2 0x14cc0e288c9042a) (w 0x68e0d183d8838b 0xdac1ec836905d1 0x1e2c1d681c486d3 0x19e405a86bf0f7e)) (q (w 0x21b41734b3f8d7e 0x2be657c868090db 0x2d0633c80b70d39 0x277433f8adf0cc1) (w 0x33c23e49dd8a66 0xda443081a288fb 0xe7c17341a386d6 0x68e0d1836b07ae))) (q (q (w 0xda64c780831305 0xdae3b583cd0f19 0x263c1e6c37f07b1 0x68c13789838346) (w 0x260c0d188330b1e 0x23c60c688f08b1f 0x23224c1c9dd0cf9 0x2b624eec2150982)) (q (w 0x32423e4ad9831a 0xf361e681a288fb 0x1ac2594cb290f01 0x1325a4c6b3079e) (w 0x56e033806d02b6 0x118423184210fe9 0x115c44a89a112b2 0x21fc3eb851b0a0a))))) (q (q (q (q (w 0x132c26685ab0b5a 0x2cc43489bb07ea 0xf64276827106de 0x9f4299852f1066) (w 0x2d241d289e70346 0x26941e6858f076a 0xf3459483b51692 0x1daa3fac3d70b1e)) (q (w 0xf62434c77d079e 0x241432587d70fc2 0xe941da8b49042a 0xf344f384c10b1e) (w 0x2ca43fa886907ae 0x163c0d18997079a 0x192e10a8840879b 0xf342c7839f05c9))) (q (q (w 0x68c1ec828b132a 0x1c7c1e7871c8347 0xf3c34842e5804e 0x13a44c7439f8d1e) (w 0xf3c56b8734879b 0x163e1728027000e 0x126408a81530d4d 0x298a353c49d08a2)) (q (w 0x1f8647b814101a6 0x1de43bd87fb0f01 0x218459247f58d66 0xf5c1c48381131e) (w 0x2c8a3fdc1a307b2 0x68c1ec83890702 0xf5c3fd886d0347 0x1fec49181a29083)))) (q (q (q (w 0x14cc56f41a39082 0x184c20a85d08ff7 0x17460d182ed156a 0x1fc4c480b10ff5) (w 0x27e42e88313136a 0x215443c88b5022e 0x25fc0d183a512fa 0x263c27989e109de)) (q (w 0x68c1768ad88ba3 0x2106013897a8c27 0xda4420843d0e05 0xc341878ab5136a) (w 0x25fc27989e10ba2 0x9c4c38b1d131e 0x10f64c784e90346 0xbb40c6839314f1))) (q (q (w 0x2cc32543938346 0x192e1c183d48ba3 0xf5455a836f116d 0x263c0d182ed142e) (w 0x2bb445a897f12fa 0x68c27784f313c2 0x10f44be8b1d131e 0x1ea221ec98f09d2)) (q (w 0x2cfc3de47038c26 0x68c21e83030602 0xe4c0e287b69083 0x260c0c68a0515f6) (w 0x14cc2978b3d1082 0x10f4181830105da 0x1c0c3db41c58346 0x6345028afb0726)))))) (q (q (q (q (q (w 0x68c17685330a5e 0x11243104703816e 0xbb41b7837d12d6 0x68c18084f305f2) (w 0x194c437885c8893 0x18860d1830105f2 0x23ea309c0b70c25 0x15ec4d486b30642)) (q (w 0x8c3b888610726 0x21b604e85c08af7 0xbe44b5887907a9 0x210245bc1a305fa) (w 0x1e6c4b588b7109e 0x68c21e830105f2 0x9c2420c4f309de 0x193445b81c500fe))) (q (q (w 0xbb422483d5074a 0x13bc0d1843d0602 0x2d450241c589e6 0xf0c31f8415031a) (w 0x36c3d187950ce6 0x213c1ea80dd01ae 0xc0c17685330a5e 0x21bc4b544498346)) (q (w 0x68c17c844907a2 0x13cc21e8841038a 0x68c1768808838b 0x19364b5884e8893) (w 0x26ac3bc82f90af5 0x2174181866f0602 0x68c011843d10c2 0x20260e288470af7)))) (q (q (q (w 0x21542df834d109d 0x714430885d1012 0x10f417e830105f2 0xbdc4af41c58346) (w 0xbde0c681a305da 0x712404c1351455 0x21e4147484189d2 0x15ea45bc1a305fa)) (q (w 0x21542f9457b9082 0x2104430857b0f02 0xbe418082fd038a 0x7160d18023087a) (w 0x68c1868971142d 0x15ee05a87fa887b 0xed454f86bf0cf2 0x21060d183a5075e))) (q (q (w 0xe941da857b0d71 0xf541b389428af7 0x1ef458c884106cf 0x13bc0e281a3087a) (w 0xebc1958942887b 0x68c21e87bf130a 0x230c122443d838a 0x1a5c18b80b701da)) (q (w 0x19cc2bd864b1286 0x2c443ca831302f2 0x1e9c3cd8af10f3e 0x13bc279843d0f2e) (w 0x7140d185330a5e 0x1ed41c9869e81db 0x634334443d8cf6 0x22c428b895f040e))))) (q (q (q (q (w 0x140c31a863b10fe 0x68c176852f0982 0xe4c350457b88b2 0x15ee2bd867d0c6b) (w 0x9c43818b3d1305 0xebc1da8a9f00fe 0xd9c0e281a3074a 0x13bc07681c50346)) (q (w 0x20c37140ed89e6 0x3b60e280ed013e 0xcc41958acb00d1 0x3b41d9886f1286) (w 0x68a034c1c50346 0x27c2e040ed909a 0xcae0d183010106 0x17ac3428393001d))) (q (q (w 0xcac18180831092 0x3b40d1864b013e 0xbe432681c500d2 0x29b2076c1a300d2) (w 0x112438580a10106 0x156c279879507ba 0x1e5c3cd867309de 0x35c06d87a30e4a)) (q (w 0xc0418180ed01ba 0x7140d1802700d2 0x854478406989d2 0x2a7c4d0899d01db) (w 0x266c4c88b29130a 0xe9403482ed1692 0xed41d783b30346 0x97a198c1c50657)))) (q (q (q (w 0x3b435c43678f36 0x11263cb86730f4e 0xc0c17e8367109a 0xebc1da83310602) (w 0xbb41d282d10766 0x1cd2198c1c50346 0x27c4c9463b91ea 0x26541ea8345071e)) (q (w 0x1a40e281a31286 0x740bb46e38662 0xbf408c81210056 0x287452c402b8346) (w 0x20fc4a984ed069a 0x82c01581f30b3e 0x28404c87430d7e 0x1cac3cd8533065e))) (q (q (w 0x27c2e087b3004e 0xd9c03482db1122 0xc040e282f905fa 0x1d0a0f9c1a30dc6) (w 0x1eec47a820b8142 0xb6c0e2889103e6 0x1cac3de80690ef6 0x68c3718301004e)) (q (w 0x20040d6820a83e7 0x18842df87bb097e 0x1dec3de872b03e6 0xcc403481c5004e) (w 0x68c371830105f2 0x82e47a874083e7 0x1b8c181843d0af6 0x1a400381f30346)))))))) (q (q (q (q (q (q (q (w 0x13b4381459f804e 0xbda310c6770d36 0xbde32f8681016a 0x19a4007802b11fd) (w 0x26417b8393167a 0xae04f81a30606 0x188217bc3930d2d 0x7cc0d183030056)) (q (w 0x2dba015c1c50dc6 0x8fa310c1a305f2 0x634103895f0c3a 0x68c17685330a5e) (w 0x71403d8ad28c3b 0x1b8c0e2802b0c42 0x2af447a843c8057 0x68c37183030b3e))) (q (q (w 0x9c034800703e6 0x2a642bd87288b3f 0x1a4013859f087a 0x7cc0d186e30606) (w 0x1874368443d8056 0x68c181807b001e 0x82c3da457b813e 0x7cc37181c50af6)) (q (w 0x82e0138069000e 0x10f4105872516f1 0x68c37182f9004e 0x7ca015c02b0662) (w 0xac33e87b70c6a 0x1ec0d186e30606 0x71404f802b0dee 0x6b427687c28057)))) (q (q (q (w 0x63438180b710d6 0x1d24181867f03e6 0xac39886e30346 0x1ec01586a3004e) (w 0x71404f802b1092 0x2172015c1c50142 0xac43785bf12d2 0xcc437182f90602)) (q (w 0x25c4590402b8346 0x68c186898503e7 0x82e0348991038a 0x267454f83af1641) (w 0x68c10589a10726 0x1a44c8899b038a 0x163c04c86b08417 0xe7c594820b10d2))) (q (q (w 0x1a400383cf038a 0x21341474069804e 0xc0401581c50f36 0x79c287420b8346) (w 0x37406b83fd07f2 0x9c1e883af10ba 0x1a40d1802b038a 0x19cc17b87a683cf)) (q (w 0x82c0f3828f0f2e 0xac0d180690606 0x21a2034c1c50142 0x79e5a4858f09ca) (w 0x25b41ac82d305e5 0x68c4a183d50742 0x1a41d9802b10de 0xbf42f9428f838a))))) (q (q (q (q (w 0x21bc0d182f90602 0xa3c0e283b30056 0xcac1ea406980d2 0x714034802b071a) (w 0x82c2248952851f 0xecc1da828f0606 0x1a41c683d5074a 0x68c17681c50056)) (q (w 0x1a6277898e8057 0x2dc4fc8a431369 0x1a408b88c90166 0xe940d18533040e) (w 0x25fc3f4897d116a 0x1c276808a838b 0x13bc4d0899d167a 0x68c0138985153e))) (q (q (w 0x22e1da83af04e2 0x22e04584ef1321 0x1ef43df8b191081 0x82e0d183af130a) (w 0x11442278083134d 0x21a2147c02b07d2 0xa3a17bcb490b1e 0x16bc0c688b114ce)) (q (w 0x82c59e85951306 0x68c176852f153e 0xebc1da8271074a 0x1ae405987e28417) (w 0xbdc10587a71622 0x7141da83a50116 0xf3c31d408b84e2 0x2ca400389e710d2)))) (q (q (q (w 0x79a0e2c02705ca 0x22c1e683b509d2 0x2dc4da408b84e2 0xdbc1be8a51153e) (w 0x25f44c781a30a66 0x25fc45a820707aa 0x22c4c4806906d6 0x79e4c784e90fd2)) (q (w 0x2cac08c8177133d 0xf3c01384ed11fe 0xb940598a6f01c2 0x1cd459480991692) (w 0x79c2778007079e 0x82e277839f004e 0x1ab43a289a514a1 0x9c629988ff0e8e))) (q (q (w 0x1b143a488df0f85 0x2cf408c82710e62 0x201454f82d308a6 0x2641b7837d12d6) (w 0x79c01581a307aa 0x9c10581c50116 0xdbc04c8b0c838b 0x82c0e287a307aa)) (q (w 0xf520e2c08b03ce 0x130434b802b121e 0x9c34481ad0d42 0xe7c351868b0d3e) (w 0x22c0f3820b038a 0x9c651081f0838b 0x2642147c02b09d2 0x714105828f09d2)))))) (q (q (q (q (q (w 0x1a2045c08b03ce 0x27e2034c08b0142 0x2ad418688790ba2 0x278c22b88d9082a) (w 0xb4427983e913c2 0x263c01581a3074a 0x1a1c4c741c592fa 0x25fc08b81c507aa)) (q (w 0x28403488b51312 0x2841e640698116 0x27ba034c08b00d2 0x24ac1fb8647065e) (w 0x9c27780070046 0xbf418082f90056 0x11f2045c1a300d2 0xf542618083056a))) (q (q (w 0x25ac0d183010056 0x218a08bc1a305f2 0xfec22782b50106 0xac1f4811704ba) (w 0x68c03482fd05f2 0x9c0118007022f 0x27c1ad847c838b 0x22c0e2892b1212)) (q (w 0x1a418082f90056 0x184c474408b8346 0x1a444d5866f11aa 0xc0c18084a309de) (w 0x71601181a300d2 0x1acc05883ad0ff5 0x1a443bf8b05012e 0x19bc4238771038a)))) (q (q (q (w 0x22c01181170606 0x29aa0e2c1a300d2 0x280404d818501d6 0x22dc46586b30162) (w 0x19bc0e284fb0fe2 0x1dd4348871f1356 0x9c2978023022e 0x22c17e830305f2)) (q (w 0xac03481a30602 0x263a034c08b0142 0x1a2045c06900fe 0x27c04540b180fe) (w 0x61603d8068822f 0xf3c0c281170da9 0x28401380b1000e 0x27423e408b8116))) (q (q (w 0x9c03d80b1000e 0x22c180802b00d2 0x1ec23e40b18346 0x8c0c2c09f022f) (w 0x1a404583010162 0x68a034c02b0346 0xda2045c06915da 0x263c01583e91222)) (q (w 0x249c26b89848163 0xac1d9886f0346 0x291c25e41c580d2 0xcbc4a08447135e) (w 0x13941c789f509ae 0x13bc4ca83d50142 0xac05883b3004e 0x21bc04541e780d2))))) (q (q (q (q (w 0x2c40f380690766 0x23e4441893c8117 0xf3c0ff87350417 0x2841a68007135e) (w 0x28844ca83d504be 0x9c04582e510d2 0xac05883b310de 0x2722045c1e700d2)) (q (w 0x21c44028aaf096e 0x26541ea8ac3062a 0x68c0e281e7153a 0xac05883b310de) (w 0x9c40f641c580d2 0x21bc0e2808b0c96 0xac03480b10766 0x1acc05a843a8117))) (q (q (w 0x149c20a82210912 0x135c46a88e908ae 0x19bc42e885513ea 0x13bc3ba89ab000e) (w 0xbb4013852f0946 0xbf4181830100d2 0x9e01181a30116 0x114415a81f90149)) (q (w 0xff41fd8525089e 0xf441e1884f07ee 0xac04580690346 0x68c17c864c814b) (w 0x1a4052808b10de 0xbf43ba89ea814b 0x294034808b0346 0x63437340b18046)))) (q (q (q (w 0x28cc4cc845714f2 0x215442d86910162 0x1dd43b889ab0cde 0x14bc0118027014a) (w 0xc0c180806905da 0x8e0d1808b05fa 0x840cf81751449 0x89c48a80d501a2)) (q (w 0x21742c3832f135e 0x22cc04f886f0142 0xac41d980990746 0x22c18083030046) (w 0x860d1802b00d2 0x1ab2011cb3d15f1 0x1faa013c68b0166 0x23f43c8402b8042))) (q (q (w 0x1ef2034c7b90ede 0xaca045c5370a72 0x844f440a5845a 0x1a4c05986b48163) (w 0x71641e88788347 0x7620f3c0211365 0x211447e40e781ce 0x845a741ed92ba)) (q (w 0xa3e20a889884e3 0x1db2159c30f07b1 0x14fc3c742e58a7e 0xcae0bc8af085ef) (w 0x2842197c1990621 0x2d4338433188d6 0xd6e0c1823e86b3 0x1f521b4c37f10a9))))))) (q (q (q (q (q (q (w 0x14fc3e2436b8042 0x9fc3b7437d8a76 0xe4e29d863c84ff 0x199a1cfc53b0f21) (w 0x3d21d0c67501d6 0x2c58043cd832e 0x10ee1c183d8879f 0x3121b0c53b06c1)) (q (w 0x3ac395443d826a 0x8442844478f56 0x122629f88648893 0x91225bc0210f9d) (w 0x8430f452f96aa 0x15ee2358aa68a67 0xe621aec02106b9 0x841cb43998042))) (q (q (w 0xe560108394872f 0xd921b1c02106c5 0x841af43658042 0xe6e010839a86bf) (w 0x156216fc02105bd 0x844d845598042 0x163e01088188b0f 0x14d22cac0210fdd)) (q (w 0x844e845358042 0x16be01088168b3f 0x271a2ddc0210b75 0x8437545bf8042) (w 0xfce01083f28ba3 0x51214ec0210539 0x8430441458042 0x119601084648c13)))) (q (q (q (w 0xa92309c0210ff1 0x8437942a58042 0x187e01089d48c3b 0x274a310c0211659) (w 0x842d046358042 0x18ee0108b3a8b43 0xa1a31ec02116a1 0x8437042878042)) (q (w 0x192e0108a828c8f 0x23aa0b4c02102d1 0x84119464d8042 0x180e01086028467) (w 0x20a2092c0210249 0x8441646878042 0x1b8e01089808dc3 0x17da373c02110b1))) (q (q (w 0x844d645f78042 0xd2601083488dd7 0xd02379c0211545 0x8423343418042) (w 0x14402983188043 0x23f218cc32d05e2 0x294c18c85c50bbe 0x1bc43ce82a104ca)) (q (w 0x1dac4bb8acc8633 0x19ec47487ad0632 0x20c456d87b509ce 0x1e3413e830d085e) (w 0x1e7c1d988550776 0xb3c2ea431989f6 0x17164e1896c88cf 0x147428782b3118d))))) (q (q (q (q (w 0x57421783890632 0x14ec3e14319874a 0x2a44aa83190e07 0xc043cf838911ba) (w 0x25b42858a3c8e17 0x2154381450b8602 0x1c2c173850b12aa 0xf4a385c3010f3e)) (q (w 0xe2446e80a90632 0x1e7c57040a98f3e 0x1e7c05488550b8a 0x2e044c240a98e06) (w 0xc66186879f10f2 0x43402a86250289 0x143c0e4855b044e 0x148c293849108ee))) (q (q (w 0x156e3b5879f0a62 0x1542e2c1730289 0x215426d855a8c4b 0xc4c33d830d0e16) (w 0xc643cf8985070a 0xd8a054c7030152 0x14ec3c0431993b6 0x1ec4318835c8ab7)) (q (w 0x14ec398463195e6 0x14c42aa835e8e07 0x1c2e29d87b08aab 0x1e9a3e7c3f71309) (w 0x14ec3b747a78a76 0x1f8e27280a88fab 0xf623f4c53b0f71 0x5441f847eb892e)))) (q (q (q (w 0xf620a8c48f091a 0x4e407d43f18356 0x1fe623b89fa8fdf 0x1fee03d80950b71) (w 0x2ba400c07b0b71 0x6ac1eb406180c2 0x8b40fd8744815f 0x205e0158644900b)) (q (w 0xacc33d48198a36 0x2154360838b016a 0x170a414c79f0786 0x14d401585b30c8a) (w 0x20b629d822d040e 0x20b4420c0970e89 0xe9437887590f3a 0x1eec414827d0f86))) (q (q (w 0x2d4360887911de 0xa6c26146f18f3e 0x9942e587b505be 0x20143d685af0c8e) (w 0x13ac3f884e711d2 0xbf43b586f10f82 0x1f0c29d883305da 0x23bc3dd818d1052)) (q (w 0x1e7c05a86c110f2 0x29fc33244c38cf6 0x20143da802b0c8a 0x1e3403e81ed0e8a) (w 0x27c020803f013a 0x1b0410a853b074a 0x200441487c30ff6 0xf419d8b5683db)))))) (q (q (q (q (q (w 0x7b43b583031002 0x2d7436041ed8986 0x199601585a88677 0x1c4c11886f1847e) (w 0xb5c24e81790332 0xf643608321042a 0x7b43dd831316ba 0x20a43e1853b0986)) (q (w 0x1e7c54e41ed8f3e 0x1fec36041ed83da 0x7b60f6867b016a 0x1932261c22d1081) (w 0x16e400e81710232 0x2cc36080970e8a 0x8ec0bc81ed0d3e 0x6ac0e241718472))) (q (q (w 0x1eec11dc3130b02 0x5e40b887130306 0x1b0405b867b0f3e 0x5c60f6869f0166) (w 0xac2d485ed1081 0x1a7c05986c10986 0x14aa3acc53b03da 0x185c11f848d03fe)) (q (w 0xd342a0802b0b52 0xf543dd82ed153e 0x1f0c1e1858107ae 0x19ec261879f0eb2) (w 0x1a7c05986c1016e 0x1b0404a817103da 0x5c60f6869f0166 0x820f6c12107e5)))) (q (q (q (w 0x2bd40bb44c38a7e 0x13d40ef808115fa 0x202c04e8a968a57 0x174c2ef83948eb3) (w 0x12ac0e185888ed7 0x14ca0e1c22d0962 0x10b42594589863e 0x94c12c83070b92)) (q (w 0x134626884b48b93 0x272a3d6c31f0735 0xe7c18f87b5903a 0xdbc3f1829b14d2) (w 0x25b418383810ab6 0xb9c1b087a706fa 0x1e9c1be896d060e 0x113c3dc47fb86c2))) (q (q (w 0x2424209863107ba 0x168c24c831f0f62 0x128c4b182d7073e 0x156c1c4836f0fc6) (w 0xdf44b683070702 0x20063fd83610f4e 0xdf44b6830707ad 0x200640083610f4e)) (q (w 0x52c01b854508d1 0x1814509843f088a 0xc8c2fd85f513b6 0x126420986310806) (w 0x120c3f187b907ba 0x1d7437c82bf06de 0x2bcc3d8829b0faa 0xc1c40082cf0b46))))) (q (q (q (q (w 0x156c1b087a712da 0xafe3fd837d0702 0xafc51081b9073d 0xa6c16785a30f62) (w 0x128c3fd87d51002 0xe042ad836f0fc6 0x1e9c1be896d060e 0x20d415fc53b06c2)) (q (w 0x13ac381432386c2 0x17d629d87488a8b 0x179c2ab893d0a89 0xe7c18f889d072e) (w 0x17d41be83610fc6 0x17d615f83d88a8b 0x5140b981370a89 0x24244f184950726))) (q (q (w 0xe94273887912e2 0xdf43f184a30a62 0xc1c18983230ab6 0x1e9c1b085f5061a) (w 0x176c2cc88f88727 0xafc1c983d48a8b 0x994273870a8727 0x1c0e4b883d48c63)) (q (w 0x17d43d3830d057e 0x21cc1b242bf86c2 0xe7c18f888b0b8e 0xdf41b087e3057e) (w 0xbb419187d50ab6 0x18c41c987e90bea 0xc8c3ea855b06fa 0xc8e072854a857f)))) (q (q (q (w 0xafe1be84e9057d 0xadc1ab888d12a9 0x13cc2748b450602 0x14fc3a34357857e) (w 0xdf629f87c086c3 0xe4e18b831f097a 0x29521cfc8351689 0x15041b340438086)) (q (w 0x9741dd85f286cf 0xafc17e82f906ce 0x5040048af48ab7 0xe7c180855a8b8f) (w 0x17ce2a087ba8ab7 0x15043bd831f0f15 0xf4c1df80428beb 0xafa021c2bf0ab6))) (q (q (w 0xbe41b3825d109e 0x27322adc3d905fa 0x2154493463185fe 0xbfc31884db0e17) (w 0xafc2ad846b073e 0xc0415b40438086 0x10e2ad80430f4f 0x1f062188111093d)) (q (w 0x127c23a842f13e1 0x1f562d2849d137e 0x139c13984eb1455 0xbfc23b819d05d2) (w 0x10c3e0895510aa 0xe7c18087d50f4e 0xf4a139c2bf06ae 0xafc249850f0a3a))))))))) (q (q (q (q (q (q (q (q (w 0xaf416683d28f83 0xb9c48486511232 0x13943e082ff0b46 0xafc18087d504e6) (w 0x10e021839f06ae 0x156a139c7f108a1 0xecc1ea40438086 0x10e02182bf059b)) (q (w 0x2d120f1c1e30a1d 0x14fc3db42ff8712 0x156e29f8b02873f 0xf5a328c2910085) (w 0x1e9c1dc89d905c2 0x25b2170c2bf0ca2 0x2d141d983b990de 0xafc02182a905c2))) (q (q (w 0xb862728a268553 0xd5c5a283b3070a 0x275c15482bf0086 0xbe41b342a98552) (w 0x19441c282e705f3 0x1f064eb8b450086 0x29041b383851689 0x194402182bf0556)) (q (w 0xdbc3da42ab8f82 0xaac17d89b68f6b 0xafc5a287a30602 0x1f04154865106ae) (w 0x142c02142fb8a7e 0x1ed2285c7c105f6 0x1dec3c585f3063e 0x25b416782f30a16)))) (q (q (q (w 0x19441ab82bf12ca 0x15043e0829b0552 0x150454382fb0086 0xbcc18082f885e7) (w 0xbec3288043070a 0xbe6276837c85e7 0x96415580410579 0xaa63e082a904ba)) (q (w 0xaae5a288d7057d 0x64c15ec9370ab5 0x127424c842d0556 0xc041908965059e) (w 0xafc5a2838f0f4e 0x1f04328804306ae 0x1d0a021c2a905e6 0x150435f42a98a82))) (q (q (w 0xb3e2a0878a8557 0x10e17984e70085 0x1dea179c5410d39 0xc0c02142fb8a82) (w 0x215414882b286af 0xd5c1eb80430f4e 0xbfc1594291857e 0xeec1df829106ce)) (q (w 0xd5c02182bf07ae 0xa462f288fc8087 0xb921abc96d073d 0xdf2285c04312da) (w 0x25b43d740a98152 0x22ec505437d8a7e 0x1552328c3d1057e 0x155629f872f035a))))) (q (q (q (q (w 0xafa328caf10ca1 0x65c1dc83d1057a 0xf4415f86510326 0xfec4b64193860e) (w 0xd8215ec3070326 0x3dc2ad821d0aaa 0xc7c43e82610822 0x232a1b0c4f5057e)) (q (w 0xf8c29383610a7e 0xbb41b782bf0946 0x11dc17c83ff07a2 0xbdc150834d0922) (w 0xf4450583450576 0xd5c28582bd0086 0x64c1fd82bf08d6 0x7dc06342f9860e))) (q (q (w 0x12f429381c709e2 0x282c1a2834d092a 0xbe41f383fb07a2 0x31e15f819308d6) (w 0x31c0548a03111d 0xaec17b82f906fa 0xaf4505896b068a 0x115c235850b06ae)) (q (w 0x10c15f819307f6 0x31e18383d106de 0xc4c02183850911 0x31e29880c7028a) (w 0x26120c9c86f057d 0x31e1e88193018e 0x64e25e880b0df5 0x7de29881d70e5d)))) (q (q (q (w 0x228a15ec0c70cad 0xe941ca42f98766 0x174c22b85df1332 0xa842b88a03063e) (w 0xdf444782f905ee 0xb941b782bf12d6 0x156a1b0c39f0086 0xdf606e80d701b6)) (q (w 0x1cba1dcc3bf1491 0x16640ec84898a7e 0x13d40708a4d0bb6 0x223c17c841105ee) (w 0x25ac1f182970516 0xee4520836104be 0x10c15f853106fa 0xd8605482bd06de))) (q (q (w 0x22242b8449192da 0xa8418f8795072a 0x1e5c3c285a3074a 0xfec3b1886f0eea) (w 0x10c15f82f90922 0x2a415e80c706de 0x270a054c3610702 0x31c15f80a9077e)) (q (w 0x143438540a986c2 0xafc054883107f2 0x2a61b08389018e 0xaf415f83ff0965) (w 0x2a425187e306fa 0x1eba17cc297018e 0x1fe42ad43618a7e 0x31c17c8361085a)))))) (q (q (q (q (q (w 0x14a449b84a30fc6 0x31c24c82bf0152 0x10c2c0886485f3 0x51405484a30fc6) (w 0x24ea248c53f0a62 0x16640ec850b81c2 0x994244835d0bb6 0xc5c276836109e2)) (q (w 0x71c2938193043a 0x22bc0cb855b09b2 0x25ac12f888f0922 0x14c417c847708ea) (w 0xb9415f82bd06de 0x128c3f1837d0086 0x56422f42f98152 0x221c503842d0a52))) (q (q (w 0x12cc23588310b4a 0xaf406382f91436 0x128c3f1837d057e 0x13b405442bd8152) (w 0x176c50f839285f3 0x13c4244836314a6 0xe4e44782f70a62 0xe4c248c51d0931)) (q (w 0xbe41f3836104ca 0xbdc1ab888f0542 0xefc1b48a1b052e 0xaf41d288550766) (w 0x128c3f182e506fa 0x10c15f80c70152 0x13945a240a986de 0x15043d540c78152)))) (q (q (q (w 0x174c2ef839a857b 0xdbc150831f06be 0xe0417d80c70be6 0xaf2063c0a9168a) (w 0x2a7c1eb42e589ce 0xd9c1df846685ef 0xafc5a2838505fe 0xefc1c082e10152)) (q (w 0xbfc5a2838506ce 0xafc05480c7059e 0x10c2a08768818f 0x1ecc23885d485c3) (w 0xe141b383bf0a82 0x31c15f82ff168a 0xf52054c0a905c2 0xacc4f540c78786))) (q (q (w 0x1ecc40881448567 0x222c07080eb0552 0x166441d81d911f2 0x14c41b285db0bae) (w 0x9942a084eb0e56 0xbec18f84e7057a 0x2d1427285f309d2 0xbe605483d48553)) (q (w 0xd942e985df072d 0xecc15482ce85ff 0xb92154c2bf05f2 0x3bc49842e584ca) (w 0x75c0ec8373035e 0x176c2af85990052 0x17d41e583650546 0x139439582bd0be6))))) (q (q (q (q (w 0x2d1429884eb09ce 0xe943cc87570dda 0xaac1d982cf04fa 0x19e417882fb0786) (w 0x20cc17980a90566 0xbe442a82a905da 0xb942a0879b057e 0x2d1427482fb168a)) (q (w 0x2b404b86b28053 0x98c02888e081df 0xf4c176805305be 0x179447e83a50756) (w 0x762028c2a10b96 0x6b40d280330646 0x9a404181f70dee 0x1e84244824d0a62))) (q (q (w 0x156c42a893680a7 0x126442f8197061a 0x2cdc20981450936 0x52c02984090806) (w 0x17ec222843f08ae 0x19f4028860b0b2e 0x251437a87a10d86 0x19241cf853f0542)) (q (w 0xee41b080c70566 0x13dc27983e906fa 0x10c15f853109d2 0xe4412680290152) (w 0xc9418d831f0946 0x192416586a680a7 0x10c15f846b089e 0x261426d850e83af)))) (q (q (q (w 0x10c424d84990222 0x115c554880f0a92 0x182c222843f0232 0x1de4150894500a2) (w 0x1fc433788cb03ae 0x3bc15984eb09f6 0x2b43ba86d70ee6 0x2a415f8053111e)) (q (w 0x128c1c8824d0052 0x146192831b063e 0x2aaa029c83d13d5 0x136c28389850922) (w 0x7de1be805283af 0x1443f182bf0152 0x2a402940518052 0xa8e01482bf04c7))) (q (q (w 0xa8c43783b30f09 0x126a028c051057e 0xfec02942a382b2 0xaa615f80a90052) (w 0x2aaa155c4db13e5 0xaae155852307fa 0x2a401483fd03ad 0x17e459341d7857e)) (q (w 0x4442a487df166a 0x126c32482a305da 0x13a40a485250932 0xecc1df81d70a1e) (w 0xafc48482ab074a 0x128c02880a90086 0x139c15480290fc6 0x10bc1fc86c880a3))))))) (q (q (q (q (q (q (w 0xa415480510a0e 0x2a401481f7057e 0x1d8c1314029857e 0x10c01482bf05c2) (w 0x10e01589248053 0xd92028c31f072d 0xac46d40a9863e 0x5120a4c0290223)) (q (w 0xb2c4f141d78fce 0xac30b41f7889e 0x5a42024263891e 0xaa60c6848c8547) (w 0x145a155c9db06c9 0xa42d742bd902e 0xb2e0c18042857f 0x16ba167ca810b3d))) (q (q (w 0x6041b542e18522 0xdac0bc862485cb 0x1de41728145026e 0xe9405a821505c2) (w 0x2a22170c7710ebe 0x2b3c118809b1156 0xa4170409b8052 0x21e435988550f02)) (q (w 0xc4c337877512e2 0x13ac32787f285c3 0x2b3c04d84f102f2 0xa405a821505c2) (w 0x1acc1d283130cde 0x21543c082d110f2 0x274544409b8eea 0x24840a242d1959e)))) (q (q (q (w 0x1bc43bd81790306 0x1e0410a877b0a72 0xb8440b87f485c3 0x21e435983a505a2) (w 0x21543c0877b0a72 0x10340bb42d18eea 0x95416842e188a2 0xb44180809a85a3)) (q (w 0x27441b409b84aa 0x2b4059869100f6 0x154c2dd40ef81de 0x23bc43c897884ab) (w 0xb96216849e85a3 0xaf2178c9350b75 0x44215ec4590a72 0x3bc53542f383fe))) (q (q (w 0x1c7c07580290306 0x180c46542f98e0a 0xbee38f870501de 0xbea18dc0ef0085) (w 0x110c42a42f985f2 0x150416542fb953a 0x6d60e081b48647 0x7621abc0290055)) (q (w 0x2b3c1b0c449107e 0xbe21b3c71f0052 0x5e41b380e102ea 0x2b3c01480ef0086) (w 0x68409a81fc85f3 0x38407e892d106e 0xdf607784b686cf 0xe4e10e89c50a49))))) (q (q (q (q (w 0x24621bec37d0e3d 0x10ac4674397826e 0x2aaa1cfc8550776 0x84293836f09be) (w 0x16a412081ff073e 0x5e43bd87750056 0x4ac5b6854901de 0x3bc01585a90a5e)) (q (w 0xdf40bc800705f2 0x582010cacf0052 0x7fc08c844108ae 0x16a449a82410a5e) (w 0x1ddc1ee802b0b76 0xdf40bc8acf0042 0x1df43ba80ef0052 0xbe43bd83970ef2))) (q (q (w 0x2ac24d4021800e 0x4ac22084571552 0x24d400381730232 0x1dec0148acf0b76) (w 0xac2d4890105f2 0x1de4077877707ba 0x1dfc2738acf0052 0x1c3be83970042)) (q (w 0x232a010c2f90ef6 0x124c0b940ab87fe 0xe5e17c877b06fb 0x4dc22884951241) (w 0x7fc1b381768797 0x16ac433887f0a2e 0x5e456782450b52 0x115c29b871f01de)))) (q (q (q (w 0xd9e003813708a2 0xd9c1cb83cb093d 0x1dec003813708a2 0x5e425b436785f2) (w 0x5cc1cbc71f01de 0x2b3c01587fe87d3 0x1f64233c413085f 0xd9c1f4812b072e)) (q (w 0x1c0558537160a 0x843c082f90ef6 0xd9e0bc831a8157 0xa8a1f4c5cb0b5d) (w 0xf742dd84130fee 0x4ac3bc87d90636 0x2b3c1b38173026e 0x1dec003877d0052))) (q (q (w 0x2ac3bb802105f2 0x2ae180875e8043 0x1dfa151c1790085 0x24242738173072e) (w 0x1c01083e3026e 0x9441d583988043 0x12ac0d78339064e 0x17f42ff85cd095a)) (q (w 0x140c28082850846 0xa1614d874d0ee6 0x12fc493809b0f9d 0x188c3eb877f050a) (w 0x16a42d684e71086 0x5e401486b30486 0x25340ff82211062 0x152451b8103085a)))))) (q (q (q (q (q (w 0x1c7c0778393101e 0xf6c0108a5f0efa 0x1c229890907fe 0xbe43bd83e308d6) (w 0x4a40ce83308137 0x104c3ee4285954e 0xc9e24e849902f2 0x152426e877f050a)) (q (w 0xa452f877501de 0x14942948351097e 0xa1617c877b08d6 0x20c433780550155) (w 0x24241f1842d0336 0x152410e82848157 0x2ac4a6419b800e 0x1dec01087050336))) (q (q (w 0x26c099890905f2 0xbca04dc3e3000e 0x19ba055c02901de 0x1dec07783130692) (w 0xa4010870505f2 0xe5e0148466850b 0xe5c1d5c367093d 0x297c3bf8b05050a)) (q (w 0x26c17c877b0042 0x26e48484e70052 0x20c409981150335 0x1dec00389190b4a) (w 0xe5e010809b05f2 0x7521edcb05085d 0x5f40bd88e3035e 0x5b4202805700b2)))) (q (q (q (w 0x224c2a480eb037e 0x104c1ed877f0862 0x1df417c877b0e3e 0x1fdc29a85990b0a) (w 0x1c143af8a5f0b76 0x4cc1d5816d8042 0xbe43bd80070232 0xa140108a5f072e)) (q (w 0x8452f831a8267 0x5e40b6849e8757 0xab414283970756 0x26c09982f90ef6) (w 0x297c0b3831a8137 0x26e04d80210e0a 0xa8433184a5087d 0x24742938771074a))) (q (q (w 0x97c217821d09be 0xb94215877f0a92 0x11dc38787771126 0x1274209845708ea) (w 0x1c7c0038367093e 0x1df417c877b0eea 0x24d43fb8779050a 0x1d7c52f809b0b76)) (q (w 0x1dfa099c0210e0a 0x104c1ed870f1126 0x1c143be82f90e3e 0x8452f85bb0fee) (w 0x127c0bc83aa82db 0x1de4099816d055b 0xa1417c877b0136 0xbe4156877a8137))))) (q (q (q (q (w 0x2d2c2924133850a 0x3bc19384bf160a 0x137c1cf852682db 0x1dd423b8549043a) (w 0x1c0b6849307b6 0x104c142802114be 0x4cc214877f085a 0x18ca156c2f90ef6)) (q (w 0x11d41ed42e58056 0x1dfc156825f02da 0x1c216842b0852 0x297c17c877b0eea) (w 0x4cc20982850042 0x16ec3fb840682db 0x3ac09984130136 0xa140b687770e3e))) (q (q (w 0xa40108a5f0e0a 0x6dc19981928043 0x4ce15082548137 0x2d4c0b98135129d) (w 0x1494235809b0a92 0x22bc555409b8a4e 0x11d428e816d84be 0x13645a984d70eea)) (q (w 0x26c26c8b5302c2 0x1dec00380210eea 0x26e01084e505f2 0x26e04d8acf0155) (w 0x1dd40778985064d 0x5e4094849e8157 0x4a648682450cde 0x11d412f84330cca)))) (q (q (q (w 0x135426b877f0156 0x1dec3ba80ef097e 0x2b3c014802105f2 0x4a20b0c09b0e0a) (w 0x10cc332877501de 0x149c16b877504be 0x149c1dd87050a4a 0xa417984a311d2)) (q (w 0x3bc17c877b0042 0x26c2a48161159e 0x4fe09f81fc8253 0x3540db821d0336) (w 0x26c00380210252 0x135c055877e8137 0x11dc3848a75097e 0xbe43bd809b043e))) (q (q (w 0x2b3c01480070042 0x3bc33289ba8043 0x2b3c01087810052 0x1e00380970d66) (w 0x14d2010c0eb03b1 0xa841cd409b8052 0x1c7439480ab863e 0x58639681298e42)) (q (w 0x64e11681fb0e31 0x4640fc864d0e31 0x245c393419b83fe 0xcb20fdc72f0a7a) (w 0x43c21b421d87d2 0x9562738411092e 0x17943988ab70731 0x19340cd85af040e)))))))) (q (q (q (q (q (q (q (w 0x112c38c80290232 0x243908a5d026e 0xa6c00e81770326 0x2bfa0cdc01f05d6) (w 0x7c175819b0142 0x28aa0cdc009003a 0xfc3f0404f809e 0xa160cd8a57009e)) (q (w 0xa1417580410d99 0xad436642858336 0xa140cd804f05d6 0xab409c86cc855b) (w 0x28aa0cdc19b050a 0x814014864d0232 0x24440b042858e32 0x103404f85af0bca))) (q (q (w 0x13cc003803f02ee 0x66c014828509da 0x295c38c822d0d9a 0x1c64102841a82c3) (w 0x159414842858d56 0x1c8409984570b5e 0x204405081f90e52 0x1c7401480b3050a)) (q (w 0x1ec34481930336 0x5dc08c8aa102f2 0x5863558161003a 0xdaa142c029048d) (w 0xc642d742918052 0x2a6415ac265055b 0x13b427287270052 0x99457142f3800e)))) (q (q (q (w 0xbe618f8365163e 0x21cc18dc0290891 0x1c179872d05f2 0x1ec39086890106) (w 0x66c38e87110132 0x20620b0c1610326 0x130430f419b840e 0xbe6040886c85e7)) (q (w 0xc9e527831f0ed5 0xcb63dc83ad0d79 0xf5a178c2f10889 0xa4021433392de) (w 0x57c290847e8087 0xd9e01482f082bf 0x239c1b5c0290b3d 0xa1e0148286872f))) (q (q (w 0x34e06984771159 0x1d521d5c1ad07e5 0xf6e125824f087e 0xd8c1b283390651) (w 0xfce23686308653 0x66c28b8343099d 0xd0e0158645040e 0x1da199c3331069)) (q (w 0xf0c1eb40778562 0x106e0bc894c880f 0x10a61c3838b0b25 0x6aa215c41511c9) (w 0x60c4af41ab8f96 0x21e43e381f0885b 0x2a613280a883e3 0x2363c6808d0f11))))) (q (q (q (q (w 0x10be01482310b5d 0xc7c04643198632 0x1b8c3b0408d895e 0x10ce10a86608863) (w 0x114e38e885d0781 0x1bfc233c09d13ed 0x119c37e447f845a 0x8c4117822d0dfe)) (q (w 0x1226117816088cf 0x1fbc039449188ce 0x14aa249c08515fa 0x119e2338491010a) (w 0x1b52252c0091071 0x119c39a8081013a 0xf5a233c22d0922 0xadc199426d84da))) (q (q (w 0x9b442743338602 0x1eea136c301056e 0x36440742cb8596 0x6ee55d81bb0923) (w 0x28ec1a68acb042d 0xfec48d421787aa 0x12be04e8a2e869b 0x2202259c2590ca5)) (q (w 0x14ec05244cf94c2 0x135611b8812814b 0x254226dc25b155d 0x8b432e42d785ae) (w 0x141e11889fe89bf 0x6aa286c4eb0c85 0xadc3f641ab95e2 0x143e2c68aa6856f)))) (q (q (q (w 0x79a28ec8cd08cd 0x35c26841e78a72 0x148612d85c889a3 0x10a20cdc22d0335) (w 0x6ec23d4429871a 0x11ee29c86e08377 0x9021a0c53d0681 0x8c42b3452b8462)) (q (w 0x114e39284528a73 0x1a1a121c0290485 0x14dc179453f8a7a 0x66e29d819a85e7) (w 0x171229bc3d11595 0x14ee122881502f2 0xc1c1a28a410575 0x150651d886f1416))) (q (q (w 0x226a2a9c36f06c5 0x23616788e7011a 0x7dc24e86ef0931 0x4be324812f08da) (w 0x227435682150e91 0x11b626c8ab083ef 0xd36227834d08a9 0x73e5498303039d)) (q (w 0x126a1d5c0290755 0x1156490817315d2 0x5be226816f04a9 0xbac22a849505c2) (w 0x1da212ac2e90816 0xd4c04942e18fca 0xf0418781f08127 0x31c4ca896683e3)))))) (q (q (q (q (q (w 0x25ac5ac430f8786 0x17421a9c7c715a2 0x2a640fd440b863e 0x11560148588889b) (w 0xdaa24dc0290b75 0xa430e449d8bbe 0x1b040b881790aab 0x57453a8a650786)) (q (w 0x364286455b82b2 0x29d40a9855b0e8a 0x1bc22adc15902ba 0xa4102822d02f2) (w 0xc7c0d682ce8abf 0xf0c2af86b50d56 0x149425f8a650766 0xa4116815902ba))) (q (q (w 0x12422afc55b09d6 0x5640ae8a7502a6 0x159e01482a48acb 0x9cc39f874107ba) (w 0xc7c2b2881f09ce 0x5742758525097e 0x1ce2139c15902a6 0x157c27582730922)) (q (w 0x57453a81530ab6 0x57653283b302b2 0x3640ae850d0159 0x576274815902a6) (w 0x1932139c2050d61 0x27d4268450d8242 0x25cc34944d188d6 0x156e01487710f1e)))) (q (q (q (w 0xca2120c0290481 0xbd4154426784ce 0xbd60c1848c8553 0xca610f80d90b61) (w 0xca40ab81dd03f9 0xf620abc4f1043e 0x19f20eecab3086e 0x2cc05a86a105f6)) (q (w 0x13ac33e421f8f46 0xe544218645120a 0xa84278867b063e 0xeb44d184f70cde) (w 0xc841664329842a 0xfce12c83f2859b 0x2d821e2c3c50b35 0xf7439f455f8056))) (q (q (w 0x29ec39445658e82 0x162609084d48ae3 0x164e4ab807b0cb5 0x19222cbc44312e1) (w 0x29f22cdc46b0da6 0x85435d45a58982 0x2c2c3b945ab8f62 0xfd41f787830f3a)) (q (w 0x236046859e8b5b 0x29c22d7c9db06bd 0x2440445b18012 0x2a7416c83208b8b) (w 0x110c38142d987b2 0xb6616c80668887 0x132c2ca833f0a29 0x16a411f82130b7a))))) (q (q (q (q (w 0x122c20f802b0c8a 0x145a19fc02b0c2e 0x17a2245c23f090e 0x7042bf45158102) (w 0x140458d84210c32 0x94423184c10a7a 0x18d4179862708c2 0x1abc35286b70892)) (q (w 0x145e260847b0a7a 0xb94260853d0a05 0x1402172c6c30a7a 0xf7a281c53d083e) (w 0x1ac42a3856b051e 0x110c42e86611412 0x1adc35c83d9148a 0xb3c15281c10d4a))) (q (q (w 0xcdc1bd83390d02 0x18cc23185030a2e 0xac31a82f30c2e 0x14f423d82e506de) (w 0x70636184c10a22 0xf54167c36f0b0d 0x1b0c0e083a505cb 0xbce4e084508383)) (q (w 0x14f429a859901cd 0xcde04186f681cf 0x64a1bdc2310c6d 0x1b42231c22f09ea) (w 0x207c11680950102 0x624123447b812e 0x189c19480710386 0x17844ab85b30ac6)))) (q (q (q (w 0xbe408c814b0bce 0x79c30483950ab2 0x8541d6822f0a62 0x119c15083dd0166) (w 0x13c42f585b9063e 0x220405c85a7152e 0xe442da86591512 0x204231846705b6)) (q (w 0x58423d809d0a2a 0xbb44a54071845e 0xb2427887448173 0x252404287370e8e) (w 0x11ec0fb822d0722 0x52e2888071103e 0x52a0e1c31f05fd 0x1f4038881f09d6))) (q (q (w 0x75a038c071103e 0x52e118807106f6 0x2c2423382650385 0x75c35483ad0296) (w 0x1c423182310e1a 0x52c0388a0c8297 0x129c317834280e3 0x8242208465145a)) (q (w 0x155c31d893508b2 0x8b410382bd0a6a 0x70e116855e8297 0x52c0f3c6c70289) (w 0x1bd40e181790306 0x8b4241808b0f42 0x2b1a045c7470f6e 0x2a7c18789750092))))))) (w 0x1261e183d70f8e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14362787926),(5,1026919682631073927),(6,1026919682631073931),(7,79174099320848),(16,1396172513494884399),(17,85772108693537),(18,1139547611097497821),(19,837755302798901281),(20,129),(21,27717009470),(23,65288783417697960520188038),(26,1693419988130340967),(33,4161142816),(34,1032474637155697984122497769489),(36,76473413581748345632956561),(39,896316393150300294),(40,1558308699163549783),(41,139104396017880),(48,66498631664601462463430801),(52,104581381609640746623664220),(56,8389353535),(57,1058472370632253579),(58,2028404386284037923462673126735878),(59,1058470171944542347),(60,65289816507438526236926088),(69,74962034730071763123576887),(70,40213893525859268897552254628077748274),(73,8154433775209471484040),(77,3539006),(82,175930249535520),(84,12618090917005437362255),(85,12765664871794137030735),(86,14362820694),(87,132505715474608),(88,68723436552224),(92,132498466873425),(97,11208310918),(98,11476746374),(99,16980312221),(100,15234842758),(101,14905419600110310195234),(102,11342528646),(103,11610964102),(104,12147835014),(105,9335169526511208628397),(111,194621209362531),(114,2089335797133173826439968242941962),(115,4464621029224614387753),(116,139104932888783),(118,37783101309053563100700689),(119,14362001441),(120,10846928735012546469894),(121,10847144907794660253702),(122,96768768680071),(125,127005875364010),(127,819750800968704134),(128,1035927981128999046),(132,487304290122605574901487157182466651111458),(133,126456052441258),(135,15637799081),(136,70372905418784),(139,1135039063264534666),(142,1441220607819079727),(145,2170465435547780508135207559380998),(146,576523978249035831),(147,10994520702001000833034),(148,856725237389638863760793460790),(150,96768768712843),(151,626470506330030860124707995828),(153,38689611206323248063561770),(157,1802321),(158,76473450479738993033724076),(159,8633923006042299809964),(160,1053944578930204810),(162,11677450286),(163,247606446115881703097323814922),(164,4161241120),(168,4103511361042210280158765329497078970909524002),(170,76473450479738993235148974),(171,139100771770541),(173,7674764354758795935880),(174,139104932470957),(175,130307833176253),(176,12215246902),(180,4161151015),(182,8892357585203552157872),(183,581901641641864836435907305643),(184,16241279009),(191,13577348635934796931113),(194,1135039063265075353),(199,2271877479334687806636249575604240),(200,8043744288724418265240),(201,12214329398),(205,68726725247035),(209,981870490875019297),(213,132505983983792),(217,11289668611578937106450),(218,2312442301262406305528384630046738),(220,34760417753075723381891146),(221,73148867591322213893497014),(222,133053122248883),(224,74959156763271189135605788),(225,70377133269040),(226,1085492869354684573),(227,139102986346675),(231,9298185953725314728081),(235,12215238702),(237,11437260581316103290899),(238,136355549880488),(241,9187577554574280925337),(243,96761184370731),(246,576519580135342127),(247,1414163272303001642),(248,136904499765393),(249,73450877644756344293146824),(250,172627285393450),(251,138550948626493),(253,113648177664763679797346358),(261,63225945612343),(265,15089999657227509891106),(267,9335156016261948473563),(268,1139539913106366621),(269,2515266397298923014271456770277404),(270,316944992623171196288982704190),(271,1139547053219913757),(281,22951944259),(282,1080977169931173935),(285,1085492866334302353),(286,626470506366937860168507170961),(288,175926021685280),(289,1441185969645944864),(296,14942313105852063088706),(298,8892389116447922110639),(305,4722875446807511941168),(307,846853145309220564802562310151),(310,16980517071),(311,118211460325577),(312,27717009467),(313,927827290380279867),(314,9335151511563211866289),(317,70730646931632093517660294),(319,1135020366264647741),(321,13208332681419164295238),(322,175925887369248),(323,481918149437308975),(324,1121528813669032093),(326,1049465171377447046),(327,13577348635934461648913),(328,34088887386144),(334,7708172398800220013494626989596701),(337,97315369500704),(338,4722888963654916128830),(340,13577380161132188786705),(341,235851083300934),(342,576509136654090302),(343,1139539913509396685),(345,139103523504273),(346,4722830402015615115326),(347,9150670557827942711496),(349,8634067138824709456076),(350,4612208498113751007292),(351,3506238),(352,108202661326189092844003375),(355,13318999609771288756258),(357,73148867100363874281840672),(358,1139536064748814489),(359,977349846737248318),(360,132506453254297),(362,931043344366755122988932988980),(363,1090001416650145997),(364,1026935074518605960),(366,1558296054712639567),(367,1504246261309063238),(368,8855473096552094556231),(370,990860645619359806),(376,4722848421910810181674),(377,9298240006267967348906),(378,13577380161132188794927),(379,125359091253393),(381,139103522988177),(389,307042983687456028022492430370),(392,1085494517279621265),(396,48384350666799),(397,3440702),(400,125358889861273),(401,62126568103968),(403,34760011924706101771714630),(405,16175112241),(406,9298212941231439978587),(407,1085494517279613073),(408,1139543212648112304),(409,1974479),(411,136353871380600),(413,8929251036512834699292),(415,1427417853996285966247357308516074821542805538),(416,4464621029225822404656),(420,70371898556433),(422,1058470170803470504),(425,125358755258513),(427,3383358),(428,981863889644036125),(429,11806492730052984668207),(430,1540279456911474758),(431,188022394642514),(432,70372905377830),(433,188022394642502),(434,188022327492678),(435,481939041164967978),(436,1139536064883138775),(437,3407934),(446,1085497817961980074),(457,1139540460647653546),(458,1558296054712647754),(459,3039294),(460,190221686366282),(461,190221619183690),(462,1099011914909589682),(463,9335137995816125046960),(464,8486322008206566809616),(469,63225878470698),(475,1139544312226996437),(476,1139547061408899277),(480,136904500183197),(482,1139544310683238557),(483,76473450448206100000374941),(485,8892389113699277168815),(486,132502896582791),(487,1026919682832433320),(493,199027308986435),(495,194620672491619),(496,194621209395299),(497,16242262243),(498,76171292834334579537576138),(499,15705358563),(500,22482518078),(501,130307833077937),(504,132505983910064),(505,9187564045425471774925),(515,16980246685),(517,38690090862214756103282713),(519,1121528813668892873),(523,797232803033186448),(525,9335137998015349202993),(529,13282160193960348811304),(530,9335169527061702738093),(531,13282196226605859799080),(532,9335142501614775640217),(533,4464621029225151258671),(534,13577366650333239574575),(535,3506223),(536,846820508149536170097108516951),(537,702640715096104976),(538,1117020816129196200),(539,1117024664621293736),(541,14430109849),(542,102816082649222),(545,1026941126060482705),(547,8855473083357954695207),(548,28186771518),(550,931005871429888218025383829558),(553,9187433411894454108214),(554,517964540790104126),(559,1026919682631098536),(562,68723436568618),(563,639039),(564,13429788193594314162220),(566,1139544311152943261),(567,9150670557278186627245),(569,139104932888784),(572,71032730817082911062605962),(574,1135039063264411782),(575,100616991399982),(576,1117027414004408500),(580,12215246911),(581,7708107969703015840642138135576636),(584,9335142475223409205418),(585,129206509297839),(589,3473470),(590,2842686),(594,126458200187019),(599,12550455324),(601,1139544312495554773),(602,9335137998015416795348),(603,66524144861216),(604,9298244509318241714379),(605,15235178663),(609,9335043359741414195232),(611,247605539200129040543652315146),(612,2332724719933924086383570313297926),(615,12281151512),(616,9335147008513407549609),(617,4125806661722910743014263376384913609589063714),(618,11142297321521979711530),(621,139104597401805),(623,1441222253462421533),(624,9150688575525389566132),(625,1117027414004367540),(639,1693423836756484184),(643,1360149213027319846),(644,136904500183244),(645,128655344132135),(646,576519580202524719),(647,139104060244156),(650,100615784054812),(654,4464621029226359480383),(655,16175005841),(656,9335169526511544410281),(661,1441222253529653280),(662,1135039057962598461),(663,11806704430575981674528),(665,576511335945879614),(666,28992077886),(667,9335142497765746729169),(668,96723363809133164656713760),(669,11806681889487094005792),(671,544997684231733310),(672,9335137989768207081678),(673,14351864145614343323654),(674,188573962166327),(675,14315123789751604543522),(676,963869287847886934),(677,163425616307353245215308726278),(678,15089733908562725388294),(679,15089887040847405711394),(680,129204361674891),(681,188031051685958),(682,32438814507037),(683,3547451),(685,113648177610738079072419930),(686,8633913946059842347066),(688,927827288299634705),(690,8634112156672665083962),(691,522480785270915134),(692,810742502202146832),(694,3186983),(695,12550455386),(696,8634112154473641828406),(698,3219763),(699,14647165200672710262850),(701,9335137998015148130492),(702,1139547609687875765),(704,16175038609),(705,3481903),(706,3547439),(707,563016481593032766),(708,91277847448039477437923375),(709,9262121027),(710,16980418748),(711,70372905377842),(713,132502896451729),(714,576527280542253118),(715,1026942225773437073),(716,3547447),(717,76473450479738995382894798),(718,3416379),(719,27918336062),(720,3394610777814605455402),(721,1121528814205984976),(722,916113412467674390415538610231),(725,1135033560404377661),(726,1666464917665529957),(727,235851150450770),(728,1053944579668435079),(729,3547457),(730,126453099315302),(731,13208413754460270772294),(732,133050169081970),(733,28455206974),(734,15052993570294320398402),(735,35063091961364546388115530),(736,131950657454192),(737,4237577169922119083631047376055497164075794466),(738,1035930730847658123),(739,70730646913613845308473515),(741,3514703),(744,4722911482202070597657),(746,1139547610761887961),(748,1745107),(750,9335151511563212128465),(751,3416411),(753,129205167054983),(754,3514715),(756,85771169087516),(757,128652122570858),(758,175930249535536),(763,576527279736946750),(769,544997681010171936),(770,3416427),(771,108202698242195238399959087),(774,13208332681419566997542),(777,38689869460746876463071270),(778,13577366650333038239821),(781,9335147004664647131343),(783,4722929496601989447742),(784,12483674158),(787,3449203),(790,2535600817311215543840439949131810),(794,4612231017210392854588),(796,122408203798455938494070850),(798,4612194984015730008106),(799,810742502202245148),(800,539769061058762446553242501160),(803,4612194984014522073136),(805,4722645732437975711782),(810,819750794995089425),(811,1745104),(817,38689574245281106435366974),(834,83572145831960),(867,11812593707),(870,100064820248630),(872,102263843504186),(874,113258959781966),(876,1135006073687965820),(877,1026919682966642856),(878,119856029548634),(881,103371644061172647422779471),(883,614090803521065513412828594264),(885,22952984643),(889,103372086837123639960862807),(891,136348703965304),(903,108203104088588605979025455),(904,100066095317046),(906,14315123789751940145186),(923,9150548933144977547322),(940,8670951612624504545455),(979,16175112399),(982,1558308699096408138),(996,196819561537603),(997,125359158403281),(998,129207314800841),(999,132506386596049),(1000,931005871798895159291025457210),(1001,9150639005135377129515),(1003,3449209),(1004,9298244509318241452204),(1005,8855364976073895190575),(1013,132506789281969),(1016,2040035),(1019,3481959),(1022,1139544312226742453),(1025,76473745632148873740386504),(1027,1026940026280861894),(1030,9298212957725321977899),(1032,129205167055014),(1034,175929444130848),(1037,1080949679992578107),(1040,12483674175),(1041,12013617286),(1042,13893157009),(1043,4464621029226359152672),(1045,132503701938349),(1047,2629947),(1049,13960290457),(1050,16175005903),(1051,117657006293078),(1053,3481935),(1054,16175005897),(1055,3449143),(1060,138547727220860),(1061,102265118572602),(1065,139103523430553),(1066,139103523545288),(1067,1253439),(1070,125358554357967),(1074,1117005966950203439),(1075,3383607),(1078,131953945788528),(1079,16980418780),(1081,3449175),(1082,14429536280),(1083,3088727),(1084,125359158263965),(1085,14765719633),(1087,3416445),(1088,12282052632),(1090,68727194738743),(1093,12322906976431257542726),(1098,72846488431799447537041440),(1099,1695949),(1100,1657386792259280913),(1103,1035930179346415677),(1104,1089973374874959933),(1105,599233709292125307270466224332),(1106,1135035759427665981),(1107,13208413754460270542886),(1108,13651153631026661310546),(1109,102816149790859),(1110,9150670557827942449320),(1112,3481969),(1116,127007553347719),(1117,139104060383445),(1118,1441222252657115153),(1119,11745411121),(1120,13577348635934797389872),(1122,136351858475181),(1128,103674724075314193145249824),(1129,623996742093032377854448730280),(1139,3416435),(1142,7651115062),(1143,16174882969),(1145,13960339591),(1148,170432020308023),(1150,1558304301117038671),(1153,1085492868750631110),(1155,13208332681418425950255),(1156,16242229475),(1157,134706416238771),(1158,1441218404366417937),(1160,15772434571),(1161,12282323082),(1164,1139543212648317098),(1167,1117010369292337304),(1172,13651108582383788974135),(1173,76171182131347190535807180),(1174,170427993702438),(1175,9335079442422691348680),(1177,74962256217145972794523792),(1178,3481963),(1180,11745444009),(1181,128655344132262),(1182,1414193508939948087),(1183,9262121006),(1187,927843787483856943),(1188,8043618171438351753274),(1194,132505916866767),(1197,131951059410991),(1200,3449191),(1205,125358889951436),(1206,136904500256972),(1207,1026942225639669967),(1208,125359158419656),(1210,117110606110860),(1212,132506453770393),(1213,126456052441227),(1218,132506453704913),(1221,1769677),(1222,136353804820632),(1226,1802441),(1228,9335169527061367455961),(1244,139104597278893),(1245,1441220604396306461),(1246,13356005721448725102666),(1255,284758551638698843234070356047),(1259,16174932170),(1261,3514711),(1262,37783396492987538264555549),(1263,8486466127797655748697),(1265,8707921672962785788108),(1266,594280737183515286349388570656),(1270,1802329),(1274,139104530301141),(1278,9298240006267967471818),(1280,9298240006267967332527),(1283,1139543212648267957),(1285,132506453770452),(1287,114852565094406983399596124),(1288,132506990485680),(1290,11745443879),(1291,132506453770455),(1292,1085496717980950733),(1293,1139543212648243401),(1297,119861331804371),(1299,8929215044004330766538),(1300,1441220607819079721),(1301,1035927981598785670),(1302,15089945614031377539106),(1304,1085495067505197165),(1305,1121521666105155791),(1306,139104396075209),(1307,8929070911221921120426),(1308,13208413748962376736809),(1309,16980336848),(1311,109412029908202684592807978),(1312,9335137998015148269772),(1314,1135026967362044060),(1317,626472622208523650349258932401),(1318,1540294300586934359),(1320,37783396492985339241529376),(1324,614092012594657280801826586802),(1325,8670987648019868237962),(1326,1053962173465280650),(1329,109413622153383),(1337,11745181830),(1339,136351992299640),(1342,111829918476942290041921591),(1346,1396179110363324454),(1348,12282052694),(1349,136349979033720),(1350,125358822776989),(1351,9335151511563211866284),(1352,1139513522210095274),(1353,138553096478876),(1354,127005338452103),(1355,71032730812578761746538634),(1356,9150548930945954291766),(1357,127005405601927),(1358,125359090770065),(1359,125358554357905),(1360,11812593799),(1362,13577348635934797389871),(1364,1139547610761617589),(1366,1139544862318485692),(1372,13893189777),(1373,1080994218401956011),(1375,9150404799260976144438),(1376,9150269683578593550423),(1378,96768767647783),(1380,129204428857483),(1384,125358755676364),(1386,10268786742),(1390,129207314800785),(1394,13208386729564038815782),(1395,119859250954375),(1397,8633913992795529773191),(1399,981899631557959818),(1400,16175112368),(1403,761937),(1405,9298276032309361516649),(1406,12282355850),(1409,1116991675178483832),(1411,13355924648408021327914),(1415,1026942225639727261),(1417,76171477310752275358351477),(1418,1062978719843836079),(1419,124806650757288),(1423,12618117945200271351833),(1429,8486430115490425069607),(1431,8486484121854260568154),(1432,8633913996085943459883),(1433,7600743172038122463310),(1434,1035926881885814886),(1435,9150620988537844391975),(1436,1085495067438088337),(1440,1080947483117223969),(1441,11807051242930184871984),(1443,9150688561780017922200),(1446,1914089222441812010),(1451,14497210513),(1453,125358822367377),(1454,125354862911633),(1457,70730646931628243549544618),(1460,563013179299782688),(1464,1067482319001608397),(1467,1950129011556843552),(1473,136905372762332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e200bc01701e5 0x8bc04e872d0102 0xf620a5c22d0e8a 0x25c44bc420992de) (w 0x103c4b8424791de 0x11e2164cb830762 0xd24389407780ee 0x19ec34f80b70052)) (q (w 0xa40a5802a85f3 0xa40a582450b52 0x2bc41a42ff82e2 0xc3e1f883d6815f) (w 0xbe418982ff02f2 0xa4389814b0596 0x85419d42cb82e2 0x44433d82fb0f86))) (q (q (w 0xb2c389879f117a 0xa40a5802b0b52 0x274450402b82e2 0xa8c55042cb812a) (w 0x52c01482cb0b72 0xd8a015c1710056 0xcc42bd42cb86f2 0xbfe508850e85f3)) (q (w 0xca609581570921 0x139c1dc8a4100a5 0x7160d581c48677 0x52c0b8802b0221) (w 0xde4261402b8052 0x94c23a82b68223 0x5c61bc83188297 0x15dc0d4831d0961)))) (q (q (q (w 0xc2c30786110a86 0x53c083848708d2 0x192c1408039002a 0x239c2dd87f715ca) (w 0xf7417882c30b3e 0x41e26082bc802b 0x222a0a7c4ef0055 0x27443a41a987d2)) (q (w 0x814092814e857b 0xa434480950d02 0x21d427b82bd0d16 0x286c45d838e824b) (w 0x8145bb42bd88d6 0x23f2161c0290a6a 0xc661d2830b893a 0x155c5428ac503dd))) (q (q (w 0xaa18ec1ad0b32 0x1394015434389da 0x2a140b281ee86f7 0xde43c743b1835a) (w 0xd8c1b2831f0d26 0x14c1b48a1686c7 0x14c1d9854086cb 0xc04057436984da)) (q (w 0xfa625184f8815f 0x7ba0f9c1f30055 0x293400343f180ea 0x6a2207c36f0702) (w 0x15e413485770506 0xa8417881270a96 0x49e014844912c2 0x17da0d4c38d0885))))) (q (q (q (q (w 0x8fa141c029083e 0x16f4516823f8052 0x6000826685e3 0xd6a133c0710e91) (w 0xa4131435b8052 0xc7c26082a484c7 0x118430f42a58052 0x33a221c0290752)) (q (w 0x154595444980f6 0x13c401544618742 0x6de0db802a88c7 0xaa234c4d90055) (w 0x128c2714475897a 0xf8e25183e288f3 0x6f2122c0290489 0x135c01541bd8946))) (q (q (w 0x121e014850488f7 0xcd2253c0290a01 0xa424643358946 0x12f6014851a891b) (w 0x123a26bc0290a31 0x128c484448f8052 0x1206251848089b3 0xaa271c0290b1d)) (q (w 0x12cc01544e593ea 0x13b601485948967 0x1742277c0290cc5 0xedc01544f18052) (w 0xa76014829c876f 0x289a27cc4a31145 0x128c4cc45018946 0x9c601482708a07)))) (q (q (q (w 0x13821f2c3e50055 0xe7401544e18946 0x14160148612873b 0x2c4a212c4a30849) (w 0x128c525450f8946 0xb5601482d48a2f 0x13fa28cc0290c95 0xa445e44ff8052)) (q (w 0x14c601487d08a37 0x17da29ac0290dcd 0xa41a4453d8052 0x150625186f28693) (w 0x14da16bc4a305ad 0xa429745378946 0x14ce01485328a5f 0x5421dcc4a30771))) (q (q (w 0x128c51b41518052 0x1566251890a8a97 0x14aa26fc02909bd 0xa415a452b8052) (w 0x4ce0148132856b 0x6ea10ec0290439 0xa415641bb8946 0x14ee014853a855b)) (q (w 0x10a210bc4a3042d 0xa429c44298946 0x124625184908a73 0xaa268c4d10055) (w 0xa4154446d88da 0x7b601481ec8553 0xa8a205c0290815 0xf1401542a38052)))))) (q (q (q (q (q (w 0x1436014850c878b 0x2320e1c0290385 0x16b2046c4a30052 0xa4245455f8946) (w 0xbd601482f48917 0xaa19fc029067d 0xa41b045638c36 0xca6251832886c3)) (q (w 0x5219dc4a30675 0x1ff401540158052 0xae2cb8a9c8053 0x10a251c81b0e85) (w 0xeb4185456b831a 0x274539430b80e2 0x4e451545778106 0x1fc09240098012))) (q (q (w 0x15e60d684e28273 0x2d322bdc1330e39 0x1d9c2bfc49b07ba 0x11022c7c4670eca) (w 0x126c49a8133165e 0x51403887068267 0x99c39c44418e2e 0x15ec3944267845a)) (q (w 0x16561ab85a88af7 0x165e3a085050e7d 0x1c622cfc41515c9 0x169e3a0873f0e1e) (w 0xb3a2d6c1ad03d9 0x52a167c72f0326 0xb3c3958731060e 0x15dc0a2836f104e)))) (q (q (q (w 0x13cc39384e90e5e 0x25ac1c181250166 0x52e35581930e4a 0xe0c09280b30291) (w 0x1c6435582050326 0xbec333414b8296 0x6340d5872a859f 0x1cbc122811102f2)) (q (w 0x6ae34483570b52 0x29321c1c56b0e55 0xdbc2b5c2bf13b6 0x64c0a58721000e) (w 0xb5c19086888b73 0x1c9439785030222 0xecc0a580070326 0xb5c2ea45bb8b72))) (q (q (w 0x16e41d9872512da 0x2cc2dd45c98296 0xb5c19086890d56 0x16e40a583b30a06) (w 0x26ea0a5c5c90e4a 0xd5c2d486ab0166 0x52c398838d0d12 0x161c39742d78326)) (q (w 0x64c0a5873105ae 0x264390414b86de 0x20c2b5800685af 0x64c04c87210e22) (w 0x1aaa0a5c36f0296 0x1a241e185b98166 0x1c9405a82ce8b77 0x14fc39342cf8b76))))) (q (q (q (q (w 0xb3c1e186aa8b77 0x172639282fa859f 0x16e62e485b90d11 0x1cbc39583430b75) (w 0x7c42c0836f0296 0xb3c0c98725018e 0xd0c39345b98b72 0x1cbc0c68263082a)) (q (w 0xe34176814b0e56 0x1a241eb80c705a2 0xb3c0c98725016e 0x1aaa131c5b90cce) (w 0x16e43338263016a 0x1c22a837a84c7 0x16562ca823e859f 0x8540c985b982f2))) (q (q (w 0x16ee35582630e62 0x1a2456a803d00c9 0x1aac05a86670166 0x2cc344808f0b76) (w 0xd0439740658d56 0x60c1a182cf0e4e 0xfc0b984550dfa 0x18c56a80070e56)) (q (w 0x195c03f82ed0626 0x1c8454e83a50326 0x2d433387250056 0x18e35580b30d12) (w 0xac03180911489 0x1a2439280b50cce 0xae13186ab0166 0xb643e58093153d)))) (q (q (q (w 0x199c54e80650056 0x1aac05980b50d12 0x7240f4402b8e4a 0x19603d871080c7) (w 0x23e015809515a9 0x24601580190e21 0xf942bd82f503cd 0x185c21087270c5a)) (q (w 0xd5c29e853f09da 0x26415c87210506 0x64c38d86cb012a 0x52c1b782630e62) (w 0x1cac181830905da 0x1c940f8872f0626 0x246048806d0056 0x1840ac80970451))) (q (q (w 0x24417b83d7069e 0x18601582630e4a 0x1cc42f680970e31 0x1caa048c02b04c6) (w 0x8e42e184bd1462 0x1b2c391809102f2 0x98c39881930e36 0xd5c2d486450e5e)) (q (w 0x1f2c13e82970712 0x1c9403083a510f2 0x199a030c02b0326 0x1a240308093816e) (w 0x2d6c0494061811e 0x23c344802b0e4a 0x16a4048406180c2 0x24e0c9817906ae))))))) (q (q (q (q (q (q (w 0x107c17883a90b85 0x24411c823b0e56 0x13b42d486450996 0x2a64397853d06ae) (w 0x2dc333835303e2 0x1c9438d86cb0e46 0x23c344802b0326 0x1cc43908061037e)) (q (w 0xac04c809304c6 0xd5c31981fa8057 0x1cac0a583430326 0x7c45ae8a990626) (w 0x1863928b5b06a6 0x23e39381930569 0xd0c04788070e39 0xa2c0038a990e4a))) (q (q (w 0x52c0308657123e 0x2d741a981f116b6 0x81c12040618e4a 0xd5c2d4802b011f) (w 0x31a048c2db08ce 0x1c6404887310356 0x184333802b012e 0x24600382db08ce)) (q (w 0xe0a049c14b029d 0x199c015809312aa 0x9ba049c2db08ce 0x244049887905fa) (w 0x1bf2048c0610e4a 0x1c7402a809382c2 0x19403086670122 0x114a048c37b00cb)))) (q (q (q (w 0xf541de81610caa 0x199c03280910296 0xb4c294406180c2 0x246110840700cb) (w 0x34a0d5c7f70935 0x1b0a069c1590686 0x36c02941bf843e 0x12840ac84248393)) (q (w 0xd2c1df825f052e 0x26e423b80db0f96 0x56606c81c90902 0x13b20e4c3bf04bd) (w 0x6fc4c283d906de 0x12fc23d822f0786 0x11dc06d85290a4a 0x34e0ac80d302b2))) (q (q (w 0x34c06d80251705 0x1d1c2c487ae804b 0x5660d5840481a7 0x79e35882c30e69) (w 0xa8c0a481ff05fd 0x96117802508ee 0x48a084c17d0211 0x2c1c51c850504d2)) (q (w 0x7a611b83dd01d6 0x1ae20fdc2390761 0x19a10fc6970166 0xa6454f815b007a) (w 0x2154011821f0566 0xf0c1dd83bf043e 0x87e03d80cc807b 0x8862b480b50c7d))))) (q (q (q (q (w 0x88401e809d043d 0x6b424687428453 0x256c1ab84e30c2e 0x14942a8845703ae) (w 0x89c176823b951e 0x215c1318479043e 0x8a40f0810d03ca 0x20cc477802d00f2)) (q (w 0x88406b81c90716 0x3fa016c3bb007a 0x2a3c11d80ff9592 0x34406a819f00c6) (w 0x35407f4063845e 0x734547823b01a2 0x3540cf8063005e 0xba031c22f01a2))) (q (q (w 0xbe06a81cb03a2 0x98c17688ef00c5 0x20cc03d802f00fa 0xeec06e81c90716) (w 0xbc0f1803d005a 0xe2c419829300f6 0xb41dd80dd0392 0x1ec068809d007a)) (q (w 0x1122016c03d005a 0xbe0ab84910262 0x1d0c071815106b5 0x764375855f01ca) (w 0x2fc0d281ad035e 0x166430b89db0c4e 0xafc18d84e30b66 0x18e4ad809b06ae)))) (q (q (q (w 0x574031812d0c41 0x1f413188c509f6 0xbc03d80cf0066 0x1fc14a807910ae) (w 0xe2c41988ef05da 0x36c0a181c904fa 0xeec01e802d01b2 0x2d4361402d8766)) (q (w 0x28540ea402f8cfa 0xc6c41f83ab0232 0x13042784033835a 0x1e627a81d680c7) (w 0x36607e809d0185 0xa8436a40ff9022 0x15bc086c7ad0bd6 0x65c1e7412d893a))) (q (q (w 0x772098c58d0a2e 0x35401184110332 0x4b4098807b003e 0xf8c04e809703f2) (w 0x8bc021817502ee 0x58407f817502f2 0x13d400380d909ce 0x125c08a84368263)) (q (w 0x45645c82790822 0x5dc0ba8131087a 0x139c06c80ff07c6 0x3f408a407980f2) (w 0x139c1f18a731536 0x95450040d9813a 0x204454a804f081a 0x13e06c84f5026e)))))) (q (q (q (q (q (w 0x4b208ac2ab057d 0x5e40ba88ab01fa 0x1c02784890b2a 0xd84366413181fe) (w 0x27407e848901c2 0x14f4050878e81fb 0xab413084110826 0x1fac0ee41438ad6)) (q (w 0x2841b182610822 0xc6c439814306de 0x1ec0964143800e 0xf8c24480070286) (w 0x4d40ba80d501fe 0x1ae207ec0fd02ee 0xf3c10a812d812e 0x7c06641438db2))) (q (q (w 0x43c49c8411026a 0x4c407e814301ee 0x1e402780ff07c6 0x3de27a84e7009f) (w 0x1e407b80a10881 0x3de04f86d080f3 0x1e5a07ec3ad00a1 0xfdc3b189e3043a)) (q (w 0x3fe3c283fb04b6 0x97412d80a10791 0x4d622a87848263 0x23e439e8131076a) (w 0xf541d2809b0b32 0x13ac39284e9000e 0x8bc392413186f6 0xe941d981348287)))) (q (q (q (w 0x1c1bd813110de 0x4c6275814309d2 0x21ba0a8c56b0f09 0xf4417341578766) (w 0xf7421f829b0746 0xc5c3cd879708b2 0x1d8c1af87a71256 0xdac15a88730c0a)) (q (w 0x5440ab86d90636 0x1c0a1813106de 0x139c27484eb166a 0x35c1fb80dd06f6) (w 0x1ae2098c25b01b6 0x18d40a8c3b5042a 0x4d41d281310f46 0x37406d80d70db2))) (q (q (w 0xd43cd4135874a 0xf6417680ff0f4e 0x13b409887a306de 0xd0c59a81310f46) (w 0x35c18d87d7026a 0x1b640a880dd01b6 0x54606e80d701b6 0x66c10a812d0e79)) (q (w 0xe9436c81510a26 0x4b606e80d701b6 0x14fc11f832b0f35 0x36c1a18b350f46) (w 0x16cc0a8c0dd01ae 0x18b20aec1310136 0x39e3a886df01ce 0x39c3cd85b915e1))))) (q (q (q (q (w 0x12f426b815d06ea 0x1e8c1b5887f025a 0x2cd41d286d90262 0x37406b80db0686) (w 0x39e09a84630e4a 0x4b609880350f45 0x67410385770e79 0x2bc418980db01ae)) (q (w 0x1f5c096879b056e 0x2cd428786350636 0x39c3ba84f3029e 0x4c43d183fb04ae) (w 0x37406d80d70db2 0x1e439e40e7874a 0xd541f480db14fa 0x1e8a096c1d30262))) (q (q (w 0x39c36c813105ca 0x4d606d80d701ba 0x4c43d189ed0a7d 0x35c09a8343166a) (w 0x4d607380dd01b6 0x20ec280829b05bd 0x2cd424d80ff04ca 0x35c06e846309ea)) (q (w 0xbb4073825d01b6 0x1d8c1fd83f90932 0xd5409a879b0f4e 0x2842f6873c82bb) (w 0xfe424c82ed01fe 0x16cc578817907f6 0x5bc0a241618136 0x114416f805504c2)))) (q (q (q (w 0xfdc28084f90536 0xbb41fd825d04b6 0x4b20b7c3430ec6 0x143c0b7878500aa) (w 0x20ec0b087950686 0x4c418d849b0c4e 0x37406d80d70db2 0xc4c3398af101ce)) (q (w 0x1d8c1fd83f90932 0xd5409a879b0f4e 0x512096c15d0e4a 0x135439e815d8aee) (w 0xfdc22881190756 0x13dc392814f07f6 0x35c06d84f3166a 0x58604d858501ba))) (q (q (w 0x1cf43c281e902b9 0x1bc0d281ad0576 0xf742b384ad062e 0x189c30281610f2e) (w 0x143c18d836b12c2 0x13cc0a78725166a 0x1d8c096877509ee 0x1e6c57887a702f2)) (q (w 0x35c06e80e7026a 0x1d441f6825b01b6 0x1e12073c1310f46 0x8b4038873d0142) (w 0x35c06e86d901ce 0x13f42df407181b6 0xc7c1ee82a1064e 0x15243cb8265139e)))))))) (q (q (q (q (q (q (q (w 0x13d427b89e3166a 0x119c0a182db08c6 0x36c06b83f701ba 0x4c43d183fb04b6) (w 0x55c3c2886f074a 0xc6443740e780e2 0x1c40ab80e70f0a 0x22fc247412d8f2e)) (q (w 0x9840a282e905da 0x167c2db870f01c2 0x1c9459a83dd082a 0x35c06e84f709e6) (w 0x258409887a301b6 0x1e6c24d88b10636 0x1e5c09687630f4e 0x634121413581ce))) (q (q (w 0xa6c55c8673005a 0x4d42a4831f072a 0x26c1b585b30bbe 0x4b43b187a70f36) (w 0xf0c06d80d701ba 0xfec1fe852503fe 0x39c3c2886f074a 0x1652096c07102ae)) (q (w 0x1cf458a81450306 0x4643d385a10f36 0xd3422889e30536 0x35c1fb80dd025a) (w 0xff429281ff04b6 0x1e1443783a507f6 0x4b6073807102ae 0xf645ab82ed01fd)))) (q (q (q (w 0x544120836f0442 0x7fc43783c30262 0x2cd41fd83fd0a4a 0x37406d814f0a92) (w 0x55c04d85b301ae 0x39c096834300e2 0x35e22c857e80e3 0xbea06dc1ff0b29)) (q (w 0x21dc24340dd80e2 0x3fe191874281cf 0x1c4096c5d910b9 0xf5c4b88a228263) (w 0x1c4043883307b2 0x4d41b682e8826b 0x118a098c13111e6 0xf4c1a38135866a))) (q (q (w 0x4d20a1c131010a 0x4c40428143068a 0xd4a096c071025a 0x118428c413180e2) (w 0x50e038825e826b 0x21520a8c07110a5 0x1c442e415780e2 0x586038896a82bb)) (q (w 0x25b20b7c0711309 0x1c4190419b80e2 0x36038800c833f 0x200a005c0710015) (w 0x1c452041c980e2 0x7360388a168397 0x282a0e8c0710969 0x1c423941d580e2))))) (q (q (q (q (w 0x7860388a3283bb 0x2a7a0f1c071125d 0x1c411e41e580e2 0x87e03883c083d3) (w 0x14da113c07108bd 0x1c4587422980e2 0x8f603888788477 0x2d6a121c0710565)) (q (w 0x1c4029425580e2 0x95e03882d080a7 0xe7a12dc07115a1 0x1c436d425d80e2) (w 0x85e038821684bf 0x10a2074c07101d1 0x1c4166426380e2 0x9be03883c684d3))) (q (q (w 0x7c20e7c071039d 0x1c41f941f180e2 0x4be038812e84f3 0x240a104c0710411) (w 0x1c4123428b80e2 0x1260388048848f 0xb22149c0710ac5 0x1c45c1429580e2)) (q (w 0xa8e0388364852f 0x5b20f9c07103e5 0x1c41b4416d80e2 0xab6038833a8557) (w 0x6a20e2c0710389 0x1c428441a980e2 0xade03882f88567 0x2a32144c0710511)))) (q (q (q (w 0x8f40ea407180e2 0x22a2129c25904a6 0x159a12cc24d049e 0xae6126824f0982) (w 0x93c12586c706cd 0x12dc2d1875a8577 0xf6c176805f08ae 0xdac2e5860505be)) (q (w 0x10e41258249057e 0x5e40cc866b045e 0x76202fc22f0576 0x26c1b3859902d6) (w 0x75c117824f0496 0x17e3a5805f03a6 0xd0c02f843901b1 0x276c27986ea80bf))) (q (q (w 0x74c02f81d7085e 0x18a44ed823280bf 0x93412781ad0962 0x17e02f87330686) (w 0x17e02f84f30e99 0x9040bc81ff056d 0x93c49440d9848a 0x140a0b5c397049a)) (q (w 0x1d7423581cb077e 0xd742e988e704b2 0x1d6c126824906de 0xab41a141d78e9a) (w 0x1d3a119c05f0eaa 0xf541d28247072a 0x18c314868d0bca 0x75c119875d04b2)))))) (q (q (q (q (q (w 0x139c279875b0e9a 0x17c3aa824d0496 0x92408a405f8686 0x18e0a7874d049a) (w 0x25c35741d782d6 0x6643358043016a 0x2c541be849f02f2 0x13640eb8733026e)) (q (w 0x1cca0ebc05f00c6 0x18c26c816b0796 0x1022031c1d700be 0x1c040ebc0eb0356) (w 0x1d4c127824900c6 0x9240eb406380be 0x1baa119c753049e 0x8bc031425989d2))) (q (q (w 0xb7c05c843e80c7 0x258441d89350806 0x92c124831b0936 0x17c3a9822f049e) (w 0x102205cc0630eaa 0xd9c4b08119142a 0x93c12582490636 0x17c3a980630eaa)) (q (w 0x75a031c0b908ce 0x1d4c0318701046e 0x17e127824900be 0xdec3a985b70eb5) (w 0x6ac12782490686 0x93c124890680c7 0x6ae11b80628173 0xe941ca80a10e9d)))) (q (q (q (w 0xafc25f85e50a4e 0x934127824b0ace 0xae43ae80db046e 0x1d5c0c182370eb6) (w 0x139c3a940db80be 0x8dc18d89610172 0x1c0205cc70101b6 0x2e402f87570356)) (q (w 0x24ac5b8844e8173 0x8dc0b540db8562 0x2e605c87330e02 0x8ca0d5c7cd03c5) (w 0x1c0411b80b90686 0x16dc12c875a8173 0x92418d887312c2 0x119c02f8757049e))) (q (q (w 0x5aa0ebc75305b6 0x8b4031416b845a 0x1ccc02f875702d6 0x121440883da80c7) (w 0x100c20482df01c2 0x126c4b0883b126a 0x93c12582490636 0x17c3ab87530172)) (q (w 0x8bc03181d70e96 0x75e11782be80c7 0x162c1cd80a30e9d 0x9341258137152a) (w 0x1244548800c8147 0x26f42c5875d1272 0x126c08c8935152a 0x92c051875506ce))))) (q (q (q (q (w 0x17c3ab81d3049e 0x75c2f28063045e 0xe5c258400d8172 0x934127800d0342) (w 0x5ac399400d845e 0x360318343001a 0x17e00684630e35 0x18e00684f70e35)) (q (w 0x28e00684f50e35 0x25841ae84fd0f91 0xafc2b3831b13b6 0x18c3a684eb0eb6) (w 0x1c0411880a30ea6 0x1c6c126824f0492 0x1d32031c05f001a 0x13f43ab835d0546))) (q (q (w 0x25843ae87c90b6e 0x159c18d82b913b6 0x9341278249057e 0x1f438d40a380be) (w 0x15d40d940b9801a 0x41407884c50ae6 0x10243e484ab0962 0x175c2e987f711ce)) (q (w 0x2e4346837906ba 0x28c11684f70e9a 0xc12782490ea6 0x3438d824d000a) (w 0x17c3ad806302c6 0x13ac006871b09ea 0xc52001c00d0e36 0x54404883d704ae)))) (q (q (q (w 0x161e1899501ba 0x6f2006c0831091 0x2cc26f405f838e 0x24605b851a80c7) (w 0x23e3df808f0e85 0x150a051c2310291 0x2e6001805900ae 0xc8c395844703b1)) (q (w 0x1c62078c31b107e 0x8bc116810589d6 0x1c6404080f682d7 0x6e20d9c22f045a) (w 0x14c23182bd0aba 0x3ec39f851d0e86 0x1cdc04086d1007e 0x214056846700fa))) (q (q (w 0x1d1c0d982670e72 0x8b4410822f0e32 0x6f62cd8a068367 0x11fa0b5c16b0365) (w 0xa842f541b38462 0x16d456087590372 0x274050856f1512 0x20403e846309d6)) (q (w 0x119c16d84f50366 0x1054243416b82d6 0x8bc0b581928367 0x30430686e482d7) (w 0x5ac0ac41938176 0x6e60b582be82b3 0xd5a04dc16b0135 0x6f409741c782d6))))))) (q (q (q (q (q (q (w 0x5ac2518148825f 0x75e3008422837b 0x5220f1c16b09c5 0x256c021414982d6) (w 0x5ac22a422d82d6 0x860b58020845f 0xf5a118c1ff0291 0x912119c25b077e)) (q (w 0x5ac11f423782d6 0x7660b581d8847f 0x48a120c16b0481 0x5ac4dd41238006) (w 0x9260b58586848b 0xc6a125c16b09d9 0x5ac1b5424d82d6 0x9660b5849a849f))) (q (q (w 0x225212dc16b09dd 0xc31c426782d6 0xab6001854c8547 0x16f2128c00304a1) (w 0x5ac46842b98006 0x5ac00185c28577 0x5160b58144857f 0x392161c16b14a1)) (q (w 0x5ac28240e58006 0xb360b586348593 0xa42167c16b0c8d 0xc03a429182d6) (w 0xb460b5851880eb 0x14fa0b4c16b02d1 0x5ac29e42d382d6 0xb6e0b584c285b3)))) (q (q (q (w 0x14ca172c16b0a5d 0x5ac02142e782d6 0xad60b582b48087 0x87217bc16b06cd) (w 0x5ac29d421d82d6 0x76e0b581da85f3 0x23217dc16b0645 0x5ac245408d82d6)) (q (w 0x7060b581c085fb 0xbfe001816b067d 0x44218bc16b06c1 0x5ac221411182d6) (w 0xc0b580148633 0xc0b58126802b 0xc6e00183f0824f 0xe001816b05e1))) (q (q (w 0x41a152c16b0549 0x5ac1ad410782d6 0xa0e0b5828285e3 0x79a09ac16b0269) (w 0x5ac06b41e782d6 0xc860b589dc81af 0x15e208ac16b0229 0x5ac2b5432382d6)) (q (w 0xce0b58032864f 0x4ca195c16b0afd 0x5ac2cb413382d6 0xcee0b58594866b) (w 0x36207fc16b01fd 0x5ac04740d982d6 0x3c60b580f0811f 0x1cac0a28447062d))))) (q (q (q (q (w 0xcfe2ef824e82d7 0xa5a1a0c1c70b51 0x15dc02742898512 0x6c60d881ec809f) (w 0x7b63dc80a50e81 0x16ba14bc14f0949 0x92c0f181b90952 0xd364ed81b88697)) (q (w 0x8241eb434f86be 0x27404a81f68413 0xd5603d85c086a7 0xcaa00ec01d14e5) (w 0xb841654015802a 0x20bc12042e18d3a 0x28b415c4357927a 0x1b140e086be8573))) (q (q (w 0x82e0fb820a8383 0xc21adc4bf0495 0xc6033806b0226 0x8a033c0b70cd1) (w 0x2dc09c411380fe 0x44c04a8083001e 0x34124814e8227 0xcdc05985e9080e)) (q (w 0xe041b781250106 0x18fa006c07f07b2 0x33c06680b304aa 0x584092808301a2) (w 0x44c03f800d0612 0x214279897a801b 0x1afc0c1833a810b 0x7dc09283130166)))) (q (q (q (w 0xc240b08243012a 0x44c0068085028a 0x11c018407f80fe 0x10ec1ec837f02c2) (w 0x44c006807f0106 0x11e04587c48063 0x51203fc10b0289 0xbf425340858332)) (q (w 0x3404e80308117 0xc60ba8144801b 0x522085c12b0289 0xb940a24113840e) (w 0x4ae07081d8824b 0x52209cc3270861 0xab42f84175840a 0x5cc0a2419987c2))) (q (q (w 0xab60fb814882e7 0x7a427080d50339 0x11ac21282b7155a 0xa1420d8b0281ab) (w 0x3540ff8223044a 0x6761e2826e81ab 0x1cbc3e282071279 0xee40e5805283d3)) (q (w 0x26c2d980d88397 0x1d1c12487488447 0x2c425b8730844b 0xa1625b874684df) (w 0x3ca172c4f50055 0x173c2b6800105e2 0x61c0c58a2d0a8e 0x276c0e385a90676)))))) (q (q (q (q (q (w 0x141c37640018372 0x177451d40bb8176 0x3ce1d982ab042e 0x1164177817f05fd) (w 0x1d0c3a48183085a 0x1cec39a87470e82 0x1d2210bc1c70c2e 0x1d1c3a08743020e)) (q (w 0x4ce099858e85df 0xbf635d82570d31 0xb6433f836f04a9 0x5120c4c41d0312) (w 0x1484268417782ee 0x7944ca891e84ab 0xcde1e180dd0262 0xb562a7862f05a9))) (q (q (w 0xd7634c80dd0ce9 0x51216dc36f05b5 0xdbc169435f8b62 0x1ebc054878e86c3) (w 0xd9e231802a86cb 0x3407783750505 0x22e266808a8507 0x1d221b4c2570d45)) (q (w 0xdae334868b01ba 0x8da1b6c361018d 0x54c15b43758316 0x4f60aa8919027a) (w 0x1ec20a9c1130f71 0x18f437c415588ca 0xade05e80c10dd2 0xc521becb330ed9)))) (q (q (q (w 0x66218ac3d7132a 0x35c00a40c18182 0x66413581228333 0xcd420c81af034a) (w 0x1cec07585a7125a 0x1d0438c873f0d9e 0x48e1268961107e 0x1d943b6837d0365)) (q (w 0x7142c041998ed2 0x1ce40548734835f 0xd361a681b38e7e 0x1cfc3a182d30e8d) (w 0xac409681aa86ff 0x7600e893a825b 0x104c13084b905c5 0x15942d3873f120e))) (q (q (w 0x25403d88488357 0xa5e14b801c84c3 0xfe5b1803f0039 0x7d2158c00914e5) (w 0x69e04d8557034e 0xa9c0d381b101c9 0x15c4195844508ba 0x1c9c12786050e46)) (q (w 0x69e285814481cb 0xb2c0ec840105b1 0x7d606e89468363 0xac2153c3790695) (w 0x1cdc1bf42e395ce 0x1edc165869a8657 0x30408f813486ff 0x181c0ac826b0fb6))))) (q (q (q (q (w 0x9344b08415114e 0x26c2cc80eb03b6 0x1e3a060c23510ca 0x47e3a387c5053a) (w 0x8f20acc41505c1 0x7360e6823b107a 0x8ee18082790565 0x8f639b834b0e8d)) (q (w 0xa8c124426b815a 0xa9418c83df0bde 0x1d243a387390982 0x4dc0a242498e86) (w 0x3e607c8144826f 0x5120cbc1970289 0x24ec0a24195832a 0xa762a8814484f3))) (q (q (w 0x512151c9390289 0x20440a242a5952e 0xc6657e81448567 0x5121a5caa10289) (w 0x43c0a240fb81f6 0x3d607a8144821f 0x1da1c0caeb0289 0x58c09e407782c6)) (q (w 0xe0e2378144827b 0x105a197c32f0289 0x58c09f438982c6 0xe2e1e68144827f) (w 0x5121caca950289 0x2d8c0a243978926 0xe7e2c981448737 0x5121d1c5c50289)))) (q (q (q (w 0xca40a243b58bc6 0xc7618e81448653 0x5121dcc43d0289 0x20ac0a240338066) (w 0x2600481448777 0x5121dec5770289 0x58c0b5404f809e 0x3560b180d482d7)) (q (w 0x5120b1c2970289 0xac40a2401d803a 0xfe01f8144852f 0x3ba0a2c2e30289) (w 0x6c14640ef801a 0x46452d401b80da 0xfc04f801c851b 0x76402a81a6807f))) (q (q (w 0xc20d3c67f0ede 0x2a1402180e102f2 0xb52158c09b0b32 0x18cc0c581870402) (w 0x62e0e384b70292 0xa16ac1ff0521 0x3ac18b4003899a 0x19a21dfc73f05c7)) (q (w 0x6341b783c18486 0x16a406c874305a6 0xf1e39f81c7096e 0xb6e06383c305b5) (w 0x19841218361113d 0x137c16d86bf031a 0x16a41e384b70292 0x95c15e4361838e))))))))) (q (q (q (q (q (q (q (q (w 0xd821e3c0c7039a 0xd860e385a901b2 0x1fc45d844b05d5 0x31c203815d003e) (w 0xd2c42542eb852e 0x2bec158818a8797 0xf2c05286f90f4a 0x12dc0a4817903ee)) (q (w 0x71c2d48361011e 0x16c0258974879b 0x6240c781c502da 0x80437c87a50f62) (w 0x53412983cb014a 0x5240bc81ff03ee 0xf342418383096e 0x16a41b081d30012))) (q (q (w 0x16e301804b838e 0x19fa0b6c1af0cd1 0x5b40528189835e 0x12dc0a4817903ee) (w 0x12c02d808f0692 0x12e1b081c70b52 0x16e165837901cd 0xaba073c12d0289)) (q (w 0x63e03d82690192 0x56202dc26500b5 0x6e416c818f13b6 0xecc09683d506de) (w 0x512096c1d30012 0x5a418b418f85d6 0xdbc1ec82ed091e 0x71c30b82d3082a)))) (q (q (q (w 0x5a41aa82e082d3 0x4b40c781b913b6 0xd72096c1d30012 0x21a0b4c0b50166) (w 0x67c18a81950696 0x2cd412584bf09b6 0xbac236836f0432 0x5a435d80c70786)) (q (w 0x74c1f480ef025a 0x742043c04b001a 0x95451a84e5086a 0x74c1f4808708d6) (w 0xb8c043c04b001a 0x149c1b7835a825b 0x1aec0ff80c70786 0x4b43d5816905e2))) (q (q (w 0x21c02581c70b52 0x55c27281d4825b 0x11ac09e8a3509b2 0x39a043c087025a) (w 0xdbc12140e785d6 0x1ec191832a825b 0x12c00681d3052e 0x166447c834c82d3)) (q (w 0x2b74011418f8136 0x185400141af8132 0xdc41fa86a3040e 0x564169803500b6) (w 0x71c31986170b52 0x64c0dc89db05c2 0x2001c24d12c2 0x1ec410381d90116))))) (q (q (q (q (w 0xa0c0c980030f26 0x276c4b0819905c2 0x16a431986450b32 0x71c04d81b9049a) (w 0xe440c2832b035e 0x21c02580ef001a 0x2bec247400182d2 0x16a430b8b410bda)) (q (w 0x71c41282ed02f2 0x7c479834b0656 0x340e9829700f6 0xa02dc0870096) (w 0xcac0cc82e10506 0x12c077800d022e 0x18cc0e98009010e 0x16c0dc89db038e))) (q (q (w 0xe9c1d482508007 0xa0c0c382bf0196 0x81c51485ed0116 0x1e4c3d587b10f0e) (w 0x1914001873f0dca 0x40e385a90c66 0x1aa000c0870096 0x8c0268313010a)) (q (w 0x34123898d0132 0x11d2001c3830012 0xd1c1a888230192 0xc1c0b7819f07aa) (w 0x7dc19d8179061e 0x1cd2026c25700f6 0x3bc0068737056a 0x1a3c1be81b080b7)))) (q (q (q (w 0x6e44ed809b0b32 0xc4c02e865e80d7 0x1a8c2f68179061e 0x16c03582650596) (w 0x6e42d489db009a 0x13619980ef038e 0x22e2c080850389 0xe7c17e80b50ce9)) (q (w 0x22c35d40cb8112 0x1a6405b80b30cea 0xc0c7804d0196 0xccc0e9800901de) (w 0x602580870002 0xe3a484c10a61 0x2025c3030411 0x4743d8404d85c6))) (q (q (w 0x16a4026873f0f56 0x22e0008087038e 0x60418783130ce9 0x81c19d80cb82f2) (w 0x13439f81178f62 0x60458001010e 0x101c1e281e50cf9 0x10c36181ff031a)) (q (w 0x71c2d484df0292 0x21e3de82b1009b 0x31c3b6836f0569 0x21c07781bf01ce) (w 0x43d7874703a6 0x57419b80c0810f 0xbd422b88bb0a06 0x31c20383c305da)))))) (q (q (q (q (q (w 0x60c11b80ef037e 0x1d1c21c81d3010e 0x185c2d487bd0f5e 0x1bda043c001038e) (w 0x242f681790696 0xbc40e385a903a6 0x16a404387c5040e 0x43de8747038e)) (q (w 0x6fc0ba86c2810f 0x40438747078e 0xc4c02e867c8117 0x16a42f68179061e) (w 0x22c3e28113038e 0x604380010e8e 0x1760bc812b0061 0x21e04d85990086))) (q (q (w 0x22e1fa83ef0959 0x2a1410080e309a5 0x1cfc37281ad0406 0x2a12060c2f10042) (w 0xdec00040e7888e 0xaa40cd83c0823b 0xa6c227845708e2 0x1d0c39a826505be)) (q (w 0xbb407480ef0e7e 0x172c01980e983ba 0x21c0e381b90c2e 0x41bd800109b2) (w 0x3fc17d80e682b3 0x57604d859903a6 0x185c074416982b2 0x40dc85cb038e)))) (q (q (q (w 0x302074c16909b2 0x39c045c1ad0116 0x13ec21c81d301d2 0x16640e385a90a22) (w 0x56412686270136 0x306000837b0002 0x71c2d4808b0f7d 0x934313809b0b32)) (q (w 0x5140cd80708117 0x9a06dc0db112e 0x36c1a681850132 0x426c80c103a6) (w 0x36e191808701de 0x1c603881e1043d 0x22a073c0210e7d 0x10e406d83bf110a))) (q (q (w 0x474060800109f6 0x2d45ab86688117 0x30601386ad071a 0x1ec406dc0eb1509) (w 0xec2074c09b0b32 0x2c42cc8557040e 0x20d2058c0e90136 0x8ec04540e9871a)) (q (w 0x1374556411d8002 0x7bc0cb825f03fe 0x24640e481190662 0x16d20a2ca1908d6) (w 0xb0439a415980f6 0x51409741698e7e 0x61614a81b2828b 0x22c0e984e9000e))))) (q (q (q (q (w 0x40dc89db023a 0x514144820a830f 0x26c2ab8187035a 0x22c26c811d0002) (w 0x22c09e80b0828b 0xdec0a2818709b2 0x61404540b18002 0x2c4077811d0002)) (q (w 0x4bc0dc89db0416 0x22c08e84d9052a 0x22c00082890002 0x7da000c00106f6) (w 0x2c7a045c1790796 0x98c06340b18a8a 0x2641358249023b 0x3bc00683ff0872))) (q (q (w 0x4f600080870e76 0x19a406e80f70491 0x9c356807b016a 0xffc21c873b027a) (w 0xc8c000808701de 0x37401683d481ef 0x340c8413d84c6 0x13042058738828b)) (q (w 0x1d243458099000e 0x74c1e38257039a 0x3da0c2c74701ee 0xe944f641878396) (w 0x7dc3a483210586 0x1d1c0c286ad030e 0xda40588790830f 0x1f120c8cb690163)))) (q (q (q (w 0x264003819116d2 0x6460e983c7039a 0x6440e581f706ad 0x19a20c3c0f7030e) (w 0x9c356839f016a 0x6160c380f7030a 0x2c426085a50ab5 0x1674473863303d2)) (q (w 0x26447c859110ce 0x19fa058c1d304ae 0x1ad20c8c6c5016a 0x5e411f419386b2) (w 0x50a0cbc5b3063a 0x26342c0832f075e 0x66e0068023028a 0x64c2d281970c55))) (q (q (w 0x91c1cf802f0322 0x72c05881f70336 0x61c00680ef030a 0xbe07b800103a6) (w 0xbc3a386030e85 0x3de17d87bc8163 0x23c0638229080d 0x61613881bd0b52)) (q (w 0x1a7415d8b1f0f15 0x31c08e836f0132 0x61e30181bd0786 0x1c0c38b690f7d) (w 0xbc0e98603030a 0x2c601780f70162 0x92207bc11d0279 0xcec07b81f70132))))))) (q (q (q (q (q (q (w 0x41ff843904d6 0x1cec05880ef001a 0x2c601787430306 0x16642ab83b10bd9) (w 0x2c208ec2070b66 0x4f611180b18646 0x5240bc816d03ed 0x1d1c09e84b70692)) (q (w 0x7da09ec0b1005e 0x29448681790312 0x36625b80d90482 0x35436182050a55) (w 0x16a406c80a50f8a 0xbc000813d04e2 0x3f43a4402f8162 0x3dc2f287390d5a))) (q (q (w 0x9ac0dc824704ae 0xbc077800d0162 0xbe00083430646 0xba058c0710181) (w 0x82a000c00109ce 0x4079402f8132 0x52410781468183 0x1d2406b89bd0076)) (q (w 0x1d043a183750182 0x16a439d873f0aca 0x41278605038e 0x1a6c03186bc8077) (w 0x304017803a81ab 0x40e9803e805f 0xc9401b81268077 0x189c25884ad067a)))) (q (q (q (w 0x116c22e8a3f049a 0x93c30282a1087e 0x69401b84c68183 0xa8421f845d0182) (w 0x181401d8735147e 0x159439f873b049e 0xdd401787390e82 0x40e385a90e86)) (q (w 0x8cc1848160805f 0xc8c01740378486 0x2c40a8823c805f 0xcc060c0ef001a) (w 0x3bc00080f3031e 0xc3a34033805e 0x6a40f880268007 0xd3439a82a90cd2))) (q (q (w 0x1d2422c80030162 0x18cc30b87410e86 0xbc0778001038e 0x1eca001c3230066) (w 0x574001402f85f6 0x74c09187428067 0x1ea2058c0030002 0x404d85990042)) (q (w 0x3bc05885ad0006 0x552001c0030066 0x860d6812101b6 0x3cc39a80ab0e71) (w 0x179407787410182 0xc8c019c0010372 0xb3a058c0870157 0x8e41b783a510f6))))) (q (q (q (q (w 0x1d1c1778225141e 0x1d0404381c70c8a 0x2c43a487430002 0xe191800309ce) (w 0xa058c0bd0175 0x256c25b40bb81fe 0xbec35f87bd0092 0x2f605181ff040a)) (q (w 0x1afc03880490469 0xa1c17d81ff040a 0x400180bd005e 0x1efa017c0bb035a) (w 0x54c0908465102a 0x16a405d81ad005e 0xbe0008003038e 0x3741ea840f04d5))) (q (q (w 0xc7c12d8669074a 0x30439c873500aa 0x276c0e9874101e6 0xbc077800d0372) (w 0x12619180030002 0x87c013838d07b1 0x5fc16282fe80e3 0xbb40388747141e)) (q (w 0x1d240c1842d08b2 0x185c39d87410e86 0x12401781c70c8a 0x404d85850162) (w 0x16a45a140bb8006 0x2ec0248001038e 0x7ec00180bb0b5a 0x16642ab802f0176)))) (q (q (q (w 0xdec001c0030136 0x19a409682d2805f 0x12dc1a1818d0e7e 0x1d0c001802f0e8e) (w 0x12dc04582408093 0xdec0e385a90e8e 0xa12024c0490006 0xdec3a180490306)) (q (w 0x22641b540498006 0x185c3a38089082a 0x1cd40e3802f00b6 0x14441a181630e7e) (w 0x1243a180010006 0x185426682b88113 0x105401a82831182 0x185c39d86cf0e8e))) (q (q (w 0xce41bd81c70c66 0x1cd413282b5022a 0xc0e9873f007e 0x1d043a1874908b2) (w 0x12407780010112 0xfe0958278806b 0xd600183430069 0xbc195815103e9)) (q (w 0x2260248035001a 0xbb455280710e8d 0x71c22c82cf0c2e 0x1d0439f80890e92) (w 0xd40c180490002 0xd600183430e86 0x62a024c4150315 0x11c05287a515f6)))))) (q (q (q (q (q (w 0x16a404782b70006 0x1c601a8001038e 0x122026c04d0f79 0x6f444f86b70d4a) (w 0x52426f804d05b6 0xd41a181c70b52 0xbc024c0030a22 0xb2c2b68016809b)) (q (w 0x1a8c003854703b2 0x9843e284f306ea 0x7dc04786f90f4a 0x276c10382010406) (w 0x6e40a485a90b32 0x1c41ff81c70136 0x5e01a804d03a6 0x5a00ec0950039))) (q (q (w 0x180c0234017805e 0x1240e385a9011e 0x5e0178001002e 0x2540ac836d0ded) (w 0x2d435e404780f6 0x87433640498cee 0x87435d404d8cea 0x3bc02680b50d62)) (q (w 0x1c60ab83d6809b 0x8c49983c31329 0x166401f4089801a 0x1a8a01fc0010136) (w 0x2ae2045c67f016e 0x9840c840418082 0x12fc13a806c811f 0xa6412580a583fe)))) (q (q (q (w 0xe3c0df836f05e2 0x37419b81e50486 0x12cc0e385a9001a 0x101c03283148177) (w 0x15413940658786 0x7fc10280650cc2 0x101c011405585e2 0x2ec02a81510526)) (q (w 0x71c2d48003006a 0xbc01f8001002e 0x1a7405986be805f 0x19606e833700ab) (w 0x2ee5a081510469 0x2ec0f281dd00c9 0xc00084b3005e 0x78a00bc03f002e))) (q (q (w 0x37c17b803900ea 0x4c071854f0be2 0x1e9440685890a0e 0x17b45a182010406) (w 0xd4001818305e2 0x161405881c70b52 0xfc00080170136 0x1ecc103850c8007)) (q (w 0x5c01a80030f7e 0xba2001c03f0002 0x4e59c83050036 0x14c1878307033d) (w 0x12dc2cc805c802f 0xc8c3a3809b0066 0xa2c1f583b68037 0x5dc1cd8a6305d2))))) (q (q (q (q (w 0x74c2e381730546 0x53c1a180250002 0x5c345402f8006 0x12dc13281790596) (w 0x1c3a3873f0e6a 0xbc0dc89db029e 0xc0e9801b0686 0x99416586808067)) (q (w 0x79c0bc889f002e 0xb6c25b824109be 0x71c2d4814f000e 0xd0c01781b913b6) (w 0xcc00181d30036 0xd62a980c6802f 0xd401cc4df0d85 0x5c3d7876d04ca))) (q (q (w 0x6e42d489db0066 0xbc0a78007038e 0x5e0e9801b0686 0x12fc291849502e5) (w 0x2541b781410496 0x941e18407018e 0x1c2019c0030002 0x23bc024804d05da)) (q (w 0x74c0a280dd0326 0xfe00182ab0002 0x6c1a1802f0066 0x99401a4033802e) (w 0xfc01987af0eda 0xd0c01781b913b6 0x5e00d801701de 0xc6a00dc3c30b01)))) (q (q (q (w 0x15c02c87150402 0x4c0ed876d0172 0x2cdc37a87a10262 0x5f40bd817903a6) (w 0x672017c1810cfa 0x19f40ff81790622 0xce1a481490086 0xd611c8589113d)) (q (w 0x34a01fc3230685 0x155c2cc8585005e 0x1f4c3a380030136 0xbe0df803f0002) (w 0x1d202ec0e7002d 0x1c035805900ae 0xdc06e8013125a 0x227c35b866101d6))) (q (q (w 0xd2402e84df05b6 0x16640e385a90292 0x5f40bd81790136 0x5c00181d3096e) (w 0x19a412e85808027 0x2a140b283aa80af 0x15c1a1809b0b32 0x12dc1a481790026)) (q (w 0x55a009c003002e 0xc4c121806d0532 0x5e40c0867d0b02 0x1edc04d858501a6) (w 0x15e0018001002e 0x4c3db85ad0e8d 0xe202cc0170002 0x16a402b80590066)))))))) (q (q (q (q (q (q (q (w 0x5c0098747038e 0x166402e40138006 0xb8c06540338136 0x12fc29381ff0676) (w 0xf0c063836f0496 0x12406e80d48073 0x15c01a850c80af 0x4c00b80330072)) (q (w 0x26c2c281c70b52 0x1a2a019c0030002 0xf0c12b858100ce 0x2cc05a836a806b) (w 0xd628880350d5a 0x4c01a803f0065 0xbc3db40338006 0x5c00980350066))) (q (q (w 0x86a009c0030002 0x24b40818017834a 0xc41c080e10202 0x5240218179029a) (w 0x94288800103a6 0x1664001873b0d9e 0xb1c213402f8136 0xcd457281030502)) (q (w 0xc41c080e10202 0x10c108820d02f2 0x13ec01284830292 0x1cfc3a0873b0d9e) (w 0x41bd824d12c2 0xc60e980030026 0x24b40a6817d002d 0x26c2cc81490086)))) (q (q (q (w 0x46c0bd84d4802f 0x5c10681088067 0x120c2b281490086 0x1b3c27d85110006) (w 0x9344b080eb0e76 0x4c04d85850066 0x5e00087410e7e 0x5e00b8031005d)) (q (w 0x6c44f402f8562 0x146c07581490cea 0x16a40018a85005e 0x5c04d8599038e) (w 0x4c273801306f6 0x4e009837b0156 0x7dc0bc81c507a9 0x89412084b706de))) (q (q (w 0x5e00180130e8e 0x16a400b82890559 0x6e0018013038e 0x91c135402f8646) (w 0x34001834d052a 0xbe017803b01de 0xba018c08f0115 0x840f6402f8646)) (q (w 0x16640e385a90036 0xbc00080130136 0x5a418081aa8037 0x258400181d30aca) (w 0xbc0008013049a 0x1ee200dc01b01de 0xbc00d8021023a 0x4009809b0b32))))) (q (q (q (q (w 0x90400e81f68037 0x71c2d480010026 0x69a00ec73f05c6 0x9bc0bc830f0626) (w 0x26c2cc81d30f8a 0x7400080130666 0x44c00d837b0006 0x2d4356401d803a)) (q (w 0x16c1cf82570cd2 0xc00e83330e7e 0x95c1cf80488043 0x1ea43b3826506fe) (w 0xc3a017c33301de 0xc4019c313010a 0xd140d08a58806b 0x7141ea81e3168e))) (q (q (w 0x5bc18681d304ae 0x1340c94039861e 0x5bc0f980390077 0x3418782ed061a) (w 0x6e44ed802f0666 0x5e42f6402f8066 0x840e385a9005e 0x7401a80010036)) (q (w 0x6c1bd80030026 0x45a00dc3bf0003 0x4c001801b05c6 0x5c1a140018002) (w 0xfc0e385a90002 0x95c35640178002 0x19c334868b016a 0x65c1a1401b8066)))) (q (q (q (w 0x5c00d8035040e 0x400980030136 0x7610981d68037 0x91c0fb89490599) (w 0x34001826b04ae 0xd0c0098749002e 0x5e000803f0002 0x60418783130cf9)) (q (w 0x1d1c3e281c302f2 0xc009801b002e 0x1a6a000c00109ce 0x24a001c677016e) (w 0x27c18c40138002 0x1aac0ba8718802f 0xe5c00dc00100c2 0x841cb802a8043))) (q (q (w 0x13dc00940218002 0xbc252827a805f 0x84009835f002e 0x8627a801a802f) (w 0x5c00082e5002e 0xac17d872a802f 0x1702017c0170002 0x71c2d480c505f2)) (q (w 0x20401784f700e6 0x2c7c37b4035805e 0x1dc04088810dba 0x6e44ed80ef09b2) (w 0x34039802f002e 0xe60178463006a 0x1a7201fcac113c9 0x27c17d878b163e)))))) (q (q (q (q (q (w 0x6e44ed807d007e 0x5c01784f7015a 0x155454586c2807f 0xfc3a387bd0306) (w 0x204017403f802e 0xfe0178463007e 0x1f400180410bd5 0x9e4258026809b)) (q (w 0x2a2c04a83790a69 0x8c020851480af 0x143410284cf00ae 0x134077807d004e) (w 0xe4017803f002e 0x9e199802f0102 0x9c00082e50042 0x412017c4e7004f))) (q (q (w 0xb5a01cc0270002 0x155416886ab01ca 0x1cac59887290306 0xd427580170002) (w 0x9c1bd80270072 0x5e40574017805e 0x1aac1028291005f 0x9c14480010e32)) (q (w 0x5e01384eb002e 0x9c00084eb0055 0x2b0415a4017802e 0x27c013c5b50daa) (w 0x13dc056807d0102 0x6a01ac01b002e 0xa3c334403989ee 0x5c3a387350e7e)))) (q (q (q (w 0x1d841be8540807f 0xd944ef86e28083 0x1361b1804104ca 0x276c01c80ad00fa) (w 0x6c00b80350372 0xd4275801a806b 0x4e27580128073 0x8400d803908c5)) (q (w 0x1f4031869c8043 0xa7201cc0950d7e 0x10202bc31903be 0x90c079836f0dc6) (w 0x77c13c405981de 0x8402bc02b00ae 0xbb417a405b8002 0xf428183d708ae))) (q (q (w 0x11f202ec24301ba 0x964458805d1222 0x84015808109b2 0xac231805b0002) (w 0x16202ec0010042 0x5c0dc89db01ba 0xd4c42440598042 0x85c5a1850d040e)) (q (w 0x160c2d480b100b2 0x20400b8259038e 0x60c00080210056 0xac231805d00b6) (w 0x22202cc0210002 0x25423e405b81ee 0x5c02d807d0046 0x84015808100b2))))) (q (q (q (q (w 0x401584630002 0xb409d405b8042 0x22402380490076 0x41c545402d81e6) (w 0x81c03e80030046 0x22c401f802d0062 0xac040801704b2 0x16c23180010042)) (q (w 0x16401080010056 0x4010802b09ea 0x17041a080388007 0x8401587430102) (w 0xac27580030002 0x792001c0010042 0xb612181dd070a 0x6e00d84f50069))) (q (q (w 0x277a018c00100ae 0x1041b186e304ca 0x34077842f13b6 0x2640018257002e) (w 0xac27a80310036 0x2a2a00bc0010036 0x6c01580170102 0x1f401540178002)) (q (w 0x212201ac0010036 0x7dc54982cd013e 0xc4c1d2803d123e 0x8c001800d0b02) (w 0xd600b801b006a 0xe600080810055 0x155c3508247023d 0x26c05986450bca)))) (q (q (q (w 0x6fc3618271085e 0x5c01c80350e8e 0x5e001801b0062 0x2a434c40138026) (w 0x4e200dc68f0d26 0xa018c1b913b6 0x199a01ac0170512 0x81414881810a3e)) (q (w 0x1c64015814b0d56 0x4c01a80030002 0xc27580168007 0x41b380208007) (w 0xe0f580018006 0x2009c559151d 0x4dc0004017836e 0xd605080008043))) (q (q (w 0x201cc09d0001 0x7f4000403b812e 0xfe0858000807b 0x2020c1f90001) (w 0x15f400040478ade 0x15e15280008093 0x202cc2b30001 0xc10d405b9552)) (q (w 0x18e53b800080bb 0x2033c4af0001 0x152c000406b90da 0x1c61c9800080db) (w 0x2039c13f0001 0xe8c00040758376 0x1f61da800080ef 0x2042c3290001))))))) (q (q (q (w 0xeec000408b8772 0x24e1de8000811f 0x2027c04f0001 0x14000407980f2) (w 0xe00181b48003 0xf2002c19501e9 0x43c46940138026 0x7c13d40958fb2)) (q (w 0x7e049807714ba 0xa5a03bc09307d1 0x7e00f809780fa 0x19c023830b0da9) (w 0x4cc3c440998072 0x16c1d28457045e 0x8c400940498092 0x22c00282268027))) (q (w 0x4640924005807e 0x22e01a801e80b7 0x16425d82d50079 0x2402b817302f2) (w 0x2604580350042 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16979828889),(1,282280554353289553171869614098),(2,98967523303470),(3,14362787926),(4,1058472368483450912),(5,98967590600839),(6,1761313),(7,79174099320848),(9,626470204061475273047100252192),(10,20605366676720917908702815054700265506),(11,12148170866),(13,846820508149536190439751344152),(14,2535578530763325079249585648762914),(15,1035947774955667502),(17,85772108693537),(18,139104395567159),(19,74961887246206010609680471),(20,1139540460714762354),(21,12214255649),(22,16980582545),(23,16174932017),(24,8486484171882576412759),(25,16174424110),(26,219),(27,16980304017),(28,139),(29,157),(30,12617924778),(31,11611234350),(32,1548459),(33,393248),(34,1032474637155697984122497769489),(35,1097818),(36,42041886266114733410412528151395229738),(37,1695889),(38,6937198172229635205747204971978839),(39,9150625492140961980462),(40,1558308699163549783),(41,16980517080),(42,1080949682677350433),(43,8670987648019867975726),(45,175924947804192),(46,307039355139001662269479469084),(47,1139531664219070579),(48,12215099446),(49,16644096120),(50,76473708756666323770933281),(51,1097756),(52,104581381609640746623664220),(53,16107225200),(54,846776797584769139),(56,139104060088490),(57,1053945678844493871),(58,8855504637148823732339),(59,1117019163639832622),(60,1040449173210423342),(62,15771689006),(63,126456052400174),(66,139099831689262),(67,3691364384),(68,76473708756663025706074145),(69,126457730220078),(70,70730646931578211273465906),(71,16174653486),(72,175925014765585),(73,1761326),(74,623996742093032377854448730158),(75,129208052793390),(76,113258691272811),(77,432),(81,4026916896),(82,626470204061592351791723225149),(97,11208310918),(98,11476746374),(100,15234842758),(101,1085493960878989359),(102,11342528646),(103,11610964102),(104,12147835014),(110,16979796113),(116,136905372590233),(118,37783101309053563100700689),(119,704545),(120,1080990366620311584),(123,1139539908609597473),(124,100616522227758),(125,127005875322926),(134,856725236946610734828823994455),(136,9335043359741346840601),(148,856725237389638863760793460790),(151,9335137998015014060238),(154,69520835506133846121111594),(161,14228750536),(164,491552),(167,1761394),(168,16980238489),(171,16980353224),(173,7674764354758795935880),(175,130307833176253),(181,1080990366620844079),(184,544983388365643801),(187,11409866798),(204,931005871798895170287752110158),(209,981870490875019297),(220,428),(223,1139547055636545569),(224,9298276037809067155484),(227,413),(229,1139547061341741171),(231,1135026966757605521),(234,16175038676),(236,20804198438),(238,16980582608),(241,450610),(242,14228791441),(270,3948067152569081397327),(272,6641602578040793202721),(275,98967590625448),(278,131951059394592),(279,63228093358167),(287,21475328048),(289,16980312209),(290,175930249314333),(293,8121122904),(294,420),(295,416),(298,9335169526511544115314),(307,8892393607397393498144),(310,16980517071),(319,1135020366264647741),(326,8670987648019867975723),(339,544998782669348889),(350,76473708761182572614697112),(356,517972787932479526),(358,563016481593065532),(359,563012083009585200),(362,12683968544),(364,8121024600),(366,1558296054712639567),(369,6912663599),(371,6174761042),(376,175929444237359),(377,9298240006267967348906),(381,7583686688),(395,450598),(403,63228026224727),(406,9298212941231439978587),(413,491568),(415,347),(416,321),(417,1892466),(420,3154378769),(421,11812266030),(423,5906292818),(445,2039922),(452,797231153564221487),(453,132502493650990),(458,127005002620974),(460,190221686366282),(462,1099002568724856946),(464,8486322008206566809616),(499,15705358563),(500,1117019165787865203),(519,12618694462033774927963),(533,4464621029225151258671),(535,3506223),(537,702640715096104976),(550,931005871429888218025383829558),(561,1499250),(564,139104664068210),(601,1139542662825287794),(612,2332724719933924086383570313297926),(620,15436898419),(626,139104060350578),(639,206716307021912),(641,9335169523761758806131),(662,1135039057962598461),(668,11807051246232075100192),(687,1666451723256750181),(688,927827288299634705),(704,16175038609),(716,3547447),(725,1135033560404377661),(729,3547457),(730,126453099315302),(754,3514715),(757,128652122570858),(787,3449203),(800,539769061058762446553242501160),(811,1745104),(834,83572145831960),(874,113258959781966),(982,1558308699096408138),(999,132506386596049),(1016,2040035),(1041,12013617286),(1043,4464621029226359152672),(1051,117657006293078),(1060,138547727220860),(1106,1135035759427665981),(1110,9150670557827942449320),(1116,127007553347719),(1142,7651115062),(1143,16174882969),(1150,1558304301117038671),(1161,12282323082),(1164,1139543212648317098),(1167,1117010369292337304),(1183,9262121006),(1197,131951059410991),(1221,1769677),(1222,136353804820632),(1259,16174932170),(1261,3514711),(1278,9298240006267967471818),(1325,8670987648019868237962),(1351,9335151511563211866284),(1353,138553096478876),(1356,9150548930945954291766),(1373,1080994218401956011),(1375,9150404799260976144438),(1399,981899631557959818),(1403,761937),(1419,124806650757288),(1435,9150620988537844391975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x872010c44d0e55 0x1b542da88fd15ee 0x1c03d80470bd6 0x8202cc0390126) (w 0x1640e38633010e 0x2404981b90bca 0xcfc02c40218116 0x11a41ce852680b3)) (q (w 0x5c0218179012a 0x7fc013838b0016 0xf9c04980070292 0x8402c808f0072) (w 0x2603b808b0012 0x5e02b807d0191 0xd400f803900b2 0x229410e85aa8043))) (q (q (w 0x5e401482ed0676 0x1040028abb02b6 0x8c03f898d0696 0x18cc01d81990346) (w 0x9c0268019038e 0xe400b81b913b6 0x8401a8009003e 0x8a002c093000e)) (q (w 0x2401d80050066 0x9fc0a440058042 0xe9411780468013 0x5e1c683d500f6) (w 0x19c414f845b0089 0x19043c587890ec2 0xe940a6822f00ba 0xdcc0a483d50086)))) (q (q (q (w 0xc400d836f06ee 0x93c0ee802d05da 0x69428881b913b6 0x12fc081808d017e) (w 0x1040248a8f044e 0x6e42f281290232 0xd412686270abe 0x1404b808b002e)) (q (w 0x4c0428093000e 0xcb2009c097010a 0x6611787ad0542 0x6e3c882450d69) (w 0x6e42f280090032 0x122004c09b0b66 0x24fc1c5800b00b6 0x1c00480850026))) (q (q (w 0x26c2d980390076 0x1404b80350116 0x2e002837b0126 0x8bc1d2840f07a9) (w 0x24c00380170346 0x276c005837b0076 0x1600280350372 0x1322005c0f90185)) (q (w 0xb9c13e875f0dae 0xe940ab80510732 0x244a009c1b90bca 0x2c0bb80050072) (w 0x20da002c0050072 0x2c5a005c047021a 0x5e48c846b00e2 0x33a00fc04f0685))))) (q (q (q (q (w 0xe4002803f072a 0x142738005003e 0x1e401f80fa803f 0xd0c002801f0126) (w 0x59c0214005800a 0x86179806c803f 0x3ac00f80150591 0x7e0c082d4802b)) (q (w 0x1a6c34c86830029 0x4bc4ad40158d2a 0x762013c4d9026a 0x10cc33f40298742) (w 0x19ba019c3490292 0xa9c3c7403f8692 0xf2020c7210d26 0x33c06280d10456))) (q (q (w 0x11601d80391046 0x262c1898aef13f9 0x1c018836f07b2 0x136402280810106) (w 0xd401c84e7005a 0x3240628a5a8063 0x102024c0350072 0xd4121836f064e)) (q (w 0x1360408083000e 0xf22027c52d0145 0x1604189898d0cae 0x13417d804f00af) (w 0xec00280490106 0x1a12027c031006a 0x16601c80670166 0x60c2d980a7047d)))) (q (q (q (w 0x1540e0809b045e 0x1340d1805701de 0xc4027800d00b2 0xc601a803b000a) (w 0x314007801f0079 0x7e01c80051046 0x139c26c828d004d 0x8c019402789d6)) (q (w 0xe40028027007b 0x9e018803b006a 0x8c00281cb0459 0x9e01380310076) (w 0xec026c0230459 0xf601d803c809f 0x9e0028031004e 0xec04d85b30a71))) (q (q (w 0x1ac41d6876e8063 0x3bc0d1801900a2 0x13a400480068033 0xd421785e50032) (w 0x26442440098076 0x2404080518bd6 0x9c01c8005005a 0x5404880288013)) (q (w 0x139c27480070252 0xec00480230a22 0x179404d85990b66 0x1401a8027085e) (w 0x2401180050066 0x142004c4eb0076 0x1d428140158072 0x10411783a50b02)))))) (q (q (q (q (q (w 0x2a014c98d000e 0x10bc2f280290102 0xd401c80370486 0x2e0048005004e) (w 0x247c03480830131 0xc4c4528a93074a 0x6401881490b02 0xd401d842f0bca)) (q (w 0x2401380050016 0x1cc1d2805e8017 0x199c0ff88fd004a 0x52433b866d0ce2) (w 0x10bc2f2804f0692 0x8c0028027006a 0x7a00cc03b0016 0x442013c03b0046))) (q (q (w 0x197c33e86710026 0xd412686270abe 0x4427b803f0692 0x240028019004e) (w 0xf401d800b0046 0x112004c0050016 0x1ec00f400b80f6 0x2c00480dd01ee)) (q (w 0x8841a440118012 0x33c06680d1001e 0x1ec01d8039000a 0x52009c00901ba) (w 0x44009801580f6 0x12c02640098012 0x4601d800504da 0x8c29c40138012)))) (q (q (q (w 0x1404d804b0b66 0x6600980090076 0x17942d987ad0035 0xa6c003842f0136) (w 0x8c00289d709d2 0xec01a8013039e 0x7e27580090032 0xfa2010c7f10041)) (q (w 0x22e417482770102 0xc0400f8013008a 0xb32009c0090032 0x3b42f54019842a) (w 0x1ac010800f05da 0xe3407481cf07b2 0x31401d803509d6 0x54442483ad01a2))) (q (q (w 0x1ec02380670072 0x62007c0090026 0xe40a88849075a 0x3c031804700ce) (w 0x26004801300f6 0x24231400f86f6 0x66004814e8027 0x1aaa00fc0090685)) (q (w 0x863988061048a 0x12013c2e30d31 0x90c1c4402981e2 0xaf40128017115a) (w 0x24002846b04aa 0xec07585aa802f 0x26c0a4859903b2 0x640148017000a))))) (q (q (q (q (w 0xb600780090686 0x1ac4018c2650855 0xec07780b30d76 0x5ac2cc81d9166e) (w 0x1a6201bc0050136 0x1a3c350869d0062 0xde00280ef006e 0xb64140801d0675)) (q (w 0x5c427f87b10196 0x2cdc07180eb06f2 0x18cc2cc80bf03b2 0x3bc0e3809b03c6) (w 0x9c01b8483000a 0x341a18037002e 0x3c0048005005a 0x209c0a78a98803b))) (q (q (w 0x1cbc0158009000a 0x13943e78266805b 0x8201bc46b025e 0x2afc01b80218682) (w 0xd4016872b11da 0xac39783430e4e 0x76004800f003a 0xb613f88fd1149)) (q (w 0xde00483430051 0x60c12580a50675 0x6fc0a1836f0532 0x26340f2824300ca) (w 0x2425980890076 0xdc0068005003a 0xb3c3624039801e 0xb448f80a705da)))) (q (q (q (w 0xec0d18a93114a 0x16a4006818305e2 0x140dc85e5038e 0xf401d8054807b) (w 0xd400e80370072 0x6840f14037801e 0x96002802500e6 0x44410e83a505b9)) (q (w 0x1a2439787210e4e 0x7fc012871d0e52 0x1c0dc81490bca 0xd0c01a801d0032) (w 0xe600780370012 0xcc2c083a50059 0x16a42f2803b0036 0xe40e381b90292))) (q (q (w 0xdc01a8005003a 0x104c0af84988037 0xb642c08313004a 0xec1b781bf0046) (w 0x7401b800f00a6 0x8a00ec01b0056 0x7401d800d00ae 0xd400780370036)) (q (w 0x118c014400d8026 0x5a009c01f0012 0x2400f800f029e 0x118c00f800501e2) (w 0xc0413340178012 0x2a64413872b08d6 0x5c393872f029e 0x118c00f800f000a))))))) (q (q (q (w 0x9200bc009001a 0x5c009814903fe 0x6454c88268027 0x7c39380050e56) (w 0x118c00780130e5e 0xbc02140138012 0xc5a009c00d0026 0xa00bc005166e)) (q (w 0x1e4c372834f00de 0x14171837903c6 0x6400380270012 0x524021817b02fa) (w 0x24231800f002e 0x4c010801f000a 0x32001c00908c6 0x73c01140078022))) (q (q (w 0x1c00680030076 0x60008003806a 0x752003c0150005 0x23bc0298157070e) (w 0x1400f80f1001b 0x46001800b0006 0x19d2009c0b50ac1 0x4c33c866d0062)) (q (w 0x7c00180dd01de 0x40df802b000a 0xc0068011001e 0x1ec02480068003) (w 0x2a000c0010006 0x118c001800102a2 0x12 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  intro h7 h28 h32 h55 h59 h61 h79 h80 h95 h96 h97 h112 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R (R (R (R u79 (R Z774 u71 71) 79) u80 80) u95 95) u111 111)
  have u75 := (R (R (R (R u79 (R Z775 u71 71) 79) u80 80) u95 95) u111 111)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1501 32),Z2604,Z3800⟩,⟨(R u79 (R u75 Z555 75) 79),(R u34 Z1802 34),Z2805,Z3918⟩,⟨Z967,(R u112 Z2045 112),(R (R Z3093 u28 28) u59 59),Z4020⟩,⟨(R u32 Z1190 32),(R u112 Z2255 112),Z3539,Z4123⟩⟩,⟨⟨(R u65 Z130 65),Z1536,Z2665,Z3832⟩,⟨(R u79 (R u77 Z660 77) 79),Z1866,(R Z2911 u128 128),Z3938⟩,⟨Z1038,Z2077,Z3223,Z4040⟩,⟨Z1235,(R u77 Z2320 77),Z3595,Z4149⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R u32 (R Z1629 u28 28) 32),(R (R Z2722 u55 55) u61 61),Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1910 34),Z2966,Z3958⟩,⟨Z1074,(R u34 Z2131 34),(R u63 (R u32 Z3273 32) 63),Z4060⟩,⟨(R u18 Z1293 18),(R u112 Z2370 112),Z3672,Z4165⟩⟩,⟨⟨Z395,Z1746,Z2767,Z3896⟩,⟨Z917,Z1985,Z3013,Z4003⟩,⟨(R u82 Z1121 82),(R (R Z2194 u11 11) u59 59),Z3452,Z4104⟩,⟨Z1428,Z2512,Z3737,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1507,(R (R Z2620 u55 55) u59 59),Z3806⟩,⟨Z565,(R u98 Z1826 98),(R Z2880 u55 55),Z3923⟩,⟨(R Z995 u28 28),(R u112 Z2052 112),(R u123 Z3100 123),Z4026⟩,⟨(R u32 Z1199 32),(R u112 Z2266 112),Z3553,Z4128⟩⟩,⟨⟨Z159,(R Z1548 u96 96),Z2678,Z3840⟩,⟨(R Z694 u13 13),Z1880,Z2922,Z3943⟩,⟨Z1046,Z2089,(R (R Z3227 u125 125) u128 128),Z4045⟩,⟨Z1245,Z2337,Z3614,Z4153⟩⟩,⟨⟨Z287,(R u34 (R u1 Z1663 1) 34),Z2733,Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),Z1929,Z2972,Z3982⟩,⟨(R u18 Z1082 18),(R u98 Z2151 98),Z3324,Z4064⟩,⟨(R u82 Z1325 82),Z2380,Z3684,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z402 u71 71),Z1765,Z2779,Z3902⟩,⟨Z934,(R (R (R Z2009 u71 71) u111 111) u119 119),(R u127 (R u123 Z3050 123) 127),Z4007⟩,⟨(R u7 Z1135 7),(R u75 Z2205 75),Z3491,Z4110⟩,⟨(R Z1442 u96 96),(R Z2538 u97 97),Z3756,(R Z1442 u96 96)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1514 32),(R Z2643 u119 119),Z3813⟩,⟨(R u75 Z600 75),(R u98 Z1836 98),Z2897,Z3929⟩,⟨(R u82 Z1007 82),Z2056,Z3177,Z4030⟩,⟨Z1211,Z2276,Z3574,Z4132⟩⟩,⟨⟨(R Z191 u66 66),(R u63 (R u32 Z1562 32) 63),Z2691,Z3854⟩,⟨Z788,Z1892,(R (R Z2938 u59 59) u61 61),Z3949⟩,⟨Z1057,Z2102,(R u63 Z3236 63),Z4049⟩,⟨Z1254,(R u112 Z2357 112),Z3618,Z4157⟩⟩,⟨⟨(R u7 Z304 7),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3880⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),Z2990,Z3986⟩,⟨(R u18 Z1094 18),(R u98 Z2160 98),Z3333,Z4088⟩,⟨(R u82 Z1334 82),(R u112 Z2472 112),Z3716,(R u82 Z1334 82)⟩⟩,⟨⟨Z460,Z1778,Z2787,Z3908⟩,⟨Z938,Z2015,(R u127 (R u123 Z3057 123) 127),Z4011⟩,⟨(R (R Z1176 u71 71) u95 95),Z2226,Z3498,Z4114⟩,⟨(R (R Z1470 u13 13) u61 61),(R u34 (R u18 Z2557 18) 34),Z3774,(R (R Z1470 u13 13) u61 61)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z1520,Z2654,Z3827⟩,⟨(R u79 (R u77 Z648 77) 79),(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z3934⟩,⟨Z1023,Z2065,(R Z3200 u61 61),Z4034⟩,⟨Z1218,(R (R Z2300 u13 13) u61 61),Z3579,Z4145⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R u32 Z1620 32),Z2700,Z3861⟩,⟨Z830,(R Z1900 u97 97),(R u123 Z2952 123),Z3954⟩,⟨Z1065,(R u34 Z2119 34),(R u63 Z3266 63),Z4055⟩,⟨Z1274,Z2363,Z3635,Z4161⟩⟩,⟨⟨(R u7 Z319 7),(R u98 Z1739 98),Z2755,Z3884⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z2998,Z3996⟩,⟨(R u82 Z1113 82),Z2172,Z3341,Z4097⟩,⟨(R (R (R Z1366 u11 11) u28 28) u59 59),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3722,(R (R (R Z1366 u11 11) u28 28) u59 59)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1791,Z2799,Z3914⟩,⟨Z960,(R u112 Z2039 112),(R u123 Z3068 123),Z4015⟩,⟨Z1182,Z2233,Z3521,Z4119⟩,⟨(R u77 Z1481 77),(R u98 (R u82 Z2583 82) 98),Z3789,(R u77 Z1481 77)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1502 32),(R (R Z2615 u55 55) u59 59),Z3801⟩,⟨(R u79 (R u75 Z556 75) 79),(R u34 Z1811 34),Z2859,Z3920⟩,⟨Z970,(R u112 Z2046 112),(R (R Z3094 u28 28) u59 59),Z4022⟩,⟨(R u32 Z1191 32),(R u112 Z2256 112),Z3540,Z4125⟩⟩,⟨⟨Z146,Z1545,Z2670,Z3833⟩,⟨(R u77 Z664 77),Z1867,Z2912,Z3939⟩,⟨Z1039,Z2080,(R (R Z3224 u125 125) u128 128),Z4042⟩,⟨Z1236,(R (R Z2323 u111 111) u125 125),Z3596,Z4150⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1630 32),(R (R Z2724 u55 55) u61 61),Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1911 34),Z2968,Z3959⟩,⟨Z1076,(R u34 Z2134 34),Z3317,Z4061⟩,⟨(R u18 Z1297 18),(R u112 Z2371 112),Z3680,Z4166⟩⟩,⟨⟨Z398,Z1752,Z2768,Z3899⟩,⟨Z922,(R (R Z2005 u111 111) u119 119),Z3015,Z4004⟩,⟨Z1129,(R (R Z2195 u11 11) u59 59),Z3458,Z4107⟩,⟨Z1436,Z2513,Z3738,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1510,(R u123 Z2629 123),Z3808⟩,⟨(R (R Z588 u11 11) u28 28),(R u98 Z1827 98),(R Z2881 u55 55),Z3924⟩,⟨(R u82 Z997 82),Z2053,(R u123 Z3105 123),Z4027⟩,⟨(R u32 Z1200 32),(R u112 Z2267 112),Z3555,Z4129⟩⟩,⟨⟨Z173,(R Z1552 u96 96),Z2679,Z3841⟩,⟨(R Z695 u13 13),Z1881,(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨Z1051,Z2091,(R Z3228 u125 125),Z4046⟩,⟨Z1247,Z2338,Z3615,Z4154⟩⟩,⟨⟨(R Z296 u66 66),(R u34 (R u1 Z1666 1) 34),Z2736,Z3876⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z2977,Z3983⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),Z3325,Z4079⟩,⟨(R u82 Z1329 82),(R u63 Z2394 63),Z3686,(R u82 Z1329 82)⟩⟩,⟨⟨(R (R Z403 u71 71) u80 80),Z1766,Z2781,Z3904⟩,⟨Z935,(R (R (R Z2010 u71 71) u111 111) u119 119),(R u127 (R u123 Z3051 123) 127),Z4008⟩,⟨(R u7 Z1141 7),(R u123 (R u75 Z2206 75) 123),Z3493,Z4111⟩,⟨Z1447,(R Z2539 u97 97),Z3763,Z1447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1515 32),Z2647,Z3817⟩,⟨(R Z617 u80 80),(R u98 Z1837 98),Z2898,Z3930⟩,⟨(R u82 Z1008 82),(R u112 Z2057 112),Z3195,Z4031⟩,⟨Z1212,Z2277,Z3575,Z4141⟩⟩,⟨⟨Z194,(R u63 Z1566 63),Z2692,Z3858⟩,⟨(R u32 Z789 32),Z1893,(R u123 Z2940 123),Z3950⟩,⟨Z1058,(R (R Z2112 u73 73) u97 97),(R u63 Z3246 63),Z4051⟩,⟨Z1256,(R u112 Z2358 112),Z3619,Z4158⟩⟩,⟨⟨(R u7 Z307 7),(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3881⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z2991,Z3991⟩,⟨(R u82 Z1103 82),(R u98 Z2161 98),Z3335,Z4091⟩,⟨Z1341,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3718,Z1341⟩⟩,⟨⟨Z471,Z1779,Z2788,Z3911⟩,⟨Z940,Z2017,(R u127 (R u123 Z3061 123) 127),Z4012⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2227,Z3500,Z4116⟩,⟨(R (R Z1471 u13 13) u61 61),(R u34 (R u18 Z2560 18) 34),Z3784,(R (R Z1471 u13 13) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1525,Z2655,Z3828⟩,⟨(R u77 Z654 77),Z1852,(R (R Z2907 u119 119) u128 128),Z3935⟩,⟨Z1027,Z2070,(R Z3201 u61 61),Z4036⟩,⟨Z1227,(R (R Z2302 u13 13) u61 61),Z3589,Z4146⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1626 32),Z2706,Z3862⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1901 u97 97),(R u123 Z2953 123),Z3955⟩,⟨Z1069,(R u34 Z2122 34),(R u63 (R u32 Z3268 32) 63),Z4057⟩,⟨(R Z1282 u73 73),(R u112 Z2367 112),Z3639,Z4162⟩⟩,⟨⟨Z353,(R u98 Z1740 98),Z2756,Z3885⟩,⟨(R u82 Z912 82),Z1958,Z3003,Z3997⟩,⟨(R u82 Z1114 82),Z2175,Z3434,Z4099⟩,⟨(R (R Z1367 u11 11) u59 59),Z2488,Z3724,(R (R Z1367 u11 11) u59 59)⟩⟩,⟨⟨(R u79 (R u75 Z543 75) 79),(R Z1796 u97 97),Z2800,Z3915⟩,⟨Z961,Z2040,Z3071,Z4016⟩,⟨(R u32 Z1184 32),Z2239,Z3524,Z4120⟩,⟨(R u77 Z1490 77),(R u98 (R u82 Z2586 82) 98),Z3791,(R u77 Z1490 77)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1503 32),(R (R Z2616 u55 55) u59 59),Z3803⟩,⟨(R u79 (R u75 Z557 75) 79),(R u34 Z1813 34),Z2871,Z3921⟩,⟨(R u18 Z974 18),Z2047,(R (R Z3096 u28 28) u59 59),Z4023⟩,⟨Z1192,(R u112 Z2261 112),Z3543,Z4126⟩⟩,⟨⟨Z147,Z1546,Z2671,Z3835⟩,⟨(R u77 (R Z669 u73 73) 77),Z1868,Z2920,Z3941⟩,⟨Z1043,Z2083,(R (R Z3225 u125 125) u128 128),Z4043⟩,⟨Z1239,Z2329,Z3602,Z4151⟩⟩,⟨⟨Z262,(R u32 (R Z1631 u28 28) 32),(R (R Z2726 u55 55) u61 61),Z3873⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1916 34),Z2969,Z3960⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),Z3318,Z4062⟩,⟨(R u82 Z1319 82),Z2374,Z3682,Z4167⟩⟩,⟨⟨(R (R Z400 u71 71) u80 80),Z1763,Z2769,Z3900⟩,⟨Z924,(R (R Z2006 u71 71) u111 111),(R u127 (R u123 Z3045 123) 127),Z4005⟩,⟨Z1130,(R (R Z2196 u11 11) u59 59),Z3488,Z4108⟩,⟨Z1440,Z2525,Z3739,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1512 32),(R u123 Z2635 123),Z3809⟩,⟨(R (R Z590 u11 11) u28 28),(R u98 Z1828 98),(R Z2883 u55 55),Z3926⟩,⟨(R u82 Z998 82),(R u112 Z2054 112),Z3111,Z4028⟩,⟨(R u32 Z1202 32),(R u112 Z2268 112),Z3559,Z4130⟩⟩,⟨⟨Z187,(R u63 (R u32 Z1557 32) 63),Z2680,Z3848⟩,⟨(R u77 Z706 77),Z1882,(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨Z1052,Z2093,(R Z3229 u128 128),Z4047⟩,⟨Z1248,Z2339,Z3616,Z4155⟩⟩,⟨⟨(R Z298 u66 66),(R u34 (R u1 Z1668 1) 34),Z2745,Z3878⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z2978,Z3984⟩,⟨(R u18 Z1087 18),(R u98 Z2157 98),Z3327,Z4081⟩,⟨(R u82 Z1331 82),(R u63 Z2396 63),Z3697,(R u82 Z1331 82)⟩⟩,⟨⟨(R (R Z404 u71 71) u80 80),Z1769,Z2782,Z3906⟩,⟨Z936,Z2011,(R u127 (R u123 Z3055 123) 127),Z4009⟩,⟨(R Z1151 u55 55),(R u75 Z2211 75),Z3495,Z4112⟩,⟨Z1452,Z2541,Z3765,Z1452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u32 Z1516 32),Z2652,Z3823⟩,⟨(R u79 (R u77 Z646 77) 79),(R u98 Z1838 98),Z2901,Z3932⟩,⟨(R u82 Z1009 82),Z2060,(R Z3198 u61 61),Z4032⟩,⟨Z1214,(R Z2297 u61 61),Z3577,Z4142⟩⟩,⟨⟨(R u1 Z200 1),(R u63 Z1568 63),Z2697,Z3859⟩,⟨(R u32 Z791 32),Z1894,(R u123 Z2941 123),Z3951⟩,⟨Z1063,(R (R Z2114 u73 73) u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4053⟩,⟨Z1260,(R u112 Z2359 112),Z3620,Z4159⟩⟩,⟨⟨(R u7 Z310 7),(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3882⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z2992,Z3994⟩,⟨(R u82 Z1107 82),Z2170,Z3337,Z4093⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3719,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z472,Z1789,Z2793,Z3912⟩,⟨Z949,Z2021,(R u127 (R u123 Z3062 123) 127),Z4013⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2231,Z3510,Z4117⟩,⟨(R (R Z1473 u13 13) u61 61),(R u34 (R u18 Z2561 18) 34),Z3786,(R (R Z1473 u13 13) u61 61)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z1533,Z2656,Z3829⟩,⟨(R u79 (R u77 Z658 77) 79),Z1854,(R (R Z2909 u119 119) u128 128),Z3936⟩,⟨Z1032,Z2074,Z3220,Z4038⟩,⟨(R Z1229 u96 96),(R u77 Z2309 77),Z3591,Z4147⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),(R u32 (R Z1627 u28 28) 32),Z2707,Z3863⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1903 u97 97),(R Z2963 u125 125),Z3956⟩,⟨Z1070,(R u34 Z2125 34),(R u63 Z3269 63),Z4058⟩,⟨(R Z1285 u73 73),(R u112 Z2368 112),Z3641,Z4163⟩⟩,⟨⟨(R u7 Z361 7),(R u98 Z1742 98),Z2757,Z3886⟩,⟨(R u82 Z914 82),(R u7 Z1962 7),Z3004,Z3998⟩,⟨(R u82 Z1115 82),(R Z2191 u59 59),Z3437,Z4101⟩,⟨(R u123 (R u75 Z1383 75) 123),Z2499,Z3733,(R u123 (R u75 Z1383 75) 123)⟩⟩,⟨⟨(R u79 (R u75 Z544 75) 79),Z1799,Z2802,Z3916⟩,⟨Z962,(R u112 Z2042 112),Z3085,Z4017⟩,⟨(R u32 Z1187 32),(R u112 Z2250 112),Z3525,Z4121⟩,⟨(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3793,(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u32 Z1504 32),(R (R Z2619 u55 55) u59 59),Z3805⟩,⟨(R u75 (R Z562 u73 73) 75),(R u34 Z1815 34),Z2872,Z3922⟩,⟨(R u18 Z983 18),(R u112 Z2051 112),(R u123 Z3099 123),Z4024⟩,⟨(R u32 Z1197 32),(R u112 Z2262 112),Z3546,Z4127⟩⟩,⟨⟨Z158,(R Z1547 u96 96),Z2673,Z3837⟩,⟨Z687,Z1872,Z2921,Z3942⟩,⟨Z1044,Z2086,(R (R Z3226 u125 125) u128 128),Z4044⟩,⟨Z1242,Z2335,Z3613,Z4152⟩⟩,⟨⟨Z277,(R u32 (R Z1632 u28 28) 32),Z2732,Z3874⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),Z2971,Z3981⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),Z3321,Z4063⟩,⟨(R u82 Z1323 82),Z2375,Z3683,(R u82 Z1323 82)⟩⟩,⟨⟨(R (R Z401 u71 71) u80 80),Z1764,Z2778,Z3901⟩,⟨Z926,(R (R (R Z2008 u71 71) u111 111) u119 119),(R u127 (R u123 Z3049 123) 127),Z4006⟩,⟨(R u7 Z1132 7),(R u123 Z2199 123),Z3489,Z4109⟩,⟨(R Z1441 u96 96),(R Z2537 u97 97),Z3741,(R Z1441 u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R u32 Z1513 32),(R u123 Z2640 123),Z3810⟩,⟨(R u75 Z599 75),(R u98 Z1829 98),(R Z2884 u55 55),Z3928⟩,⟨(R u82 Z1000 82),(R u112 Z2055 112),(R Z3123 u128 128),Z4029⟩,⟨Z1205,Z2273,Z3572,Z4131⟩⟩,⟨⟨(R Z190 u66 66),(R u63 (R u32 Z1560 32) 63),Z2690,Z3849⟩,⟨(R Z723 u80 80),Z1886,(R (R Z2935 u59 59) u61 61),Z3947⟩,⟨Z1053,Z2096,(R u63 Z3235 63),Z4048⟩,⟨Z1251,(R u112 Z2356 112),Z3617,Z4156⟩⟩,⟨⟨(R u7 Z303 7),(R u34 (R u1 Z1669 1) 34),(R (R Z2747 u119 119) u125 125),Z3879⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z2989,Z3985⟩,⟨(R u18 Z1089 18),(R u98 Z2158 98),Z3328,Z4083⟩,⟨(R u82 Z1332 82),(R u63 Z2399 63),Z3706,(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1777,Z2783,Z3907⟩,⟨Z937,Z2014,(R u127 (R u123 Z3056 123) 127),Z4010⟩,⟨Z1156,Z2223,Z3496,Z4113⟩,⟨(R Z1469 u61 61),(R u34 (R u18 Z2551 18) 34),Z3773,(R Z1469 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1519,Z2653,Z3826⟩,⟨(R u79 (R u77 Z647 77) 79),(R u98 Z1839 98),Z2904,Z3933⟩,⟨(R u82 Z1012 82),Z2064,(R Z3199 u61 61),Z4033⟩,⟨Z1215,(R (R Z2299 u13 13) u61 61),Z3578,Z4144⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u63 Z1571 63),Z2699,Z3860⟩,⟨(R u32 Z794 32),Z1898,Z2946,Z3953⟩,⟨Z1064,Z2117,(R u63 Z3265 63),Z4054⟩,⟨Z1268,Z2361,Z3632,Z4160⟩⟩,⟨⟨(R u7 Z316 7),(R u98 Z1737 98),Z2753,Z3883⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z2997,Z3995⟩,⟨(R u82 Z1109 82),Z2171,Z3339,Z4095⟩,⟨(R (R (R Z1364 u11 11) u28 28) u59 59),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3721,(R (R (R Z1364 u11 11) u28 28) u59 59)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z1790,Z2794,Z3913⟩,⟨Z950,Z2027,(R u127 (R u123 Z3063 123) 127),Z4014⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2232,Z3517,Z4118⟩,⟨Z1478,(R u98 (R u82 Z2577 82) 98),Z3787,Z1478⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1535,Z2664,Z3830⟩,⟨(R u79 (R u77 Z659 77) 79),Z1855,(R (R Z2910 u119 119) u128 128),Z3937⟩,⟨Z1037,Z2076,Z3221,Z4039⟩,⟨(R Z1234 u96 96),(R u77 Z2311 77),Z3593,Z4148⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),(R u32 (R Z1628 u28 28) 32),(R (R Z2721 u55 55) u61 61),Z3864⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z2965,Z3957⟩,⟨Z1072,(R u34 Z2128 34),(R u63 (R u32 Z3271 32) 63),Z4059⟩,⟨Z1288,(R u112 Z2369 112),Z3651,Z4164⟩⟩,⟨⟨(R u7 Z362 7),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2762,Z3895⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1979 u55 55),Z3010,Z4002⟩,⟨(R u82 Z1120 82),(R (R Z2193 u11 11) u59 59),Z3439,Z4103⟩,⟨(R u123 (R u75 Z1387 75) 123),Z2511,Z3735,(R u123 (R u75 Z1387 75) 123)⟩⟩,⟨⟨(R u79 (R u75 Z545 75) 79),(R u34 Z1801 34),Z2804,Z3917⟩,⟨Z964,Z2043,(R Z3092 u59 59),Z4018⟩,⟨Z1189,(R u112 Z2254 112),Z3536,Z4122⟩,⟨Z1500,Z2594,Z3799,Z1500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
