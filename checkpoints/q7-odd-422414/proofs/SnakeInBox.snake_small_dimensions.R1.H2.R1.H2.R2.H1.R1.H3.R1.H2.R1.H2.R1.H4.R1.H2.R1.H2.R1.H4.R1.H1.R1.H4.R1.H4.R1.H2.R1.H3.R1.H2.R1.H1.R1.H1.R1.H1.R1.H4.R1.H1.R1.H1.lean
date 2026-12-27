import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12483739702) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825541159) (lf 101553901283135817486237712) (lf 2072701)) (node (node (lf 2080497675) (lf 15705350250) (lf 2080497675) (lf 2080497675)) (lf 8929043885775664726162) (lf 120410617757850) (lf 3440943)) (node (lf 12282224791) (lf 846779546229620890) (lf 1044962122311188646) (lf 3359083)) (node (lf 10805829783) (lf 1663051) (lf 13577380161132188991568) (lf 113259898847256))) (node (node (node (lf 10134560903) (lf 1523808) (lf 10134560903) (lf 10134560903)) (lf 7181000715) (lf 16309199059) (lf 139104060407996)) (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (lf 12685058197) (lf 121510733389981) (lf 3375425)) (node (lf 17044376608787) (lf 1532087) (lf 136904835915977) (lf 3391859)) (node (lf 2214830097) (lf 981897982156300426) (lf 1666395090623021106) (lf 10469769244))) (node (node (node (lf 1138699) (lf 16643981379) (lf 1138699) (lf 1138699)) (lf 15906218155) (lf 16443416787) (lf 3187075)) (node (lf 5570256915) (lf 12416639127) (lf 53332555800609) (lf 3457359)) (node (lf 120409073901723) (lf 1745097) (lf 1630362445917274154) (lf 3539325)) (node (lf 417827) (lf 15906611405) (lf 112434676543674628493180980) (lf 15369224222))) (node (node (node (lf 86321394720907) (lf 128657491050586) (lf 86321394720907) (lf 86321394720907)) (lf 131953275011216) (lf 53332287234073) (lf 3244315)) (node (lf 117110136348821) (lf 8120639513) (lf 827491) (lf 3408225)) (node (lf 6936696433977169445004) (lf 127007486173319) (lf 110016382146554406048989228) (lf 113259361976336)) (node (lf 1876149) (lf 113813078204559) (lf 2039929) (lf 786467)))) (node (node (node (node (lf 1204363) (lf 12214599734) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 114912858284177) (lf 68726792364093)) (node (node (lf 43432789794823) (lf 16242221170) (lf 43432789794823) (lf 43432789794823)) (lf 4094074931) (lf 68725987057755) (lf 3162419)) (node (lf 48932092846103) (lf 8389107757) (lf 66528037642343) (lf 3506539)) (node (lf 1318945) (lf 99740291179273090748661770) (lf 132507057856721) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 15704997994) (lf 11208351879) (lf 11208351879)) (lf 129204227498123) (lf 14698569875) (lf 25636634718)) (node (node (lf 97316511015049) (lf 138554572243056) (lf 97316511015049) (lf 97316511015049)) (lf 31339772796967) (lf 1135028616763703500) (lf 3506497)) (node (lf 10404098780955983101962) (lf 175930450870328) (lf 132506789159081) (lf 3277173)) (node (lf 53328528744465) (lf 5436448843) (lf 133605898215603) (lf 133051376877596))) (node (node (node (lf 2885902347) (lf 13825253454) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 16443416725) (lf 3260675)) (node (lf 14161191059) (lf 1515577) (lf 106390194929471084095471648) (lf 3244369)) (node (lf 8043492070650799079562) (lf 1876181) (lf 130307900137643) (lf 3441023)) (node (lf 1466531) (lf 1695823) (lf 136905641320629) (lf 133051511095326))) (node (node (node (lf 112710479093899) (lf 138553095848026) (lf 112710479093899) (lf 112710479093899)) (lf 63225610002451) (lf 12765570287955625001034) (lf 3473695)) (node (lf 30238650343447) (lf 136901614297241) (lf 1876195) (lf 3514795)) (node (lf 8117414155484147122316) (lf 5973286983) (lf 132507057873069) (lf 15369109520)) (node (lf 6912548903) (lf 114363102445710) (lf 66527500640313) (lf 1876131)))) (node (node (node (node (lf 1105927) (lf 128655075131446) (lf 1105927) (lf 1105927)) (lf 11879653513) (lf 1080978823360118984) (lf 14020102025498287898684)) (node (node (lf 113809185431691) (lf 16913309820) (lf 113809185431691) (lf 113809185431691)) (lf 7852236853) (lf 68725987057749) (lf 3408183)) (node (lf 101715631349911) (lf 139100906021045) (lf 66527500754985) (lf 3375473)) (node (lf 18144022437905) (lf 129207314784459) (lf 132506990739632) (lf 136349643374616))) (node (node (node (lf 13356032135) (lf 16912957564) (lf 13356032135) (lf 13356032135)) (lf 1053936882281627786) (lf 1744981) (lf 1056893)) (node (lf 7674638256168252850316) (lf 1396146674501828646) (lf 1135028616360984732) (lf 3195205)) (node (lf 120407194837147) (lf 581699) (lf 9150634525732254580904) (lf 3375481)) (node (lf 88521357598865) (lf 7315628109) (lf 133605831098546) (lf 10940039198))) (node (node (node (lf 13624254603) (lf 131955220676686) (lf 13624254603) (lf 13624254603)) (lf 20267221030) (lf 14094483606) (lf 3350935)) (node (lf 12013756563) (lf 3825655833) (lf 106993846205060452603936802) (lf 3211609)) (node (lf 121506840682651) (lf 12027628456416746422278) (lf 1062978719843958954) (lf 83572547584016)) (node (lf 1384611) (lf 43435743043599) (lf 139104933028053) (lf 12215148598))) (node (node (node (lf 112711552966797) (lf 15704342624) (lf 112711552966797) (lf 112711552966797)) (lf 102816485367955) (lf 121510733439179) (lf 3227941)) (node (lf 100615582834835) (lf 1116994424628740264) (lf 1892455) (lf 3342691)) (node (lf 18144022421519) (lf 7047159881) (lf 139104396091597) (lf 133050571571216)) (node (lf 6912532487) (lf 53331750412361) (lf 13872528070709319761976) (lf 16107044899)))) (node (node (node (node (lf 4764852231) (lf 138550679928886) (lf 4764852231) (lf 4764852231)) (lf 15637749897) (lf 63228026200147) (lf 139104127525053)) (node (node (lf 113810124955787) (lf 136354877866086) (lf 113810124955787) (lf 113810124955787)) (lf 16443154611) (lf 68725987057693) (lf 3522871)) (node (lf 828746454143238280) (lf 139100905971869) (lf 108807751488355205353373736) (lf 3482023)) (node (lf 53328528793617) (lf 120410416439435) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 110511187435657) (lf 15435874371) (lf 110511187435657) (lf 110511187435657)) (lf 7315365933) (lf 6241853525) (lf 8657969249)) (node (lf 1812127763) (lf 12416639155) (lf 6376087631) (lf 3211591)) (node (lf 120407060603019) (lf 630857) (lf 59930564976683) (lf 3219847)) (node (lf 88521156264080) (lf 13758980237) (lf 68727329415253) (lf 113260301500446))) (node (node (node (lf 11476885643) (lf 14630518874) (lf 11476885643) (lf 11476885643)) (lf 132503030833297) (lf 14094483606) (lf 3547567)) (node (lf 86321931657363) (lf 3825639449) (lf 1053968771944571042) (lf 3490139)) (node (lf 121508719763613) (lf 15503794375) (lf 62129722712109) (lf 10939924496)) (node (lf 1482921) (lf 12322848423038629232654) (lf 9298276040563618513076) (lf 13825064995))) (node (node (node (lf 43431850270727) (lf 16912449632) (lf 43431850270727) (lf 43431850270727)) (lf 133602945163411) (lf 120960977617098) (lf 3162411)) (node (lf 12282175639) (lf 12685107371) (lf 1612345298024710182) (lf 3539303)) (node (lf 10551960966121102983182) (lf 15638077641) (lf 8855504637150434525356) (lf 86871619387416)) (node (lf 819747502366670982) (lf 62128917192781) (lf 16712106168) (lf 16643981347))))) (node (node (node (node (node (lf 1138823) (lf 12214362166) (lf 1138823) (lf 1138823)) (lf 7046766631) (lf 132505178595533) (lf 68727329366109)) (node (node (lf 43432789794827) (lf 16107044965) (lf 43432789794827) (lf 43432789794827)) (lf 8929061900174174208146) (lf 1810525) (lf 3457327)) (node (lf 12282159239) (lf 1548349) (lf 127558852591782) (lf 3391851)) (node (lf 10805829775) (lf 50033081294923) (lf 1657395039200706664) (lf 119856968712216))) (node (node (node (lf 11208302727) (lf 1523813) (lf 11208302727) (lf 11208302727)) (lf 10994736873683535806474) (lf 14295916691) (lf 1139544861982818492)) (node (node (lf 10035389081661512728584) (lf 138554169589866) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 16443220149) (lf 139103053766813) (lf 3408193)) (node (lf 50029859676187) (lf 1532063) (lf 136904835915945) (lf 3424627)) (node (lf 53328528777233) (lf 1053955576194228362) (lf 134706483716307) (lf 15369207836))) (node (node (node (lf 1812062219) (lf 16912449603) (lf 1812062219) (lf 1812062219)) (lf 12685025453) (lf 14295916693) (lf 3195139)) (node (lf 5570453523) (lf 12282388631) (lf 53332287299617) (lf 3490127)) (node (lf 120409073868947) (lf 1876169) (lf 1630361895557480490) (lf 3359103)) (node (lf 811043) (lf 14832738445) (lf 112434676557187076642734132) (lf 126454441230366))) (node (node (node (lf 95117487743115) (lf 131956025983066) (lf 95117487743115) (lf 95117487743115)) (lf 131953274978448) (lf 66526963769369) (lf 3391773)) (node (lf 954862087250813074) (lf 136901614297269) (lf 860261) (lf 3440993)) (node (lf 8117288054694580748428) (lf 15503777927) (lf 110016824868412175078228012) (lf 119856431841296)) (node (lf 1026919682631073954) (lf 114363102478534) (lf 66528306077785) (lf 1335392)))) (node (node (node (node (lf 1335435) (lf 12214640694) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 132505178595473) (lf 14020102025498824900700)) (node (node (lf 5301723143) (lf 16643981413) (lf 5301723143) (lf 5301723143)) (lf 7852171315) (lf 53332555816989) (lf 3277107)) (node (lf 88520954929301) (lf 8389107741) (lf 62129454243913) (lf 3244397)) (node (lf 18144022470673) (lf 120410416455883) (lf 132507057856689) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 16107651184) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 16309182611) (lf 8658067577)) (node (node (lf 6493974569610265067656) (lf 136355683172466) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 31339772796951) (lf 995415378645057692) (lf 3522881)) (node (lf 10404368996933625331722) (lf 1441222253529727008) (lf 136904835670185) (lf 3309941)) (node (lf 6509830169) (lf 7315497035) (lf 134156727894226) (lf 136349911810076))) (node (node (node (lf 5033385995) (lf 15369617486) (lf 5033385995) (lf 5033385995)) (lf 15906218125) (lf 1098999269653364884) (lf 3285391)) (node (lf 10403111059) (lf 3825655861) (lf 106390194929471083827036192) (lf 3162451)) (node (lf 8043618172539877081226) (lf 125358554317000) (lf 129758144512202) (lf 3473791)) (node (lf 1859747) (lf 44535523139655) (lf 139104664576213) (lf 136350046027806))) (node (node (node (lf 112711552835723) (lf 827488) (lf 112711552835723) (lf 112711552835723)) (lf 11289650596080848748562) (lf 12765570287955625000986) (lf 3490079)) (node (lf 30238650327059) (lf 136901614280857) (lf 1908965) (lf 3539297)) (node (lf 8117414157133615890572) (lf 7047028807) (lf 139104127639757) (lf 126453501706256)) (node (lf 56628540153895) (lf 113813011087502) (lf 13872528070710125199448) (lf 15435874339)))) (node (node (node (node (lf 1543577607) (lf 131953610063926) (lf 1543577607) (lf 1543577607)) (lf 15637815465) (lf 941365585509941392) (lf 139104664527069)) (node (node (lf 87420906365063) (lf 128658296356966) (lf 87420906365063) (lf 87420906365063)) (lf 12416622771) (lf 53332555767837) (lf 3424567)) (node (lf 6789122479188201341064) (lf 103916399599773) (lf 66528037642281) (lf 3408241)) (node (lf 2214846489) (lf 120410282221707) (lf 132506990543024) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 13825065027) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 5973385299) (lf 8658034801)) (node (lf 7674638256168252850312) (lf 1396146674501828630) (lf 6510338139) (lf 3227973)) (node (lf 102814874558611) (lf 614467) (lf 9150666052578913616040) (lf 3424633)) (node (lf 88521223381137) (lf 14027432139) (lf 2007157) (lf 100066161770526))) (node (node (node (lf 10403045515) (lf 133054732320846) (lf 10403045515) (lf 10403045515)) (lf 20267221006) (lf 1720470) (lf 3449251)) (node (lf 14161240211) (lf 8120639543) (lf 106994141352965631956762658) (lf 3359067)) (node (lf 86322065875085) (lf 13893181639) (lf 129207784521898) (lf 85771570872336)) (node (lf 1417379) (lf 12322848423588720623686) (lf 139104933028021) (lf 1523747))) (node (node (node (lf 918828891648401546) (lf 16107044960) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 121510733439131) (lf 3260709)) (node (lf 10268893331) (lf 1116994424628740248) (lf 1612345848116297798) (lf 3359079)) (node (lf 17044242358287) (lf 14027399367) (lf 139104396091565) (lf 136349106503696)) (node (lf 127005875314855) (lf 62128917192783) (lf 136905641238713) (lf 16107462768)))) (node (node (node (node (lf 2617434119) (lf 1523779) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123400) (lf 63228026183699) (lf 139104597410012)) (node (node (lf 113810124955783) (lf 138553901154406) (lf 113810124955783) (lf 113810124955783)) (lf 12685090997) (lf 139103053766869) (lf 3277117)) (node (lf 828750302635278472) (lf 139100905906333) (lf 136905372803303) (lf 3506545)) (node (lf 6509830175) (lf 129206509461643) (lf 1666395641519816786) (lf 12483526684))) (node (node (node (lf 110512261177481) (lf 15704342595) (lf 110512261177481) (lf 110512261177481)) (lf 7315234829) (lf 7852466261) (lf 1056881)) (node (lf 3422740499) (lf 101717107957927) (lf 6376087583) (lf 3342663)) (node (lf 120409073885339) (lf 696397) (lf 58830516477995) (lf 3375485)) (node (lf 1335331) (lf 14832771277) (lf 68727597867093) (lf 119857371365406))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 132503030800529) (lf 66526963769429) (lf 3383707)) (node (lf 117108257235091) (lf 8120639541) (lf 1089997568963535010) (lf 3539291)) (node (lf 121506572181645) (lf 13490512007) (lf 68726792478765) (lf 100065222246416)) (node (lf 1876137) (lf 114912858300615) (lf 9150688575524852891828) (lf 13825761358))) (node (node (node (lf 2080514063) (lf 15435874405) (lf 2080514063) (lf 2080514063)) (lf 133603213598867) (lf 990912328639266970) (lf 3244331)) (node (lf 10671546515) (lf 12685107355) (lf 128108608643271) (lf 3178857)) (node (lf 10551960966121102950414) (lf 14027399305) (lf 9298226494919463764140) (lf 10939990040)) (node (lf 1035920284480454790) (lf 62128917192777) (lf 136905574121656) (lf 16644333688))))) (node (node (node (node (node (lf 1204359) (lf 113261912113206) (lf 1204359) (lf 1204359)) (lf 3825541129) (lf 114912858316945) (lf 68727329366077)) (node (node (lf 5301723147) (lf 16108003440) (lf 5301723147) (lf 5301723147)) (lf 1482805) (lf 53332555817045) (lf 3506479)) (node (lf 6715326495144419672198) (lf 8389107765) (lf 127008761233574) (lf 3441003)) (node (lf 10671546511) (lf 58829979623499) (lf 1657395039200706640) (lf 10201333784))) (node (node (node (lf 13355786375) (lf 1876154) (lf 13355786375) (lf 13355786375)) (lf 102815948431499) (lf 133605361361107) (lf 1139544861982818492)) (node (node (lf 79724190736521) (lf 133057014022256) (lf 79724190736521) (lf 79724190736521)) (lf 16443154581) (lf 139103053717661) (lf 3440961)) (node (lf 50029859659795) (lf 1499295) (lf 136905372803273) (lf 3473779)) (node (lf 6509830173) (lf 1053962173263995018) (lf 134706483716275) (lf 126454307012636))) (node (node (node (lf 2885804043) (lf 119860592590926) (lf 2885804043) (lf 2885804043)) (lf 11879686285) (lf 16443482325) (lf 3219847)) (node (lf 10134659219) (lf 12282290327) (lf 106390194929471084095537232) (lf 3539279)) (node (lf 120409073868939) (lf 1745101) (lf 130307900334283) (lf 3383707)) (node (lf 1368227) (lf 15906480269) (lf 139104933028083) (lf 128653464518686))) (node (node (node (lf 112709673787531) (lf 133055537627226) (lf 112709673787531) (lf 112709673787531)) (lf 1466419) (lf 12691900403601361141784) (lf 3359007)) (node (lf 954862087519248530) (lf 101717107875993) (lf 893029) (lf 3473761)) (node (lf 8117414157133615939732) (lf 1035941177416278150) (lf 139104396091627) (lf 9664462864)) (node (lf 1368103) (lf 936862535504150670) (lf 66528306077753) (lf 1876003)))) (node (node (node (node (lf 1335443) (lf 15369420854) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 132505178579089) (lf 14020102025498824900668)) (node (node (lf 5301854223) (lf 16644874360) (lf 5301854223) (lf 5301854223)) (lf 4094107701) (lf 68725718605901) (lf 3309875)) (node (lf 84122774184073) (lf 11658900734476825231388) (lf 62129454243881) (lf 3309933)) (node (lf 2214846493) (lf 129206509478091) (lf 132506789224625) (lf 131951596797976))) (node (node (node (lf 11208417415) (lf 16241868914) (lf 11208417415) (lf 11208417415)) (lf 837764100167843978) (lf 133605361344659) (lf 8658067569)) (node (node (lf 7674566190327676371080) (lf 138554706460786) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 31339772698647) (lf 1135028616763703452) (lf 3547567)) (node (lf 87421711769747) (lf 175930450870304) (lf 9150666052579048063144) (lf 3342709)) (node (lf 6509830161) (lf 6241787981) (lf 134156727894194) (lf 138548935098396))) (node (node (node (lf 9597722763) (lf 126457662455886) (lf 9597722763) (lf 9597722763)) (lf 8707709976289488486540) (lf 14161600663) (lf 3293443)) (node (lf 12013723795) (lf 66524279136309) (lf 1859683) (lf 3277139)) (node (lf 1286173) (lf 1630279) (lf 129758144512170) (lf 3506559)) (node (lf 368681) (lf 44535523139599) (lf 139104664576181) (lf 138549069316126))) (node (node (node (lf 95118293082253) (lf 1876064) (lf 95118293082253) (lf 95118293082253)) (lf 11289920812058490978322) (lf 12765570287955624935450) (lf 3522847)) (node (lf 30238650327047) (lf 136901614182553) (lf 1941733) (lf 3162467)) (node (lf 1302559) (lf 5973352521) (lf 139104127639725) (lf 128652524994576)) (node (lf 3691307015) (lf 1712209) (lf 13872528070710125199416) (lf 15436374118)))) (node (node (node (node (lf 1543626759) (lf 133053121708086) (lf 1543626759) (lf 1543626759)) (lf 12416524425) (lf 1080978823225868432) (lf 139104664527037)) (node (node (lf 113809185431687) (lf 131956831289446) (lf 113809185431687) (lf 113809185431687)) (lf 12685058227) (lf 68725987057741) (lf 3473719)) (node (lf 720660063086346376) (lf 139100906021037) (lf 108807456308923179341512744) (lf 3441009)) (node (lf 53328528793625) (lf 129206375243915) (lf 132506722107568) (lf 86871887822876))) (node (node (node (lf 110511187370119) (lf 14630469699) (lf 110511187370119) (lf 110511187370119)) (lf 4094009387) (lf 6241820755) (lf 8658034785)) (node (lf 7674638256168252833928) (lf 1396146674501730326) (lf 6510338127) (lf 3293509)) (node (lf 120407060603027) (lf 680003) (lf 1925227) (lf 3449251)) (node (lf 88521290514576) (lf 14832738507) (lf 68727597867123) (lf 12483543070))) (node (node (node (lf 11476787339) (lf 136353267253326) (lf 11476787339) (lf 11476787339)) (lf 20267188238) (lf 14094483606) (lf 3482023)) (node (lf 14161436819) (lf 66524279136297) (lf 106994141370980030466244642) (lf 3391835)) (node (lf 103914386186389) (lf 127007486189767) (lf 1941613) (lf 86871082516496)) (node (lf 1482915) (lf 12322848423588720623630) (lf 136905641074869) (lf 1523875))) (node (node (node (lf 918828892453707914) (lf 16241279072) (lf 918828892453707914) (lf 918828892453707914)) (lf 133602810945683) (lf 121510733373595) (lf 3309861)) (node (lf 10671562903) (lf 1116994424628641944) (lf 1612345848116297766) (lf 3424615)) (node (lf 86441664234464075638292494) (lf 15638012103) (lf 132507057627309) (lf 138548129792016)) (node (lf 127004935774343) (lf 53331750412305) (lf 16712106216) (lf 16241279011)))) (node (node (node (node (lf 4764917767) (lf 13825949774) (lf 4764917767) (lf 4764917767)) (lf 1400875) (lf 12470512450370236071954) (lf 139104597409980)) (node (node (lf 711647915559436422) (lf 131957099724906) (lf 711647915559436422) (lf 711647915559436422)) (lf 12416622741) (lf 121510733455517) (lf 3309885)) (node (lf 828750302635262088) (lf 851282596235411612) (lf 132506789404873) (lf 3539313)) (node (lf 2214830105) (lf 129207314768011) (lf 1666395641519816754) (lf 113260167282716))) (node (node (node (lf 900812294115631238) (lf 16107044931) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686315) (lf 7852499029) (lf 1056865)) (node (lf 5570224147) (lf 101717107957911) (lf 6375989279) (lf 3342667)) (node (lf 120407194820755) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3391869)) (node (lf 319523) (lf 15906513101) (lf 68727597867061) (lf 10603986974))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 97318323159184) (lf 53332287332377) (lf 3522833)) (node (lf 99516339658901) (lf 3825541145) (lf 1089999767986790562) (lf 3318163)) (node (lf 121508719730837) (lf 15503843527) (lf 68727060930637) (lf 12483428368)) (node (lf 1482925) (lf 114912858300559) (lf 9298262528114529304756) (lf 14630469667))) (node (node (node (lf 43432789811215) (lf 15436914790) (lf 43432789811215) (lf 43432789811215)) (lf 6863008549520194945170) (lf 120960977617050) (lf 3309867)) (node (lf 12282159251) (lf 12550824091) (lf 127558852821190) (lf 3309929)) (node (lf 10551960965571011592206) (lf 15638012041) (lf 9298240007367613317292) (lf 100065759117336)) (node (lf 1035927981061849222) (lf 53331750363153) (lf 16712007864) (lf 16912449571))))) (node (node (node (node (node (lf 1335431) (lf 119858981978166) (lf 1335431) (lf 1335431)) (lf 7046897705) (lf 132505178595529) (lf 68727329235005)) (node (node (lf 2080497671) (lf 16241279077) (lf 2080497671) (lf 2080497671)) (lf 3825639475) (lf 53332555817037) (lf 3522863)) (node (lf 1253401) (lf 4094009373) (lf 1908841) (lf 3457387)) (node (lf 720663361889681550) (lf 58829979639883) (lf 1657395039200673872) (lf 15369175064))) (node (node (node (lf 10134610055) (lf 15436562534) (lf 10134610055) (lf 10134610055)) (lf 129205167038635) (lf 16309248211) (lf 1056863)) (node (node (lf 97316511015053) (lf 136355548954736) (lf 97316511015053) (lf 97316511015053)) (lf 1499191) (lf 139103053652125) (lf 3473729)) (node (lf 50029859659787) (lf 12483739806) (lf 136905372803241) (lf 3539315)) (node (lf 2214797329) (lf 1679437) (lf 134706483585203) (lf 131951865233436))) (node (node (node (lf 5033287691) (lf 13825212494) (lf 5033287691) (lf 5033287691)) (lf 15906250925) (lf 14832803989) (lf 3227907)) (node (lf 10403094675) (lf 828762948696850582) (lf 106390194929471084095537184) (lf 3178833)) (node (lf 6862900449933387776138) (lf 1876173) (lf 130307900334251) (lf 3408255)) (node (lf 1400995) (lf 8707854109071898132620) (lf 136905641320661) (lf 131951999451166))) (node (node (node (lf 95118293049483) (lf 136354072559706) (lf 95118293049483) (lf 95118293049483)) (lf 63225610018867) (lf 1794139) (lf 3408159)) (node (lf 1237015) (lf 136901614297257) (lf 958565) (lf 3490145)) (node (lf 8117414157133615939724) (lf 1646665) (lf 132507057873101) (lf 9664503824)) (node (lf 3691323431) (lf 114363102478478) (lf 66528305946681) (lf 1335397)))) (node (node (node (node (lf 89070240874630) (lf 126456051843126) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 132505178546321) (lf 14020102025498824769596)) (node (node (lf 87420906365067) (lf 16912449637) (lf 87420906365067) (lf 87420906365067)) (lf 7852204085) (lf 68725718605853) (lf 3359031)) (node (lf 101715094462613) (lf 103916399665309) (lf 66527500755017) (lf 3285391)) (node (lf 53328528793629) (lf 113813212455051) (lf 132506990739664) (lf 133051108442136))) (node (node (node (lf 13355901063) (lf 16644522104) (lf 13355901063) (lf 13355901063)) (lf 1053944578930204834) (lf 1089990970819895442) (lf 8658067553)) (node (node (lf 7674638247921714299016) (lf 138555109113976) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 30239992635415) (lf 1135028616763637916) (lf 3178821)) (node (lf 87421711769739) (lf 175930450837536) (lf 8855486620552901755048) (lf 3252619)) (node (lf 88521357631633) (lf 7315529805) (lf 134156727763122) (lf 10603487262))) (node (node (node (lf 11476770955) (lf 128656685744206) (lf 11476770955) (lf 11476770955)) (lf 2886000655) (lf 1720518) (lf 3326211)) (node (lf 14161207443) (lf 3825655849) (lf 63229100089443) (lf 3178841)) (node (lf 85837127663781805736280076) (lf 56630151012359) (lf 129758144315562) (lf 3539327)) (node (lf 10773348927599370633250) (lf 44535523106831) (lf 134706483601589) (lf 12214255651))) (node (node (node (lf 112710479126669) (lf 15435874400) (lf 112710479126669) (lf 112710479126669)) (lf 133602945179827) (lf 12765570287405265141786) (lf 3178789)) (node (lf 10256632912558071889926) (lf 833265998702641304) (lf 2007269) (lf 3309923)) (node (lf 18144022454295) (lf 7047094345) (lf 130307900154029) (lf 131951059927056)) (node (lf 6912663591) (lf 53331750412365) (lf 13872528070710125068344) (lf 15704809578)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 15637881001) (lf 1728595) (lf 139104664395965)) (node (node (lf 113810124972175) (lf 133056342933606) (lf 113810124972175) (lf 113810124972175)) (lf 12148170901) (lf 53332555702301) (lf 3506487)) (node (lf 828750302635278484) (lf 139100906021021) (lf 108807751456828358694338600) (lf 3457393)) (node (lf 2214846481) (lf 129207314800843) (lf 1085497268139327664) (lf 10940022812))) (node (node (node (lf 92919001391241) (lf 1876035) (lf 92919001391241) (lf 92919001391241)) (lf 7315234859) (lf 7852433491) (lf 1056889)) (node (lf 1204243) (lf 1396146124410372118) (lf 6510338079) (lf 3342661)) (node (lf 102814874558603) (lf 811075) (lf 59930565173323) (lf 3187075)) (node (lf 88521290481808) (lf 15906480331) (lf 66528306159701) (lf 10603749406))) (node (node (node (lf 13624270987) (lf 138552290541646) (lf 13624270987) (lf 13624270987)) (lf 166029074677774) (lf 1622166) (lf 3514795)) (node (lf 7748434236364146507923) (lf 66524279136281) (lf 133606435250403) (lf 3473755)) (node (lf 121506572230797) (lf 113812943986823) (lf 68727060930667) (lf 9663963152)) (node (lf 1417385) (lf 12322848423588720590862) (lf 139104664330421) (lf 1335363))) (node (node (node (lf 1171471) (lf 16643981408) (lf 1171471) (lf 1171471)) (lf 133603213631667) (lf 120410684874907) (lf 3326245)) (node (lf 10268893319) (lf 12685107379) (lf 1612345848116068390) (lf 3457383)) (node (lf 10551960966121102983190) (lf 13490512009) (lf 9298240007368016167084) (lf 85772107743256)) (node (lf 127005875298439) (lf 62127843434513) (lf 136905574121656) (lf 16241680498)))) (node (node (node (node (lf 9597689991) (lf 14631256154) (lf 9597689991) (lf 9597689991)) (lf 7181017131) (lf 14698586323) (lf 139104597278908)) (node (node (lf 927820697673220230) (lf 133056611369066) (lf 927820697673220230) (lf 927820697673220230)) (lf 16443187381) (lf 139103053766861) (lf 3350935)) (node (lf 1269787) (lf 1135011022429913260) (lf 132506789404841) (lf 3359091)) (node (lf 53328528777241) (lf 1053962173398221003) (lf 1666395641519685682) (lf 119857237147676))) (node (node (node (lf 900812294652502150) (lf 16241279043) (lf 900812294652502150) (lf 900812294652502150)) (lf 12684992683) (lf 14832804051) (lf 3162371)) (node (lf 3422773267) (lf 12416639143) (lf 53332555800657) (lf 3359055)) (node (lf 120407194820747) (lf 1679561) (lf 1630362445917470762) (lf 3416479)) (node (lf 352291) (lf 14027432077) (lf 112434528969722038816768052) (lf 10604027934))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131953275011240) (lf 66526963769417) (lf 3211543)) (node (lf 117108525703317) (lf 8120639529) (lf 1876069) (lf 3375457)) (node (lf 121508719730829) (lf 13893165191) (lf 68727060930605) (lf 9664225296)) (node (lf 1876141) (lf 114912858267791) (lf 9298276040562678857908) (lf 14631067738))) (node (node (node (lf 5301739535) (lf 15704342629) (lf 5301739535) (lf 5301739535)) (lf 8929061901273753084066) (lf 120960977551514) (lf 3359023)) (node (lf 10671546503) (lf 12550758555) (lf 127558852821158) (lf 3342697)) (node (lf 10805829787) (lf 1044949476249747592) (lf 1974385) (lf 12483493912)) (node (lf 1384489) (lf 62128917192721) (lf 136905574121656) (lf 16912769148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf4a458c427089d 0x13ca459c3f3096a 0x13d245ac331066e 0xf9a45bc1bd0386) (w 0x113a45cc3eb06e6 0x1ec12948bb869a 0x19963a28664917b 0x1cd434048bf8d42)) (q (w 0x7bc27c82510dea 0x21da460c899102e 0x1a82461c86f0a12 0x118c3c648c58e8a) (w 0x272463c8a710e6 0x10141f348c980aa 0x1aae32c86aa9197 0x19ac19786570d51))) (q (q (w 0x233e39a8732919b 0xcbc2f688d18d4a 0x235626b84fc91a7 0x1b8a46bc7450cfd) (w 0x17aa371c7330e6a 0x199436f47338a12 0x18a246dc17b11b3 0x1d0a46ec65b0e86)) (q (w 0x238636f88df8e8a 0x239626588e38c52 0x239e3e383ff0ea9 0x73c35a86dd0ce9) (w 0x195437b48e9867a 0x1cc2476c4f911d7 0x23be31488df91be 0x11e233fc8c50cfd)))) (q (q (q (w 0x109c23c48f1872e 0x23d601383e891e7 0xd2a47bc7450e21 0xd2a47cc4050812) (w 0x3442d848fb878e 0x23fe32c866c91fb 0x158c338872f0e15 0x24060f782508ac7)) (q (w 0x1c42481c5a30a95 0x1d34314490591ae 0x18a432c874e8e9b 0x1c64334466d8cda) (w 0x3dc22b49078d06 0x134131824c9213 0x2c0f180550122 0x242e2848586849b))) (q (q (w 0x243625984b70f75 0x243442c84bb0f79 0x66c0cb8764921b 0x24462f48586921f) (w 0x1b7c388832f0996 0x9ec00749138d42 0xd7442f49158392 0x1a2639b8688922f)) (q (w 0x160a48cc2d30561 0xdcc22b491b8a26 0x1bce47b86f2923b 0xd9448fc4030695) (w 0x3a40bd492186e6 0xa4c13e4923832a 0x8fc120861c924b 0x24a63408254924f))))) (q (q (q (q (w 0x16ba495c5650b1d 0x15942a5492d8b8a 0x19143688464925f 0x1b4637486e68c8b) (w 0x1c6436049318d52 0x1ef2499c74b0d83 0x18f43c249358c7a 0x1b0e37486c2926f)) (q (w 0x194c34949398d0a 0x1a4e46c84c88ca7 0x1a8a0bac4b702ea 0xcb449dc73d0e7e) (w 0x4d409c800e927b 0x25063a286d2927f 0x18f441049438dbe 0x251e3188878928b))) (q (q (w 0x207a4a4c63d10b1 0x3a49fc7d5127e 0x4cc09b87df8fbe 0x3a49fc93f0276) (w 0x1f8c007494b8ffe 0x1f563ea800e929b 0xf8a4a7c12d025e 0x1d24314495186ba)) (q (w 0x127c1c5847e8e93 0x2556498832c92a7 0x9544abc6550d05 0xb2415a49598d4e) (w 0x1fa63f4800e92b7 0x1d14347495d8696 0x257e15a86a10d1f 0xad434bc6570d2d)))) (q (q (q (w 0x13bc30d49618cd6 0x196438e496389da 0x1a5c15b49658b0e 0x1f4400746978cd6) (w 0x1a0c38c874a8fa3 0x259e12a86838c52 0xd2a32cc6590d0d 0x1cfc39e4969893e)) (q (w 0x19ae32b866a92d7 0x25b640482d310ed 0x195e32b86e70991 0x19cc136864b0d15) (w 0x25be357833c8c97 0x25c627684ef0c39 0x1ffe44887ff03c5 0x19460e786510ced))) (q (q (w 0x17e233bc0cf08f9 0x11341f549738b8a 0x25de46b86de92eb 0xc8c400497984aa) (w 0x25f6214845292f7 0x16b22b1c563039d 0x135c2a6497f8b8a 0x260e3a286be9303)) (q (w 0x1cfc36a49858dbe 0x26261a983e8930f 0x19a24c5c5c50be9 0x18ac43b498d8d82) (w 0x18e443b498f8c5e 0x15c42c949918c66 0x18f431b88769327 0x265e0798118932b)))))) (q (q (q (q (q (w 0x191619e86450d61 0xa84223815d01c9 0xf8c02b809c8d63 0xe6423c499987d2) (w 0xcb446287429337 0x231618587438c52 0x161a466c8cd02f5 0x1f6c00746f38de6)) (q (w 0x21bc25b87c28fb7 0x267e26787c4933b 0x133c43849a18f92 0x268e4d084b710ea) (w 0x26963e084b710d9 0x1f8e3f184b70f61 0x269e3d0812310b1 0x26a627484ef0b55))) (q (q (w 0x26ae12a890702f5 0x26b6253831b02d1 0x114a4d7c5750b1d 0x7140fd49b18846) (w 0x824106859483f7 0x16441bc85309367 0x19b40bd49b58b26 0x21cc31a88a6936f)) (q (w 0x13bc2fb49919322 0x195438b49b989d6 0x21e424788589377 0x9242a749bd8f42) (w 0xef42be49bf847e 0xd1420a49c189da 0x1d1438044158682 0xbca4e1c7310e03)))) (q (q (q (w 0xcba179c2f503b2 0x160a17ac62712b2 0x1cd43914959920a 0x13c02a80aa938b) (w 0x1c7e3a2871e938f 0x16542c883bd0af5 0xbc23a2c1db042e 0x9724e4c1d703ba)) (q (w 0x7bc17a49cb841e 0x201c0f7885e85eb 0x273e380873a939b 0x1c7c38849d18a7a) (w 0x1c8439f86908e3f 0x275610b837e93a7 0x15ea4ebc3ed07d1 0x1cdc31f49d989da))) (q (q (w 0x73c000866f13b7 0x277e10f822113bb 0x1c824f0c5b50f95 0xb4c45047218e7e) (w 0x27864f087cc93c7 0x19fe129867f0659 0x18fe320863f0001 0xfa2320c96b0e25)) (q (w 0x4f44a649e5805e 0xb44169879093cf 0x27ae1a6845093d3 0x13e24f6c4070695) (w 0x13a426d49ef83de 0x195434a44db8396 0x16402d855293e3 0x27d61cb83ea93e7))))) (q (q (q (q (w 0x27de02a80570aa5 0x161a4fcc2d3065d 0x27f631389fb87fe 0x1afa4ffc5650a99) (w 0x195435346bf91ee 0x12d425b87b88cab 0x211c25e87bc91ef 0x24341cb88f791ee)) (q (w 0x280e2d9861a9403 0x187a32ac6550e2d 0x186a502c5b30606 0x12dc3c24a078aca) (w 0x12dc3d94a098ef2 0x126c4b44a0b9012 0x3a506c47912d3 0x3cc22847e38fc6))) (q (q (w 0x283e283837e88a3 0x280e2cd85551405 0x1f12508c14308f9 0x1c1a509c871096e) (w 0xa8c30d47078e32 0x27c437b4a158c42 0x1c0e39f87028def 0x1c124f8c40707d1)) (q (w 0x166c29e87230e6a 0x1c8e28e858e8e0b 0x27f4482c90504a5 0x207c259882093fb) (w 0x28662228620942f 0x1b2e35787370d95 0x120250dc5b510ad 0x155c3084a1d872e)))) (q (q (q (w 0x28861a98456943f 0x1612511c4270901 0x1cd437a4a258aae 0x1cd64ac82548deb) (w 0xf9a4acc35d07d5 0x3f42294a2780a6 0x28ae1a983e29453 0x11f2516c0cb08a5)) (q (w 0x10a42274a2f876a 0x164c10985309463 0xd7c22c4a338b1e 0x28de21f834a946b) (w 0x17d42fe829f0bb9 0x28ee06984529473 0x98251ec18307cd 0x114a130c26303ae))) (q (q (w 0xeec1a58263887e 0x113a51fc35308fe 0x280c29e4a4187b6 0x290e14982ee9407) (w 0x17d42fc82170a5d 0x291e10985fc948b 0x274631389d10c21 0x1a1a482c9050b09)) (q (w 0x1dec007468792ca 0x196c39d86108ef7 0x44ed86ae8cb7 0x1bcc27a46af867a) (w 0x1bce313850903de 0x28e20e8c1d1001d 0x16b24b2c5f509de 0x13a426c49db899a))))))) (q (q (q (q (q (q (w 0x76c01d834a89b3 0x29264aa84c68077 0x12b62568345095d 0x11f2257c05b07d5) (w 0x1ba438d4a4b884e 0x293e2138452949b 0x294624f839108fd 0x11f4529c4450b55)) (q (w 0xe5c1f14a55884a 0x296629585f494af 0x85e2fa82170bf1 0x73a52dc07b0eb5) (w 0x28bc240464b8c96 0x297613b85b0945f 0x17ba52fc73f0ccd 0x16d446fc62911be))) (q (q (w 0x298e47184c694c3 0x11a4532c9870e8d 0x18bc2448a678c52 0xdcc2814a698966) (w 0x135c2d54a6b86f2 0x29be124861a94db 0x11f423c805b0745 0x18c4185832a94e3)) (q (w 0xa642d385da94e7 0x15ee1e0857a94eb 0x196e234865b0da5 0xfa369c5570a79) (w 0x85453bc02506ee 0x29ee28d859494f3 0xcba36aca5f0da9 0x48c2364a5f85c2)))) (q (q (q (w 0x91c2bd4a7d870e 0xfa2bdc5950b1e 0x7e05a80b1003e 0x11b253fc35d08b1) (w 0x16c5134a818912 0x2a0e10a803c944f 0xe24327869f0d79 0x15ac2a54a858002)) (q (w 0xfa2544c38d150f 0x29343734a8b812e 0x142c1fd85808dcf 0x2a361f98580949b) (w 0x18a2547c3f10995 0x12645314a918e8e 0x2a562448a629527 0x18a439e873f0e8d))) (q (q (w 0xcf23a3c60b0e7b 0x1cec30646b78d6e 0x2a661618452952f 0x1842336c66d02ed) (w 0x1d2c3144a9b9276 0x17d238cc7190e97 0x8ac48a4a9d8b12 0x2a861b2844e953f)) (q (w 0x1a62551c6ab14e5 0xacc3a786998d5a 0xbc2294aa58c52 0x6ac5314aa7889e) (w 0xf9c01583e29553 0x2ab601383ea9557 0x2a82557ca3506be 0xb9c2fe4aa1954e))))) (q (q (q (q (w 0x2ace1f985849563 0x1c5a55ac8ef0e65 0x142427947178e32 0x13fc10585fc8e33) (w 0x7cc27f4ab78a46 0x9bc2d64ab98a46 0x1acc19e4abb8b92 0x2af628d85f48d67)) (q (w 0x2b255fc5c50c35 0x1ad419e4ac18066 0x2b0e25d86288d6b 0x177a562c4cd0b55) (w 0x2b1e2d585b10532 0x1462477c8ef0be1 0x80e27984f90406 0x1f41ea89850991))) (q (q (w 0xcf6365833c9593 0x1202365c6e90db1 0x37c22546d9828a 0x2b2e24d861a8dd3) (w 0x15342a5805d0741 0x2b0c47084c8959b 0x299423548e18912 0xd742274a658c52)) (q (w 0x2b3e28d858e9587 0xcba499c9330c51 0x72c26c4ad185a2 0xa0e0e4828289b3) (w 0x7f20fcc1c503f1 0x13bc2ed41fd838a 0x177627785dc8bb7 0xa0226ec1cb09b9)))) (q (q (q (w 0x71c11642818392 0x8be0e3822e845b 0x1762118c1c70461 0x72413f45d989de) (w 0x9f60e4827c84ff 0x15e22efc4ef0bbd 0x13ac296457989da 0x14be275852e8a5b)) (q (w 0x15f2299c4eb0a65 0x13b42bb457d89da 0x14c627585308aef 0x29d2492c1c91249) (w 0x18cc3994a7589de 0x145627185148e67 0xe222e0c4e70b81 0x6fc11143898666))) (q (q (w 0x145e27185168447 0x170a28cc4e30a31 0x139c2df45c389ce 0x9b60e0826c8b7f) (w 0x1582135c1c104d5 0xcd420e456189ca 0xd461988350883b 0x1342269c1c309a5)) (q (w 0x70c26a44d18386 0x248e25b892289ab 0x26b2569c0f31361 0x12cc54049ad80e2) (w 0x2a161998a849503 0x29224efc1bf13bd 0x12cc54a4a498c7a 0x231631888c4952b)))))) (q (q (q (q (q (w 0x244a470c4b711c1 0x193400049138c6e 0x193e32780008c9b 0x2321c6430001) (w 0x192400046478c8e 0x192633781ce8003 0x73a337c671039d 0x19d40e746718ce6)) (q (w 0x18a63a78628839f 0x1972331c73f0cc5 0x1cdc376465d8d5a 0x19d639b86788ce7) (w 0x191a321c7390c85 0x1cbc33746478e5e 0x19e639786b28cdf 0x19c2000c70f0001))) (q (q (w 0x1b7432646718e1e 0x1ab636e86b48c9b 0x3a327c69f0c9d 0x75400741c5838a) (w 0x72e0e5800e83ab 0x3a0ddc1bb001d 0x72400741c7838e 0x74e0e9800e8393)) (q (w 0x3a34fc7d7001d 0x1ec400746b38fce 0x1b763f6800e8d6b 0x3a376c7f7001d) (w 0x1e5c007470f8fe6 0x1cde3fd800e8e5f 0x3a39cc7ef001d 0x1c0f1400f8eb2)))) (q (q (q (w 0x2e00581e2800f 0x134a006c00d03c5 0xcdc26841e3866e 0x134e19b84d489a3) (w 0x13420f1c4e103c5 0x138426944d189c2 0x135627484dc89a7 0x242a26ec44114e9)) (q (w 0x18bc54a473f8c66 0x1d6631788e08e9f 0x9f23cbc34d07c5 0x14c42ca41f783ee) (w 0x1ec64ec824703ae 0xaf449247d79466 0x1fb606684528fcf 0x7223f7c9bb0b05))) (q (q (w 0xf9a3f9c00b000e 0xf042c947f7876a 0x23862b88a328ff7 0x1612485c8dd0d41) (w 0x39c2294a758e2e 0x2b56326868c952b 0x16c2529c43f14a5 0x5e256bc5ad0882)) (q (w 0xe9256cc3d9131a 0x2b6e1f483e300ae 0x163c2ca824713b1 0x187c124857895bb) (w 0x2b862108ac295bf 0x2af2571c3090ca1 0x105c5624ae58b8e 0x2b9e4dd8584958b))))) (q (q (q (q (w 0x8c254dca9b0659 0x242c1974ae980aa 0xcbc46885f095d7 0x276a468c58f0a0e) (w 0x146c2bd49db84ca 0x163c2aa8a9a95db 0x155c53a4a9b8a36 0x2bbe39e860e94eb)) (q (w 0x2bc62ab83870cb5 0x182a485c90b0655 0x25ac234859b0a6e 0x2bd636083d895e7) (w 0x187a57bc2650b3d 0x9042be4af9862e 0x152c57ec55315f7 0x2c06073845695ff))) (q (q (w 0x1c32581c7210b35 0x2c1611c85610d5a 0x133c39989c30da5 0x157447447338b6a) (w 0x155c2c049c38abe 0x2b7e56f861a960f 0x2bfa584c5d10c35 0x105c2294b0b872e)) (q (w 0xcbc32a8586961b 0x48c247846a961f 0x2c4e15186209623 0x186c31082a30bb5) (w 0x2c5e20b844e962b 0x25044598469069a 0xed42a548b39306 0xcf619e841c9633)))) (q (q (q (w 0x114a533c38714cd 0x129c1a54b1b81ea 0x2c7e3108b1d894a 0x1ba62e584210dd1) (w 0x182a590c1ab0655 0x33c2174b238aae 0xd64592c457089e 0x1c2e3858560964f)) (q (w 0x2ca61ac851d09f9 0x114a593c341164d 0xd6427e4b2b8302 0x2cbe07c8456965b) (w 0x2ca2598c35908ad 0xdcc2c74b3389ae 0xde42c84b3586ea 0x3d422b4b378b26))) (q (q (w 0x2cee21084529673 0x2b1a59ec3631211 0x135c2a54b3f89ae 0x17c414785c09683) (w 0x2d1621085aa9687 0x2d0c2f54b478b96 0x2d261ac85029687 0xe8a5a5c5cd0b59)) (q (w 0xaac1354b4d876e 0x2d3e20b85aa8557 0x2d462b383910a95 0x115a5a9c3b90159) (w 0x194437f4b55869a 0x2d661ac844e96af 0x8b25adc931098d 0xe7423f4b5d847e)))))))) (q (q (q (q (q (q (q (w 0x14141ba84fe96bf 0x2d8e17d862096c3 0x177a5b2c05d0461 0xed45664b678546) (w 0x115a5b4c4d71682 0xd6c22b4b6b86c6 0x2dbe59a844e96db 0xaca5b8c69302ed)) (q (w 0x15945b74b7384ca 0x173413985ac96df 0x2b342d1861c96eb 0x2de62f3860e96ef) (w 0x11fa5bdc0e71619 0x15c458a4b7d8702 0x47406280e4962b 0x281419540c58236))) (q (q (w 0x12741a54a0591be 0xf0457d4b7f8942 0x17da57dc54b0aa6 0x183c1648b818b66) (w 0x1b84355896b0656 0x2a6c1f684c90dd6 0x2e0e07f8b6a9537 0x2a6a5c2c0ff08ad)) (q (w 0x238c2644a9b8a36 0x17f25c3c3f311c7 0xc40fc4b89841e 0x105c1c08a029717) (w 0x13f2501c47d08fe 0x2adc5c5c4ff1716 0x17f415f8b8a971b 0x132215fc4ff156e)))) (q (q (q (w 0x159c2a54b8f8336 0x2e4e292834a9723 0x154c2b780590459 0x148427e4b958a96) (w 0x2cb62908b2c972f 0x146c55e84451471 0xd042928a389733 0x1d343688b8e9737)) (q (w 0x26fc3104b8f87e6 0x15ac1a54b9d8ada 0x2e8628d82be973f 0x2e8e2e982e30bed) (w 0x187a543c391150d 0x2d8a5d2c5d30622 0x28e2528ca510ad6 0x166a5b1c34106f2))) (q (q (w 0x2c6a5d3c749138a 0x141c27b4ba9882e 0x17e25d6c5f51757 0xa8c2ee4baf85c6) (w 0x2ec618d86208547 0x2e242c84bb38ada 0x46a5c4c5650a4e 0x8f412e4bb5806e)) (q (w 0x14bc0ec85dc976f 0x13342a64bb9948a 0x195e1f686569777 0x2eba5dec34d1649) (w 0x10b42d84baf8b92 0x2f0612c8596977f 0x34415c82fd04f9 0xeec1a54bc38526))))) (q (q (q (q (w 0x2c1e1f98b06978b 0x2f1e2e482730b5d 0x2afc30e83170955 0x15cc30e4bc98b8a) (w 0xd2c2b88abe9797 0x2f3e2128969179b 0xafa5e8c4d71659 0xe043cb4bd389ae)) (q (w 0x2f561ae84fc8f2f 0x8b25ebc38d0695 0x17542fc4bd98482 0xd7c47a84568bab) (w 0xd042e88a4491eb 0x2f7604883ea97b7 0x23c25efc4410695 0xd2a478c4450882))) (q (q (w 0x11fa584c9691612 0xd4c5924be196fe 0x1541f34be38682 0x2f9e1cd855317cb) (w 0x2b0a5c8c38d1721 0x36c06b4be9883e 0x2fae2da860e81b7 0x12aa371c6e3098d)) (q (w 0x7ac27a4bed8682 0xd3427941eb8a22 0x1ab439585be8a23 0x2c36586846a8b7f) (w 0xa46148843b0b7d 0x28a22dfc39b07cd 0x171c2d54a298856 0x182a5f8c42117df)))) (q (q (q (w 0x1202148c6110522 0x232a5f9c42d0286 0xedc2c748cb871a 0x2fde1c683e297eb) (w 0x2b724f6c40313d9 0x2fe61a584070a4a 0x114a515c4071455 0x146c5e94bfb8856)) (q (w 0x2ff6107859497a7 0x2ffe2c982430c39 0x1ec2600c35315b5 0x2fd456e47b1876e) (w 0x1ec63d88a3297eb 0x2cda601c38107d5 0xed451b4c058aca 0x9ae345826a946f))) (q (q (w 0x1caa345c5210be9 0x141c56e4c078d5a 0xf9c1a6838b09e6 0x33c5614c0987d2) (w 0x29fa605c35d08ae 0xcb253fc0d30196 0xd1458a4c0d8606 0x303e17685fc962b)) (q (w 0xd545cb4c118a46 0x304e10481f8972f 0x188260ac3bd0695 0xd142bc4c0d981a) (w 0x30663738586982f 0x113a60dc12d030d 0x45260ec3530856 0x16645f14c1f81e6)))))) (q (q (q (q (q (w 0xd4c47a899897c7 0x308e1a9844e9843 0x1a241364c25884e 0x309e2e985f88d13) (w 0x2a82614c5d30bfd 0x184c2fa4c2b887e 0x30be292858f185b 0x16ee2de85bb1385)) (q (w 0x17b2039c3b900e5 0x33c0e24c3192da 0xd7c22b4c33805a 0x30de33a8222986b) (w 0xf842404c398c92 0x30ee09e842908b2 0x1df261ec2e1102d 0x30fe40b846301ea))) (q (q (w 0xfaa620c4d70aa5 0x310e51a835f08ee 0x201a622c463102d 0xc141954c47870e) (w 0xa3c3074c4985b6 0x1932147c3050656 0x264a625c125024e 0x8642fe4993881a)) (q (w 0x1f4253cca7714f2 0x3136406800d0016 0x3132609c0291825 0xa5430f4c4d800e) (w 0x11fc0698478989f 0x314e1d983a498a3 0x31325a1cc071685 0x18f43a64c07901a)))) (q (q (q (w 0x2c41088a76989b 0x31c0b54a77815a 0xdf400f40c782ce 0x188200fc0b50432) (w 0x2bf20b5c243048e 0x2efa57ecb4109ae 0x16b262ac7d1122a 0x182a62bc2730b92)) (q (w 0x2b1436945e38bc6 0x31661218592958b 0x316e0658a270fa1 0x317609184bb02f1) (w 0x27f262fc4291459 0xef42a787c7043a 0xd2c26a85070806 0x247428285030eaa))) (q (q (w 0xa404a8427083e 0x14c3f18aaf004e 0x25441ae83eb00ee 0x243447b89a514fe) (w 0x247460a4029896e 0x282a4feca570a96 0x31860f78a7f8642 0x1e52631c7b504aa)) (q (w 0x30d447b4c658346 0x31a604e83e698cf 0x1f8c635c1450f69 0x12040658aa718db) (w 0x24341a5841f08a6 0x107c47b8a41134a 0x102448689a50696 0x1f8a520c8f7080a))))) (q (q (q (q (w 0x2441f34c6f8196 0xf92638ca4111ee 0x2432639c35f012a 0x10a45168c758902) (w 0x31c43f14c77921a 0x290447b8c7318ee 0xd7c04a83e898e3 0x31cc62f87e298e7)) (q (w 0x243463883991482 0x25a423e4c7791ee 0x1be41648aa298f3 0x1ec63d88c090bf2) (w 0x2dfc2228795033e 0x2b4c50487bd08fa 0xe2c1a58a551346 0xd744ce8a0109b2))) (q (q (w 0xd4c63b8c790f9a 0x31cc3f1842907d2 0x23dc63883991482 0x113a0cfc9a5121a) (w 0x1f8c214819f07c2 0x31c41cc8a4118e6 0x1f8a0cfc8f7121a 0x23da551c0fd0206)) (q (w 0x1c845014c099846 0x31cc3f14c778e06 0x2904604842918f7 0x31c447b890d0732) (w 0xd7c51687e29813 0x107c63ec47d089e 0x2694604834b12d2 0x243463883990716)))) (q (q (q (w 0xc2c3ca4c0991ee 0x11f42418b7f13a2 0x10a462f8a551346 0x267426c87e30696) (w 0x26941ae835f06a6 0x24341cc838b0702 0x30243e6855711ee 0x2804509819f0f8e)) (q (w 0x2954563419f98e2 0x118c39987c9084e 0x31ea399c7cd0f96 0x24341cc8a411462) (w 0x67e0cf8c7111ee 0x1f8c22980cb0901 0x23dc227835f121a 0x24346358c7493a3))) (q (q (w 0x291439949d193a2 0x268c3d884f10f8e 0x2dfc52984450f2a 0x136450987cd08ea) (w 0xf841ed838109e2 0xd2c5698a090352 0x1f8c4d283530716 0xd7c48689d10732)) (q (w 0x67c3aa88f7089e 0x28b423e43e18f7a 0xe643f183e108eb 0x113c1af890d13a2) (w 0x2ee451c43e191ee 0x166c38f85808e67 0x189c3e589e10a12 0x1be432c8c628e3f))))))) (q (q (q (q (q (q (w 0x1dc2bd850709e6 0xe3c51383e708fe 0xd4c3f189210696 0x13c44d2834d06be) (w 0x109c4d1841f0852 0x15ee47b890d07c2 0xf8c1cc88f50fc5 0x15ec4f688f7121a)) (q (w 0x107c21488f7134a 0xd2a2bdc90d07c2 0x9c63347b196c6 0x1ec419f873293a3) (w 0x2434213841f134a 0x23dc1c583e28f63 0xe041f14a2d921a 0x160438887010da6))) (q (q (w 0x1d541ff88f70c4e 0x28c62ab87bd033e 0x841f183990fc5 0xd2c22b8a31141e) (w 0x23dc4d287b1145a 0x1c7c20f842909e2 0x1ef40cf875507fe 0x1f1c50987cd0aae)) (q (w 0x109c3e489a30af6 0x1ec61f08417121a 0x1c7c3d883530e65 0x15ec3e383ff0aae) (w 0x109c20f87c91346 0x269450983e1082e 0x1d543de890d11ee 0xf863e684f1033e)))) (q (q (q (w 0x1f8c1a583bd17cd 0x152c4d2835f06a6 0xd2a2bdca0111ee 0x295c1de89c11456) (w 0x152c2a982410af6 0x10a4213841f09b6 0x280448688f7134a 0x114c0658c6c8e3f)) (q (w 0x23dc5008481155e 0x13c41f0871f121a 0x113c1a98a0c87c3 0x9c02a87e28e67) (w 0x154c2bd89fd07d6 0x10a4213841f09b6 0x23dc4d28a010e66 0x29fc3da457b921a))) (q (q (w 0x184c2fa87cb0de6 0xc0c30e46f387c2 0x189c38e86ab065a 0x1cfc2fa87ca8e67) (w 0xa02399c3ed0e66 0xc04190873f8532 0x1bcc3da87330c2e 0xde43ca87c70346)) (q (w 0x11fc1a584a3080e 0x1f8c02a805312a6 0xf8c1f583ed13a2 0x1d543de88f7134a) (w 0x268c20f8429033e 0xf842bd890d084e 0x15542c246f389e2 0x166c4e982b48e67))))) (q (q (q (q (w 0x17d42fe85b30592 0x1f8c635847e8f63 0xf844b4842906be 0x243447b86f306a6) (w 0x155460646f3934a 0x274e31383ff0b0a 0x274c3e3840711e9 0x6a463b86a30e26)) (q (w 0x1f8c1a989091412 0xe6423b84710696 0x1f244d186f30716 0x26942148427083e) (w 0x67c3aa87bd11ee 0xf842bd8a13121a 0x266c63e419f89e2 0x1bce0cf890d11ee))) (q (q (w 0x26943798c2312d1 0x67c1f0890d11ee 0x67c56187c2833f 0x1c4439943e191ee) (w 0x1354379c8d70a9e 0x1cce3e38bd504aa 0x29ac515837903ca 0x254c3f1834b00aa)) (q (w 0xa44e883ed00ee 0x2694313895107d6 0x67c3e1835d0f7a 0x107c213842911ee) (w 0x2d824e9c90d07c2 0xe6426a834b1866 0x115c4e98a010716 0x26941f08427083e)))) (q (q (q (w 0x67c3e1835d121a 0x30cc22b43e191ee 0x135428289d3889e 0x28040cf87c306ba) (w 0x22c447b890d0732 0x67c3e1835d121a 0x10a43f149fd91ee 0xd741f5844f13a2)) (q (w 0x27f40cf87c311ee 0x2dfc25849d1921a 0x153c23f841f0782 0x29ac28284d5089e) (w 0x288c4a883e1134a 0x15448687bd0052 0xd744fe83eb13a2 0xf8647b819f0f86))) (q (q (w 0x1cca379c6f304a9 0xeec1a58a2b06f2 0x1dc4a883ed08fe 0x189c511835d07d6) (w 0x24343de8029134a 0x27f41f589d100aa 0x23dc0cf87c306ba 0x1f0c5f483e103ca)) (q (w 0xa648688f7033e 0x20820cfcac311ed 0xeec51387e30286 0x12dc1c58a2f08f2) (w 0x113c1f0c35f0052 0x2082399c90d11ee 0x32c3f189d1828a 0xd7c5008a2308a6)))))) (q (q (q (q (q (w 0x12dc47b844f121a 0x266c3f149fd8052 0x2b5c5298453019a 0x1ccc1a589fd09b2) (w 0xd7c0cf890d134a 0x1cce47b844f06a6 0xad437bc6f709f1 0x26744d181ef05a2)) (q (w 0x114c0738aa31416 0x28240cf8733069a 0x113c1af87e315a6 0x1b6441049fd91ee) (w 0x23dc48689fd0732 0x31ba4fec029096e 0x154c240845300b2 0xd7c48689fd1402))) (q (q (w 0x1ccc26d88f7089e 0xf841a5419f833e 0x26942278353033e 0x9520cfc90d11ee) (w 0x28ac48f43e18d0e 0x14c23f468787c6 0x115c1f580270fc6 0x23dc486819f0852)) (q (w 0x1f8c4e8847e8e67 0x10a447b873306be 0xa425b890d033e 0x1ec16882f48e67) (w 0x267422b8aa31416 0x1d940c889d314d6 0x1f8c4848a090812 0xd2c1a984290732)))) (q (q (q (w 0x12dc4d2819f083e 0x243447b87330716 0xe643f188f50052 0x67c21488f70e66) (w 0x196412a4733921a 0x1dc0f784f90df2 0x26741f183e7069a 0x1ccc23888f712a2)) (q (w 0x1c7a3f1c90d033e 0x185c126457b8af6 0x17d41738aa30c26 0x230c5d185fd08ae) (w 0x24344b483530a0e 0x21cc47b8733134a 0x2082126c029096e 0x1f8c50584b70642))) (q (q (w 0x2674213857b1346 0x1ccc23888f712a2 0xb9e014890d033e 0x29ac26a81e50de5) (w 0x1bce1bc83ed09fa 0x196412a8c611041 0x2324379899d0e3a 0x1d9403d891d004e)) (q (w 0xd4c20388730812 0x107c1dd834b11ee 0x1ccc23882e7134a 0x12dc486819f084e) (w 0x1ec238fc6270052 0x21e41268a0b03de 0x1c7c2c38a251186 0x26742bd8a131346))))) (q (q (q (q (w 0x189c01388c90de6 0x11c42138875082e 0x39c1bc835307da 0x1ec2038873123a) (w 0xeec1a584090eca 0x24340cf841f0e66 0x12dc47b82e7134a 0xd4c23883eb0052)) (q (w 0x107c39983bb0696 0xb9c4d2890d033e 0xecc209402991ee 0x9364af832e833f) (w 0x2f12173c0cd0391 0x15ee240847f087e 0x16ac313c29904f9 0x10ac47e46f38b62))) (q (q (w 0x1cce62983e88e3f 0x16c23f1c4270b61 0x23de21385ab0532 0x16c247ec23513b9) (w 0x243621388f704fa 0x7e2126c2d10499 0x247e27e8505041a 0x207a4afc35d08ad)) (q (w 0x45a4cec0290646 0x20824d1cb1b0886 0x267425989a58646 0x4fc4f3499d8052) (w 0x279e1bc85fc93a3 0x247a4fec9a50051 0xf042be4a0186b2 0x154c5ec854a9413)))) (q (q (q (w 0x283e191881c9417 0x27f4509c4b50052 0x28c607d877a945b 0x1b7451cc35d0a09) (w 0x1dc0e581c505ea 0xbd6014809b0132 0xf2520c1850051 0xb2422b811b06a6)) (q (w 0x3c4fe81ad05ea 0x26404d81d1012e 0x26c04c87d10052 0xc945208029145a) (w 0x28b404d80990ef6 0x28b44ce8c3b0052 0x267253fca410052 0x29040148a2d1876))) (q (q (w 0x1f4416882f49483 0xa404d8099064a 0x29fc520800f0352 0x28b404c80970136) (w 0x207204dc9fd0052 0x27f425a87d51886 0x26740c3813f0646 0x15ea17ac0290136)) (q (w 0x28b61f583e706e6 0x1f52520c399027e 0x3fc5208a7f8646 0x4fc4ba84809483) (w 0x1fa452049758732 0xd2a3f4c0ff12ea 0x1fa4507497586b2 0x12d44ce802905ea))))))))) (q (q (q (q (q (q (q (q (w 0x61a17ac09b13fa 0x26c17a813d01f6 0x247a04dc99d0052 0xe5c2a9413d86ba) (w 0x7c40f489dc85eb 0x18741e084aa83d3 0x133c2cd47e98c3e 0x26c0bf8028933b)) (q (w 0x27f62aa854e82ff 0x60604d81810051 0x283e1f38a3f07d5 0x167a33ac6750c91) (w 0x1964128459f8e42 0x114c21487d4947f 0x20945074a41986a 0x285c1918a410732))) (q (q (w 0xa40bf81810646 0x13ac5ea887c82ff 0x13844ee418189d2 0xdd422b49dd866e) (w 0x20840bf8a12941f 0xa8a0bfc0290646 0x283c1a542a38c2e 0xcfc48e8c009427)) (q (w 0xa40c1817e942f 0x128c23f40298136 0x7bc437409b8262 0x60e1ab89f082ff) (w 0x163a4f8c51b09fd 0xc5430e4a418a4a 0xa4c27587f30ada 0x17e410b85f5124a)))) (q (q (q (w 0x17142d685ab01aa 0x15341db85529547 0x1fc046875496c7 0x1ee403d87609773) (w 0x2344db4bb99772 0x5fe0bf8808978b 0x15325ecc4270b55 0x2fc41a54be98ad2)) (q (w 0x24941138b631803 0x85c2fc82930fe6 0x16ac06a85f509d6 0x2d44874c098b5a) (w 0x18ec4544c0d8312 0x30344668c3b8c62 0x29a43de4c0d8052 0x2ee460687cd0f76))) (q (q (w 0x39c08880b51842 0xb241918a0f05de 0x3024213837906fa 0x15341c0824b048e) (w 0x2fa420b8aa30aa6 0xa4c3f98925044e 0x17d427582170bf2 0x30262d685ab01aa)) (q (w 0x17ea546c6391519 0x1c3764c0d86f2 0x1f52610c8890016 0x34412800b000e) (w 0x11cc21f842e9887 0x1c00586b498a7 0x31863e0800d0f82 0x1654631c3bd13b1))))) (q (q (q (q (w 0x1b8c2f74c678b22 0xa4c15d82f08dc7 0x135c2824c6b8416 0x31be26b84fe98db) (w 0x153250cca190bb5 0x28642ec4c718ada 0xfd41ff88508bb3 0x122424587ac9433)) (q (w 0x2084245879a8f5b 0x31de4c183d498eb 0x78a63dc5650b21 0xf4a0f1c6510de2) (w 0xd341ec46f1870e 0x120451783a298fb 0xd3457a86d68747 0x12644344af588d2))) (q (q (w 0x214a3d6c7ad0f3e 0x171430e4a1b9436 0x3206267880e98ff 0x26f22bcc3c10af1) (w 0x155c3e247ad8f5a 0x18742bc861e937b 0x114c55381048af3 0x32160d687bc9907)) (q (w 0xef41bc85890821 0xeec4b484aa8823 0x11fa643c445163a 0x104a644c39d0272) (w 0x83c2c84c8b868a 0x24404a86b4991b 0x323e1f984c8812b 0x3182648c5090b05)))) (q (q (q (w 0x452649c25904b6 0x2ec1554c958072 0x2c4c50342ab850e 0x321c3104b138aca) (w 0x146c2c84c878c3a 0x32662b98c58992f 0xe1c3a686c307a9 0x16c0a34c9b8972)) (q (w 0x174c188861c828f 0x69431e8aea993b 0x1ef401485f90592 0x16542928b1d0f2a) (w 0x327e5d285d30f82 0x17d2554c63d1551 0x327454e8c9f0b16 0x83c2cb4c9d8ba6))) (q (q (w 0xdcc58b8ba6993f 0x15c43e1834b1342 0x18f42c8859509fe 0x1f2426a80290f7a) (w 0x17142e8820b041e 0x2e2410b85fd0b66 0x1f0464e8c610a4e 0x32762b2861c9343)) (q (w 0x11b24d0c9a10f69 0x103c1a54ca1870e 0x329609d847c9947 0x10bc592800506c9) (w 0x32a618c861e994f 0x30242d682b90bf1 0x32143aa4cab8a8a 0x32b624487ba990b)))))) (q (q (q (q (q (w 0x7cc13e80091415 0x1e541818168995f 0x147c65784fe9963 0x2bf41208a9f18c2) (w 0x32be26b8b410aa6 0x1ad2659c0d50fd9 0x1746598cb586c6 0xd8c21586b49967)) (q (w 0x17465985b1196f 0x1fb465a4cb389ae 0xd2c56b839d084a 0x1f046598b6306b2) (w 0x123c6584cb589ae 0x237439d860b0c1a 0x1f342d984490c56 0x16c2108b470b56))) (q (q (w 0x1eec1d084b900a2 0xd641a58a53196a 0x32cc2a68b630aaa 0xd743dc84d70f82) (w 0x173c6574cb18f96 0x2b5c2108b470b56 0x1ed2657c4d7068a 0x135c65885530456)) (q (w 0x32bc5cf8ac69967 0x135c3e08363196e 0xd646598cb11682 0xc454f822c973f) (w 0x135c630852309fe 0x89c3da4caf973e 0x1f041a58b63195e 0x16c45cf85c90b8e)))) (q (q (q (w 0x32be65b835909ae 0x135c6578cb70b55 0x15b44938980995f 0x16b41378ab918c2) (w 0x249e26b85c51546 0x8a42a68cab0aa5 0x32ae26b8b9f195e 0x14845b082bb0bf9)) (q (w 0x2d8c65585c70696 0x9bc55c8c610452 0x135c5cf8caf0f82 0xd2c2908b8c8577) (w 0x172413e8a9f16c6 0xc26b87c10b8e 0xaec5cf8caf0012 0x2e7c26b82bb1812))) (q (q (w 0x1f045b189748577 0x2a7e26b82bb15ae 0x2a7c1148ab718c1 0x32bc15d85ad0b92) (w 0xd2a15dc4d7173e 0x2bf254fc5670a3a 0x173454f8533067e 0x9bc2d68ad70b92)) (q (w 0x8a45a0891f18c2 0x8343e0800300ba 0xaec46a84d70a0a 0x7de0fb86b49573) (w 0x135c2828ab913a5 0x9e448f4ab98576 0x7de28281f7000a 0x16c257ec4830c41))))) (q (q (q (q (w 0x1fbc34a4b8d8856 0x4643bc82d70562 0x14140f2891f005a 0xa4c14b87b30c66) (w 0x17342d6826504de 0x1f1c2998c6106fa 0x249c2b2856d0f96 0x2354282820d0a0e)) (q (w 0x2ae42a685550576 0x2ee439a429789ae 0x7dc4fb839b015e 0x14140f288d50a0e) (w 0x15342aa85530576 0x19d20fbc4d71572 0x11411182cd05aa 0x1a6412882550562))) (q (q (w 0x1ecc2c1871d0cb2 0x16b413281f704ee 0xd041bc837d0bbe 0x1efc3d787cb0a66) (w 0x8340f285070a6a 0x155415d88d50a0a 0x7743e687c70c5a 0x15f412582470466)) (q (w 0x2ae42a6829716c6 0x148460041f789ae 0xaec46a87c103ee 0x7de26b8ab916c6) (w 0x2a7c63085cf1689 0x8343e081f717d2 0x153415d88d50a0a 0x115a0fbc4d71572)))) (q (q (q (w 0xe5c1f34277858a 0xaee2fe87ca852f 0x263c43c8635115d 0xb5631e8946859b) (w 0x1c7658e831b0c49 0x6ac31e82d115d5 0x133c476874a8e6b 0x23b61bc85328fdf)) (q (w 0xa642d380d50505 0x251e1c388a2924f 0x263e22783751541 0x16ac06682c30c4d) (w 0x189e56b842108a6 0x319a54fc1f70f91 0xc943da4ab98a4e 0x243e4878c84968b))) (q (q (w 0x20125cfc56b0c41 0x153a600c81307e6 0x472642c3b3077a 0x2344024cab81ba) (w 0x32c62eb834a995f 0x314a151c4450545 0x1440394c5381a6 0x25604b809480e7)) (q (w 0x2892565c5cb1595 0x343f94a258c5a 0x32ce2038a408fe7 0x287a5f5c62b17d5) (w 0x12e453e4a1f8c5a 0x12ee25d8b1094fb 0x3122588c3431735 0x12dc6264b9b8c56))))))) (q (q (q (q (q (q (w 0x27760e189dc9893 0x3242626c639191d 0x18f45904c8f8c66 0x2b1e4d48ac69643) (w 0x2f6a19ec3350679 0x18e45834bdb8692 0x1c760ef871c960f 0x2ad255cc1d71571)) (q (w 0x18ac5304ab58c66 0x270e27289c294c3 0x16ea147c631051d 0x18e42c145bb89ca) (w 0x7a60de81e89923 0x297a468c63711a1 0x18e45264a5f8c6e 0x1ba625286e8949b))) (q (q (w 0x2b42626c4b51899 0x12e45334ad18c76 0x294624f8a5094cf 0x2a6a126c63b0499) (w 0x20946214a9b8c7a 0x2b5c2ef85ac9887 0x32d611c88e88bbf 0x28b265bc4cf09e9)) (q (w 0xfd43ba4cb9872e 0xcfc4ec4cbb90ae 0x32f61d983a093b3 0x164265fc4ed1599) (w 0x115a660c4eb09da 0x27642984cc386ca 0x13fc5b085328a63 0x226c28488ae93b3)))) (q (q (q (w 0x152c02e822c998b 0x2d5c28b4cc78a9a 0x1d941fb884696af 0x33262fb87ca87ef) (w 0x15f2665c0f90ef1 0x22aa666c54d16c6 0x2282667c8970a12 0x1cda668c8930a12)) (q (w 0x2234003800b001a 0x3356220845299a7 0xfa0a4c0cb0291 0xf1403a4cd786fa) (w 0x15cc2ec8bca80eb 0x2c00681ca99b3 0x71266dc4e9000e 0x11042ee4cdd801a))) (q (q (w 0x1a6e338869a99bf 0x17b2670c5b5102d 0x109c5534ce38a12 0x339e09d847e99cb) (w 0x153a674c39d0db1 0x19045124a099412 0x176430e4641943e 0x1374629861e99d7)) (q (w 0x33ac60b85da89bb 0x17442fc4c178af2 0x14c62988c6699db 0x2faa633c3810901) (w 0x1f1239ec62b0e7a 0x17e20fbc7c903ee 0x3fc5184beb85de 0x2c006877a9463))))) (q (q (q (q (w 0x1e1e3c380070f0e 0x1ce2537ca6f0c3d 0x2204006800b000e 0x3400381c699df) (w 0x2c00387da99e3 0x20123edc84b001a 0x2e2a679c84d03de 0x141c5c04cf58a36)) (q (w 0x33e62e285f699ef 0x33ee423838710b1 0x238a67ec5f31795 0x118c5314cff8c6a) (w 0xa4410877f0c6a 0x34003894c9a03 0x68c0074d038016 0x2c00680070e5e))) (q (q (w 0x341631a88e48347 0x1e22683c1230f35 0x29f2684c1ef01d2 0x6543b24d0b930e) (w 0x21b468141918322 0x3400386dc9a07 0x308243ec87d0016 0x7bc4d54c21801a)) (q (w 0x209c3da80e900f6 0xf52686c77f0eba 0x18a249cc2531272 0x7bc44c4a3f947e) (w 0xdd44584d0f902e 0x344e1b988b09a23 0x3340e48399131d 0x339445885af09f6)))) (q (q (q (w 0x34441a5844514a6 0x11f45178a4f1446 0x23446d4d15884e 0x12f456c48db989a) (w 0x94402288fc95b3 0xb9c2294d1784aa 0x13d42d989da9a33 0x194c37a85ed1232)) (q (w 0x89c63849db919e 0x346e10e825098e3 0x347616881930655 0x71a1e2c3c50af9) (w 0x41268fc0f301ee 0x2400182eb05c6 0xb542e989949a43 0x349604688469a47))) (q (q (w 0x12a2693c08d1355 0x34a60b2816100de 0x17d2695c07b1199 0x97a696c4ef09d6) (w 0x2413e4d2f841e 0x2b4108825e9a63 0xb4c5754d338162 0xbac17687da9a6b)) (q (w 0x158638685609a6f 0x2b8a386c2e11641 0x1141114ae3860a 0x125424886b69643) (w 0x94459082548923 0x2a3e22f8a8e9643 0x78e2da85bd03c5 0xcf22dec5e30989)))))) (q (q (q (q (q (w 0x1dc1f445e38182 0x34ee09b81ca9a73 0x132229fc7070a7d 0xe5c6284d3d8912) (w 0x2aae1cb8aaa9a7f 0x3506048839907cd 0x1c2a20ec4330839 0x66c485466f8cde)) (q (w 0xe342a7470b896e 0x163a6a2c5671a87 0x34f21baca3306ea 0x18fa69ec62d07fe) (w 0xcf42354d4781da 0x31ee28f8c7a9a93 0x187a21bc4370b85 0xdac28c45c38b8a))) (q (q (w 0xada28cc4f509f2 0x351a6a5c25702e6 0x117c2624d4781d6 0x3536145860e898b) (w 0xd2a6a7c0e712b5 0x17444f64d518ae2 0x167421b85a09aa7 0x19cc39684d1086f)) (q (w 0x2a8a268c6490ca2 0x29ac391467389ae 0x11de23b85528e5b 0x355604380810c99) (w 0x16142c1836f0a2d 0x15942c94d578472 0x27dc02c8a2c9ab3 0x91c2a74d5b8aa6)))) (q (q (q (w 0x15d45c94d5d847a 0x328a5c9c5930b2a 0x2e4e5c98ca3881a 0x357e14f829b0c39) (w 0x1c8a6b0cb511611 0x10ec2e04723881e 0x16522e0c5ed0be2 0x59a2f8c51d081e)) (q (w 0xe041f24d638366 0x2c7e3918b1e9acb 0x359e32886ff0a31 0x9b25dfc279177d) (w 0x1224433426d95aa 0x19840954ad5915e 0x149c409412b8c8e 0x2fc1364d69980e))) (q (q (w 0xd341f2426d8382 0x35b6167832e9ad7 0x5a234dc69b0619 0x12243074d6f809e) (w 0x15be2b7854e9ae3 0x30226b9c30b0f39 0x325a6bac5a70b52 0x15ba6bbc2490486)) (q (w 0xfcc3b7456f844e 0x312a50cca190ec2 0x12245774d79810e 0x149c12d859495df) (w 0x32bc3d94d7b8816 0x27a461e877c995f 0x30f6046817a93d3 0x17e2678c00b19e1))))) (q (q (q (q (w 0x350a6bec5d305d6 0x2f5c2a54d438ad6 0x1c5e38b858697af 0x35fe18a83111a05) (w 0x1fca4b3c1ef12cd 0x30826c0c25904b6 0xb4c3ad4c219112 0x2b9c3344d838ee6)) (q (w 0x1742a48b4c95cf 0x2d3612d8c7a8a93 0x31ee55986e71899 0x1b9e62686e71519) (w 0x2a361f98c191899 0x36163ba84890ec5 0xcba656ccad0f99 0x1ada498cc4d1262))) (q (q (w 0x20ea249c4970926 0x125e19a883514ce 0x2b8a41dc8ff18b9 0x138c2f54d8785be) (w 0xb4c4854d8989ce 0x17f26c5c7cb0f66 0x8143244d8d8a36 0xebc58242058c7e)) (q (w 0x11b2582c60b0c1e 0x2a4447189870752 0x1b40b34d8f890e 0x364e18187429b23) (w 0x20626cacae30921 0xc6c6c84d978e9e 0x366606f81629b23 0x2ed26cdc0dd0225)))) (q (q (q (w 0x197c07742e585ca 0x15b418d8c7e81df 0x2ed631b8d348cbf 0x34d609b81331299) (w 0x1d0a6cec0610159 0x19840944d9f8c76 0x198606081298c8e 0x36860d281ad0ea5)) (q (w 0x13126d1c4cd09f1 0x17242fc44c587e2 0xc3c6304da585d6 0x155c4284da78626) (w 0xb4c42a4da9909e 0xb4c6694dab900a 0x37c08e4dad980e 0xbb429185f69b5f))) (q (q (w 0x1c006870e8bef 0x6943ce4db18016 0xd2c2b58bd69b67 0x36d603b83e497af) (w 0x29f26dbc3150fe5 0x8f46784db98916 0x32da6dec2131b77 0x20ec36d4dbf83de)) (q (w 0x317241dcdb9031e 0x1d4a349c48b0d26 0x27620c7c18f0332 0x31943aa475383f2) (w 0x2343da418f831e 0xfcc3494c65903a 0x8742aa89048d27 0x62e0c587a0920b)))))))) (q (q (q (q (q (q (q (w 0x36e60cd81ab0ef1 0x3400580070fbd 0x36c64428db09b83 0x370e3c0846310a9) (w 0x3702349c08d0d25 0x118c4174dc190ba 0x371e1718c269b8b 0x215a6e2cdc50efd)) (q (w 0x231a6e4c79d0932 0x131c2648dc307e6 0x6640d487789b87 0x1d540ca87508353) (w 0x1fc3b141a98352 0x36a442b4dcb908a 0x215c6d486109b9b 0x59c22380e29b9f))) (q (q (w 0xe5c505444782c2 0x374e3f9897e9ba3 0x331a21ec43d1685 0xfcc4724b438aca) (w 0x375e1da805e9bab 0x1d726ecc3bb0951 0x11ea6edc17b00f6 0xe6c5ee447b8272)) (q (w 0x95c024817897bb 0x1d34314866b0cb2 0x286c46f4ddd8102 0xfd463b4a1b978a) (w 0x8ac2a94c778dbe 0x2c0038cdc9bbf 0x219c34987aa99bb 0x23ba349c855114e)))) (q (q (q (w 0x31d440f4de18a12 0x378e1bf834a98eb 0x10f22edccd50bb5 0x2ad439883f907f6) (w 0x142446e8d0514c6 0x1e6c091881e887b 0x379651381d299ab 0x27ea172c0f905c9)) (q (w 0x142438b49fb8a12 0x280e2678a028e2f 0x13fa6f3c5570e8d 0x154a6f4c1f30426) (w 0x16d455a4deb838e 0x37be680882e9bdb 0x2ac058837b007d 0x2c610c8cd6807f))) (q (q (w 0xf1203ac24b00e9 0x3d451843c58496 0x335e2758d149463 0x349a378c4b90de1) (w 0x18ec1974d15897a 0x2a3e25a8a8e9a4f 0x131269ec4b31a79 0x18cc4fd44c58c6a)) (q (w 0x26d666089b493f7 0x33625abc4e316ad 0x70c0f14cc183ba 0x19be272866e83c7) (w 0x2dc266cc1971a55 0x12d446d44b7896e 0x1c2e31e870a91b7 0x2e4a0e6c1cd1aad))))) (q (q (q (q (w 0x18bc5774b7183be 0x2e4e31e893095df 0x298a25ec4bd1789 0x18d42de4bc58c5e) (w 0x2a3e31a8a8e8b7b 0x35c225ac4b50989 0x12e465044c58c5e 0x78e27381e28973)) (q (w 0x2aca546c6391519 0x18dc4fc4ab38c76 0x29d63168a749943 0x2bba5b8c25916e1) (w 0x18ec63d44b38966 0x31ee1a08c8a95df 0x33c2645cc8f10c5 0x2c546584d2b8482))) (q (q (w 0x32c60f089690c3e 0x2bca6abc55710e1 0x3332579c9870e42 0x41354d718492) (w 0x14c629889b484d7 0x63c3b2818b0f79 0x2084549879a8317 0x10f444d418f9062)) (q (w 0x2a4e1a68b00936b 0xd2a580c6bb06a1 0x1ec62e4b5996b2 0x37c640f879b0eba) (w 0x219a6f9ca53158d 0xf1a645c85f1916 0x37c43da406b80d6 0x209c6f6882c9be3)))) (q (q (q (w 0x33326f6c8311056 0x3f44be4df5838e 0x37e60d5877e9bef 0x35aa4dac8431369) (w 0x11142d74dfb87da 0x114c25882c31bfb 0x23a642188e89bff 0x298c2488ae30e85)) (q (w 0x23a63fe88e89c03 0x1fac41c8ae30d6d 0x3314289855d0e7a 0x16142718ccf0a12) (w 0x130626084c30b0e 0xb1a289c3211bd9 0x1f4c4e14ccf8592 0x139411c88e91036))) (q (q (w 0xb6c489858307f2 0x349c6cf85e905be 0x116c46e87110d42 0x1c4426085e988be) (w 0x20ac22f845b11ba 0x20b2260c3210a26 0x323c41345138b6a 0x1cc46c489b50c12)) (q (w 0x23746cf8a630e22 0xfec2dd48e98b32 0x22dc55a8c8f0b0e 0x23743888509116a) (w 0x1f0a2ddc7490dea 0xc943e649b5864a 0x26d46f082df0b76 0xc8426088e90336)))))) (q (q (q (q (q (w 0x16ee09c8be08983 0x130619084c11055 0x130c0cd87171369 0x20ac19084c10bd2) (w 0x155431144c18642 0x254c1a545e9991e 0x120c2f4462386a6 0x2ad453187110b66)) (q (w 0x17a66cf830311ba 0x32d2474c0910b7d 0x22dc16f82db09ca 0x349c64783f9116a) (w 0x1a8438889130dea 0x142446e87491b3e 0x17a422d845f116f 0xe458e8d908bd3))) (q (q (w 0x244a4dac0ad1a66 0x17a441349c391ba 0x270a2f4c4c10642 0x36641a54cb587e6) (w 0x26d42048405163a 0x1f0a4dac0610122 0x26d43dc83f30e2e 0x36e448787950f82)) (q (w 0x26d60d2819b064a 0x26d26ccc3f30e2d 0x26d626085e90312 0x116c21e85b71569) (w 0x323c45a88b709ca 0x1c5c38886f507f6 0x16de28488dd0e92 0x44e06c81b30225)))) (q (q (q (w 0x3245bc3250d69 0x2c746c881650632 0x2ad606c80370072 0x1f043ca80f10226) (w 0x22dc1928db9121e 0x14240c488ef0592 0xc943e187170986 0x26d42f481a50336)) (q (w 0x32c51d40f18982 0xfcc513884c8987 0x18042db89c307da 0x1b722f4c4c101e2) (w 0x3c430085b70986 0x1dea078c5e90982 0x2d12260c0cb01f2 0x3c619080f10336))) (q (q (w 0x3c607883211055 0x332a2dbc0f91b89 0x16ba2f4c0e70cda 0x6cc0b048b78842) (w 0x6940cd879491df 0x270e0cd87b8936b 0x1ad25a2c19b0f85 0x26d40998ccb8336)) (q (w 0x378601c80ac9b23 0xc844174ded8366 0x2c32702c0f11c07 0x19b4073874d0d96) (w 0x10bc1a08cc2961b 0x2f9602e8be49987 0x17ac16f850f1c01 0x1d2446785b514c2))))) (q (q (q (q (w 0x381e3a788309c03 0x1a8407c8a5f0efd 0x17944854e0991ba 0x2e9c30f84f30606) (w 0x105c2178441069a 0x20a4267845308ae 0x38243a486f50012 0x20b47038a630906)) (q (w 0x12244184e0b904e 0x1f5c706c3ed19fe 0x1f5c6c9861e8faf 0x10fc1a08349068a) (w 0x16dc229842f0882 0xc8470280091c16 0x330e66184529b27 0x34141f68be71c12))) (q (q (w 0x2f9a705c4db0012 0x110421f8a071c1a 0x16dc2298cc3085e 0x136c0048e051c16) (w 0xf626c9c3211b26 0xcba705c38718ca 0xe1435b87431b0e 0xe1646e86a114d2)) (q (w 0x31f2470c8e10695 0x20746328457070e 0x20a441888e1142e 0x38241f68c7d904a) (w 0x1b0c702874f1a0a 0x382c40e4e098e9a 0xe1441888e1142e 0x206c3e988291242)))) (q (q (q (w 0x1d3436188251046 0x115c20b8385869a 0x117c2db8a1788a6 0xc943138e0908b6) (w 0x38141908d9309b2 0x28cc294800a8c4f 0x1594589892b1766 0x20c42418c7507da)) (q (w 0x20943a78a631a0a 0x2c142f3832e9767 0x1cec350848911c6 0x382e22f845b11ba) (w 0x382c418856506e9 0x114c22b84211242 0x208c40d8bb30b6e 0x381429a857f104a))) (q (q (w 0xdd61908d930c4e 0x1dfc07e8ad318f9 0x132c3a783ed14be 0x1b0c46e86df0d42) (w 0x2b4c50b46278e9a 0x116c22f8dc50b6e 0x38143ea83250c4e 0x2e32313c32106ea)) (q (w 0x8fc6604a1784f2 0x20c2569cb4313fe 0x105c505838114d2 0x136c56985b708a6) (w 0xdd426d8ad31c0e 0x2e3670286270642 0x7540e489ff0bbd 0x28a45d9c1cb038e))))))) (q (q (q (q (q (q (w 0xdd47028627171a 0xd1c1db8a3286eb 0x189e56d83e3067e 0x2e361a2840311c1) (w 0xdd61908375103d 0x281646e86a11409 0x31f64ff823f1685 0x6ec34f8e010dd9)) (q (w 0x1f320ddc6b30dba 0x1c3446f8a1b0c0e 0x23743508a6305c2 0x181e07380f90efe) (w 0x181c56e84eb1425 0xe4c1cc841f064a 0x23941f68e0506ea 0x6ec4a546078642))) (q (q (w 0x11fc30384290377 0xdd4531848308fa 0x10a41ce81ba8c0f 0x298a0ddc47d08fe) (w 0xdd430381bb0906 0x20b44ce88288377 0x1d244e28513104e 0x1a7e2db84528c0f)) (q (w 0x1ace4188607082e 0x120407c839d0ef5 0x1c366fb846308a6 0x144e39d85130c15) (w 0x144c3c98ded1975 0x28b41a588e307da 0x13b42aa84830962 0x152c23f89f7009e)))) (q (q (q (w 0x2d442318a0b0aa6 0x107c3ea839d11ba 0x6ec6fb86b30e1a 0x38141ba832109b6) (w 0x1e3c501878a8377 0x26cc0fd45138f12 0xa6614c8c4e8d67 0x1acc16380d50506)) (q (w 0xb24170851301f2 0x120c1f6847d140a 0x27141ba8a6311ca 0x2b4c54887030e92) (w 0xc8470281bb09b6 0x46415285da8e1b 0xcbc18182c90c3e 0x3e422b8377065a))) (q (q (w 0x2c544b185130696 0x179c57b82c68a27 0x1acc197882d0592 0x120c47185b707da) (w 0x1a7c20b841f0a26 0x2714381870d08c6 0x23743a48a910d42 0xc8426d8e0515a6)) (q (w 0x292c0ddc3750376 0x109c34f451386ea 0xdd40dd832114c6 0xdfa0ddc5130906) (w 0x21a201dc5290076 0x20d442f88651c02 0x23743988e071b12 0xd241a287d68a27))))) (q (q (q (q (w 0x34c217881f0682 0xc843e985130d3e 0x1cf2289c1bb1c0a 0x1bb44a5830b0932) (w 0x4ec0a181450e5e 0x176e09c818e8a53 0x4d63ea8135031d 0x20c20c7c5290bb6)) (q (w 0x17a422984170c0e 0x1f5409f8463023e 0x144c294818f1bee 0x27cc0dd418f8376) (w 0xb1a289c18f09b6 0xfb457582c90d66 0x381406580d111ca 0x6ec19085130faa))) (q (q (w 0x34c192814a81a3 0x34423184c108a6 0x34619081bb0a26 0x4d626d89f30269) (w 0x37dc22981c708ed 0x27cc09a84630982 0x6ec0c7832101a2 0x17a466740d189b6)) (q (w 0x7240e28a0514be 0x1a8408f8a27064a 0xb84502413591ba 0x1374163414b8bd2) (w 0x1d0c0c7c2c90606 0x47c0a586b3140a 0x2c54192813514e2 0x52e14d831c826b)))) (q (q (q (w 0x120c1f68df70269 0xdd40dd8a6311ca 0xcba09ace0501a2 0x24843598743031e) (w 0x1a84239841f12c6 0x17a446e845308ae 0x47c09a8463064a 0x3441ba8e050376)) (q (w 0x136c068832115a6 0xc9470440d19c0a 0xc8440f8e07168e 0xe1209ac4d901a2) (w 0x105c2108457064a 0x207c702869f0b6e 0x117c22d832101a2 0x120c23c4135826a))) (q (q (w 0x3e46e28a62831f 0x16c23c848308a6 0x109c3f18a5d0392 0x34426c81350e3e) (w 0x37fc23c41358376 0x153c2b28567084e 0x2ecc02d80590272 0x34409a8e050376)) (q (w 0x3460dd84c306ea 0x4d60d681ab0ea1 0x6ee3e284b90f71 0x1ed2170c7bb195a) (w 0xc9419083758336 0x4dc6c840d181a2 0x102c4744385936a 0x11ce0d2872e88c7)))))) (q (q (q (q (q (w 0x1f0223bca530951 0x102c1f444c18336 0x144e0688e0289bb 0x293a294c40b1a81) (w 0x40c61a45b781fa 0x179e2e588b68bb7 0x29122f4c05707d1 0xe4c23c46078b8e)) (q (w 0x1a7e20f8aa08727 0x163a359c4430229 0x16fa386c4eb09da 0x72c51c45bf8132) (w 0x1c7e1ae8c0b13a6 0x29c2397c3e900ae 0x9dc28143938726 0x11e23a8c51d06b2))) (q (q (w 0x14123c5ca71073a 0x1f065b58363005a 0xdfc4d9802303f1 0x2bea011c51d0a06) (w 0x1f5e5298ac7146e 0x246245bc1ef1231 0x2640c348df84ce 0x204c45b88949367)) (q (w 0x280e07d8bfa916f 0x28160e581d31be9 0x22c2509c13f16bd 0xd7c5c24a1b92ea) (w 0x85c52185ac9497 0xbbc4dc4a438bf2 0x2ae252ec1e103b6 0x33d428d84ff0412)))) (q (q (q (w 0x13fe2108aa08413 0x39252fc43f1635 0x2ae608a811b053a 0x152a569c5651599) (w 0x18ac4544af7877a 0xed41cf4b5f8c66 0x302e0148d8a970b 0xae015802708ad)) (q (w 0x313e315862d114d 0x1eec3dc8a670f89 0x333e5da88769977 0x6443de4d419012) (w 0x259a0c8c1a90f0a 0x1f144088893011a 0x270c42341a98052 0x36260cd88709387))) (q (q (w 0x1d8642381ad0ec1 0x1f126c5c19b0f75 0x6343cf4d919b12 0x37b60c987769b27) (w 0x32fa6fac02914c5 0xd042544cbf89d2 0x31dc2644dff867e 0x31de01483f500fe)) (q (w 0x1d92700c41714cd 0x4d609a8785034e 0x2de20d3c6d50971 0x2a44531870b12d6) (w 0x1a0c12b46d58052 0x2162341c02903de 0xf0423b470b9b16 0x12a223bcb6909ae))))) (q (q (q (q (w 0x9646e04b799856 0xeec3fd4e0384b6 0x37ce2668df28ff7 0x2bb65768ae51bb1) (w 0x37661dd83c11465 0x2de623b8dff16f2 0x381e1da8d5d0ff5 0x2d62558c5271561)) (q (w 0xa457849a99352 0x26a620b89a895e3 0x1ee43c081951b85 0xcf25acc029108e) (w 0x370e21983ef07e2 0x29123f3c0cd0fcd 0x13ec2d54a459a5a 0x3a446d4e098bea))) (q (q (w 0x26f43e348db832a 0x3836704844e937b 0x22ca560c02b1581 0x2d7c45748b38052) (w 0x37b60c68dec96bf 0x299a6abcd5710e5 0xfcc4314b4f969e 0xe1c3694e0f908a)) (q (w 0x13647008ac69c23 0x4043794e019146 0x8a501ca0308a6 0x14741ac850304ee) (w 0x280e20b8a0284ef 0x2372484c35b1211 0x2ed44034e138052 0x6343de4e1590ce)))) (q (q (q (w 0x2c724dac9b50f42 0x16c213bc2770e1a 0x385e22986f3019a 0x280260fc0d9183d) (w 0xf045a3834b064a 0x2da426b8b8309da 0xf045a384aa9403 0x2fb270ccb6909ae)) (q (w 0xfcc3e34bed867e 0x40c5b64e1b8f72 0x96c08e813496db 0xc6c66d820f0422) (w 0x30145bb831902ba 0x2b3465f834b16de 0x129425381890aca 0x1fcc01c8caa8423))) (q (q (w 0x36e446a820d18d6 0x15b430985ad121e 0x135c50083590a0a 0xd0e1a1818916d2) (w 0x21cc31d83f7161d 0x349c32a8c908a0b 0x115c016891e9403 0x2c3e26b835916c2)) (q (w 0x32fc5bb8b6f0695 0x1c643e14b778aca 0x28ca635c7cb0f8e 0x38646ec4cab990e) (w 0x27a41974cbf97da 0x1d0e01487429bb3 0x242a685cd0b1521 0x6743ca490b8052)))))))))) (q (q (q (q (q (q (w 0x215a6f6cded0ef2 0x16cc5624d739ae6 0x2a446f38a670e06 0x2d7a562c029070e) (w 0xb443c14b5f989e 0x38763188868989f 0x36a4428862d0c15 0x1dac0f7875a9c3f)) (q (w 0x240e4818a449c43 0x1d74410838718ed 0x2b22711c81d1052 0x1fb46414ac987ea) (w 0x2bb66968aec8fdb 0x1ef26fec43f1bf9 0x1982712c02911c6 0x11a425c804300f2))) (q (q (w 0x1b7c4c1894107aa 0xa41c383f50992 0x19860148ac880f3 0xfbc19e81250971) (w 0x299c22d845f0d96 0xa43a78c4911c6 0x1ebc03c87549593 0x178a624c7c50f6e)) (q (w 0x1efc65d82e108b6 0x2ea453342e18f96 0x20744148def0bc7 0xa40d381789753) (w 0x96412d8c42834f 0x2ea456487b49c4f 0x208c2cc8483105e 0x20c4318881d1052)))) (q (q (q (w 0x3502564caed1042 0x2ed44024ba98052 0xb826a0c02910aa 0xfc45318a91130e) (w 0xb860148e2507de 0x299c1ec841713d5 0xcf24f5c029070e 0x382c4504e2588b6)) (q (w 0x1b0407389eb10fe 0x298c3a584bd092e 0x131a714c029011a 0x1b7c23483d51b86) (w 0x19a433289870d82 0x2bd26e1c0290cce 0xa42298457082e 0x350471482e095eb))) (q (q (w 0xc8c5d4857f0b32 0x2ea62418ac905aa 0x2f422f83ef0679 0x298c47184bd0866) (w 0x1f3443c88af14ce 0x2ea444788571146 0xc8c16a85990906 0x2b2419080291592)) (q (w 0xa470a4ac995da 0x2b24576881f0642 0x37e42f187b49593 0x207441488210336) (w 0xf622f1c2d50906 0xc8c3de808d1176 0x1d2c53386c1082e 0x120c4238871070e))))) (q (q (q (q (w 0x2ea601485e305aa 0x4a270ac3231385 0xad402083d9002e 0x39c0798ccb069a) (w 0x36e42298aa7089e 0x30401487af0f6e 0x194c36084170972 0x1d243a58a67130e)) (q (w 0x1ecc1c382d31522 0xa40cd87c50f96 0x120c5d483231c57 0x178c70a82d5029a) (w 0x178c19084ad1592 0xc8c6c545e39592 0x178c40f88591753 0x20a22f1cac915da))) (q (q (w 0x21c2564c81d14ce 0x299c6c44aed94ce 0x2bb47148e009b13 0x105c1668cbb1a82) (w 0xc8419184d9158e 0x36266c48cba95db 0x2b2457683231386 0x120c1668ac7082e)) (q (w 0x178c26c8a530afe 0x13645018a6895db 0x208440e8829070e 0x18c44b34a039062) (w 0x1fea700c0291062 0x38044008abb1c4e 0x1ed4632819b1c46 0x18c425488211406)))) (q (q (q (w 0x294c2418831104e 0x18c657685e309b2 0x641364a038646 0x14e427c86831a96) (w 0x2a8420b8a690a6e 0x255c1b68291051e 0x25ac35086530dea 0x1d2c5868a6311c6)) (q (w 0x377454888dd0e92 0x21343dc880519e6 0x21244198857109e 0x2c3601482d5108e) (w 0x105c0d4ca670351 0x16645868d4b9542 0x37fc24182d50bc2 0x294c57684a9074e))) (q (q (w 0x2bb650185e309b2 0x270c55084171b11 0xb546ff848315da 0x18c41908a030bc6) (w 0x3ac076812a8c63 0x2346ee84bd02f2 0x19ac19187bb1b16 0x20d40a681ef0e9a)) (q (w 0x4ae014881f0fba 0x21640958321100d 0x211440f885f1c3a 0x178e25685e30c62) (w 0x3844305891b03c5 0x25044dd87070e76 0x2bc423483090dae 0x78e0148557070e)))))) (q (w 0x1c4439d85bd160d 0x155c38487010da2 0x38422dec02907e6 0x105c41085bd1be6) (w 0x20c4415882f03c6 0x13c4241881d1052 0x1e3859a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,70427603630808318149271692),(17,8892371089404626256054),(20,95),(21,1171591),(29,596751179678757247349001887889),(31,435805674616520401644369838214),(53,71334740861516989502693515),(57,111611974123661),(58,130302598029450),(60,1427393349677757698625255076419096355226746897),(74,932325396946477086),(77,1139531115805270173),(88,128103306305670),(98,64079857652130375701569672),(99,8117414157133615882380),(104,614087779472288341232139903070),(109,64383048328715367900954771),(119,14462490561363849658374),(120,5030631862444457987395752072847454),(137,55616380669045303061651592),(148,163418362162067680691423887366),(149,539789312189676081014744145975),(154,10201727009),(158,1040455772629549190),(163,7490215850328657715346),(164,8043492070650799120522),(165,851282596570955932),(181,139102986313901),(186,2596388617443280652359075392307214),(191,126456051793959),(192,15369625702),(193,1085481323139809415),(197,86871888756769),(199,120410617757789),(200,86871620321313),(207,941365585442832528),(209,564555065922452715531917860897),(211,264946977058585738679398121486),(212,4746653354684516694234366011392079),(221,856725236946700783730016108570),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,911232676960712175905661231149),(231,14905419600110310195234),(232,92918531571846),(233,95117554827398),(234,99515601338502),(241,41875712506517958886723432188460089435),(244,255045873673483131460744527882),(245,13208413748962376736809),(251,1040418382992457758),(252,100066833784966),(253,126455112851590),(254,126456052375686),(257,7302553858654636807934968194465862),(258,16616688727486171559200521059907477510),(260,76171514199766513923932342),(264,5132051341429416908983685057060897),(267,16712106153),(273,1342130966025822218),(278,102266125508746),(279,128655344107691),(280,128654404575370),(294,4169211879530732658710),(304,16107577488),(305,14832803990),(309,163424407602926079720237907974),(310,34456821063449881121734662),(315,9335137995815655178397),(318,837769598330101906),(319,1089973376620331187),(320,1089971177462849682),(321,1089973376486105234),(327,14020966716625668972576),(328,4237315833064303522959802078134545244209348674),(331,1058466322915647630),(332,139102986346675),(337,134706416558269),(341,168229104672791),(349,1044936279223894046),(351,136904768807138),(358,16913465473),(362,2064513),(368,23021416398906859838428733398093336971623312654366),(370,824251651280019601),(371,98416425255046),(377,136351858475160),(378,1058470171944542378),(414,34458075586179676921987090),(417,2821381868102176708578801156191020541996179489),(424,1468216364308684806),(442,102265185378337),(450,6899793937529641377825),(452,12175328513094859710474),(457,8634067138824709456011),(465,8634062630277010899082),(482,138554573168781),(496,4722875446807511744526),(507,927820695659610193),(520,130307765969102),(522,131955691233424),(526,1522279352187379730),(539,921139219441970303187357696050),(542,1427416492866838577283415079489927483971092512),(547,465519862336850895076083253388),(552,115462009725075),(561,1085496716705276043),(569,5756041752418271895585),(570,120960977617043),(571,76171292811814381706494158),(573,8117553796212875042955),(584,123315045737123898500644930),(585,123314123386407213708361757),(587,8634058081589755764803),(598,138553297944732),(599,932353984919879819),(601,563013731606028348),(602,12987052816778924777545),(603,316941969902744220258676195350),(604,12765628834750780792858),(605,12765709898993713274909),(606,576504185160458262),(608,125904685375521),(609,1269907),(610,14020088509750865256508),(616,4125806661722910743014263376384913609589063714),(617,194621209395299),(618,16242262243),(620,15705358563),(621,16242229475),(622,1085481322938507406),(639,1094501167584100552),(642,72543149884011646206541856),(648,1612398074985767010),(649,74961887142613322904117342),(650,13282160193960348811304),(651,13282196222757367775272),(652,891425031574052344718489354278),(660,1085487920612253835),(662,1117024664621465768),(663,1080992019110232232),(664,623996742093032377854448730280),(665,1117024664621220008),(671,1914089222441812010),(676,130305953980587),(688,14905473674646081077292),(689,2515288693821595256373964144181282),(695,1058458625931436205),(699,1135039063399415980),(700,9335151511563211866284),(701,8412701700842472407194),(702,1135039063399170220),(719,1878064824006098994),(731,133605361115283),(733,8412701696994047139979),(735,1058460275534192779),(736,7627107077052457967525339045756980),(737,1139547611231649980),(746,136903493353653),(748,9150688575525389566132),(749,13893034119),(750,1135041812513849524),(751,9298276039463032750258),(753,76171292838837628738158798),(755,139104530112690),(756,936862535571259531),(760,1085494517279621265),(763,1121530463137374361),(771,75264598469620858676224200),(785,76472970792327787375550618),(787,614091105900292572028834799814),(788,28992077918),(799,14351864145614343323654),(800,4612194984015327526972),(801,14499438098204019736582),(802,297135835857880420980431011864),(803,14647012050793696149510),(804,14315123789751604543522),(805,282280554021248159845097685010),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,3023169),(811,129665005469205874506170400),(812,3547439),(813,2596457946921700691196017059119164),(814,3547409),(815,9335174031210683146397),(816,316941969902739739748860157969),(817,3416349),(818,3383583),(821,3514655),(822,4722789838828884672534),(823,277331515939561726010775109666),(824,14794739135668052885538),(825,9335174031210683621558),(826,11031603344631304355874),(827,990912324880752787),(828,14647165200672710262850),(831,576493740471091214),(833,576517380843585550),(835,8892357580805170086086),(836,1751962930699984914),(837,136905574113481),(839,3383607),(841,337599989247519875276934325816577061290015),(843,1292563332980850710),(844,3547447),(845,307039355139001662269479469084),(847,1035948325114331336),(853,3547457),(854,14942313105852063088706),(855,2028448957264014187361744988487686),(856,121508719665298),(857,7859263322892843270280),(858,711649014735487006),(859,15052993570294320398402),(863,3023183),(864,3481935),(865,3514703),(869,3514715),(872,3514721),(873,13356005721448725102666),(874,316950433453469273119013470239),(876,986403780672577675),(878,1035908187906162790),(881,2596448045819348736855267885908000),(883,34156139369260889183739936),(884,1139544310682984601),(886,1089951383434608754),(888,12322906976431257542726),(889,8966135548799832473746),(890,3449191),(891,1400676115538296870),(896,3383659),(897,3416427),(898,35063092006408789468790858),(899,3481963),(901,119857371365409),(902,16175112400),(903,1080944184179867760),(907,4722911480553876996176),(908,13208413754460270772294),(910,9335151509361906786461),(911,127007485673606),(912,3416435),(913,1085497268072161425),(918,1085497268072161446),(919,8523332624589384106118),(921,70730204160228680669446282),(922,53332622630937),(923,1116972981198831736),(924,1053922586415644778),(926,4612231017210527318076),(927,1103514961828012178),(929,8590426144),(930,76171219020309195453202601),(931,4722929496601989464156),(932,28186771550),(933,28455207006),(934,28723642462),(935,563003285842886688),(936,132506654941367),(937,74962256293718160368271494),(940,4612122917624390877215),(944,113259361976353),(957,684627416971264024),(963,810742502202212376),(965,8117553796213143863435),(971,114363101438023),(982,138553096110173),(984,616564261504849560192244039702),(992,15503999111),(1000,819735405792378934),(1002,102264380407942),(1003,5111781311830805532666432163913928),(1005,927840490828922958),(1007,981864992377716826),(1009,133605831172274),(1011,102266997989527),(1012,9335151499467107565724),(1014,945855989319712920),(1015,38689869460746878073749542),(1017,1026919683100868776),(1019,995409880751382670),(1021,132505983885488),(1023,1135006073687965820),(1053,32342344752912628957028366),(1086,1035926881885814886),(1112,16309248198),(1113,124825760276270868144447562),(1114,196819561537603),(1115,93700606493217119598936114),(1116,113813011112078),(1117,1720391),(1118,166029074620433),(1119,2629919),(1120,74961887138102024681865258),(1121,1117019159009239136),(1122,68725785231389),(1123,1117024659184681049),(1124,770202407363797126),(1125,1058459725644046478),(1126,38689094467773164385648654),(1127,3449209),(1128,72846488431799447536992288),(1129,4722911482203211235360),(1130,1094503917638443206),(1131,3383599),(1132,2892063),(1133,34155733486838173957087257),(1134,27717009502),(1135,11437526324480443850790),(1136,626472622171585122908642083016),(1137,4722803383716721328160),(1138,4722803383716452892704),(1139,8855148803293056737310),(1140,1058460275534078091),(1141,3481959),(1142,1117024664621293736),(1143,56825306493165181198278796),(1144,1103511116020621519),(1145,133605428519114),(1146,13960339591),(1147,133605831172277),(1148,1026937277300465809),(1149,584376615431939793531317059724),(1150,16616688737389691836617105506075492358),(1151,3547423),(1152,166033168457770),(1153,5050921702712615728929378366210248),(1154,8744526876850935955470),(1155,2482463),(1156,13490135175),(1157,70372771168288),(1158,8966135553747634798738),(1159,10604380193),(1160,111225898316026437010325561),(1161,124523824041332733221928992),(1162,1094477525801844870),(1163,981898531575742554),(1164,1396182408629731366),(1166,14027399318),(1167,1040455772025569414),(1168,72846267160992591470190726),(1169,10551974489564368805902),(1170,837771247731761298),(1171,134704335896755),(1172,28186034190),(1173,1139543212648366288),(1174,1139547611231568050),(1175,1139543212648317130),(1176,38689795628728538641137696),(1177,22482518110),(1178,10604257310),(1179,10201604120),(1180,3468348217263261040654),(1181,3121473),(1182,209465555517472),(1183,86322065752154),(1184,3383643),(1185,2892123),(1186,1523841),(1187,9298212923638247186507),(1188,14630789210),(1189,1134987379708313724),(1190,80273610948704),(1191,837756952402681990),(1192,127007553347786),(1193,1139531116141191322),(1194,194072392728608),(1195,3481903),(1196,127007486197902),(1197,1396217593001721878),(1198,7822338331537795268742),(1199,15503843478),(1200,1292563883072208918),(1201,16980418780),(1202,1135044011537268948),(1203,576517383460937742),(1204,1139536064883155144),(1205,3416445),(1206,136351656443961),(1207,14315123807345938333762),(1208,16980418748),(1209,139104933011640),(1210,1040456872476901575),(1211,2892079),(1212,23689740302),(1213,12215115830),(1214,14698070163),(1215,1139547611231699122),(1216,1094504467595583658),(1217,3383631),(1218,2892111),(1219,3416411),(1220,114363102470286),(1221,139104933011688),(1222,2744607),(1223,128108541395150),(1224,16644964481),(1225,1139543210634641553),(1226,2031745),(1227,828746454009012360),(1228,7674777888648294695046),(1229,990912328639307915),(1230,13651113095330943262802),(1231,8633787858466026315806),(1232,9335174030106943537182),(1233,7859141725703306944662),(1234,1302624),(1235,981870487116439579),(1236,1094501717272789075),(1237,3468159040237502382094),(1238,9334975834338937225364),(1239,1085495067505434797),(1240,14295416979),(1241,7637672709877644050571),(1242,10604478497),(1243,4722789838828884639758),(1244,16711983288),(1245,3481969),(1246,8855491084563197567006),(1247,129206173802669),(1248,1135039063399211180),(1249,113260301500449),(1250,3449203),(1251,6494024117452704669832),(1252,136351858475181),(1253,101716705247376),(1254,1035947773277192231),(1255,3121515),(1256,986375739971518560),(1257,13288923274),(1258,7674750867052342616200),(1259,113812742193233),(1260,9150666051479267508390),(1261,8539496120686536751460354921783334),(1262,29922832695026112912244742),(1263,264949393987766173110248816646),(1264,9298275992726473170974),(1265,1117021357562339383),(1266,936862532081139847),(1267,136903225057464),(1268,136351656902713),(1269,826989285683717990840082751502),(1270,1085492868750647503),(1271,1612345298024710199),(1272,1121528813870399654),(1273,129207784136843),(1274,1058466322848465038),(1275,129207784038539),(1276,1441222257623359520),(1277,13577348635934461796369),(1278,129206173646957),(1279,1139543212648317098),(1280,4169450606599229341728),(1282,9298240006262598221958),(1283,1139544862318485724),(1284,76171182131344440615600298),(1285,1058470170803519626),(1286,9335079442422691348680),(1287,15638012054),(1288,990912328639144083),(1289,1058466873409265803),(1290,139104060407989),(1291,133605830877331),(1292,1080977169931051089),(1293,8966158076695788814540),(1294,1058466323049865370),(1295,14020088508102268911676),(1296,13893181590),(1297,133605361270938),(1298,1657393389933256784),(1299,114363102093451),(1300,16308953235),(1301,132505044336841),(1302,8412701699742960402574),(1303,120410617782426),(1304,87421308977176),(1305,74962293209726508034818248),(1306,115462613680263),(1307,1026942225236975816),(1308,127008761307302),(1309,10403102867),(1310,936862535503847583),(1311,70375052754982),(1312,1121528814205796553),(1313,9187577560622265974936),(1314,1121530463741853896),(1315,136901547139241),(1316,3579091739248066789408),(1317,13892837511),(1318,13577312604388663763017),(1319,16309248150),(1320,1139539913039519931),(1321,133605831188693),(1322,1094498968963555482),(1323,1058466322915647686),(1324,136905573867689),(1325,819734300642762767),(1326,136904567079064),(1327,121510330359961),(1328,4612231017210527285304),(1329,4722803383716721393696),(1330,4722789871818260496410),(1331,4722848418613416312911),(1332,563003285842837578),(1333,127007620407462),(1334,1099011915513651410),(1335,139104597278893),(1336,8634067138824709456076),(1337,1441220603993653277),(1338,563012083009699920),(1339,62871485144761566481203340),(1340,136902553567369),(1341,1121528813870252208),(1342,104576031414278396255133725),(1343,87420973432966),(1344,12765709902292852490266),(1345,900821639964467334),(1346,262466865186225991416331452422),(1347,1139539913509396685),(1348,1139539913509298381),(1349,936862535235395729),(1350,4169432588352093806624),(1351,12987052816778052313120),(1352,27918336094),(1353,581655),(1354,1720343),(1355,15200693646216236204092),(1356,14094360755),(1357,5050916748228279694519476251230240),(1358,1121530463809020113),(1359,1058472916629209118),(1360,126457931743432),(1361,9335174031210683580598),(1362,4722789852024635015190),(1363,1720455),(1364,436900847076179993),(1365,1058466322915647623),(1366,932356186828890247),(1367,115462614106247),(1368,136905372393641),(1369,1657386792527863887),(1370,5132014178744612506526785484234889),(1371,136904701657257),(1372,64078972100324597892792456),(1373,1121529913046130869),(1374,136905574195431),(1375,1139547611231781084),(1376,7674566194725924208775),(1377,15503868111),(1378,601677549331117465749892587599),(1379,9298276039463033012434),(1380,70729761343754080665428050),(1381,1139544312226996437),(1382,8707921672962785788108),(1383,1121528814205984976),(1384,1441214006856777753),(1385,76473450479738995181469900),(1386,9298276025712023183453),(1387,133605831123122),(1388,23879015370781403396653070),(1389,8634058125577939419334),(1390,9298244509318241714380),(1391,9335151511563212128460),(1392,133606166667471),(1393,15089999657227509891106),(1394,1121529914053157077),(1395,1292603469383696464),(1396,128654404575375),(1397,70375052869664),(1399,4169450602750603288608),(1401,69288605738238080202272175032671887442),(1402,5534437603311664840718),(1403,1058470171273437386),(1404,1139544860908806301),(1405,9298240006267967611082),(1406,139104060145757),(1407,9298240006267967471818),(1408,1837511533753065478),(1409,1878064824006230098),(1410,4237315833064222388369022851401518292576829506),(1412,76473745632148873740386504),(1413,76171182131347190535807180),(1415,1094503917571088566),(1416,1135044011537342665),(1417,1139543212648267957),(1418,9335169527061703000269),(1419,1622099),(1420,1062978719844114637),(1421,14094164121),(1422,1139536064882999453),(1423,626470506366937860168507170961),(1424,1360250921812328486),(1425,114852675792886373922201692),(1426,133055538430150),(1427,133056410894537),(1428,132506655146185),(1429,14094180511),(1430,136904701657289),(1431,13289054361),(1432,15503794326),(1433,1094507216374653129),(1434,132506990485703),(1435,132506990485680),(1436,13288857753),(1437,16309198998),(1438,15503401095),(1439,623996742166823858302160109778),(1440,1094504467595583690),(1441,9335137998015013798060),(1442,1035914782559707169),(1443,139104530219221),(1444,127558852616358),(1445,1139544311555596466),(1446,9335137998015349203089),(1447,604188189753312003772203622479),(1448,1085496717980950733),(1449,62871706699349633019265160),(1450,1228871),(1451,297137347494716228791800496162),(1452,7140022271288023484934213834866766),(1453,97021019827457707991564320),(1454,103916332474506),(1455,138555110064257),(1456,127008761258150),(1457,129207784546474),(1458,128656484958379),(1459,1135043461982617789),(1460,73450951463264434129682638),(1461,15503376519),(1462,13490380935),(1463,1139543212648186057),(1464,1121528812594897041),(1465,1396214294534086678),(1466,1139544311555645621),(1467,5132051341429416895469587640451260),(1468,5111781311830842426154579247448270),(1469,679959),(1470,120960977158219),(1471,1026942225773822109),(1472,136904768422005),(1473,15503450247),(1474,1053963823470985419),(1475,38689795628729639025369120),(1476,1139547611097555113),(1477,1044962122311057576),(1478,626472622171585122908306514120),(1479,38689795628729639025369119),(1480,1085496717980852429),(1481,4169401060405050540064),(1482,8670987640872774353051),(1483,1121523315976560841),(1484,76171514204273961842016477),(1485,1441220608355901472),(1486,1139539913106604205),(1487,1139539913106628796),(1488,136905372786914),(1489,1139547610493149365),(1490,1139547609687875765),(1491,4722888963654916227154),(1492,981887529614262305),(1493,1612416766616059942),(1494,13208990287230585585702),(1495,136905506611381),(1496,1139540462862180509),(1497,74962367019223544285446278),(1498,66526762164256),(1499,97318256050320),(1500,113260302041103),(1501,129758144053347),(1502,133055538430023),(1503,1094498968963309715),(1504,8892393620597372199057),(1505,12416606363),(1506,4612122919274464084000),(1507,1121529911972421813),(1508,626472924476854018960980017339),(1509,1139544862318100653),(1510,626472924476876542457211945160),(1511,626472924476876542457144828104),(1512,1121529913650503881),(1513,1121529914053189863),(1514,127558852821199),(1515,76473229087284912872612040),(1516,134156727894235),(1517,1139547611030405333),(1518,1058459725174284427),(1519,1103507267192979656),(1520,8412701696994047139994),(1521,119860660609139),(1522,114363102224523),(1523,1058470171206344843),(1524,1085496717980573866),(1525,9187577527084074205336),(1526,121510666248348),(1527,1121529913046376658),(1528,136905506963669),(1529,1094495119531794579),(1530,9298244509318241714379),(1531,1058460275534569670),(1532,623997044324487280414646984908),(1533,16308682899),(1534,1085495067505270953),(1535,9335151512113102061741),(1536,8855364996965891448886),(1537,113812742193227),(1538,1139543212648112304),(1539,819754099772031030),(1540,9187577560622870315190),(1541,74960116142588953004081182),(1542,1121530461661241528),(1543,136904768299161),(1544,136904701190297),(1545,100067437764751),(1546,1067478470241165512),(1547,626472622208523650349258932396),(1548,1589841044790116432),(1549,5903674262249538740366),(1550,133604555956371),(1551,720662262310920328),(1552,1089970077414260850),(1553,14094557385),(1554,133605361311945),(1555,139104932528309),(1556,1139547610493157557),(1557,1035949424625959112),(1558,1139547610829095133),(1559,9335174030110232281289),(1560,931005869658613443843792371808),(1561,116009685147786),(1562,13892763783),(1563,1751958532116537354),(1564,262473513392650549699564290058),(1565,16913399937),(1566,10551960991959693385750),(1567,74960116147105199498666038),(1568,1094503917571096746),(1569,102266662387880),(1570,9150404769024406110233),(1571,8043600130098720235574),(1572,318530550611899078785951817579672935579676),(1573,122407096840658888262115334),(1574,12987016787981905813536),(1575,981868287690743863),(1576,120960977551507),(1577,133055739748507),(1578,601707171482019217629267410998),(1579,1121529913046163637),(1580,1085497266528559277),(1581,62871780391747587306209334),(1582,10551947455322220896270),(1583,14698111123),(1584,810742502202261534),(1585,1135037413930442924),(1586,113262181203983),(1587,120410617364555),(1588,62871780481821228651331718),(1589,886440030384621453999480553502),(1590,1094503917571063974),(1591,1094503917638443174),(1592,1139539913509134509),(1593,114363102011527),(1594,119859250954333),(1595,38689205310393034637312017),(1596,9335079442422691332250),(1597,117112015798416),(1598,9335137998015013822650),(1599,1139547611231781052),(1600,8486321992267675230262),(1601,945855987910377618),(1602,129206643695786),(1603,9335115476167445512380),(1604,1058466873409249419),(1605,111230326070596813047300186),(1606,1085497268139139241),(1607,1657391190910009447),(1608,1657386792527921249),(1609,8892141388778314014750),(1610,7416311777694326096017),(1611,1121528814205984944),(1612,1139543210836074669),(1613,4722848418062922276878),(1614,1139544862318485692),(1615,8892393620597372297385),(1616,175929981067296),(1617,1085492868750647441),(1618,990912328639144093),(1619,73148498570860252624437448),(1620,1139544860908757149),(1621,626472622171612145606991610044),(1622,9298140884736309698590),(1623,927841589400092687),(1624,626472622208528145703354466485),(1625,1121528814205788361),(1626,38690090848694061817782304),(1627,13208386729564038815782),(1628,8670996655768945770638),(1629,579421832443497163427190292510),(1630,981899631557959818),(1631,344406966321081349236091200123955372990620),(1632,9335169527061702738093),(1633,73148498570856949995421830),(1634,9298276032309361516649),(1635,1062978719843827884),(1636,9003056044249485082654),(1637,5829828728713110102049),(1638,9298240006267967209642),(1639,1116945490454700064),(1640,9150639029324163661929),(1641,1116991675178483832),(1642,981886983817388059),(1643,133606300934298),(1644,4722789852023024173073),(1645,124806650757288),(1646,1026919682631073959),(1647,1135041812513841332),(1648,9150404784419448447030),(1649,113643749955257346237980728),(1650,16309248135),(1651,990912328102273181),(1652,1058466323049701515),(1653,9335169527061367193780),(1654,139104932765880),(1655,1053941280395296874),(1656,1026919682631098536),(1657,1035941176207327271),(1658,9187564043226314096808),(1659,136901546647657),(1660,1139547611231748280),(1661,981897975645864011),(1662,76473745654669618575777965),(1663,4464548966684787605536),(1664,837753101695549472),(1665,98967590600800),(1666,4464548966684519170080),(1667,837755298705039387),(1668,8486186851288941322263),(1669,316944992291134308760793899037),(1670,569508638951742760316945489952),(1671,1117019163639873575),(1672,133606300934345),(1673,133605361328329),(1674,355805263430934550),(1675,50180385245267462592221979176201240582),(1676,115460734533766),(1677,20268277798),(1678,11806492700915456532505),(1679,94018513068170),(1680,9187311814154826997899),(1681,16443154561),(1682,113256140365839),(1683,175929444204576),(1684,5111707026057354508643886771110033),(1685,1067478468093370536),(1686,2040037),(1687,131953811923116),(1688,837769598330101899),(1689,72543223797119520225738892),(1690,842259452384034912),(1691,9187406391946964574286),(1692,114363102445583),(1693,8375664068916520566918),(1694,106390084321065885076029457),(1695,1058466873409659027),(1696,1117005969499996192),(1697,1139539912234213546),(1698,1085496716705767594),(1699,117570471175457090184601610),(1700,470969739345992489385703566724623493185554),(1701,38884584341009378358517751044490616911),(1702,114852675792873176225456179),(1703,1396217599444312102),(1704,9335137999114659856584),(1705,76473745672688417816322255),(1706,14942159955973921456143),(1707,1080992561818869856),(1708,1139543212648169648),(1709,71032804635591001771688075),(1710,129206173704365),(1711,139104060121269),(1712,5132066196709925290091024949665992),(1713,66497856761726133561598092),(1714,936862535235256395),(1715,487304290122605574901487157182466651111458),(1716,75264229273503114548084790),(1717,936862535503691847),(1718,1441222253194059808),(1719,66497856824778177679360139),(1720,76171182140359338062487722),(1721,1135020366264647741),(1722,9187573052623585460403),(1723,1121528813870096557),(1724,122407096840658888262115343),(1725,1121528812259319953),(1726,139104932503705),(1727,1139514622124294240),(1728,8892357563211104788625),(1729,1116992772810154000),(1730,9298140877039728304144),(1731,123617277286604795088936994),(1733,981871586695659553),(1734,136905372786872),(1735,38689205319406831163146266),(1736,128653464518689),(1737,981870486713802783),(1738,2535548817784198423396314847182882),(1739,76169041687463665823301664),(1740,38690090848697360554115151),(1741,55617266144289887205113992),(1742,62870046285209169762017416),(1743,62128715694112),(1744,85771571437601),(1745,1612413468081176614),(1746,136905506594969),(1747,6973711525362110013470),(1748,8855491110951476633678),(1749,1117005969499996217),(1750,9150404814659709632569),(1751,7859141725703172726920),(1752,1080962878159519856),(1753,927827291655487521),(1754,936862535504150543),(1755,76472970657206052846985384),(1756,86871619936289),(1757,1026919682966642856),(1758,1049464069583937707),(1759,13208386729564038815799),(1760,981883686357368922),(1761,3200331179504535362387261448723846546782830606),(1762,1116994972370608217),(1763,139104932520117),(1764,9298086840441269624910),(1765,981897978128842767),(1766,9298240005716868702286),(1767,7707939643711617773674649356976188),(1768,8670987648569691291786),(1769,626472924476817994559859818664),(1770,38689795628729638756933664),(1771,66800715464475091397607563),(1772,11807033199947460640800),(1773,86445058939811431480287254),(1775,1058470170803527819),(1776,62871558931738411075223692),(1777,70126110207823587592159368),(1778,7674777874904198037638),(1779,38690238436166247341867100),(1780,1040455771018895529),(1781,8670987639219748421766),(1782,86871888822305),(1783,1116994972370567200),(1784,86446239720618525935665184),(1786,576514084792107040),(1787,14698340499),(1788,102264782725153),(1789,932356183070220359),(1790,133605495578802),(1791,138553297944777),(1793,8892312527214696603738),(1794,614090803521052000414520320094),(1795,1085496717645291693),(1796,9187577560622601748679),(1797,1427417853996265678885994274593497605732843552),(1798,1121530463943188690),(1799,8855419053355559501905),(1800,109412398870107956041179215),(1801,3383424),(1802,113262247657505),(1803,1094498968359354550),(1804,626471110792954175489398390940),(1805,8855364983771751915550),(1806,138553095888986),(1807,940906974040069923420387377230),(1808,1035927979517337616),(1810,2454453842597533747582325095989266),(1811,1085469776858718353),(1813,337598991596237440151173554653727165784092)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35022dec1330395 0xb843de46319386 0x34d236bc599097a 0x2b144394385870a) (w 0x2272384c87910e2 0x23436083f313d6 0xb843a588e301ce 0x18c43848e2b0dae)) (q (w 0x5342cc84830646 0x12b42f181e3059a 0x178c0f183210052 0xb861f9889c83c7) (w 0xfcc38087111449 0x38444e78a1e8c63 0x1b5e43c887110e6 0x1c062d88aa71229))) (q (q (w 0x20ac41086311c21 0x18c640e88291062 0x2409982310601 0x1c2666d8c111906) (w 0x43c0798d3b02c1 0x1c240eb82ef0222 0x11142d284a90786 0x13ec1918e0d0bfa)) (q (w 0x114c553844f0642 0x12b42668631178e 0x2b422d2c1e30bc6 0x20143c081ab16b6) (w 0x1c26014884710a2 0xb822dec1370b79 0xa41ec83d7070e 0x336c690845685c3)))) (q (q (q (w 0x17d410b85f909f6 0x72c1808323044a 0x25ac14845bd8b7a 0x270c56884610d46) (w 0x214440287810e12 0x212441988571b52 0x1ef2384c2d5108e 0x2ee447f81791892)) (q (w 0x11ac05686db121e 0x534241811f02a2 0x77417746db8052 0xc0411882170bf2) (w 0x3dc01087090db6 0x120c5c18b6b0056 0x8c600182d50bc2 0x8c236dcd5710f1))) (q (q (w 0xeec1e185bd0642 0x16a42d184a9074e 0x169420b842b087e 0x78c26686310b32) (w 0xcb2118c5e3095a 0x373c3a086ab1c2a 0x233462445a585aa 0xeec07380b51772)) (q (w 0x34bc10a84a908a6 0x17f422285a30592 0x1b5c16a8db9042e 0x30440148483099a) (w 0x1694291814d0646 0xc0c24184cd0c62 0xc3c66d815902be 0x133431882310626))))) (q (q (q (q (w 0x57e0f185e3095a 0xfcc51288b30e21 0x20c44158821070e 0x387a118c81d1052) (w 0x1c4c2fc896b0b66 0x141c5008c910592 0x16964288da9057e 0x16922dec93d143d)) (q (w 0x215c42383231386 0x1afc1ec45a58906 0x247c283834d0b06 0x1b6c1c3808d057e) (w 0xb5443888730f7a 0x2a3438746318052 0xe1609b8133070a 0x245421581c70601))) (q (q (w 0x24cc17046d78e02 0x2c112805f00ee 0x141c1a683850dae 0x18c415f891f156e) (w 0x315c1e182d50646 0xd1c24182310b4a 0x8c419087c10052 0x236c3bd43858906)) (q (w 0x3460385f3022e 0x340c6d3800b1b62 0x2adc2d885ad089a 0xc8c15f82f7123e) (w 0xafe190831318ae 0x1c4e985230a01 0x56415f800306c6 0x16941c2815d0626)))) (q (q (q (w 0x120c1188c57068e 0x1e340748c3c82b3 0x57601488130f8e 0x57c52981590951) (w 0x178c5c284ad03c6 0x21645d48aee82b3 0x207c43088630aae 0x120c0ac884510d2)) (q (w 0x66433041598bc6 0x2d7c2418ac882bf 0x2144647884c83c7 0x6a442b88551b52) (w 0x120c19088dd0e22 0x105c0f1832316be 0x56426c8a53158e 0x201a0d4c0290bc6))) (q (q (w 0x1eec190808d12ce 0x217c5af81e38646 0x6a4422881f0052 0x2b120d4c1590bc6) (w 0x207441484830c5a 0x298a118c8311056 0x1c4452682911c2a 0x213454888dd12d6)) (q (w 0x20cc42b8da910a2 0xa461d88471092 0x21e45c787cc857f 0xe160148c3b1152) (w 0xafc61d83231a95 0x8c42f085990906 0x12a41d38dff0352 0x178c0ac84d914a6)))))) (q (q (q (q (q (w 0x6a62f182310642 0x207c422802903c5 0x218c434862d10be 0x5662f181590352) (w 0xc0d4c4cd1415 0x28dc1a6836509f2 0x37fc4128aa108ae 0x7bc15a80e70dea)) (q (w 0x1d2432982d3104e 0x20bc315815908ee 0x78e40080291062 0x1ed40cd8e0b14c5) (w 0x18ac40d8823064a 0xa441784831062 0x20846fc8d008463 0x15fc11881e2857f))) (q (q (w 0x78e0ac88210a6a 0x209c0f18d991055 0x18ac0ac84771042 0xa440e8831105e) (w 0x8c60cd8c4c83c7 0x5621e1c2d313b5 0x34243e1450196f2 0x194c55282b103de)) (q (w 0x2aa2291c0290e92 0x148c404877d188a 0x1eca291c02913d2 0x201440988090462) (w 0x9b41828d4c8463 0x25ac5ac8523070a 0xb343a686d11522 0x183c1c245238052)))) (q (q (q (w 0x9b454282890516 0xa2e02583330382 0x1a84552816f1a4d 0x22dc169802911ba) (w 0x31ac46081250516 0x148c68f8457069a 0x2814199804b0022 0x105c215846908d6)) (q (w 0x261c29a85991542 0x1bd43298a9112d6 0x1d3436882310e92 0x8ac014821d059a) (w 0x120c3eb854f099a 0xe9c1e083b50646 0x37fc0f18c2b0952 0x5be280815908ee))) (q (q (w 0x8c61a383490951 0x78c118832102dd 0xf0468d854e82df 0x240c55041e3876a) (w 0x209c0f781e28517 0x12a440086290cb2 0x37fc0ac84771856 0x2baa0f1c02905aa)) (q (w 0xb2414e8d290312 0x17242fc802905aa 0xbe417f8bb719e2 0x163c2b7854f0a4e) (w 0xf041dd82310ff6 0x204a118c4a9076a 0x2912166c89503de 0x2e4a1c2caa10b46))))) (q (q (q (q (w 0xa2a280c1ab05a2 0xf040b784ad0462 0x30ac25481e3076a 0x78e0ac8dff08ee) (w 0x11145e3821717d5 0x11145224231887e 0x310a145cdff0952 0x35742938523975e)) (q (w 0xf041da87fb0b1e 0x5bc61584a90776 0x5640f184771bfe 0x94c4bb8c4c8b4b) (w 0x1ed4632821d0336 0x120c1c283250aa2 0xf041da882b103a 0x5bc41085a50516))) (q (q (w 0x78c0ac84771bfe 0x217a0b7c1e30642 0x387423b88590256 0x201c4228159095a) (w 0x5bc40f832102de 0x131c1f78e248257 0x2c6c3da819b0992 0x1b2c25a84b90182)) (q (w 0x1d3415f84170dbe 0x120c4178a6711ba 0x207441488211046 0x2d3a0acc029128a) (w 0x20ea0b7c82909b2 0x78e40e87b518ca 0x2af41648b931055 0x120c3cd81a512e6)))) (q (q (q (w 0x2c72145c5c51042 0x17140b7828b0d16 0x1664241894502b2 0x207440f88250256) (w 0x5be2848a8c82b3 0x20942418cbf1056 0x1e6c0d2882f103a 0x4ac70c88271042)) (q (w 0xa2c61584aa8517 0x5640958bed1c32 0x20ac28386e68517 0x2ccc2aa834311aa) (w 0x20742418b6906b2 0xafe0958825163a 0xc0c59c8dc51491 0x15945bb8b350422))) (q (q (w 0x2c7425284a70906 0x846014812b104a 0x14242c383c30e29 0x84441583f30687) (w 0x20bc31a881d03de 0x200419382bf104e 0x84641081590516 0x90c35486571ab1)) (q (w 0x357c181831d0656 0x2914164856518fe 0x2fb43cd81a512e6 0x25142e288210906) (w 0x1b9c415431d8052 0x141c29285551bf2 0x25cc2fa8d5f05d6 0x2c7432f8a5919b6))))))) (q (q (q (q (q (q (w 0x20844128483063a 0x8443398aa30b8a 0x846095881d02b2 0x30f218ec0290e91) (w 0x2dca1c2c02912c2 0x114c2d8869901ce 0x120c53384170c52 0x342c3e544778052)) (q (w 0x12b601487ab1142 0x352225ac0291769 0xdb422d898701d6 0x298c548866d1b1e) (w 0x1ee4091802919fe 0x212442288550f3a 0x26542cc8551908e 0x84419189b50906))) (q (q (w 0x120c25a84ac8b4b 0xc8c4da89950646 0x1d8a2f1c5a50422 0x132414283f51c06) (w 0x1cac46786d10b82 0xcbc35686a50d52 0x2344283845f08b6 0xeec1e087fb0b1e)) (q (w 0x216c41a8483074e 0x2a5415945c18052 0x219c16986a10d1e 0x10fc2f3832f04ca) (w 0x216416985c10956 0x26d42d285e310ce 0x4ac30085990646 0x8422d2c9950422)))) (q (q (q (w 0x342c3de45c18646 0x178e01487a110e2 0xfcc70d8a7d0f4d 0xa454888e3130e) (w 0x183c498889c8c1f 0x26d425682d30bc6 0xb4c5c944ad932a 0x26d4433886310b2)) (q (w 0x17044da8551095a 0x26542cc84830b4a 0x1ecc046883a895b 0x201c40487990646) (w 0x84425688051022 0x2ec22d86ae895b 0x143c263808b010a 0x1b4412a8919056a))) (q (q (w 0x1aa446b868f0786 0x7bc19786a10d4a 0x26d2042c02905a6 0x386409545518646) (w 0x349c1e186a48b4b 0x2134284880519e6 0x178e28483c28b83 0x21546d585c110a1)) (q (w 0x225404288728b83 0x229c44187f1107a 0x26542e083a70906 0x1a940f783c2810b) (w 0x2e4c693886f1186 0x1a4c3e5460f85a6 0x21430788770646 0xa44ca85c10906))))) (q (q (q (q (w 0x203c0b78812810b 0x21440b816f9012 0x12ac1a38cbf0b82 0x84409584831856) (w 0x2fb44ca84ad0b4a 0xd1e6d98846810b 0x21610885510109 0x12b60148bb510a9)) (q (w 0x1ef45338b7b0709 0x120c42c887112da 0x4a40dd4551932a 0x23404580bb0f76) (w 0x246415a81bf008a 0x1a3c4a0825104aa 0xb4c19786a111ae 0x140c0f2808b892e))) (q (q (w 0x1e42094c3590a3a 0x370c0fc89231212 0x1dcc09285f104b6 0xe1c0468c77034e) (w 0x222c43388a10f96 0x140c0f285510252 0x26542cc83230a3a 0x4a624184ad06b2)) (q (w 0x299a0ddc029199d 0x2e4c431889d162e 0x2e1c453449785a6 0x4a40dd84970a3b) (w 0x26540a68483095a 0xc5c4b88b1d06b2 0xa4108812b010a 0x2c7420782768253)))) (q (q (q (w 0x31dc3ad831712e2 0x204a13bc4831012 0x20441c38277196a 0x201c40288171012) (w 0x21410889950252 0x21c2094c0290256 0x22a13bc85908ee 0x534449808b83de)) (q (w 0x11dc045885e892f 0x120c1698323092e 0x22e26c8995029a 0x263c3098d810b2d) (w 0xfb43b985ab0b62 0x299c4718c77082e 0x219c4508877070e 0x265424184ad0116))) (q (q (w 0x2dd4042831712e2 0x844095812909b2 0x26542e0408b8052 0x218c23b889c892f) (w 0x136424182d30c1e 0x22c24b81bb0a3a 0xa409489950906 0xcf409287b28117)) (q (w 0xfbc22d8c3f0972 0x33fc5318453130e 0x204453384171522 0x201440b880b1012) (w 0x1664241808b100e 0x25c458e8367132a 0x4ac0428211062e 0x1bdc45b408b8052)))))) (q (q (q (q (q (w 0xc04377826509a6 0x10411581370c9a 0x242422b870f069a 0x3ac229878d0856) (w 0xe1407380e901da 0x20f444a87c703de 0x120c169860f0fe2 0x25e2094c5350b32)) (q (w 0x343c3e58c4d011a 0x5ba0ddc8a710ee 0x170419181bb0252 0x120c0458b77161e) (w 0x2c744ca84a5094e 0x214108831712e2 0x26a4533408b8256 0x4a6241885910e2))) (q (q (w 0x4a40cd89a91975 0x1f2a094c9c30906 0x1eca0b7c8770336 0x4a20ddc8090336) (w 0xc8c4ca84a5094e 0x4ac042808b0422 0x362c23b87c48253 0x4a426c82770336)) (q (w 0x6ec16989c3132a 0x22c108832302de 0x2342f189288253 0x21bc43987bd03de) (w 0x1f1c0f7834284ef 0x9dc0cd8b451c36 0x6ec0948b77161e 0x22c19189c302de)))) (q (q (q (w 0x12942538971163a 0x2144ca8211062e 0xa453240858256 0x25c42b28caa8117) (w 0x149c64f8cf88253 0x2b3c26c897f0fe6 0xcf62e2821684ef 0x36c43ed85010f0d)) (q (w 0xc541888d7f180e 0xc541dd8277067a 0x1fa425586190622 0x8442418a5d0462) (w 0x8c609580850b8a 0x30ac4bf8db70fd1 0x2142e2821109b2 0x374a13bcbed0256))) (q (q (w 0x1fa418a834399b6 0xbac13b8e0d087e 0x8c46968973042e 0x4ac04285c50422) (w 0x9de293858e8463 0xc4418a821719b5 0x8445f68c2b0fd2 0x8c455185a50b8a)) (q (w 0x582118c12b010a 0x43c08881c9026e 0x290c13d8a0f1212 0x15e426c824b12fe) (w 0x17d4290852512e6 0x1f1a087c5c5062e 0x18f450c8a0102ea 0x39c4878bb90a0a))))) (q (q (q (q (w 0x5440ab8a0f003e 0x34bc1808323023e 0x151c66d827305d6 0x120c0878aa30ada) (w 0x25cc1648a590aaa 0x17d429284110a0e 0xc5c4b88b1d0b8a 0x8c425384a51792)) (q (w 0x7e0958211010a 0x1e6c410832503c5 0x216414881f003e 0xa45b6875101a1) (w 0x43e410882f0c6e 0x13241ac8b2f1bf1 0x22cc5b686df01a2 0xa41f9882f0c6e))) (q (q (w 0xe1c410810f1056 0x20740428b1d1052 0x4ac2418825103e 0xc8400f4085803e) (w 0x2db40684085810a 0xa2c58e8821057e 0x2094042801f0256 0xc84014882f0c6e)) (q (w 0x87433f4085803e 0xed4192854f18ca 0x1fa425583030c32 0x2fb470c81a51856) (w 0x17143cd8821128a 0x4ac042801f02b2 0x2c7452c8522821f 0x43c41285c50cbe)))) (q (q (q (w 0x4ac042801f02b2 0x329a00fc01f0642 0x21600f8aa11856 0x5da087c0290dc5) (w 0xa40bd412b8052 0x55e01484ca82a3 0x5e20acc029098d 0xa40be41758052)) (q (w 0x5e6014846c82ef 0x11a20bdc02908d5 0xa4264417d8052 0x846014846e83c7) (w 0xf52118c0291225 0xa41eb42738052 0xafe01483d28517 0x26da1c2c02907b1))) (q (q (w 0xa44d543d38052 0xf5e01488cc87ab 0x196a1ecc0291189 0xa453044118052) (w 0x11ae014862888d3 0x1d32236c0291521 0xa43a5446f8052 0x125e014866c88ef)) (q (w 0x2392263c0291535 0xa43f744c98052 0x14060148ba68997 0x238a282c0290e69) (w 0xa449c451d8052 0x151e01487468a47 0x1cf22a8c0291a19 0xa468245a58052)))))))) (q (q (q (q (q (q (q (w 0x178e0148cfe8b83 0x2f122f8c02914e9 0xa451f460f8052 0x18ae01489668c53) (w 0x367a318c02919b1 0xa421e46578052 0x196e0148de6887b 0x2bca330c0291bb5)) (q (w 0xa4068466d8052 0x19fe0148aea81a3 0x3c2345c0291c09 0xa46ea40f18052) (w 0x1b5e01487168d27 0x144a371c0291879 0x7bc1ea40298052 0x1b9e54e861a8a27))) (q (q (w 0x249237bc9631799 0x154440047018572 0x15a46ae85928aa3 0x1c560048c828e13) (w 0x1c5e333898702f5 0x1c561f387150749 0x54239acd070255 0x2c0c333407d80fa)) (q (w 0x1d1e03d81508e7b 0x78a3a4c02b0e3d 0xa7c66f474b92aa 0x58a3a6cabd1b1a) (w 0x118435b475180c2 0xa7c177446188ba 0x1e461a6828a8f0f 0xfa23d3c8bf02e9)))) (q (q (q (w 0x3f44d847ab8122 0x78c1d885848f83 0x1f5e1fc86df0e22 0x2f7a3eec3211029) (w 0x1fa62fe85f90a4a 0x1aa3f7c08d0515 0xc84493406b8aea 0x78a163c5f9058e)) (q (w 0x14ba2bac3ef090e 0x3043574835941e 0x4c1024435886a 0x6c10088fc8027) (w 0x95412980b90092 0x23fc32c815102ea 0x174455e401b851a 0x1abe4c281e2840b))) (q (q (w 0x91e567824714f5 0x2d5a41ec569192d 0x83441a485b840e 0x83622985fd058e) (w 0x1aac197801b0659 0x836174820c8037 0xba63e483231059 0x23fc23547c98336)) (q (w 0x3672459c17710c3 0x1f2443a48b78122 0x18409781628f93 0x14ce0ec8532917f) (w 0xfaa0a0c14108fd 0x33c1d148c18e66 0x1afc13948c58286 0x23366af85f88d7f))))) (q (q (q (q (w 0x2282467c9a10f95 0xed41d048d1899e 0x1b1447f817491ab 0x2bc02880748d8b) (w 0x28f40da407587ce 0x236e16a84a7076a 0x3d408c80c901c9 0x114a08cc1b91636)) (q (w 0x3407d89ad0192 0xe2c04d41b9825a 0x23742178b2a91bb 0x46616a81190372) (w 0x265a0dcc63d1a05 0xf1c1c781d301b2 0x4640da81b700e2 0x348c0dc88f511b6))) (q (q (w 0x59c0638de480e3 0xc844a240c7894e 0x289c4a9842f1906 0x46647a82d503a6) (w 0x2741f383b502d5 0xb5447a81190012 0x5ae31e89a48233 0x91406380c50232)) (q (w 0xf40dc80711932 0x162c69188f50696 0x17e44f685250a4e 0xb5469689730bfa) (w 0x17d469181b8807b 0xb5465985250ae6 0x15c46af81b880e3 0xb5410780710696)))) (q (q (q (w 0x2ffc4ca803d1a5a 0xd2c2b8858f0be6 0x27b416a820f00e2 0xf64ca803d1a5a) (w 0x16542c985251aa1 0x265469689ed007a 0x18ec439403d85aa 0xf601e80c58c7a)) (q (w 0x113c64c83db137d 0x357c21f861d0372 0x17e410b8565140e 0x3144ca82d50ba2) (w 0xbbc58d8326818f 0xc5421f84530582 0x85c2fc829b0372 0x186c16a89950ba2))) (q (q (w 0x85c14d81b90ae6 0x3144ca85d10bf2 0x187a08cc2d5007a 0xb544ca85d1087e) (w 0x35f404e8714836f 0xc8c4b481b91a42 0x187430f8bcb0b12 0x17d410b82d5128a)) (q (w 0x114c55382c10bf2 0x17e40638119036e 0xd1406289950ba2 0xb5401e83410692) (w 0x76c0ef81b8807b 0x18f443740c783c2 0x17e414d8cf08233 0x18f443841b7842e)))))) (q (q (q (q (q (w 0x129e2938bfc87b7 0xb5464c829b0371 0x236e31e88088b13 0x188450a8c990371) (w 0x149461648dd85aa 0x238e69689691966 0x348c472c2eb0bfd 0x240e31e887491fb)) (q (w 0x16264ca84a70b11 0x244e48781751269 0x348c30f85890bf1 0x35ec46e85730372) (w 0xb5401e8995018a 0xf420580c48b13 0x6e469188cc9237 0x246c16a859304b2))) (q (q (w 0x265401e80c51af6 0x248e1808326919b 0x24404b8ae90292 0xb8c149807508a6) (w 0x35f453c843f0b16 0x2b6c1a585f50bf2 0x159430c86130372 0x2c7446685730ae2)) (q (w 0x162416a807111c6 0x3146bd80c71236 0x12e201ec995007a 0x18f442340718d96) (w 0x18f43b24149807a 0x162612c81b88973 0x23fc48981411289 0x16cc267859b0e4e)))) (q (q (q (w 0x186c1ed8417023e 0x31c5a884790af6 0x240c20983bd033e 0x31401e8c7b0dee) (w 0x7e20a0c99505aa 0x27c0c346f78416 0x23364c785f4813f 0x244e2b8856514e1)) (q (w 0x4642d984cf0e09 0xf6c2aa8b290bea 0x26544c584d51206 0x1c1616a85650702) (w 0x164248dc5f51329 0xb5424f86210486 0x186c2e88ca6924b 0x24a65d28944924f))) (q (q (w 0x24d2362c6c504e5 0x2a72498c16b011a 0x15cc52049338ba2 0x126c617834a9273) (w 0x265406280c7093e 0x1cf403e493d85aa 0x115c22780e7082e 0x325c1ed8119099e)) (q (w 0x240c0b58935180a 0x16cc1b982d51316 0x149420784b90bea 0x248a03ec995018a) (w 0x33c1608c530e7e 0xb5430b8457089e 0x184c03e820f176e 0x103c1b989e70bea))))) (q (q (q (q (w 0xd2c292898b127a 0x128c24d80c7136a 0x26540b580c5093e 0x24941a544b985aa) (w 0x17d40dc85d10ae6 0xb5425c89631746 0x1cf606289951562 0x237239fc5651ac1)) (q (w 0x6e412189930282 0x136c2b88621142a 0x46420f8bcf0696 0xf439e851b131e) (w 0x2ac425c89631262 0x50616a8995018a 0x1884121807d0b2d 0x14945d181b90ae6))) (q (q (w 0x26540628ab10282 0xe1203ec4b905aa 0x115c23f834d0702 0x5440ba80e7023e) (w 0x1c9c39288ff0d82 0x29bc10b81b88283 0x24bc1ed472585aa 0x13345d08119099e)) (q (w 0x265406282d50b36 0x17e414d87248e4f 0xf6a392c2d50c3e 0x6e408c8b89099e) (w 0x31416a83151742 0x320a39ec4cd132a 0x166c17684171422 0x251418a873d0372)))) (q (q (q (w 0x5ac49a814100fa 0x240c2e985b31262 0xb5425c87250b8a 0x26741ed407d932a) (w 0x46426d873f082e 0x17f46c68525131e 0x5044b180c5007a 0x16cc498816b126a)) (q (w 0x12e439285c51206 0x1c9a08cc99505aa 0x244c1a584170e0a 0x17cc03e86210ae2) (w 0x17442e289030232 0xf40a087250b66 0x258c4988995018a 0x5ac49a82d50972))) (q (q (w 0x4662b98bb080fb 0x50649a8193126d 0x32a2382c527181d 0x50438281b91a46) (w 0x31403e89b50232 0x12e416a899502d6 0x2adc5c484d480fb 0xe1225cc5271316)) (q (w 0x3a41c38151131a 0xd344a488db07b6 0x17441768b25126e 0x24c45c482170bfa) (w 0x75c4d08ab100fa 0x314293898b02d6 0x502392c2d5132a 0x26540b580c50e0a))))))) (q (q (q (q (q (q (w 0x16242ca47258e4a 0x2c74292840f11fa 0x1c944ca80c505aa 0x5044da890f018e) (w 0x35f40dc458982d6 0x26d40a085890232 0x26540b580c505aa 0x24a40dc41418e4a)) (q (w 0x31416a81190b13 0xb52393c725132a 0x2a8239ec9951252 0x6e42b98abf124e) (w 0xb54292851b0e7a 0x1c944ca80c5007a 0x18f44d3403d80fa 0x262c5de8ad88e7b))) (q (q (w 0x1cf416a8995007a 0x504498807d0e4e 0xf6a393c16b126a 0x1c9c1c08387173a) (w 0x265416a85f50ba2 0x162401e807d1292 0xf6392899505aa 0xe042a789bf036d)) (q (w 0x261c2b281790c3a 0x5d40d3866707b6 0x246c2928b1d0e7a 0x24c44ca80c505aa) (w 0x5ac49a80c70282 0xf4241807d1292 0x381c0d383da836f 0x31458e834b0e7a)))) (q (q (q (w 0x24d406381411262 0x120c03e894902d6 0x174c0dc803d0ba2 0x1c9416a8995036e) (w 0x1f459a8b24818f 0x171401e86130ba2 0x265406382d5036e 0x78a01ec149018a)) (q (w 0xcbc35486d115fa 0x35dc1f688470ec2 0x1f6c2b9824716e2 0x174c25c8205007a) (w 0x1f66c682c9157a 0x1c2b88b9712b9 0x2b3c66d800d0016 0x174c03e89ed048e))) (q (q (w 0x2af410284b909de 0x332c1918e2680fb 0x272c70986a1065e 0x1c68182c9007a) (w 0x129c2e9800d0016 0x163c2fe85f50ae6 0x14f2062c70d0b2a 0x1bd438184f30f2e)) (q (w 0x3084267831d08da 0x1fcc677887d12fe 0x15542b9856519b6 0x149c283870d007a) (w 0xc8462140c7818a 0x1bd427a81ef1ad2 0x133c283803d063a 0x336c3f9897f1842))))) (q (q (q (q (w 0x33c443e89ff0e72 0x336c006800b000e 0x314293870d0afe 0x189452f82ee8283) (w 0xc941a585d10bf2 0x52604c83e7071e 0x11bc180866b1be1 0x243c513816b92a6)) (q (w 0xd2c1c783c7163a 0xa0467e85f90ba2 0x31fc1228259007a 0x32640a48593047a) (w 0x149429380c70282 0x5aa0dbc70d018a 0x243c51383210506 0xd2c1c783c7163a))) (q (q (w 0x5ae63f803d0ba2 0x17e20dcc07b02e9 0x9640db816b19fa 0x5242c9823d048a) (w 0x31c0a08c9903a6 0x1c3406285250a4e 0x5ae1da8c688293 0x18842e8834b064a)) (q (w 0x24292870d0c3a 0x209c3158800836f 0x17443fb834a848b 0x91403b861d0c42) (w 0x6dc292870d007a 0x326406282590292 0x6de06385930282 0x1744191816b0695)))) (q (q (q (w 0x240db861d0c42 0x314292870d0292 0x50464c859304b2 0xf4a063c8f5018e) (w 0x26846f6871500ee 0x4d41974141807a 0x61403a8e130d42 0x10fc22980e70282)) (q (w 0xf430f88e3163a 0xb8c14d82c903ba 0xd2c2c585d30bf2 0x159438685250ae2) (w 0x3140638d7d0162 0x3164b4861e80eb 0x17e447a80751abd 0x1d603e80c70ba6))) (q (q (w 0x243c063c03d1215 0x50603a840b0606 0xcb20a4cced13d9 0x102c487816b807a) (w 0x78c37586ab0606 0xf4205890f07da 0x6dc4368148836f 0x50603a81410592)) (q (w 0x526643893313d9 0x1d40a0840712e2 0x6de39a881e8283 0x354a141c29b0bf1) (w 0x120c16ac6e709de 0x50603a814105c7 0x120c18181ad0e95 0x258c43689710ed2)))))) (q (q (q (q (q (w 0x32342ff42ef807a 0x68c28e43db8a4e 0xa0c01e8d03163a 0xfb420582ef080e) (w 0x68e30c861707b6 0xc544108da10a39 0x102c01e81a30636 0x159464341a387da)) (q (w 0x101c0d181488507 0xb541f6840b05de 0x2b3203ac07505c6 0x18820a4c54b0766) (w 0x15cc4ff8e07047e 0x1d4190881c8347 0x17fc164867e85ab 0xf44b48525068e))) (q (q (w 0x1152171c0751096 0x141c1a685fd1a9e 0x213467984f50996 0x105c18e86f50ca6) (w 0x1f401e85b30a02 0x1d442982d5100a 0xd1c1f6851c85df 0xf6e2518a41108e)) (q (w 0x17d42838cf309e9 0xc7437a884d05de 0xf403a807d05aa 0x2f2c18a827c85df) (w 0x16b46be8d3701aa 0x25cc2e28a430b56 0xbba06ac07505aa 0x136406a8853099e)))) (q (q (q (w 0x1f403a884d0a6a 0x235425182e281ab 0x15942a5805d140e 0x1d406a884f13fe) (w 0x23541ed834a85ab 0x212c01e8483076a 0x328c3b0874285c7 0xc0c11f87db04ee)) (q (w 0x174c2e882e30c42 0x27fc2a5805d05aa 0x213c2b2803d1096 0xd1a13bc07501aa) (w 0xc0c1958cdb0e3a 0x31fc1648d5f0a4a 0x2e244b9898b0b8a 0x213c2b2827709b6))) (q (q (w 0x1d470986a101aa 0x78a03ec03d00fa 0x351c09540d58906 0x11da0c6c18d0102) (w 0x26ec48842779376 0x215a16ac4770cfe 0x167c23642e38c5a 0xd1e205859285df)) (q (w 0x57a1edc48902b1 0x147c2ca415f870e 0x1bc20680b488ab 0x162606c8162894f) (w 0x17d2069c0d303a9 0x77412f458b89f6 0x1e1c2fe459f83b2 0x1c1c23b46138bea))))) (q (q (q (q (w 0x18b47098a968c33 0xffc0f146678aae 0x192e144864a8dcf 0x15e20abc3f302ad) (w 0x14622bcc1dd0ba6 0x1b0c23747158552 0x163c28388d28e3b 0x159425c8cea8e4b)) (q (w 0x1c9e26a84db03b2 0x169e2d382fd08f9 0x1cd61808b6508fd 0x1ce621484270501) (w 0x1cf631784990a39 0x11f239fc03d0e85 0x36c20a3c479028e 0x1c3a3a5c311062a))) (q (q (w 0x11b23b4c0fd0206 0x18642a14787807a 0x1e5e169882e8c33 0x97a3fbc03d0cfd) (w 0x18a212fc1d303a2 0x236e0f788d3807a 0x153232ac6551565 0x257a46ec621047e)) (q (w 0x79451c48e381ce 0x2186430817491fb 0x5d23d3c7a70659 0xffe03d83ff15ce) (w 0x1612481c3971ab5 0xecc5a946bf8d7e 0x19de06586769223 0xcb23c8c79108ad)))) (q (q (q (w 0x6cc64a46558caa 0x3564109892a9227 0x356460282829237 0x249609981609247) (w 0xf52493c08d0709 0xbac614492980f6 0x24c616882b4925f 0x17c20cbc1970e8d)) (q (w 0x64c3de474787e6 0x13120c9cdb90f0a 0x11ba262c32d1276 0x11042174933807a) (w 0x153a49bc5f9126b 0x32b43de493b872a 0x1b8c4c68926927b 0x1f3426287ba8dc7))) (q (q (w 0x131442249458f7a 0x2512262c857108e 0x25163ca87cd0616 0x26d448781370ea1) (w 0x2343e149498312 0x1306260886c92ab 0xfde50c83f710e5 0x28e44ac839b09a9)) (q (w 0xc031803e92bb 0x236646c815080c7 0x24a24b0c48902bd 0x258e0b687650322) (w 0x216a4b3cae516e1 0x1dc46c497786de 0xfac1d983e891b3 0x26161ea87bc92f3))))))))) (q (q (q (q (q (q (q (q (w 0x1a1a171c2e310a1 0x11624c6c9ed0bd2 0x3f61ae842b01fa 0x31222cc49f1629) (w 0x31e2062c3410ba2 0x1d24c7c341083e 0x13b469540758792 0x172c21285ae9327)) (q (w 0x16ae2e285aa932b 0xcb24cbc22717d1 0x6bc45f463b8c76 0x1b9e31c86e6917f) (w 0x3121edc62f07b5 0x18e40ab40c58692 0x34631a80d082af 0x1e2a1c9c99b0725))) (q (q (w 0x18e43eb478b9336 0x231600488c48faf 0x263a031c1d700c5 0x1c34519498f8692) (w 0x266e4b88c868e1b 0x43a303c3410c0d 0x18b42de410f8c6a 0x18d631e86548b7b)) (q (w 0x1b5a316c62d0cb5 0xd0401d46338c66 0x19562b886208077 0x3c219ac3350869) (w 0x18f436a40f18c72 0x18f661d8944886b 0x1c921e1c6370785 0xb8c26246378c6e)))) (q (q (q (w 0x1994350816a85c7 0x178406844c582a2 0x181e1a4860681a3 0xea32dc6390d25) (w 0x1784078403b881e 0x83607c820c81e3 0x18f21ffc63907fd 0x57c03c4639936a)) (q (w 0x57e03d87a680f3 0x318a0c6c18d02e9 0x18f664b8a7b12ce 0x1a4e18a831119b5) (w 0x1b5630f83c118fd 0x13d236bc2d30f65 0x23e4639472589c6 0xbec30b847c8f4f))) (q (q (w 0xd7400189d285f7 0xf9a30bc13d1472 0xe7a4a2c8b9182a 0x15c2bd439f8766) (w 0x1f9c2d743b380a6 0x259e6fc88208fcf 0x163a4cec5c71c11 0x159c0a485931b7a)) (q (w 0x3a4403414996c6 0x34c411647838f06 0x269e66a8174934b 0x26a6215827b0b61) (w 0x191247dc37f11f5 0x13dc27a836909c2 0x24f428e48b5916a 0x251e4a388689357))))) (q (q (q (q (w 0xadc15a828704d9 0x6240b389b4935b 0x21dc4618c309363 0x1f2a4c8c99110e6) (w 0x1e5c40049b78dae 0x204c16988a68f2f 0x1f0c67187ca937f 0x5260a48ad2939f)) (q (w 0x2afa32dc65b114d 0x44a4e9c5c30492 0x26ac3de411381e6 0x276e69287bc9357) (w 0x21424f5c48910ad 0x35a500c7c7011a 0xc2c41840d781e6 0x27ac4224a038f36))) (q (q (w 0x73c16e832e93d7 0x13e2508c6450d5a 0x2856266831d0dea 0x251410e80770d05) (w 0xe341a2854b0aa6 0x152c4c985529433 0x16ee1cc85ba943f 0x1d92519cb5d0a9d)) (q (w 0x6866d087a10342 0x28f626b8ab7143d 0x28fe2e48abb1811 0x6c601981b10229) (w 0x28aa520ca3f143d 0x17a61a989ed0bd2 0x195658e86550695 0x16c2492c0d91249)))) (q (q (q (w 0x9e421580fd09b2 0x9e601e862a81fb 0x2282315c96b0f0d 0x4524fcc81113f2) (w 0x4aa14ec11b053a 0xcf41a147178e2e 0x23d439789509487 0x215432d88768e5f)) (q (w 0x2926511801e8cb7 0x296643b81ad0ee5 0x14f252ec5991621 0x13d21d4c3a9075e) (w 0x237252fc2070402 0x2f0c2fc48dd8ada 0x15ec2e384250b5e 0x15ee1cb840713da))) (q (q (w 0xcf4696829b0685 0x2b5a530c5c312e6 0x151a531c4211a32 0x6943c2462f8c5e) (w 0x6743d047778eee 0x209a0cec7770356 0x20420d5c829099e 0xf423547779902)) (q (w 0x299633589328f43 0x298250ac03d1429 0x2c645694a6193a6 0x24142a94a718aca) (w 0xa0c49549058a96 0x67c1dd847894eb 0x104e68984270826 0x18407182a102cd)))))) (q (q (q (q (q (w 0x141c28840e38012 0x9de13b85868a23 0x1e9253cc07b0035 0x1f1a53dc89b0616) (w 0x21ca542c76f00f6 0x18a2546c7c70336 0x171436a4629843a 0x2a4653c846a8dab)) (q (w 0x279c2fc84490695 0x279601389e4952b 0xdfa313c9ed0c4d 0x28d201ac357006a) (w 0x2f942a741038206 0x32c50e4a978736 0xe3c3434a9b819e 0x26e422787e90882))) (q (q (w 0x1945f2805e8883 0x1960488a27071e 0x153216ac2d50b81 0x23c0c345c19ae2) (w 0x113437949b9825e 0x336c4f84aa5923e 0x25e41a54aa999ba 0x2ade1ae872e9567)) (q (w 0x2b844f64abb803e 0x17e255dc01f1576 0x10842e384530fce 0x8b2563c34b158b) (w 0x100c6a2838d0e12 0x149c5fe85fc845b 0x13fe1a084fe9593 0x260e36f8983057d)))) (q (q (q (w 0x2aca4dcc1af1371 0x5f20c0c35d0302 0x10840c049439286 0x162c2274ab39586) (w 0x1f9e3f385fa8b17 0x26761a5899d089d 0x2b6622784fb1c2d 0x113c56c84fb1351)) (q (w 0x2b6e60c81e295b3 0x339a570c9031ba1 0x15cc3104ae78946 0x14143ee4ae9862a) (w 0x19fa3c7c78f105a 0x1ada575c03d05a2 0x37d4264848507e2 0x11bc368857508c2))) (q (q (w 0xb7616e867e95db 0x21d2578c03d1c25 0xc84140478f8f1e 0x1b406c80dd0e6a) (w 0x6cc09d816702ca 0x2b40ad811c8e6b 0x12745bf88f90072 0x4ec0d98cb90e6a)) (q (w 0x634090863e82b7 0xc1c3ee82cf0c92 0x1e3c444815b0f52 0xc0c164846f0cd6) (w 0x1dc33f8657051a 0x23442980870102 0x1f2441f846b0036 0x20b401e88870fea))))) (q (q (q (q (w 0x73c1008b20831b 0x2f410847358cfa 0x312c32687dd892e 0x14d41f383810e6a) (w 0x11dc4ab846f0d96 0x257c106868a8e6b 0x39c0758815186a 0x21d401e8125092e)) (q (w 0x836432878f0f92 0x9442c1853902f1 0x804103848b0246 0x1cd444f81cf061a) (w 0x26ec23786cb10ea 0x195c146847712ae 0x21c04080770cfe 0x11ac00d808d10a6))) (q (q (w 0x221c3fa87c9107e 0x97a186c69d007a 0x474059803501b2 0x184218834b0072) (w 0x141c69986b700de 0x16142c181b307f6 0x8cc18382390f52 0x1e3c4448887107e)) (q (w 0x11dc4dd86570afe 0xb2443a8e130fae 0xd601e87c90cfe 0xdb4508843b1645) (w 0xf6c24487591642 0x73c186820105be 0x255c23786d1006a 0x1a84236896b08ee)))) (q (q (q (w 0xa3443a8e130fae 0x193c432867f0cae 0x355433e80870102 0x234429818d041a) (w 0x11ac00d857f00ee 0xf444387c9107e 0xdc44b740358fea 0x23e413b84c90862)) (q (w 0x83431f803507da 0x2040438853031a 0x11ac3eb801b011a 0x20fc3fa857f1c26) (w 0x21d401e8889110e 0x4943ee40358f92 0x1bb20c6c46f0d96 0x634432852918e6))) (q (q (w 0xf9c1c08201816e 0x1f2401a88a50816 0x56c416420d807a 0x124c24387a910ca) (w 0x2224443883f12de 0x19fc16488750f1e 0xf43e487430606 0xc240f488b482b7)) (q (w 0x5046c688ad112e 0xce422f83711156 0x83431f864f02b6 0x41c0f184c90872) (w 0x11bc368816d10ea 0x22941e4831d0dea 0xa34164878f006a 0x21c040867f0e86))))))) (q (q (q (q (q (q (w 0x1f24235883f0036 0x56e01e88870fea 0xd7c16980d11029 0x21d4083846506ba) (w 0xdb4200833b0f1e 0x8e42a041078792 0x13cc12781e909a6 0xdbc1ae889709ee)) (q (w 0x41c0ac83ad0802 0x18fc37786c70d9e 0x1b4405088751aaa 0x1c1c18e86f508de) (w 0xf9c1c083c908ee 0x229420583e9069a 0x19fc3a1828d006a 0x20fc00d80870102))) (q (q (w 0x221c3fa87c908d6 0x1f24100815b007a 0x102c1f38381007a 0x6a01ac035114a) (w 0x221c3fa846b107e 0xf43e4803500ee 0x214c046801a806b 0x20fc3fa846b006a)) (q (w 0xd63e4803d110e 0xe0424186af04e5 0x11e2050c48108fa 0x19941c086df01aa) (w 0x28408f81750d8a 0x20fc3fa8a908143 0x1dc43e4803d110e 0xe045404035806a)))) (q (q (q (w 0x2e4093801281ab 0x5d4051828f0612 0x25ac197832d02a2 0x1b8435588ff0cba) (w 0x1ec24481e30dd6 0xd601a82e88027 0x1882051c3af0ac5 0xfcc39e41078a92)) (q (w 0xcfc2b8870c82b7 0x8062da866682db 0x1bc2106c3410bd1 0x27a4485425f8e3a) (w 0x31b401a4273807a 0x1214243896e85d3 0x38e07188be860f 0x36e4186c32312cd))) (q (q (w 0xce636a8034865b 0x23e41a583531515 0xd7655180348677 0xd21afc7e30069) (w 0x144c44d436f92e6 0xd346b243ad80f6 0x10ee2d88034875f 0x11962c98b371335)) (q (w 0xd2235cd130069 0x326c433446d925a 0xd2237c03d1142 0x234430448597f6) (w 0x6b40074493807a 0x20743a3882a89a7 0xca2289c8311052 0xf413b4329807a))))) (q (q (q (q (w 0x14e6668889c84ef 0xf4246855d0a8d 0x2cfc2e78a6c891b 0xe645bf847a8a83) (w 0x151e4c0803488f7 0xd22a4cbab0bf9 0x9bc01a4427884e 0x9d613a803484df)) (q (w 0xd22aec5c90069 0x16b401a45638b9a 0x16be2d780348b5b 0x177226bc4d70069) (w 0x245401a45b18b32 0x13562cc84d48b93 0xd22d4c5a90069 0xf419745a38b46))) (q (q (w 0xa062cc8280865f 0x562217c599085d 0x171401a4159807a 0x172e2e580348b8b) (w 0x17aa2e6c03d0bdd 0xf42f645cf807a 0x108621080348bbb 0xd2212c4250069)) (q (w 0x10ac01a442d885a 0x161601e85848857 0x182a2c0c03d0b01 0xf430845e9807a) (w 0x160e01e85828bd7 0x78a2f6c03d0c19 0x166413f41e3807a 0x171e2e3803484ff)))) (q (q (q (w 0xcaa13dc27b0069 0xf42c3432b807a 0xf4e01e83d28b0f 0xd21ebc03d07ad) (w 0x166426d45ef9446 0x182e2cc896489b7 0x37d2208c03d0821 0x295401a460d807a)) (q (w 0x197655f80348c23 0x2c92333cb3f0069 0x2b9401a467f8b32 0x1abe5a380348d3b) (w 0xc72362c6e90069 0xf423b431d807a 0x1b1e01e8a6688ef 0xd2367ca530069))) (q (q (w 0x2b2c01a46d595ae 0x125e01e84968dc3 0x2e62374cbf10069 0x2f4401a46ed8b32) (w 0x1c765e980348ddf 0x2c9a39acb410069 0xf414847438b32 0x1d1e45880348523)) (q (w 0xd23b8ca290069 0x307401a478f97e6 0x1f2661280348f53 0xd23eec90d0069) (w 0x302401a47e391ee 0x132601e84c88feb 0xd240acc570069 0x1664151482d98aa)))))) (q (q (q (q (q (w 0x17662cc85d88547 0x132a41fc59918a5 0xf428044cb807a 0x214e4bf80348a03) (w 0xd22efc5df0069 0x2f6401a486199ca 0x147601e851c90cb 0x330225bc03d096d)) (q (w 0x31fc01a48758b32 0x22265a58034910f 0x305a44bc59919d5 0x1bcc01a489f8b32) (w 0x229601e8d1c8de7 0xd2455ccd70069 0x2dd401a48ad949e 0x22d668880349163))) (q (q (w 0xd22e1c5c30069 0xf40e646738ce6 0x23de6208034839b 0x2c12485c03d1815) (w 0xf425e490d807a 0x245601e8d6c897b 0x10f2318c03d0c61 0x29b401a443d807a)) (q (w 0x25962cc8cb0925b 0xd2336c03d0cd9 0xf434546078c0e 0x25ce50b80348d17) (w 0xd24bfcbbf0069 0x166422c45e78bce 0x26065d9803488b3 0xa2508c5991985)))) (q (q (q (w 0x16dc01a4029807a 0x7e00f80348b6f 0x3762341c03d0d05 0x23cc01a4a17807a) (w 0x197e32f803491e7 0xd250dca1b0069 0xf404543c38786 0x288e6ba80348117)) (q (w 0xf8203cc03d00f1 0x16643a643e1807a 0x15d601e85748e9b 0x91200dc03d0035) (w 0x16646534245807a 0x16ae2d580349453 0x337a4c5c98b0069 0x31bc01a4a4f8b32))) (q (q (w 0x1afe01e86be94a7 0xd230cc03d0c31 0x166439345a78b4e 0x22ce01e88b28e4f) (w 0x24da31ec63d0069 0xf417749378b32 0x26564ca803485df 0x57a4aec59912b9)) (q (w 0x166449a415f807a 0x24d65f780348b33 0x25824e9c9d30069 0xd0c01a4961807a) (w 0x290e52180348687 0xd2524ca490069 0x28fc01a4a3d947a 0x273e01e89ce947f))))) (q (q (q (q (w 0x26aa19ec33d0069 0x15ec01a49ab807a 0x3f607e80348af7 0x28624d4c9a90069) (w 0xf44fc4a19807a 0x2906520803493f3 0xb7252acabb0069 0xf400942dd807a)) (q (w 0x299e01e8a908027 0xd2536c03d15b5 0xf416a499d933a 0x2a2e01e8aec85ab) (w 0xd2548caa50069 0xf431447e78fce 0x2a8e55980348c53 0xd2530ca610069))) (q (q (w 0x298c01a4aa5958a 0x2ace59d803494c7 0x29e2482c03d1209 0x104c01a4a79807a) (w 0x13fe27f80348827 0x28255dcad90069 0xf40c640a1807a 0x2afe6fe8034831b)) (q (w 0xd201ec03d04bd 0x369401a425f958e 0xd62a08034958b 0x73c28b82371201) (w 0xec41b886ad0dfa 0x26ec4ab85850b0e 0x145e44588410ff2 0x24ca2a0c1d70e89)))) (q (q (q (w 0x1772038c48f00e2 0xb4406347458b6a 0x2b1e02c8d6e9083 0x14fe23b84cf0a7d) (w 0x2b2e41484cb104d 0x1f1c3de88e70b09 0x2b664dd858495af 0x32da0bbc69702ed)) (q (w 0x25dc2c146978a12 0x36fc40049778b0a 0x10da56dc829104e 0x120c3064ae58e52) (w 0x90c191831e95db 0x2b46518d2e95e7 0x90c18f4afd8156 0x6ee4bd81ba9607))) (q (q (w 0x1afe2ab83870d7d 0x5d24bdc07707a5 0x19fa582c11f14ca 0x122428e4b07869a) (w 0x180e301851c961b 0x163a587c2071b29 0x25a42b988b508d6 0x67c47948b583be)) (q (w 0x2cdc64c89ed1946 0x77c45a86210486 0x9e245ac5730dc2 0x103c5e04b1180fe) (w 0x2c5616487f6881f 0x103c0d08b178bfa 0x15cc0ef89690a4a 0xaa42ce4b198946)))))))) (q (q (q (q (q (q (q (w 0x20a40d58cb7018e 0xc744e286f5104e 0x16cc08c8b710342 0x8fc26d89ff0a0e) (w 0x15cc31083031aee 0x29bc2e888b515d2 0x188412185911632 0x208211fc5731632)) (q (w 0x1e5c0638591834a 0xc5418182a70f36 0x22d411f88750636 0x77418a8896847f) (w 0x29be03b8278916b 0x328c07a81891345 0x6844da8c59033a 0xbc418d857303be))) (q (q (w 0xbc615381d703ba 0x283c59a818507d1 0x27b4386890f0b1e 0x7c52a85cb04b2) (w 0x21d4310861d08ca 0x8fc178857303be 0x11962c8879a85e3 0x2122c8c3150636)) (q (w 0xd1c64b862117da 0xbc42c881a104b2 0x103a042c573047e 0x2c7408c440f8a4a) (w 0x103e2b981df081e 0x243c19181ad0eb9 0x268e1788085081e 0x1f4588874310dd)))) (q (q (q (w 0x268c3b28119163a 0x221c0ef8085081e 0x8fc17885730b22 0xbc60eb8cf4810b) (w 0x4640ef89391639 0x21c4583803c881f 0x136c538851d10b2 0x120c18d8573110e)) (q (w 0x129603e83c9094a 0x35740fc80031979 0xbc458e84d50e5a 0x103c1f684a5192e) (w 0x75c153807d0792 0x221c042823f03be 0x46608c831b0ae6 0x12d2207c07b04f1))) (q (q (w 0xb2c34d44a5810a 0x1aac0b5832f122a 0x129444587f90f42 0x53404282330c02) (w 0x23ac23b41198232 0x129628e8820829b 0x1ca437f8715086d 0xb2c16786710ca2)) (q (w 0x1f4c34dc7f70b23 0x8cc300857f1046 0xc744e286f5010a 0x164415487248e2b) (w 0x16cc2ce81c10fee 0x15fc38a83150c3a 0x2142b982330c02 0x1c5618e89c50dea))))) (q (q (q (q (w 0x68e0d1807515a5 0x1f45b88b110ed9 0x6ac18a861d0ba2 0x17842b98715099e) (w 0x1c5611f84db0346 0x22d43cb8303018d 0x1ca62b9872590ea 0x29f420b8b1b0f85)) (q (w 0x1e2403e885f0d8e 0x188424187f705a2 0x209c44987a5062a 0x261c39481a30e2a) (w 0x2142b982a70f0e 0x68e26d823f0232 0x135453a8bed0c41 0x77c178851b1aee))) (q (q (w 0x8fc08c87250ae6 0xa9c2b980850346 0x216042873e8347 0xbc615387970fed) (w 0x7a38ac2c906dd 0x111425581df171a 0x188411f8bed0c3a 0x21418188870232)) (q (w 0x77c52a81a30ae6 0x2141818621047e 0x3a042c1a30ae6 0x247a08cc94d0332) (w 0x113a0d1c00312ea 0x10bc229457394ee 0xc3618681928e4b 0x1a9e35389bb0b05)))) (q (q (q (w 0x1f741af80cd1159 0x1d6c6c080ae8e53 0x20341f983f51026 0x1cb44c181e28e5b) (w 0x15c02888090376 0x1f441a68377100a 0x11ac43087470f92 0x28bc1a584830702)) (q (w 0x109c308847d0bde 0x1ca41af827b0fc6 0x2192308c80d09b2 0x169e394835f0b4e) (w 0x286c3e88ce90c21 0x9ec2138a2f10c2 0x9ee406872906be 0x1ca40a288611059))) (q (q (w 0x1844367827a8c23 0x32c456427b8b4e 0x11f402d88610fa2 0x1eca2d3c42711e6) (w 0x316c09f83ed096e 0x287454d811f0fa2 0x6ec56184d91012 0x169c241827b084e)) (q (w 0x169e45680e710c2 0x32c3e88ce91001 0x32e21388ad10c2 0x2432230c64f08c1) (w 0x78c0ac8c4d08ba 0x1eca22ec6df0e76 0xe740e580fb0dc6 0x6ec06585ef0702)))))) (q (q (q (q (q (w 0x1d1c1a6886104f6 0x169c40288ad01ce 0x1b641c086e28197 0xc8c46287b30fa2) (w 0x109c0dd80cb1002 0x39c3a3834d10c2 0x32e2d38805115a 0x9fa13dc567078d)) (q (w 0xbac621427f852a 0x3c0d6894c873b 0x184656a88768b4f 0xca2195c2d30655) (w 0xad2194c7a10d56 0x1e4a396c807189e 0x14fa3cbc8191262 0x8dc11147dd8aae))) (q (q (w 0x20b636084768fc7 0x22d627484ef10c9 0x132c44086290a99 0xad40738457069a) (w 0x21f418e81ef0ca6 0x13ac2748dad1716 0x22d4190880d09da 0x182c0f081df03b6)) (q (w 0xd262758349116a 0x2c34260c3230981 0x13b4275858f07da 0x77c0ed87ff10da) (w 0x20941a4885d03c2 0x18a6181873e8693 0x25c418b87a3034a 0x6964368349104a)))) (q (q (q (w 0x20921a4c4831899 0x176c07844c18982 0x17ec5ea888d1b5a 0x13bc2748c4d1096) (w 0x1fdc164886d09d6 0x13040ef81e103b6 0x6944428af10dbe 0x160c1fd8b0e81e3)) (q (w 0x1f9426f86090b0a 0x1fdc32b886d106e 0x221457887110982 0x22420edc0f1034a) (w 0x3c424181db0c4a 0x13bc26086570606 0x3c60d2888509da 0x2440d2cccb1299))) (q (q (w 0xc843da41db921e 0x7864a181e283bf 0x2632260c8f90f55 0x3c426044df81e2) (w 0x24447c83e48983 0x39c0c9897a89d3 0x13ae1f581df01f2 0xf4a276c3210eb9)) (q (w 0x13b627684ef80f6 0x13c44ae8a6b1545 0x3e40c884ec8c13 0x208207cc0e703be) (w 0xb1449b86090052 0xfa447c84210642 0x24416085db019e 0x3c4275839901f2))))) (q (q (q (q (w 0x3e669c83d28053 0x176c01483210fa9 0x16c0b14029819e 0x3c4274405b80a2) (w 0xb060d9875083bf 0x1db2014c44d0051 0xb163ad876b1b7e 0xeb640c83ad0ee9)) (q (w 0x13a63b28d8503c5 0xfac1f6838103c1 0xbe013802f13ca 0x252c4ff83430a59) (w 0xd2c534803906fe 0x72c0e981d50702 0x25343ef81c703a2 0x1eac1f18bf7020a))) (q (q (w 0x105c47c87a7156e 0x10842268029019e 0xf746f141e181e2 0x26042a98b630a5a) (w 0x3c40e381d10396 0x27340cc892886ff 0xb321eec7bb0ec6 0x5441ea866915b2)) (q (w 0x66413c876a89d7 0x13ae03b84eb0376 0x1f2c0f7850907c1 0x13ac3d987c30f8e) (w 0x153c1f6855500ee 0xe6c26f805507c6 0x247a1bfc42106fe 0x30542a744eb89ae)))) (q (q (q (w 0x2664464839b06f6 0xf82276c0f1013a 0xdfc43988c302fe 0x266427684df07da) (w 0x108406780e7013a 0x113407b84eb03c2 0x26aa1bfc0770052 0xb244c5890f07ae)) (q (w 0xef41a58c0d06f2 0x27dc1f6854f0b46 0x2744cc88c90736 0xdfc07880770842) (w 0x3dc0f0844d01ce 0xc0408f83fe813b 0x16b430a85550faa 0x4643878a050a9a))) (q (q (w 0x72c173894d001e 0xe6c4f686b5038e 0x3dc04e83eb07d2 0x784210844d019e) (w 0x6442a8409d81e2 0x86c638800686ff 0xdfc458826105e6 0x258a1f0c0f106ba)) (q (w 0x122401743ff82fe 0xffc1ee83ad09d7 0xeb60c880e71356 0xbcc10d86930c39) (w 0xdfc2d1854504c2 0x105c1d6898b07c2 0xb4174802103c2 0xde44f683ed07d6))))))) (q (q (q (q (w 0x113401389790696 0x27408288f50842 0x8607880cf0052 0x1ef43dd8cad005d) (w 0x313c03d83d6813b 0xf5a0f0c8070ec6 0x1dd410dc07b05a2 0x1e12130c7931032)) (q (w 0x13ac40487650436 0x281c04e81e104c2 0x4140c888f5082a 0x1664014841701ce) (w 0x8433f843f019e 0x328456a41e1889a 0xb243f4896d03c6 0x4c40c421b81e2))) (q (q (w 0x202c3e788031012 0x1a8436f83d70436 0x26640a883ed0cca 0x23641f5421b80f6) (w 0x1d946c2839b03c6 0x266410d83ed001e 0xfaa10dc67f068a 0x1f7c1cd826192f6)) (q (w 0x105407c421b8436 0x2c3210dc67f0436 0x1ad41cd83e307da 0x86c3de87bb0f9a) (w 0x281c20a89988437 0x78407b890f0436 0x33c2cc802901ce 0x1134010867f087e)))) (q (q (w 0x1dc4eb858083c3 0xf4c2aa85090e22 0x1c3c2a6873715e2 0x86e0e58a0717b6) (w 0x15541c083030821 0x1f542a685530602 0x252c2448717023e 0x25343ef887d0436)) (q (w 0xb9c0e981d50e3e 0x347c35a81d10396 0x166420b80e701ee 0x8433f843f019e) (w 0x5a466a41d3889a 0xa0424b811f0602 0x33342e083c503ba 0x10dc4db0a9a)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,20771215915287549316700694248943771665),(13,130869909619354619324129294),(15,121510666289266),(16,71032435633148932811579506),(17,8892371089404626256054),(20,950373333110866071),(21,1171591),(23,512552818194895685708658917408),(26,623996741871657937073822146674),(29,8892249488366194991249),(30,481935193277063238),(31,435805674616520401644369838214),(45,8117481711128026448011),(49,53199119357152700186869899),(50,936862535705043083),(53,72845898136035275971076235),(56,4612167953620597448730),(57,111611974123661),(58,139104932995279),(60,17780392065163277217908565625148768273),(62,139104932995150),(66,139104395567159),(69,50583642456090),(74,932325396946477086),(77,1139531115805270173),(78,5111707024545090388936681622601758),(79,510079659085119510680716787846),(80,542281209391555010140188172302),(81,2515288693821595278891962281033762),(88,128103306305670),(98,1139547609620979900),(99,4026990624),(101,120408737988662),(104,1035928528602734689),(105,950359037580492934),(106,12766061198457352970266),(107,7748434236364347834515),(109,64383048328715367900954771),(113,4462655047742924050855373231497355),(119,14462490561363849658374),(120,229),(124,7674777888639838052374),(126,1053956124540297330),(129,115462613950599),(131,9335043406478376927403),(135,36574286124867380446691360),(137,6789108968389117878408),(140,5387097863744825597983),(148,76473708761182573486997692),(149,1288047087694594070),(154,10201727009),(158,1040455772629549190),(160,9335174030109292347470),(163,66499000698567076326113426),(164,626470506330030860124707995828),(165,851282596570955932),(166,359),(168,1288047087694561294),(171,12987016787981637378080),(172,1585320401323098144),(173,4612194978516896579613),(174,708174244735740890134583304224),(175,270233571908861969),(181,21475328032),(182,9335169526511208890573),(183,136350046027809),(186,1288047087694594062),(187,16624574865262352122691598),(188,1558296054712582170),(189,1558296054712647706),(190,1558296054712647754),(191,126456051793959),(192,8523350638987691802726),(193,1085481323139809415),(197,86871888756769),(198,409868250168680467),(199,120410617757789),(200,86871620321313),(201,10604445729),(203,157232243326993),(206,10470228001),(207,941365585442832528),(208,10470162465),(209,69823878815972524104794251),(210,711649014735487009),(211,264946977058585738679398121486),(212,1058456975589851235),(213,1053968769125081187),(216,5866753748655930482823),(219,86446239720617418101612566),(220,1288047087694594065),(221,12214255649),(226,91819019944070),(227,94018043199622),(228,98416089710726),(229,124804368777350),(230,111234457600773039487164461),(231,14905419600110310195234),(232,92918531571846),(233,4766906062493745623798528689127456),(234,99515601338502),(237,7637663695530825400353),(239,7822351843439678726283),(240,71032435633148932811579536),(241,1585320401323032608),(244,255045873673483131460744527882),(245,13208413748962376736809),(251,1040418382992457758),(252,100066833784966),(253,126455112851590),(254,126456052375686),(256,4612231017211802509372),(257,7302553858654636807934968194465862),(258,1139547611097522389),(260,76171514199766513923932342),(262,1085492868415037579),(264,1558295504352788506),(267,16712106153),(269,188590712400193038825192669686051323361392632506081302),(273,1342130966025822218),(278,8892389103253648261258),(279,128655344107691),(280,15200662114420499546144),(287,1139543211574140983),(290,126456320933902),(291,1121528813870252205),(294,4169211879530732658710),(303,9187505481586006507634),(304,7637861882494282096662),(305,14832803990),(309,163424407602926079720237907974),(310,34456821063449881121734662),(311,100617462112370),(313,1116992773347049504),(314,99517816004722),(315,7584153680),(316,6912663566),(317,72846451592402332255076492),(318,837769598330101906),(319,851282596369686643),(320,819754100241612915),(321,76473450479740094089068732),(325,1504246261309030414),(327,14020966716625668972576),(328,517249969341432039186687935647780430217282),(331,1058466322915647630),(332,139102986346675),(334,815239503753166984),(337,134705007009907),(341,168229104672791),(349,1044936279223894046),(351,1504246261309063238),(352,66496713050082214595928203),(354,886435798775101740845624000528),(355,9187428909396083916950),(358,1080990366620844071),(362,544997683829014560),(366,2751725593),(368,827016490425324027076103684110),(369,623994323392716757737153200160),(370,824251651280019601),(371,98416425255046),(372,1058472919313989746),(375,63779392602162),(376,136351924543520),(378,1058470171944542378),(381,9335156003616356540603),(387,117269494288334069109948482),(390,1245217),(398,420),(404,491576),(405,1441218405239021600),(406,10201341985),(407,21475295264),(410,2028471242300489109506482273075206),(412,1139547608681250930),(413,8412670174545703067793),(414,139104932405362),(417,76473745596093685287944306),(419,1085497266461343889),(420,12987503185538090393632),(424,1468216364308684806),(430,9335174026812032729202),(431,124259512238194),(439,139104932528242),(442,102265185378337),(450,1504245711217672206),(452,12175328513094859710474),(457,1053963273782313099),(462,9187316319954417287321),(463,1053962173599563979),(465,8634062630277010899082),(468,1630361895557537869),(471,936862531476611143),(473,8412701700842337722507),(481,127243907139973097386860582),(489,17594266599438),(490,171154380106678286),(491,252219173399347214),(492,8388870173),(493,12987070831177367224352),(507,131955220938833),(519,56628540071953),(521,986403231184846962),(526,1522279352187379730),(528,14295916658),(530,120410819158130),(531,14698569842),(533,14161174642),(534,120410684416114),(535,981901281160478835),(538,37783396411922744837668895),(539,921139219441970303187357696050),(541,124258908258418),(542,20605488388512722794080815482061471776),(544,75264672261088106744578187),(547,465519862336850895076083253388),(552,115462009725075),(554,1085494517749383337),(556,9335169526510470668403),(558,4594123671356724958304684588397862394318290969),(560,16617317561419301641822431885337378822),(561,1085496716705276043),(562,12483526689),(564,563016481593032760),(565,120410550640754),(566,1139547609016713330),(567,74962034874184199735730190),(569,5756041752418271895585),(570,120960977617043),(571,424),(573,68916852337807882366197899),(578,10067533938),(582,563013732679770189),(584,123315045737123898500644930),(585,43432857034778),(587,17594266632214),(594,102260756054048),(595,72845344589573134576918664),(598,1117005962520485920),(599,932353984919879819),(601,563013731606028348),(602,8120623136),(603,29319845686869884500394006),(604,1139547611097522345),(605,12765709898993713274909),(606,43432857034774),(608,954876933744763019),(609,1269907),(610,270233571908829198),(611,616566985867709923647262523424),(612,53332220182560),(613,517972787932479526),(616,4125806661722910743014263376384913609589063714),(617,5387097863744826122273),(618,15705333875),(619,129208120270962),(620,15705358563),(621,15436898419),(622,1085481322938507406),(623,1085484072321990795),(628,106394770266964405961097232),(629,512552818195021789247004360736),(631,17594266599441),(639,126458133069938),(640,63779392733266),(642,6510010393),(648,1612416773058781282),(649,9298240005716869333089),(650,13282160193960348811304),(651,578521232267633675277685002300273474306088),(652,891425031574052344718489354278),(654,53332488618016),(657,360331405865336846),(660,1085487920612253835),(663,1080992019110232232),(664,623996742093032377854448730280),(665,1117024664621220021),(668,9150666053128802877545),(671,517973337956999210),(672,9298244509315087335593),(675,1062978720179241074),(676,13208990254245236752422),(686,136905640812658),(688,14905473674646081077292),(689,139104664068210),(695,1058458625931436205),(697,63476280095962207840485516),(698,12986944727088460570656),(699,1135039063399415980),(700,9335174029561348718773),(701,616566986015747814076620333170),(702,1135039063399170220),(704,1657386792527921232),(705,202317723697256),(706,202317723697232),(707,202317723664464),(708,66496823744058005826723980),(709,1121530463137849554),(712,33801217365467661710479232388333880489371964375074),(716,1103501769634365555),(719,16107610289),(721,134705409843314),(722,563016481593065532),(723,657604719695413281),(724,124808731189362),(725,1139547610090717298),(726,134155586650226),(727,134154512908402),(728,1135041810500321395),(731,120408805367922),(733,8412701699742826209419),(734,4612194984015327363104),(735,1058460275534192779),(737,1139547609687883890),(738,139104933027954),(739,136905641074802),(740,842271545871089778),(741,139104664330354),(742,1693419988130136120),(743,1693419988130267224),(746,136903493353653),(748,9150688572223633391731),(749,13893034119),(750,1693419988130267192),(751,9298276030114096889970),(753,544988887400448032),(755,139102516559986),(756,1711436585663037532),(757,1711436585126035516),(758,1711436585663037500),(759,120410080493682),(760,68727060914256),(763,1121530463137374361),(769,4612212999513684181024),(771,1121528264047370354),(772,8523337128186527989899),(773,1135044010866016371),(774,53332488683552),(775,563003285909995552),(776,1135043460169924701),(777,1121523862779265176),(779,127008761307318),(780,58830449360938),(785,76472970792327787375550618),(787,5030634339535196795101708847538374),(788,1548320),(789,381),(790,563013732679901276),(791,563013732344275036),(792,30788406132753),(793,66528037625936),(794,4169450602749730717728),(795,72846488431799449416040480),(796,76171182054748609246560286),(797,175929444237344),(798,623997044324487282061497999474),(799,14351864145614343323654),(800,4612194984015327526972),(801,14499438098204019736582),(802,297135835857880420980431011864),(803,14647012050793696149510),(804,14315123789751604543522),(805,282280554353289553171869614098),(806,14942159955973048975366),(807,15089733908562725388294),(808,15089887040847405711394),(809,3449143),(810,76473450448206100000374941),(811,7583793184),(812,3547439),(813,9150666037728257966112),(814,1139547610761887858),(815,9335174026808475754610),(816,10552375358859539374102),(817,3416349),(818,3383583),(819,623996741871657937073956601970),(821,3514655),(822,1032479775976032704315389599826),(823,277331515939561726010775109666),(824,14794739135668052885538),(825,9335174026812368273522),(826,11031603344631304355874),(827,120960977133715),(828,14647165200672710262850),(831,119860996128883),(833,56628540162062),(835,8892357580805170086086),(836,1751962930699984914),(837,9150666050926625734753),(839,3383607),(841,1139535512979595432),(843,108203325485551235583762470),(844,3547447),(845,33801217365467661710479232388333880488271714467872),(846,1121528813870293106),(847,1035948325114331336),(851,176479200444520),(853,3547457),(854,14942313105852063088706),(855,139103389261938),(856,121508719665298),(857,7859263322892843270280),(858,711649014735487006),(859,15052993570294320398402),(863,37783101309053013345296398),(864,3481935),(865,3514703),(866,1139527814250438770),(867,481935743771099215),(869,3514715),(871,124259646742642),(872,3514721),(873,13356005721448725102666),(874,124259109585010),(875,819742001720664094),(876,986403780672577675),(877,1135039063197065312),(878,1035908187906162790),(880,1139540462795399282),(881,2914918868503589281814),(883,12987016787981905428497),(884,136904366006386),(886,76171514199764864455123059),(887,1121525515335311474),(888,12322906976431257542726),(889,8338874179505261527154),(890,3449191),(891,101717040750726),(896,102266997989522),(897,3416427),(898,136905372278937),(899,3481963),(900,1085496716772851885),(901,119857371365409),(902,9150670557827942711496),(903,1080944184179867760),(906,139104931954745),(908,13208413754460270772294),(910,1121528814138876018),(911,127007485673606),(912,3416435),(913,1085497268072161425),(914,981901277066838131),(915,9335137993614417010803),(916,1017933924792713330),(918,93699794620288599509483542),(919,127007553347782),(921,70730204160228680669446282),(922,1062978720179503218),(924,986404329086156979),(926,563003285104230429),(927,491552),(929,127008224387187),(930,13872514559911175979064),(931,14698463346),(932,127007485714570),(933,9335133469124001595504),(934,9298280541963484291187),(935,563003285842886688),(937,74962256293718160368271494),(940,4612122917624390877215),(944,113259361976353),(948,1080964526017429616),(952,12282126450),(955,8634112154473641828406),(957,684627416971264024),(961,8043600154838469697559),(963,416),(965,990912328639283339),(967,986399381619105906),(968,1504284744283185166),(971,93701048998885614040694806),(976,432),(980,113812943560818),(982,138553096110173),(984,616564261504849560192244039702),(992,14295687315),(996,120410416423026),(1000,819735405792378934),(1002,102264380407942),(1003,1855545175393804320),(1005,927840490828922958),(1006,4612203994514123972650),(1007,981864992377716826),(1009,1342132619454013450),(1011,75264635327069211141005426),(1014,945855989319712920),(1015,1504246261309030431),(1017,1026919683100868776),(1018,9187577556224219463794),(1019,458784),(1021,132505983885488),(1023,1135006073687965820),(1034,1121520564580032626),(1046,335),(1050,1080992019109970070),(1053,32342344752912628957028366),(1054,9187564045425672847533),(1055,121510196109427),(1056,32989040082969),(1065,1139547610090455154),(1069,297137347494716231541116469282),(1072,14697947250),(1074,134155586986098),(1082,9335169526508390031475),(1086,1035926881885814886),(1091,1139547610761625714),(1092,1139534962686836850),(1099,9335169523759611019379),(1103,626472622134709627167352127603),(1106,1441184869798633497),(1109,128107802738802),(1110,14698070130),(1112,1139534963089514610),(1113,17044175241230),(1115,62871780292669494613074056),(1116,113813011112078),(1117,1720391),(1118,166029074620433),(1119,8117283551094550700171),(1120,8634058125027579117706),(1123,1117024659184681049),(1125,1058459725644046478),(1126,1121530463070601422),(1127,9335137963375833579550),(1128,9150638968851158327395),(1129,344102),(1130,995415378242396298),(1131,3383599),(1133,6912663594),(1134,1139539913509404845),(1135,11437526324480443850790),(1136,626472622171585122908642083016),(1137,15503843351),(1138,1121530463204581529),(1139,8855148803293056737310),(1140,1058460275534078091),(1141,3481959),(1142,1117024664621293736),(1143,56825306493165181198278796),(1144,1103511116020621519),(1145,120960977551474),(1146,13960339591),(1147,1058472919582457970),(1148,1026937277300465809),(1149,39216931959250222094769221038484062344),(1150,127008761307175),(1151,3547423),(1152,166033168457770),(1153,8670996659618042208395),(1154,8670987639217533353998),(1155,2482463),(1156,13490135175),(1157,9150404802557564420126),(1159,10604380193),(1160,7564079388915934544008),(1161,7416298266895443984529),(1162,175925551767584),(1163,981898531575742554),(1164,1396182408629731366),(1165,1139543212648169641),(1166,14027399318),(1167,1040455772025569414),(1168,72846267160992591470190726),(1169,9335137998015148032176),(1170,56826413324833400894414988),(1171,1504245711217672223),(1172,171154380106678289),(1173,1139543212648366288),(1174,1099007517198532722),(1175,1139547610493132953),(1177,428),(1178,1121520566325100658),(1179,9187460449436949430387),(1181,1062978718434410635),(1182,1135026963468754974),(1183,86322065752154),(1184,3383643),(1186,8744783628215493673102),(1187,9298212975317508284491),(1188,8117409652433872838689),(1190,80273610948704),(1191,837756952402681990),(1192,127007553347786),(1193,1139531116141191322),(1194,1035914782559559695),(1195,3481903),(1196,127007486197902),(1197,1396217593001721878),(1199,15503843478),(1200,37782879903088132489469969),(1202,626472622171535567917967384691),(1203,12483493921),(1204,1139536064883155144),(1205,3416445),(1206,136351656443961),(1207,14315123807345938333762),(1209,124257096065138),(1211,7464223873909382567510261274869794),(1212,113813212414094),(1213,78617229123606),(1214,14698070163),(1215,1017933924591100018),(1216,74962293205176722878677106),(1218,5829603493749314469902),(1220,114363102470286),(1221,139104932921458),(1223,139102919499930),(1224,113648177709826068980858976),(1225,130304208887976),(1226,1139531116543623282),(1227,1085496717980688557),(1229,1139540462124204220),(1230,75264155693708897391542386),(1231,8633787858466026315806),(1232,9335174030106943537182),(1234,6863008549520195027115),(1235,86446239720617418101612558),(1236,124257364500594),(1237,9298140884735168348190),(1238,6287829247410280234767445055848454),(1239,1085495067505434797),(1240,8117414156033902870561),(1241,7637672709877644050571),(1242,10604478497),(1243,1116992773749678110),(1244,716158662482206859),(1245,3481969),(1246,8855491084563197567006),(1247,1117024661197946937),(1248,1135039063399211180),(1249,113260301500449),(1250,3449203),(1251,6494024117452704669832),(1252,136351858475181),(1253,101716705247376),(1254,1035947773277192231),(1255,931005871429635980159749652510),(1256,986375739971518560),(1257,1139547609687761010),(1258,7674750867052342616200),(1260,9150666051479267508390),(1261,113260301647887),(1262,29922832695026112912244742),(1263,264949393987766173110248816646),(1264,9298275992726473170974),(1265,1117021357562339383),(1266,114363102060679),(1267,136903225057464),(1268,136351656902713),(1269,9298140911124588765262),(1270,1085492868750647503),(1271,1612345298024710199),(1272,1121528813870399654),(1273,129207784136843),(1274,1058466322848465038),(1275,129207784038539),(1276,11807033228536776048672),(1277,13577348635934461796369),(1278,129206173646957),(1279,1139543212648317098),(1280,1080977170870697999),(1281,138550948626493),(1282,9298240006262598221958),(1283,1139544862318485724),(1284,76171182131344440615600298),(1285,1058470170803519626),(1286,9335079442422691348680),(1287,15638012054),(1288,69521278336081311319507059),(1289,1058466873409265803),(1290,124801482539046),(1291,1441288232415461408),(1292,71032804635584404566892599),(1293,8523422703179605311602),(1294,1058466323049865370),(1295,1058470170803470504),(1296,13893181590),(1297,9187537010630480781426),(1298,1657393389933256784),(1299,114363102093451),(1300,69521278363136448215449715),(1301,132505044336841),(1302,8412701699742960402574),(1303,120410617782426),(1304,87421308977176),(1305,8707921659766699933834),(1306,115462613680263),(1307,1026942225236975816),(1308,127008761307302),(1309,10403102867),(1310,9187537021626939244658),(1311,1121525514999603314),(1312,9187537018878160076914),(1313,9335174022960654942322),(1314,1121530463741853896),(1315,136901547139241),(1316,995408780903792754),(1317,13892837511),(1318,13577312604388663763017),(1319,1135041810433212531),(1320,1139539913039519931),(1321,1058473471284396146),(1322,8892371100401084874866),(1323,1058466322915647686),(1324,136349106503713),(1325,819734300642762767),(1326,1135044011469906035),(1327,1612345298024603689),(1328,139104932823154),(1329,1017930623036211314),(1330,287),(1331,3689646071011162185745),(1332,563003285842837578),(1333,127007620407462),(1334,4169432588352093814816),(1335,9597411383),(1336,76473450479738995382894798),(1337,1441220603993653277),(1340,130869909619354619324129297),(1341,1135033560404377661),(1343,87420973432966),(1344,12765709902292852490266),(1345,900821639964467334),(1346,1080950781652107279),(1347,1139539913509396685),(1348,1139539913509298381),(1349,1010189298781438891347935494169),(1350,131951999451169),(1351,12987052816778052313120),(1352,571996609321662447126827810930),(1353,581655),(1354,9187505484335053996181),(1355,1062978718636040331),(1356,14094360755),(1358,1121530463809020113),(1359,1058472916629209118),(1360,126457931743432),(1361,8523328117137371709542),(1362,136903493369970),(1363,1720455),(1364,75264524642111064458494120),(1365,1058466322915647623),(1366,932356186828890247),(1367,115462614106247),(1368,136905372393641),(1369,14295416946),(1370,5132014178744612506526785484234889),(1371,15503851727),(1372,64078972100324597892792456),(1373,8597223185323509571698),(1374,136905574195431),(1375,121510330515570),(1376,7674566194725924208775),(1377,15503868111),(1378,136901345615986),(1379,8117414163180929843339),(1380,136905372598441),(1381,8634112156672664846374),(1382,8707921672962785788108),(1383,1121528814205984976),(1384,1441214006856777753),(1387,13577884589031882063902),(1389,108207494967665988297711720),(1390,9298244509318241714380),(1391,9335151511563212128460),(1392,8670996659618042208442),(1393,15089999657227509891106),(1394,990463861641951598581708652594),(1395,1139531115805499549),(1396,1139543211641364653),(1397,3691249689),(1398,121502545149984),(1399,4169450602750603288608),(1400,413),(1401,1135011022027235487),(1402,5534437603311664840718),(1403,1058470171273437386),(1404,1139544860908806301),(1405,9298240006267967611082),(1406,4624914332128403415690150440697992),(1407,9298240006267967471818),(1408,1837511533753065478),(1409,1135011022429913265),(1410,85214298890254),(1412,76473745632148873740386504),(1413,76171182131347190535807180),(1414,563003285842821152),(1417,1139543212648267957),(1418,1515552),(1419,16712007712),(1421,14094164121),(1422,1139536064882999453),(1423,626470506366937860168507170961),(1424,1360250921812328486),(1428,132506655146185),(1430,136904701657289),(1432,15503794326),(1434,132506990485703),(1436,13288857753),(1438,15503401095),(1441,9335137998015013798060),(1442,1035914782559707169),(1444,127558852616358),(1446,9335137998015349203089),(1448,1085496717980950733),(1450,1228871),(1456,127008761258150),(1457,129207784546474),(1459,1135043461982617789),(1461,15503376519),(1463,1139543212648186057),(1464,1121528812594897041),(1469,679959),(1470,120960977158219),(1471,1026942225773822109),(1472,136904768422005),(1473,15503450247),(1477,1044962122311057576),(1480,1085496717980852429),(1482,8670987640872774353051),(1485,1441220608355901472),(1487,1139539913106628796),(1489,1139547610493149365),(1493,1612416766616059942),(1494,13208990287230585585702),(1500,113260302041103),(1501,129758144053347),(1515,76473229087284912872612040),(1517,1139547611030405333),(1518,1058459725174284427),(1520,8412701696994047139994),(1521,119860660609139),(1522,114363102224523),(1523,1058470171206344843),(1530,9298244509318241714379),(1532,623997044324487280414646984908),(1536,8855364996965891448886),(1537,113812742193227),(1539,819754099772031030),(1542,1121530461661241528),(1544,136904701190297),(1545,100067437764751),(1549,5903674262249538740366),(1551,720662262310920328),(1553,14094557385),(1555,139104932528309),(1561,116009685147786),(1562,13892763783),(1563,1751958532116537354),(1564,262473513392650549699564290058),(1569,102266662387880),(1571,8043600130098720235574),(1573,122407096840658888262115334),(1574,12987016787981905813536),(1576,120960977551507),(1582,10551947455322220896270),(1583,14698111123),(1584,810742502202261534),(1587,120410617364555),(1592,1139539913509134509),(1593,114363102011527),(1594,119859250954333),(1596,9335079442422691332250),(1597,117112015798416),(1598,9335137998015013822650),(1601,945855987910377618),(1602,129206643695786),(1604,1058466873409249419),(1605,111230326070596813047300186),(1607,1657391190910009447),(1609,8892141388778314014750),(1611,1121528814205984944),(1614,1139544862318485692),(1616,175929981067296),(1617,1085492868750647441),(1618,990912328639144093),(1622,9298140884736309698590),(1623,927841589400092687),(1628,8670996655768945770638),(1634,9298276032309361516649),(1635,1062978719843827884),(1636,9003056044249485082654),(1637,5829828728713110102049),(1638,9298240006267967209642),(1641,1116991675178483832),(1642,981886983817388059),(1645,124806650757288),(1646,1026919682631073959),(1648,9150404784419448447030),(1652,1058466323049701515),(1656,1026919682631098536),(1657,1035941176207327271),(1658,9187564043226314096808),(1659,136901546647657),(1661,981897975645864011),(1665,98967590600800),(1668,8486186851288941322263),(1671,1117019163639873575),(1674,355805263430934550),(1675,50180385245267462592221979176201240582),(1676,115460734533766),(1683,175929444204576),(1684,5111707026057354508643886771110033),(1687,131953811923116),(1694,106390084321065885076029457),(1695,1058466873409659027),(1696,1117005969499996192),(1697,1139539912234213546),(1699,117570471175457090184601610),(1706,14942159955973921456143),(1710,129206173704365),(1711,139104060121269),(1713,66497856761726133561598092),(1714,936862535235256395),(1715,487304290122605574901487157182466651111458),(1717,936862535503691847),(1721,1135020366264647741),(1724,122407096840658888262115343),(1725,1121528812259319953),(1729,1116992772810154000),(1730,9298140877039728304144),(1731,123617277286604795088936994),(1734,136905372786872),(1736,128653464518689),(1737,981870486713802783),(1738,2535548817784198423396314847182882),(1739,76169041687463665823301664),(1741,55617266144289887205113992),(1742,62870046285209169762017416),(1745,1612413468081176614),(1749,1117005969499996217),(1751,7859141725703172726920),(1754,936862535504150543),(1757,1026919682966642856),(1759,13208386729564038815799),(1760,981883686357368922),(1763,139104932520117),(1764,9298086840441269624910),(1765,981897978128842767),(1766,9298240005716868702286),(1771,66800715464475091397607563),(1775,1058470170803527819),(1776,62871558931738411075223692),(1780,1040455771018895529),(1781,8670987639219748421766),(1783,1116994972370567200),(1787,14698340499),(1789,932356183070220359),(1799,8855419053355559501905),(1805,8855364983771751915550),(1808,1035927979517337616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e8434c89cd0e59 0x1ff4447846085e7 0x1d6424387931086 0x240440443798992) (w 0xbcc0c6817d06f2 0x125c36586590086 0x39c49987a107a6 0x13ac43742f38022)) (q (w 0x874179885f1136 0x10fc22180e70436 0x31cc20583ed0cfe 0x9c1f5838103c2) (w 0x74c082809d089a 0x105c01080cf0052 0x63402183788437 0x4401783d3092e))) (q (q (w 0x9dc439402f81ce 0x1602017c3ed005e 0x2bc428087110c06 0xbc431885910d2) (w 0x28e428184cd0a0e 0x8420b809d0436 0x31cc20583ed1866 0x9c1f5838103c2)) (q (w 0x33c01481d3020a 0x151430d402f889a 0x1fda04ecbdb1472 0xbc04e821b93d2) (w 0x31cc013840b07d6 0x166401481d3020a 0x8433f843f019e 0x8661981e1089a)))) (q (q (q (w 0x33c01080f70349 0x7845ee80210326 0x54456b4021889a 0x1bac37288ff1376) (w 0x128c0c5898503c6 0x7940fc81d71382 0x153c53584830aaa 0x1541d984db08fe)) (q (w 0x1dc1cb890300a6 0x3c452b83ed13ea 0x71c0e58552805f 0x9c34388f9005e) (w 0x107c4fa839714ae 0x33c0738021084e 0x86078844d0052 0x1ad44a68ccb02a1))) (q (q (w 0x33c0738077004e 0x1b74207800e805f 0xfaa007c6b50fa2 0x1134499866b005e) (w 0x1f2c28387b0813b 0x27ec13b84cf03de 0x1ef43e388e70f86 0x74e3d987c50eaa)) (q (w 0x141c2808b810ee5 0x1db416284cf0d2e 0x7bc18e86f5081e 0x2a140cc815083c3) (w 0x782179c76f10e6 0x1e8434c81ef12b6 0x21bc0cc84ee86f3 0x296c1e941998ed6))))) (q (q (q (q (w 0x6641bc81bb06ff 0x1c4433581d305e6 0x77c09e8af11266 0x39c343809d0006) (w 0x107c2268029082e 0x3c4010842709aa 0xde40c8837e813b 0x3c0cc82f301ee)) (q (w 0x19ac067841701ce 0xe646198a391266 0xa401084d5013a 0x4644bd400f884e) (w 0x3c4f689e507d2 0x107c22680cf01ce 0x3e078809d0732 0x24cc335802f07d1))) (q (q (w 0x107c226800f11f2 0x3e078809d0732 0x16cc4de8adf0f99 0x1c0c0c185010a7a) (w 0x1f0c3c38027133e 0x28e400787c50d6a 0xe2c1cc834b1866 0x135404e838108e2)) (q (w 0x33c20b8427083e 0x1f32007c0f10042 0x273a017ccad0c5a 0x136442987cb0dae) (w 0x1f1c0178af10e62 0xdbc4db409d8f8a 0x60e13282b30592 0x1f14073802f013a)))) (q (q (q (w 0x1ecc3d086990f7a 0xa43e38021001e 0x39c0c185ac805f 0x300c0be409d8f66) (w 0xbc2d9809d195a 0x1eec3de844d082e 0x1a6449986cb09b2 0x8400780290f42)) (q (w 0x2761648cc8805f 0x36fc15a86970a0e 0x29bc017859903de 0x1f1406780e70f8e) (w 0xc7437a87a10d32 0x3c01487b30f86 0x179404e402f8042 0x7bc6df82b50a0e))) (q (q (w 0x105c2cc899f0a02 0x1bd43d086990f8a 0x23d435a409d863a 0x27421084df13da) (w 0x33c07387c3005e 0x1ecc0078021089a 0x602017c0f10052 0x13c4619874914d6)) (q (w 0x1a2204ec44d0e5e 0xadc05f8307050e 0x1a64108817d056a 0xd9c49987a10d96) (w 0x25640c081e50702 0x1edc3df84170c12 0x108427887bb0f7a 0x9544ab84768303)))))) (q (q (q (q (q (w 0xc020ccc1e50307 0x141c13b41d38606 0x60403b81990a06 0x10844f687c7013a) (w 0xa43d9800f01ce 0xbc226872f07da 0xb409e409d81e2 0xbc04e84d51472)) (q (w 0x7f2017c0210052 0x1354014802d027a 0xb040db409d8042 0x1341f541818cc2) (w 0x6de0b1805b0333 0x33546c98c7502f5 0x5ee0c08189036e 0x5ec0c0c053095d))) (q (q (w 0x414499866b0d96 0xbc20b80e70006 0x19fc21f8443019e 0x5ee014800f089a) (w 0x5ec1d28aad0fa9 0x113433f8345019e 0x9820bdc021001e 0xd141d2802f01ce)) (q (w 0x84007844d0cfe 0x7f455681a483fb 0x19fc1a280cf074a 0x7f6010800f089a) (w 0x5f443483d90f3d 0x98649986cb0f5a 0x187c179c30302d5 0x2bc4350838104c2)))) (q (q (q (w 0x9861e9807707d6 0xad428385fb1b05 0x296c71082c50222 0x1ec13082c1036e) (w 0x252424b83d3023e 0x1e8418e86990dea 0x5ec0fe8003020a 0x110c21f809d1472)) (q (w 0x39c33f859909aa 0x113401480cf082e 0x2760178021001e 0x21c3af8e211359) (w 0x4460208a5b00f6 0x5a418b807b09d1 0x1cbc4ac83ed00a2 0x1b7c34c80770222))) (q (q (w 0x2bc43d0849707a6 0x39c09b82c1026e 0x414226802f001e 0x27406780290006) (w 0xf4c34c811082d3 0x472088c7a1092e 0x2a8c304837b0dee 0x5ee39784f10006)) (q (w 0x4f426285a903a5 0x6d40bd807700aa 0x130408881810006 0x108401780e702d2) (w 0xc082844d013a 0x140a0b4c0cf0052 0x1cbc56281f911da 0x39426081d90222))))) (q (q (q (q (w 0x39621084df0006 0x59c03380730331 0x22da033c1370c52 0x434072806711f2) (w 0x113407381690216 0x41404e8421005e 0x3c406780290006 0x6cc6f08a3680cf)) (q (w 0x23e404881df00c2 0x16a4180407381e2 0x4444ac81a300ba 0xfa41dd84a9062e) (w 0x25ec07881370842 0x2912039c42100e6 0xeec1f140e58b8a 0x19c03984ab071e))) (q (q (w 0x1084017800f01ce 0xc082844d013a 0x1982033c0cf0052 0x3e2039c9330cd6) (w 0x23e403940f981ce 0x19c07c80f10842 0x113404e802f01ce 0x108447c890e80cf)) (q (w 0x1ce0788067013a 0xe3c0288de10695 0x243c028c09103be 0x113404e842100e6) (w 0x6240678003020a 0xa6078802900ce 0x14607888f900a1 0x19e08c80f70321)))) (q (q (q (w 0x19c1e980771181 0x3c22680cf01ce 0x3e014802f0042 0x23e4017844d01f1) (w 0x3c404e8421001e 0x23e422683e88043 0x3c404e8421001e 0x3c01381da801f)) (q (w 0x1fda007c021019e 0x4040074021936e 0x202457587848053 0xb443bd402f8052) (w 0x11342fc84410fa2 0x1fdc16489e901fe 0x19e014800f019e 0x1f4436e81ef0499))) (q (q (w 0x39c387871f1462 0x3c07f8029019e 0x33c49b836e80e7 0x27a45348797013b) (w 0x39c15a872d0592 0x2b443c440f9882e 0x3e607c81ef059a 0xb244f4809d1031)) (q (w 0x3e440387f714d2 0x1a8418e8653082e 0x285a04ec02915e2 0x2bc410586a1181a) (w 0x13542d18aa303f2 0x13c455b8609027a 0x26407f8029013a 0xe641cd800f00e6))))))) (q (q (q (q (q (q (w 0x19c017838100e6 0xfaa014c00f01ea 0x3c014844d030a 0x3c0678a7e8053) (w 0x16a017c00f01fe 0x102419d8a370886 0xfa44bc8135033a 0xa40c4844d07d6)) (q (w 0x3c4007802f0132 0x1202007c00f01ea 0x113a014c3990272 0x10bc00f402f801e) (w 0x1a46eb816680b7 0xd14250805a80cf 0x1a6078834a80b7 0x25a2039c0f11241))) (q (q (w 0x3c4333409d81e2 0x36078800c819f 0x1a005c0f10015 0x3c45fc400781e2) (w 0x40607886ec81f3 0x2dfa082c0f11611 0x3c458e410b81e2 0x4660788a2c8223)) (q (w 0x28320b4c0f10fe5 0x3c463c417b81e2 0x61607889ec8303 0x33c20c8c0f1163d) (w 0x3c45f0419981e2 0x6d607888e08347 0x286a0dbc0f10c45 0x3c465141d381e2)))) (q (q (q (w 0x7f6078828283bf 0x23e2105c0f11b75 0x3c4481424d81e2 0xa0e0788bd684c3) (w 0xeca160c0f119b9 0x3c44a242c581e2 0xd0e07883428677 0x19521a5c0f11485)) (q (w 0x3c447d436f81e2 0xdee07885ba86f3 0x32e21bfc0f10af5 0x3c450c438b81e2) (w 0x5260788148875b 0x26721d9c0f114a9 0x3c455443c581e2 0xf86078862687bb))) (q (q (w 0x2a521ffc0f115c1 0x3c412f440981e2 0xd6078803484bf 0x11ea207c0f11245) (w 0x3c4106441181e2 0x10560788ab4841b 0x14c2078c0f115f9 0xab43fb44418a82)) (q (w 0x2b0c007895e88c3 0x20cc416892688e3 0xcce199833108e2 0xccc3db83231035) (w 0x114c07384b68667 0x7bc0a684f888f7 0xccc41c83370662 0xcc607388ac829b))))) (q (q (q (q (w 0xba2199c2351871 0x1f240bd433783ea 0x11ea243c427072e 0x206a23dc48307da) (w 0x5360a688030642 0x1a2250c35900d1 0x9bc5c544af871a 0x9f225bc4d703b2)) (q (w 0x294c25b8a1f03e6 0x49c0ba41f389ae 0x2982041c083096f 0x77c2c944c1803e) (w 0xe5c57b8aaa898b 0x255467944df9616 0x13b621581c689d7 0x31ca06dc42301b5))) (q (q (w 0x98c25444ef8816 0x14b66cb880884c7 0x1a2298c4d70bbd 0x2dac27645419662) (w 0x15ac39a839508a6 0x135c357854116c6 0x10ac53180ce89db 0x7ca067c4d70012)) (q (w 0x1d4a299c27d0a66 0xedc29985df03b2 0x1bcc2108541067e 0x14ce5b580cf09ae) (w 0x14ca2a0cab30a81 0x159c50283b71bbe 0x2dac067854109ae 0x2ee4482882a876f)))) (q (q (q (w 0x37a410c80af07ee 0x27dc2ef800b03e6 0x241c4d341f389ae 0x280c171808d04ae) (w 0x2d9c15289b1158e 0x27642d681e50b66 0x2a7c0f981d904de 0x29242b383b7064a)) (q (w 0x1cd41de8be7009e 0x16402e82290456 0xd145b580cf038e 0x135c2a08b63043a) (w 0xe5451f8a3c809f 0x13b402784d70a82 0x7e40eb89a4809f 0x2aec21d8a5304ea))) (q (q (w 0x71c21589a912e6 0x15045b18b6b009e 0x31a027c8ad09ae 0x2bc4350863b137e) (w 0x1184405801a818f 0x12f40468255037a 0x53423b89570f42 0x18cc1f98808819f)) (q (w 0x145a0ebc817101e 0x196c1f98c4d0872 0x75c25a82cf12da 0x1b4423b87f7051a) (w 0x75e6a080c71266 0x229a0f9c3230f8d 0x8a640981f9896a 0xc8c41541d783ae)))))) (q (q (q (q (q (w 0x9d60d78c1a84df 0x53454582dd0ca1 0x5446bc812a854b 0xda42e742e3829a) (w 0x1ca21b4c50f09e6 0x29c458943b789b2 0x5f425f82be8873 0xd42b1892c857f)) (q (w 0x13b663d860a806b 0xfc40418d47060d 0x24cc264860d0cd6 0x10e40a44307829a) (w 0x10e65078b488293 0xba2279c24d11d1 0xb65b5802d06c6 0x572174c73312b1))) (q (q (w 0x299442883210326 0x9c07b80ff05d2 0x2dac01683630006 0x57641687ee804f) (w 0x50e0a181450e1d 0x11c11d864d0ac1 0x17ac05e80150756 0x4ac25d8179029e)) (q (w 0x19944a0866312d6 0x53424786a10d46 0x8ee3b48452829f 0x229c43988c7021d) (w 0x1e3445382d70906 0x1f1c0ca8872821f 0x22a422e8872832b 0x654087846d15e2)))) (q (q (q (w 0x1ea442883a30a6a 0x16cc222806906ce 0x3cc066878d0b5e 0x220c00488ad01f6) (w 0x130c23e8483145e 0x16dc409814d085a 0x43e0cd81f2819b 0x23ba0cac6ff0a29)) (q (w 0x3cc22941f380de 0xc8c45287c685af 0x2bc435088130606 0x132c1a684510f1a) (w 0xc8409e8895059a 0x227406684d5000a 0x10a4261882b143a 0xba468c830085d3))) (q (q (w 0x22542678619043a 0xc842408381027a 0x287444e84d51056 0x130c00480050852) (w 0x39c25e40cd819a 0x1f1c2148453151a 0x33606688510646 0x8ea09ec4cf1139)) (q (w 0x20aa11dc4290012 0x3ec02740cd819a 0xe8e079848485d3 0x1fc41d5c14d14cd) (w 0x35a216c7c71106 0x5344ef44518856 0x11b60a6864688bb 0x1932000c14d0001))))) (q (q (q (q (w 0x5343274485829a 0x12ee0a68678891f 0x25ba261c14d0d59 0x53435b450f829a) (w 0x145e0a6863e8a2b 0xa42299c14d0c85 0x5346254291829a 0x7a60a681e88a83)) (q (w 0x12422a2c14d1a2d 0x5346aa4491829a 0x15860a68d468aa3 0x10f2136c14d04d9) (w 0x53403c443d829a 0x6e0a6801a80f3 0x4a2b1c14d0c89 0x5345454013829a))) (q (q (w 0x16060a68a788af7 0x3652135c14d04d5 0x85c3a5414d829a 0x2bb42e145998b8a) (w 0x16663a788a90b32 0x2a34227834d0dc5 0xe6442883230f8e 0x1c3c24080e70702)) (q (w 0x109c4308143115a 0x43c43940cd819a 0x29a429b8290821f 0x3941b888a90912) (w 0x227411485e10b32 0x13e427b84cd075a 0xc744b586f5059a 0x1a440983a70f0e)))) (q (q (q (w 0x11c41a98321112a 0x21cc06688631106 0x28020a1c34d021e 0x24cc36182e10646) (w 0x3344318365009e 0x50c428834d10e6 0x114c22b84170842 0xeb634581d686cb)) (q (w 0x2274148822b13f9 0x1b1c4b583810706 0x105c441878714d2 0x298445484890bc2) (w 0xd9c1ac83ad0b32 0x21cc431870f06ca 0x50c00f8851021e 0x114c20b842b0842))) (q (q (w 0x9e21b2c0cd08ae 0xafc4548b0d079a 0x21cc431859901ca 0x1b0c44a8851021e) (w 0x75c06689330d96 0x9c190835b1026 0x105c210814306ca 0x33422b8453069a)) (q (w 0xd346d14027821e 0xadc132844f0876 0xb3418e86530dea 0x9c00780e7112a) (w 0x33623883211026 0x12f43c680f50f8d 0x39c439810f0a0a 0x3344288813004e)))))))) (q (q (q (q (q (q (q (w 0xe642f740278642 0x14c1cc88b8819b 0xeec5134143819a 0x109c1928009028e) (w 0xafe06681390642 0xafc0348a99157d 0x2409c81470286 0xc9419080cd084e)) (q (w 0xdec501873e819b 0x28ac2948099121e 0x63c28e41438732 0x10440d0841f1042) (w 0xf9c1f68185083e 0x50c1cc8a2b0a52 0x195c3e341438642 0x195c3b74147827e))) (q (q (w 0x51e0a3811f02be 0x50e0a186571055 0x280c0a183251369 0x4661cc81188287) (w 0xd4c0afc91d07c5 0xe64014800f06f6 0x57a014c3210286 0x263c007809d036e)) (q (w 0xa41cc848108fe 0x20fc611809c8287 0x266c181814682bf 0x22e419d8185049a) (w 0x11e420f89b5144e 0xc94066839902be 0x50c02981390052 0x1acc54181168053)))) (q (q (q (w 0x1b9c3ad40cd8886 0x78208bc8131012 0x1fdc3de886f0592 0x24cc36881170dce) (w 0xc0ed4117885a 0x50e08c80990012 0x3c1f1891d0589 0x9520a3c1190732)) (q (w 0x1e8432c81171c42 0x46404c809100ee 0x17bc26d82610286 0xc0204cc0290732) (w 0x9740ee82430e72 0x91438687fb1592 0xd4c03483c10132 0x120c238814707be))) (q (q (w 0x24403b802908fe 0x105c1cc811900aa 0x2661cc8481083e 0x1d940bf807b02ed) (w 0x178c3de411788f6 0x2a740c5882f022e 0x39c0ee89c10a52 0x120c229826504fa)) (q (w 0x109c478849b157e 0xcec1f680cb11e6 0x9842a7829709b6 0x47c01483990012) (w 0x514029813900b2 0x1f3202cc099027e 0x45e3de87950e7a 0x1db471084cb0ed5))))) (q (q (q (q (w 0x24cc33581170372 0x614394841f02f6 0x22e41f3834d07da 0xe6429483eb0316) (w 0x14c09c811f0052 0x136404c813f028a 0x1641db411980b2 0x50e0148099028a)) (q (w 0xa404c81451001 0x142c58084ca828f 0x1f4c56d81ef091e 0x20a40afc82b104e) (w 0x5d400a814701d6 0xc7424b866b0dea 0x1041e481431266 0x51402c8119023e))) (q (q (w 0xada0a3c0290132 0x7bc0af817784d2 0x22cc4138829010e 0xc7437a87a10d32) (w 0x57c0b8824482bf 0x1ed40a381bb0286 0x1041e480590232 0x4fc0a2811f0052)) (q (w 0x26402989590132 0x34fc6f540298732 0x314401481cb0052 0x14e213847c8083) (w 0x1663e6819b10f1 0x8b204ccb710ee9 0x4662018567152e 0x1fdc18482df0c91)))) (q (q (q (w 0x2bc43508b9b0e7e 0x262c19e88348287 0x57e28b8648828f 0x287a0b8c2ed0239) (w 0xfcc050417b99b6 0x3ec4be40a1811a 0xb2428382ba8317 0x2bc43fb82770462)) (q (w 0xa341b8885a831f 0x1b7c0b5832f02ae 0xa7c55e41578d42 0x96c22a419b9b1a) (w 0x161411c8156836f 0x786350816b0b0e 0x8b61708e0f0515 0x143a077c53301dd))) (q (q (w 0x20c2b0830708b6 0xa72118c9330cd6 0x73a130c0f70066 0x14cc35c429f8aa2) (w 0x2ae435984528577 0x2a9c359842e857f 0x4c40028457004a 0x3fc01581870342)) (q (w 0x366c13e42c58312 0x1bc464542e18e02 0x2e7c2aa83f70a72 0x177c2ee862106de) (w 0x1a40d0876114b2 0x22c6c28764865f 0xfda19dcdcb00fe 0xcec14583ed135e)))))) (q (q (q (q (q (w 0xce417685f3000e 0x1a42d985a3065e 0x1cc438889330d86 0xb2420b876115e2) (w 0xfdc1c0827a865f 0xcec145838507da 0xcbc2d6861f09b2 0x46c08a815302aa)) (q (w 0xb845538417053a 0xd8c01289330d86 0x47c0028189069a 0x1a400f87610342) (w 0x21ba13dc9091566 0x115a0d6c76b035a 0x68409882c504f6 0x30d40c38323064a))) (q (q (w 0x9ee0c480ff0056 0x143414480bb0a89 0xad40e184e11056 0x7bc27c84f70562) (w 0x217c01e8892853b 0x1bd4194829d109a 0x1e8418e86590d32 0x27245b883ed1aba)) (q (w 0x3c405680ab1222 0x54c164813100d2 0x46c15f86b3069a 0x1458d84570362) (w 0xcc48481870022 0x6ec1918c3504f6 0x62407f802b064a 0x2cc1df80aa8023)))) (q (q (q (w 0x259c5c18010807b 0xd6c4ea40118646 0x1bc0368069000e 0x243c0c48ac08167) (w 0x54e00881930022 0x2ca0d8c0110325 0x98408d811501be 0x6c407b890f0066)) (q (w 0x26d4008818902a6 0x2d1443740b38022 0x6c61ba882082a7 0x64a13dc011121d) (w 0xce008827b0066 0x1642f8854f1b21 0xef448883ed0c42 0x83c00382430416))) (q (q (w 0x1a401e82610236 0x77c546802b1212 0xcc07b811501be 0x243c05989b50326) (w 0x1a402d80110312 0x9340028909154e 0x62407b811501be 0x243c4da81930066)) (q (w 0x802003c0b30022 0x4e46c881670606 0x26d40c480611912 0x1c3ea4011921e) (w 0x1102015c1b10316 0xfdc4fb89c91396 0xddc14584db0236 0x182c361834d06b2))))) (q (q (q (q (w 0x68c50789331672 0x15c20f87610136 0x61c22989b900ee 0xa407a8325115a) (w 0x6c401589670312 0x23c239894c8057 0x6740d080f5030e 0x6240c580070056)) (q (w 0x11cc4e8402b8362 0x62c015813f0262 0xf9a015c0070362 0x8f40314033849a) (w 0x18407a805f045e 0xf609789b9011e 0x1c22984230fa9 0x2ce07a832c8137))) (q (q (w 0x26e204dc8210136 0x2084232809b0166 0x6244a781868137 0x25e0598097000e) (w 0x1622071c12f01c5 0x6243ea8139825a 0x4fe03789b9000e 0x207440f86c71051)) (q (w 0x9fc06b84171466 0x1f5409680d911de 0x120c46a801f0782 0xc94003832d027e) (w 0xac04b80b31372 0x259a06bc46500de 0x4fe0c487d50272 0x307a0cec02b0e49)))) (q (q (q (w 0x259c09f8275014a 0x26e400381890faa 0x307a052c4650166 0xc340ce812d082a) (w 0x35c052801f0952 0xac0c480970166 0x25e410809b08ca 0x6b204dc12f1365)) (q (w 0x6ea052c27908e2 0x61c03b80a5064a 0x26c003894d025a 0x2ce0c4813501ea) (w 0x4b40c380770149 0x2cc19281bb09a6 0x3d400381890136 0x4b404f40a5826a))) (q (q (w 0x1c2d380070312 0x2c6a04fc13501ea 0xd64088826300b6 0x27c0048a1108ae) (w 0x3d400380a5003e 0x1b0c116405b826a 0x115c1a689331042 0x92418f856b0ae2)) (q (w 0x59c15080770ec2 0x3d40c3804d02c6 0x4bc015805b026a 0x11940c48097013e) (w 0x24cc3618790814b 0xf1c1f680770ec2 0x61c0268057014a 0x4d407a8189025e))))))) (q (q (q (q (q (q (w 0xac232805b013e 0x9e40d640a5812e 0x2940348b3906b2 0x1dc026816301be) (w 0x4bc19281870376 0x4d407a8189013e 0xac232809700b6 0xd4c0668068809b)) (q (w 0x1c0c48b3908a6 0x29bc1f3409f81ea 0xee41df8951035a 0x6ec04f85a70272) (w 0x16c026809b064a 0x119404b813501ea 0x6c401580070312 0xc6c18c800a8057))) (q (q (w 0x16e210844e809b 0x25e21085c70b5d 0x2b204dc6510a29 0x27e030810d14de) (w 0x46a052c5a502dd 0x2ce01b80b5041e 0xe423580571b39 0x17bc16b810b034a)) (q (w 0x62409d842700a6 0x243c4da8193000e 0x7c0b340398056 0x62409b84f300c2) (w 0x36422840cd8056 0x1c0d285c90266 0x35e4da81930056 0x14c4546863302a5)))) (q (q (q (w 0xfb420481df02de 0x243c0c480ad01e2 0x77c04f80b281e3 0x153c47b857d02a6) (w 0x1840c480f100ae 0x7c4a483210376 0x2c01b831709e6 0xe40668313061e)) (q (w 0x8ac4da890f0326 0x54a078c02b01ae 0x17c47b807704f2 0x8ac03080f1072a) (w 0x35c09b83210376 0xbdc487802b136a 0x35c4878039019a 0x2822066c02b136a))) (q (q (w 0x7c189839b08c6 0x37c362894902c2 0x64c0c4822b019a 0x18401581370072) (w 0x33648789b501ae 0x9e41bc835902a5 0x2d41e3821300d2 0x1dc19081bb0312)) (q (w 0x2c01b894901be 0x7c4d88313061e 0x24003805f03b6 0x35c03081370072) (w 0x243c0c9802b136a 0x3c41f686be81e3 0x3644385810f0aee 0xc4c4e18077019a))))) (q (q (q (q (w 0x7c4d8831700b2 0x24003805f03b6 0x35c03081370072 0x3c64da802b121e) (w 0x3c40ef825b0169 0xc3c06f800b006e 0x7c4d889490626 0x1c0c4805f03b6)) (q (w 0x4dc00480390326 0x26d406b80610056 0xc3c0b0405f921e 0x190402c40b581ba) (w 0x2341818317127a 0x7c1c385231362 0x47406f824d1386 0x96c10783ed021e))) (q (q (w 0x2c01b89c7015a 0x1c2c10e822500aa 0x2d40668d910072 0x35c09b890f00c2) (w 0x6240158193136a 0x83c6d7824c81e3 0xdc05680ab073e 0x1441a980688217)) (q (w 0x584033801f01be 0x42c005831302ce 0x2d4078805f00ae 0x35c09b8061019a) (w 0x64c01581890072 0xc0201cc90f136a 0x15e19080518502 0x24940d28137044a)))) (q (q (q (w 0x6240ee806d0626 0x26d40c9802b000e 0x15a02fc039121e 0x15e0c4802b016a) (w 0x17b2033c25b094d 0x364449d85550c56 0x5ba066c5b50402 0x43c01c80cd042e)) (q (w 0x2c0c9803700ce 0x6244da890f00be 0x1641a285b10056 0x37c4a440678072) (w 0xc5c0c982a30b62 0x120c05240cd936a 0xdc0c4894902e2 0x54a052c90f0326))) (q (q (w 0xdcc1ac80b3013e 0x29406f80690376 0xc5c033805905ca 0x17c00580570606) (w 0x2d448780390012 0xac0c989b5026e 0x12244c8409f8312 0x442d2870b0e86)) (q (w 0x43c01c85e10b6a 0x14ac2fd40118056 0x1cc4008816f05da 0x1a404f803b15e2) (w 0x33405280df0d62 0xc5c02c82e500ce 0xe448780570606 0x4dc05a800b0012)))))) (q (q (q (q (q (w 0x6240158193136a 0x2b9c3a1401180be 0x17c40f7805902a6 0x62417281bb11a6) (w 0x243c4da81930056 0x26c201cc3ed0072 0xe403483bb05f2 0x83c08e810f01be)) (q (w 0x271c6c880ad04b6 0x874115805d00aa 0x2d400580370022 0x64c0158189026e) (w 0x4602f890f136a 0x2d400680370229 0x69409980f301b2 0xac00381890022))) (q (q (w 0x17c48789b50326 0x3413880da8023 0x364489803700d2 0x69460f813301e6) (w 0x17c008806100de 0x6240c989b5121e 0xac191802b000e 0x4616485fc800f)) (q (w 0x84427c83810351 0x2a9c22b8417069a 0x1bd449986cb01fe 0x394289402b863a) (w 0x2b4206802b03ae 0x1c210806900de 0x61c08f8131103e 0x3fc0498c35035e)))) (q (q (q (w 0xc94400882703de 0x1bca015c35b004a 0x115c1a6802b142a 0x3fc5c1882703de) (w 0xe82015c3251002 0x945658a0b1222 0xac22b84db069a 0x20845c1882703de)) (q (w 0x30d40c381311002 0x6bc53f809301fe 0x58a012c323064a 0x283c034806f0782) (w 0xae0ef84c50b2a 0x9d403b83250489 0x10e4088403781f6 0xc0c0f281651a52))) (q (q (w 0x1e8432c865704aa 0x6bc0c5800704de 0x3ec13a8077025a 0x9ca01cc0c90846) (w 0xc0c14d81010226 0x58c0b0800d0222 0x29c12d82590872 0xe401580a91826)) (q (w 0x1c21584230192 0x9d409681af064a 0xc8c012803701f6 0x3601280fb08a6) (w 0x2c42fe82150c25 0x96c2c68612804b 0xae01280ab015a 0x3d400384831bdd))))) (q (q (q (q (w 0xde191800d1372 0x6bc45f844301c5 0x344dc80f5006e 0x1c24184a4806f) (w 0x18c18f40398646 0xee04781af15e6 0xec503839f0079 0x11f40b3844901c2)) (q (w 0x77c2058039117e 0x6bc01b857307da 0x184097808f0646 0xac00689b901ea) (w 0x23c0018325035e 0x344dc80f500c2 0x111c18180c68057 0x240978061000e))) (q (q (w 0xc944dc80f5035e 0x7642cf803e806f 0x1346978a468073 0x940558b030486) (w 0xac01c8447006e 0x26e4097806101ea 0x340018009011e 0xe0d783250646)) (q (w 0x22a006c01b0f41 0x28d2012c49716f6 0xd342a4402b81ee 0x3c15a844f0592) (w 0xd040e9403781ce 0xee09284968073 0x5e00b80190995 0xf6024804b0c31)))) (q (q (q (w 0x29844c585210139 0x12626b8148807f 0x2dc2025c4251269 0x8ec387404d8d3a) (w 0x15e1fd84c880ab 0x1660df81bd04ad 0x203c405843d102d 0x17e473851c80bb)) (q (w 0x6442ec81d904b9 0x159443a840f193a 0x2004547823080c7 0x1b442ba8823105e) (w 0x208c00d40679266 0x1e8432c808d00b2 0x3284402406f800e 0x1bc40e408b90aa))) (q (q (w 0x2a044b6406f88e2 0x24e1c4818c811f 0x192204fc4b51001 0x5cc00640a58ac2) (w 0x2074053c493097a 0x125a054c8230fa6 0x55c2c340ab91c6 0x13942c140ad87e6)) (q (w 0x12540f140b389c6 0x1c4405640b587de 0x21ac3f080a68193 0x72c1af40cd908e) (w 0x11ac01140d78392 0x3b40a8402386b2 0x37e0de825081b7 0x143a068c5db01a1))))))))) (q (q (q (q (q (q (q (q (w 0x3860c685170832 0x323c2c382390145 0x28e28482db05be 0x2082071c18507d1) (w 0x27c41780a901a2 0x1a2037c06f105e 0x1a9204fc24d1312 0xd4c0da40e58786)) (q (w 0x1364357818507c2 0xd4c559806881e3 0x15945b7870c81e7 0x40c0e4835e81eb) (w 0x13644bf8029084e 0x10ec1c981c881ef 0x3fe20980f481f7 0x92081c3090e7d))) (q (q (w 0x145c0a1410b8912 0xd4c257410d8102 0x3ce0798456821f 0x1a207fc42701fd) (w 0x1c03741119442 0x45628d8b1680df 0x24ac2fa85d103bd 0x6dc0cd83dc8237)) (q (w 0x2e8c67a411d848e 0x146c12381b707ba 0x4b410281de825b 0x4be28d898a825b) (w 0x1a209ac55d11c9 0x16400d41398ba2 0xfcc40e40598cb2 0x2c34418413f9056)))) (q (q (q (w 0x208409f8143903e 0x22604480da82a7 0x114a06dc34f124d 0x42c42b4157858e) (w 0x107453441618982 0x1b3426088310e9e 0x63404180890002 0x20a449983870cd6)) (q (w 0x63e9881d1002 0x20e080874d08f9 0xe2044cafb08fd 0x8f42074039867e) (w 0x58e63e89ff1686 0x5be21385c51199 0x4b20b8c7150fed 0x46e28d811b09aa))) (q (q (w 0x4b6578871103c1 0x39c0f284170f61 0xd645988503089e 0x5540a541878a42) (w 0x107c225856d0bf2 0x4142e880c5131e 0x2cb4062c09d00d2 0x1e2c0e54105950e)) (q (w 0x114c55384450cee 0x1a20a5c41f0b16 0x52e0a5860b0a42 0xd64493809d16f9) (w 0x107c250409d869a 0x74a0aac45308ae 0x109c0298a2f093a 0x62e0fa82c08313))))) (q (q (q (q (w 0x10ea0c8c5c70bf1 0x9f20cdc00f05ce 0x6762d588530856 0x226a0d0c3f90521) (w 0x21120d2c85f0216 0x117c02b416182c2 0x6a61b5835080af 0x3b407582bb06a1)) (q (w 0x9a4133845c835b 0x194c1e982b7010e 0xa1c13641af863a 0x207400080668363) (w 0x1364394881f0fa6 0xadc0d882b48003 0x10e02181ef010e 0x442033c17304f1))) (q (q (w 0xbe0348353005e 0x542088ca890d5e 0x23fc34c812b0086 0x20c469e882a8087) (w 0x14720d8c81f0eba 0xb5a0dace1b127a 0x10a423a41b78852 0x133445d89ee837b)) (q (w 0xc7437a8729084e 0x105c63386188393 0x76e18e89c50b42 0x17e20f0c52500d1) (w 0xbc209cc5210272 0x77c07a41f5800e 0x159437080ff084e 0x806001875c81ff)))) (q (q (q (w 0x2a24102cbdb005d 0x29840b7801e8417 0x83e043854482df 0x1a2108c2a7064d) (w 0xcca109cbe317b6 0x209c13c8901008a 0x13842ce42158fa6 0x139410a421789ce)) (q (w 0x1c4400885070b06 0xa343d0865915e2 0x1a8432b89150fee 0x7d429a882b15e2) (w 0x33dc1774215800e 0x114c1a6841709ee 0x1a6415b80e708ae 0x89618e86f50f42))) (q (q (w 0x102116c4310ac5 0x1061cb84df15f6 0x1ef2112c2c90449 0x232c03441b5836a) (w 0x1f541e9842300ee 0xdc277806708a6 0x1e8434c8be30216 0x209c0f7831d0dea)) (q (w 0x20c41ff881f08c6 0x7d410a84db00ea 0x20843da85810eba 0x8be3d087d31046) (w 0x108c27b85070c15 0x115c22987d5069a 0x1e8434c8a4b006e 0xfb42df831d0dea)))))) (q (q (q (q (q (w 0x209c1ff81ef0286 0x85426d80751042 0xba117c22f03ea 0x8541178119154a) (w 0x7842fe422f83ea 0x1c11741e18322 0x297434f8068845f 0x8bc0fa8b510463)) (q (w 0x8e610a84db02c6 0x280c51488410459 0x1d7452e80031542 0x2d43a783f507e2) (w 0x207440f88310286 0x2bc436f85e11046 0x8bc10882391042 0x85426d816303ea))) (q (q (w 0xa9c0e440b5800e 0x280c0b54143904e 0x2c341fa875d0006 0x1a8440e881f1062) (w 0x5bc0a1832715e2 0x7d411780b5054e 0x11c4001c0071042 0x4c609881a2816b)) (q (w 0xb402782e91521 0x13ec33f414389ae 0x58e2fc85fd0ba2 0xc0fa81870189) (w 0x5be21f858a818b 0x28ca09cc1390bf9 0x127c1c886211426 0x133406241878ad6)))) (q (q (q (w 0x61c00181f5020a 0x2c542fc40c58422 0x15ac03485d1020b 0x2b341da88dc830f) (w 0x11c40c38cc70a96 0x3140fa80030e86 0x68e6af8c26830f 0xc3fb82c902c5)) (q (w 0x1c062818703ea 0x3142be8cc6818b 0x6f44f981c482c7 0x13f401881010106) (w 0x7d40b1851b13e2 0x222018c003018a 0xc45a88391172a 0x2a43da4031818a))) (q (q (w 0x207409f812c8107 0x4fe3e9882b0113 0x7d4062814b0061 0x40423c40318006) (w 0x4c43cd414b8e9a 0x20c440e808302b6 0x1c062882b1042 0xc41c8833f016a)) (q (w 0x7d401883910296 0x54a018c0c50006 0xc400380b5018a 0x4c606288308107) (w 0x2b246c6839d0efd 0xc1418483ed054a 0x207424484c70a3a 0x1f4c4118821103e))))) (q (q (q (q (w 0x7d400180b50262 0xc600380830062 0x1f4c41580891041 0xc0fa85e109e2) (w 0x9642764083816a 0x20c28d8247107a 0x31400181f5016a 0x2a2018c0070062)) (q (w 0xc429a81f7016a 0xc01881430006 0x2252001c007054e 0x9a45724031827a) (w 0x5c041c45d0ce2 0xb2c12a8251046a 0x7bc284850d0c76 0x2b6c414882b0fee))) (q (q (w 0x1f4c41188270356 0x196457886a1054e 0xc744e286f50f42 0x22600386010006) (w 0xfb403b83e51039 0x9541a6838107a2 0x7bc4f786d3144a 0x6ac414882b1062)) (q (w 0x19645788711104e 0x1c0c18e86f50f42 0x22604480030f0e 0x4fa05ac1bf01bd) (w 0x31641084f10c2e 0x37e2ab830912ed 0x135415384b50189 0x22600380030112)))) (q (q (q (w 0x214c0ce82950af1 0x3160448003054e 0x155436883490cb9 0x4c631d86350d52) (w 0x221c241855515dd 0x4c609883030b86 0x31426c8471103a 0x20ac001808905e2)) (q (w 0x3ac2a240c59042 0xc243888976827b 0x1fdc32b8af10596 0xa44307413f896a) (w 0xfe4167873b029a 0x1fdc32b8af107f6 0x50e2ab84b50be2 0x22441080c51062))) (q (q (w 0xc41488230fa6 0x1ee2044c0071056 0x3163de87c70262 0x309a098c3c90281) (w 0x52e429819d0526 0x1a6a0a6c21f1201 0x1804044857f0356 0x1bd441187d30bc2)) (q (w 0x19640a6831d138a 0x20a441381f50f42 0xa9c26c814b0006 0x33d20a5c1f50006) (w 0x135409741538972 0xc153814b02a6 0x52e00381f50112 0x359a0adcca1105d))))))) (q (q (q (q (q (q (w 0x1fdc1658163859e 0x6ac41381ef029a 0x15fc3e988231052 0x1bd43d086590112) (w 0xbc42f08003063a 0x2dc46214187800e 0x35ec3bf8ab3158a 0x1d74073800101d2)) (q (w 0xa9c03785810086 0xc3d081870112 0x641388230fa6 0x16cc39484b3103d) (w 0xb2426c82a70bf2 0x56c0c388310fee 0x52c57886a11042 0x2eac5fa419d8006))) (q (q (w 0x61407183e7069a 0x207403f8200837b 0x280c1228077037a 0x1ed40ad8191033a) (w 0x22415388210002 0xc7437a8af10d42 0x61c0f787f70592 0x1c00188270296)) (q (w 0xe57181948003 0x7d400081150111 0x7144f84001800e 0x4400407f8396) (w 0x51e00781468113 0x2c343a78a4d0341 0x208440f85570912 0x20a441588271062)))) (q (q (q (w 0x2bc439d87111046 0x29742ea80688297 0x29743e0806882b7 0x1fdc38880a2830f) (w 0xeba0c8caf1018e 0x3443e5419587da 0x1bc3de80010f66 0x226192808880df)) (q (w 0x143a037c47100de 0x2dc53485170866 0x23a41f387d50702 0x1d3c586836d07da) (w 0x20c2068c8230fa6 0x20446580d10426 0x1f5c3ae8077010e 0x207c57883ab001a))) (q (q (w 0x208c41587b51042 0x1bc19385db0fa6 0xd2a068c4db07fe 0x67653084ab0cbe) (w 0x15ac19c8be51465 0x6746a1838d0776 0x371c2438a61154a 0x37dc3ea419d80de)) (q (w 0x7162ed80290343 0x29b422985070fcd 0x1a41f685c70842 0x72603788b907ce) (w 0x24402c86eb0361 0x1d72048c82300ee 0x7241f684050026 0x1f4c1cd809107ce))))) (q (q (q (q (w 0x207c244882b1046 0x1dc43ea40919062 0x20840ce81c50122 0x34419385db0f6a) (w 0x10da048c00708e2 0x2042a8826b0e56 0x1c8414680d1810e 0x2dc3c38657001a)) (q (w 0x208c0d587f70faa 0x2442f080010fa6 0xc9c03785db00aa 0x6763da86010052) (w 0x1f7405b808708b9 0x20c43ea800d14be 0x208c41488270356 0x195c146831d0dea))) (q (q (w 0x1e8432c80b50fee 0x154048819d0f6a 0x15601483270bb6 0xec20d80bb0b41) (w 0x34390828d01a2 0x1fdc40f87870cae 0x208c41587b50356 0x1bc2f080010fa6)) (q (w 0x130a000c0550122 0x29341fc81cf0b72 0x297c244821f0c5e 0x155c5128657051a) (w 0x6ac3fb881f0fba 0x208c414882b104e 0x1c4432c86f5016a 0x1e8418e88210002)))) (q (q (q (w 0x602a809115e2 0x176c014897f0fa9 0x5c40a5405589b2 0x15602a806f0bc2) (w 0x25ac0a5c29102b1 0x1c4c1fd83f90da2 0x5662c18a6d0e36 0x1b7c39d87d70295)) (q (w 0x24402a83268297 0x37a000c4710002 0x1c0004055851a 0x1d45c881868003) (w 0x1d7423187d509b6 0x176c3e988230756 0x2460378001064e 0xf2403781410001))) (q (q (w 0xc9c2ed81a081bf 0x16e433641878052 0x100436484bb0866 0x1d3c244836d0752) (w 0x20c440f83ab161a 0x208c41488210356 0x1e1c38183c90fa6 0x2440c380010afe)) (q (w 0x1dc02c409181be 0x2462388090830f 0xd4c0e5819b08ad 0x176c12f8771041a) (w 0x4640378001064e 0x114a08cc0910002 0x17e404b8421057a 0x10ea07cc0f90b8e)))))) (q (q (q (q (q (w 0x16b20cdc00f0586 0x66c0ab82b90be6 0x2ac42aa81fb0b1e 0x1bac3a083db0522) (w 0x1d742c0801307fa 0x3e41d3840300ca 0x207c24480fd0faa 0x1f4c41188211062)) (q (w 0x3dc26c85db0bc2 0x1bc08c809101be 0xf9a000c3270002 0x11c4000401397ea) (w 0x604480070f6a 0x572032c34d07d1 0x1fe4096406f9526 0x2a2048c3f305aa))) (q (q (w 0x22400387b50002 0x22ba013c0270003 0x1d12044c8990fba 0x2284451853913c6) (w 0x2a657887311022 0x2044c089114d 0x89c00040df8622 0x3e6115800081ef)) (q (w 0x207ec5c90001 0x4ec0004119828a 0x4de09b8000825b 0x2099c1330001) (w 0xc5c000413b8602 0x55e1908000828b 0x20aec3230001 0xbfc000419b85fa)))) (q (q (q (w 0x68617b8000833b 0x20d5c2f90001 0xc4c00041b1862a 0x7265288000838b) (w 0x20e5c78f0001 0x205400041f58db2 0x7ee652800083ef 0x2100cce90001)) (q (w 0x15bc000420d9162 0x8566ef80008423 0x2113c2fb0001 0x31c4000422b8d26) (w 0x8be4cb8000845b 0x211cc9a90001 0x2ba4000423b95f2 0x90e5738000847b))) (q (q (w 0x41a000c0510001 0x1460a282430946 0x2ec05e87770b41 0x33842cd40bb81d6) (w 0x2262083c7771032 0x1f7440c424391a2 0x2c3440c4245901e 0x80a123cc01100e)) (q (w 0x80e2b081ad0df6 0x93627384e50c5d 0x4de09b813303a9 0x97e009851107d1) (w 0x9144094261899e 0x86429742459022 0x5d400a84968433 0x1b72131c9330cd6))))) (q (q (q (q (w 0x1c2136cc5f0232 0x201440387990246 0x1c63d988111032 0x48e62f811903a9) (w 0x226c4518cc51b7d 0x2cc0c3426f9032 0x840eb87110716 0x203a0c3caf10f42)) (q (w 0x2cc68782d30322 0x1c4412880b50fee 0x9c623b895715e2 0x8a429a8601043a) (w 0x90444f4273800e 0x90613981ab112e 0x944129890109d5 0x75c4ab81bb04e7))) (q (q (w 0x6ee26d804108ee 0x24a13ac03b13b9 0x16d435e8551091a 0x273432881cf0102) (w 0xc1405982531a1e 0x2d413882510612 0x255c5788711018e 0x75c1e4822908ee)) (q (w 0x7fc0dd80070042 0x87429a80f70332 0x22425a82448127 0x24c00380898152) (w 0x8a2049c241043a 0x19c0ba4187830e 0x180413882288333 0x6641e941bb8a6a)))) (q (q (q (w 0xa34127820e8333 0x7fc10b87f7001a 0x8b41328169016e 0x31c181813b0002) (w 0x1c844ab81bb037e 0x136c3c384770042 0x81c2c141bb8126 0x8cc2aa81cf041f)) (q (w 0x121444f88970483 0x40438081016e 0xc0c14680b3001a 0x1c4406387f7016a) (w 0x8a423b895715e2 0x1c04981bb0042 0x15341208ccc8377 0x83c22e42418166))) (q (q (w 0x2a4044826f0aae 0x21c05b85510482 0xa34059801b0002 0x31c3fb80b50606) (w 0x84388895711d6 0x136c57884770f42 0x24e11481bb0126 0x24a0ddc2650275)) (q (w 0x82c1394093800e 0x2dc2a2420b89b6 0x874127820f8002 0x24c48a820b0483) (w 0x1fdc14683030d42 0x1e8400d80870cae 0x2cc23b8957016a 0x84a105caf10e22)))))))) (q (q (q (q (q (q (w 0x2014137ca890716 0x33c00d80770416 0x2d43d0809309b6 0x1c44059847712ae) (w 0x19d4590420b95e2 0x245413dc23504e3 0x1f0c3d981ef1202 0x2d435085350416)) (q (w 0x1fdc146847712ae 0x2bc438880b30cae 0x16742ac82748417 0x254c2d9858310be) (w 0x17f410285f90a0e 0x195c3fb828d0592 0x1e8400d8081010e 0x2cc23b8957016a))) (q (q (w 0x11841548af10e22 0x240412882731126 0x11dc4ab87f7043a 0x81657886a1122a) (w 0x1bf40e781ef0399 0x405b84850a8a 0x24c2f08915040a 0xc0c35087870e42)) (q (w 0x82c32b87f7051a 0x1e8400d8081010e 0x2cc23b8957016a 0x76a102caf10e22) (w 0x125c403821d017e 0x2dc05d803b0002 0x8143bb881101a2 0x180404985e10036)))) (q (q (q (w 0x2d43c387210f42 0xa34181847712ae 0x1c4405986570fee 0x83a068c20b15e2) (w 0x9e448a821d002e 0x1ecc3e281ef1202 0x2cc10580d10f86 0x1fdc05a8303051a)) (q (w 0x1a8438889570cae 0x1f8a068caf108ee 0x1cfa0edc2370cea 0x9bc50042058a8a) (w 0x24cc335819900ee 0x204c3e3809309b6 0x1a6a105c0d1112a 0x1c844ab88eb029a))) (q (q (w 0xc444e878708ee 0x220c40988950416 0x178430080d10fe2 0x89415840d18126) (w 0x217c2a081ce8417 0x10424b8309041f 0x240413984611136 0x1a8448a865711a6)) (q (w 0x3404387f70596 0x2d457887110166 0x904112c47712ae 0xc0c165800d010e) (w 0x1fdc05a89150166 0x1c4435084db0cae 0x8de23b895715e2 0xfe41c080e102f9))))) (q (q (q (q (w 0x2bfc586848907f6 0x1044658809100e 0x1dc0438081195e 0x20641d5800d0eb6) (w 0x136c11b87cf1016 0x30da070c9330d96 0xc241828649008a 0x195c48a825104aa)) (q (w 0x1f0c3d987cd03de 0x255c07087af0f7e 0x14d457884770d42 0x224c02a889a81c3) (w 0x87405b800082fb 0x7bc48082378a8a 0xc0c165808702fa 0x2d448a80b30036))) (q (q (w 0x1a843d086570fee 0x11dc4ab8af10e22 0x1dc0ca8cae8483 0x2894369824f0996) (w 0x1ddc1228811001a 0x1f3c405880f1032 0x1c443c387030482 0x36d43dc419595e2)) (q (w 0xfb41e582550702 0x132c51286d3069a 0x1f143e681ef133e 0x255c0ca87c30f66) (w 0x2bc423b87030e22 0x3862f080e10f0e 0x65613382cb0561 0x19ec39f83091641)))) (q (q (q (w 0x2bfc1c0818d08da 0x20402088cb10c6 0x66403b8a01010e 0xeac3b788a90a6a) (w 0x255c44187c70fe2 0x58c3fb424188ee 0x58e018889d029a 0x23ac32981950482)) (q (w 0x11dc18e866b12ae 0x204c44a82cd1266 0x34407087f11106 0x1c04985e109b6) (w 0x15940d588968127 0x34604984db13fe 0x8d444582430b21 0x6fc3fb873f096a))) (q (q (w 0x11dc475857f11b6 0x2262070c31d138a 0x1804070826f896a 0x1554314889684e7) (w 0x93c02c42758a7e 0x201403b84dc84fb 0x13e41a680cf0036 0x16043ad827504fa)) (q (w 0x202c40787771022 0x23ac3d082730f9e 0x8740dd427388ee 0x7bc13a82b10606) (w 0x1f2c3e286d71216 0x194c13987c30f66 0x34604980d1063a 0x1e220ddc0cf00f9)))))) (q (q (q (w 0x21446742758e0a 0x3442f081bb0f66 0x12d445740d18126 0x24cc33581988377) (w 0x138c0e1810c8333 0x115c1a684f709f2 0x11dc47580e701d6 0xb4c15a808703de)) (q (w 0xc7432981ef0332 0x277213fc0d10376 0xd340c684f90206 0x219c1f383e90702) (w 0x6540ff838b0816 0x9fc66988550ee6 0x21c046808100f6 0x7bc0dd819900ee))) (w 0x24c26d822f01a2 0xc74329847711d6 0x207 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,56826228947471803238989939),(1,2535578530763325079249585648762914),(3,33),(5,98967590600843),(6,450378656582459406),(7,14161666199),(8,16712007737),(9,76171219020335036124225678),(11,517972787932028935),(13,15975330746489054158862),(15,121510666289266),(16,1116992773749473310),(17,8892371095451940077682),(18,414381195644887066),(19,16107061360),(20,14698537099),(21,115462613704839),(22,129208119517298),(23,14228775116),(24,8855491124144945102947),(25,954876934013198478),(26,9150643533480057020530),(27,886458769066763287439075631142),(28,127008291496050),(29,409845160357314579),(30,58830448975883),(31,1139547610426335346),(32,9298240006267967594703),(33,130870426294833414276374550),(36,76473450479741743960539250),(37,1121520566727778418),(38,9187564043222757023858),(39,129208119640178),(40,1139531116073803933),(41,120960977158258),(42,7464236255425580095622086169927714),(43,544997683828957216),(44,1950113616380551182),(45,14295810162),(46,41210733274188887150868609200074178592),(47,72541378996576721530257438),(49,626472622171607642554435346547),(50,114363101986887),(51,463901000269520919),(52,14228750536),(53,72845898136035275971076235),(55,43985766965271),(56,623992510003987372082644353078),(57,8892366588004559020166),(58,139104932995279),(60,2170458015767001613496636881993745),(62,139104932995150),(63,9187564043220945027206),(65,276878198151856822903196080689049770859957377495744518),(66,139104395567159),(68,5111781310923889784483281413423136),(69,11807033213143613030432),(71,856729467301477100055469432858),(72,9150094023399433691168),(73,72544035498905755708506227),(74,932325396946477086),(75,136903493304434),(76,76171514199754415402876944),(77,247613398103517349159771635746),(78,827020419324106808711864508447),(79,954876934147416206),(80,66196436765371994835517471),(81,61147003124512628533347503399548428322),(82,2028377149487147582856308617043978),(83,450403395728310303),(84,623996742056138889707431813226),(85,1040445315523797018),(86,68462706006797076615730139077152096288),(88,128103306305670),(89,24696987749),(90,2474019),(93,916146359717950851494646571027),(98,626472924366038413537974681630),(99,1117024661197520928),(100,8356649896469834682729151770935328),(101,120408737988662),(102,113256140374047),(103,100060859990047),(104,626467179828455837911460241440),(105,950359037580492934),(106,12766061198457352970266),(107,986368592005087346),(109,12322888955435275247623),(111,16980091061),(112,5030634339535196326670715436064800),(113,1085484072321990798),(114,97020761649607368019206182),(119,16321753051493542756696070),(120,626472622171603138407065837682),(121,113813144911986),(122,76473708761182573487079632),(123,15772000427),(124,15771984011),(125,579424250811919991410277793906),(126,98415552807026),(127,626472622171607642006760308850),(128,9298280541963484373107),(129,2765612308261699674776452982667816175969501215),(130,16712106016),(131,7505115550092952816780514607906870),(133,4612122917621169643546),(134,2535600812170365878114905330147334),(135,1058462474557808839),(136,1139539913509298290),(137,6789108968389117878408),(138,136905372786720),(139,9297870667658014490654),(140,14698111115),(141,9335174030110902853747),(142,1121528813870252177),(145,120408671215750),(148,76473708761182573486997692),(149,1288047087694594070),(150,14698127515),(151,1139547611097522290),(152,1139547611097325726),(153,10537361555),(154,1121523862712033394),(155,99516339675270),(156,1139547610426212536),(157,103366039781530),(158,411077715827804150256752676728406389481478),(159,37783101313562658608529440),(160,9335174030109292347470),(161,2535583484941518327454424182833184),(162,16980091037),(163,76473745650164371224649842),(164,9335137998015014060238),(165,560806112307312164021452343855708721709088),(166,1360145918250639405),(167,3579439764158967585178246059538173872339894287),(168,1288047087694561294),(169,9335174030110903517366),(170,127008291520662),(171,183),(172,20771621605576233811008824202821861408),(173,76171514199750018095030387),(174,159),(175,247603725516224686323537100806),(176,5050859795430280366056976819675162),(177,2194759619674257558933467445360243089939482351670409838624),(180,98968060395688),(181,21475328032),(182,9335169526511208890573),(183,9187577554025263636693),(184,139104931954720),(186,1288047087694594062),(187,11437499269896189689875),(188,1558296054712582170),(189,1058456975187476648),(190,61149599552751706422435309837928046626),(191,126456051793959),(192,1139531116342476954),(193,311310),(194,132505379938511),(195,5030631863957349638692624863019040),(196,1040451920983179378),(197,1040430481513177223),(198,409868250168680467),(199,5829680087381794095134),(200,337599988517150096800377001192080147759136),(201,10604445729),(202,1396179110094872614),(203,157232243326993),(204,463901000336662542),(205,1466523),(206,1400987),(207,941365585442832528),(208,1548467),(209,139104932954293),(210,623991301077699336354522193946),(211,264946977058585738679398121486),(212,1468231208118312966),(213,1548459),(214,193140409412957761349448032266),(215,19109822904840388575423500195379535894),(216,16980091053),(218,76171182054774997659156510),(219,14698094739),(220,1288047087694594065),(221,1135043453861158944),(222,7261726632733512506316498951528486),(226,12684992669),(227,94018043199622),(228,139103993290957),(229,120410080436338),(230,111234457600773039487164461),(231,14905419600110310195234),(232,92918531571846),(233,1040451924674576498),(234,99515601338502),(235,9150666050928169631776),(237,269902968788015713165857013770),(239,132505379938449),(240,1121528812058116210),(241,1585320401323032608),(244,31133529438102815655477258),(245,13208413748962376736809),(249,61964384938171274156474513),(250,120410617757835),(251,136904365744242),(252,1117024656499859488),(253,120960977617053),(254,9335137998013873062076),(256,129207314825355),(257,32702437332454480851705722888155690388986840408074),(258,6125535304028173109758605433913350),(260,76171514199766513923932342),(261,93700938016653054084268070),(262,139103388999794),(263,313096001099201908641827875508563434758150),(264,129206375235757),(265,626472924366146532920622940275),(266,129207784521867),(267,203417369485362),(268,1080992019110232201),(269,136351656902688),(273,1342130966025822218),(274,2810220605137840506753078704188082482120491039),(275,1139545410597699773),(276,1117024661197946912),(277,139103456174248),(278,139103993348269),(279,132506923581613),(280,623997044324469261067932500083),(283,226000403844505012894056882014647344462390002475876358),(284,15167807602),(285,139104597278877),(286,139104395952301),(287,1139543211574140983),(288,389324903307781032057100535114511956623392),(289,9150639029324633497699),(290,623994323983120690773282439210),(291,623994323392716794022311936032),(294,68726255525980),(303,7261726632733512488302100442046562),(304,59488064575352934304170806822050816103),(305,17594266632199),(309,16322417255883433553510406),(310,1035948321221427302),(311,1117019158270631968),(312,747747823952172499826674810914),(313,42041866001037499677170813510122471455),(314,9187564042672732422168),(315,7584153680),(316,6912663566),(317,6125550173816529196003893243592738),(318,15975330751437326254111),(321,9335110971468507898056),(327,14020966716625668972576),(328,63140865398124028221031242144504447048),(331,1058466322915647630),(332,139102986346675),(335,247603725516224686324409581583),(341,168229104672791),(366,2751725593),(369,122414291183437625738649622),(375,63779392602162),(377,21476384800),(378,1058470171944542378),(387,16617317566374689056132723329823137815),(398,420),(405,1441218405239021600),(408,14697775127),(410,2028471242300489109506482273075206),(411,8671010155020405497970),(412,1139547608681250930),(414,139104932405362),(417,9335173996571838972018),(419,1085497266461343889),(421,1139547607003398258),(430,9335174026812032729202),(431,124259512238194),(436,113652235457531251960594505),(439,9335137985368885264541),(447,75264524660120517112094834),(450,1504245711217672206),(453,1058466322848104590),(465,10268860530),(469,450378656582459409),(473,1085494518622142578),(482,9187518995683692052594),(489,17594266599438),(490,171154380106678286),(491,252219173399347214),(492,8388870173),(528,14295916658),(531,14698569842),(538,37783396411922744837668895),(539,921139219441970303187357696050),(541,124258908258418),(556,9335169526510470668403),(558,32342455257716895141478406),(560,30239187271703),(564,563016481593032760),(566,1787947744971800582),(567,74962034874184199735730190),(568,1892559),(571,424),(583,1841990940500246534),(584,15053106169082507141192),(585,43432857034778),(587,17594266632214),(598,1117005962520485920),(602,8120623136),(603,10551947455322220773387),(606,43432857034774),(608,1139547609553813618),(609,1824012830304206920),(611,616566985867709923647262523424),(613,517972787932479526),(616,4125806661722910743014263376384913609589063714),(618,15705333875),(619,129208120270962),(620,15705358563),(621,15436898419),(622,1085481322938507406),(628,106394770266964405961097232),(631,132505043869831),(639,126458133069938),(640,63779392733266),(642,6510010393),(650,1837523629186318408),(652,891425031574052344718489354278),(662,9297978718315480530976),(671,517973337956999210),(672,14942272545964605792262),(674,6125535306748698934758688518455302),(675,1062978720179241074),(676,13208990254245236752422),(680,1823976542863245327),(700,9335174029561348718773),(701,123314123386406114666217497),(705,202317723697256),(706,202317723697232),(721,134705409843314),(722,563016481593065532),(725,1139547610090717298),(727,134154512908402),(734,4612194984015327363104),(738,139104933027954),(739,136905641074802),(741,139104664330354),(742,1693419988130136120),(750,1693419988130267192),(755,139102516559986),(756,1711436585663037532),(758,1711436585663037500),(759,120410080493682),(763,1121530463137374361),(769,4612212999513684181024),(771,1121528264047370354),(774,53332488683552),(776,1135043460169924701),(779,127008761307318),(780,58830449360938),(791,563013732344275036),(792,30788406132753),(793,66528037625936),(795,72846488431799449416040480),(796,76171182054748609246560286),(797,175929444237344),(798,623997044324487282061497999474),(805,282280554353289553171869614098),(808,15089887040847405711394),(809,3449143),(811,7583793184),(812,3547439),(818,3383583),(821,3514655),(823,277331515939561726010775109666),(825,9335174026812368273522),(833,56628540162062),(839,3383607),(843,108203325485551235583762470),(844,3547447),(851,176479200444520),(853,3547457),(855,139103389261938),(864,3481935),(865,3514703),(866,1139527814250438770),(869,3514715),(871,124259646742642),(872,3514721),(873,13356005721448725102666),(874,124259109585010),(877,1135039063197065312),(878,1035908187906162790),(881,2914918868503589281814),(884,136904366006386),(887,1121525515335311474),(890,3449191),(897,3416427),(898,136905372278937),(899,3481963),(900,1085496716772851885),(902,9150670557827942711496),(908,13208413754460270772294),(910,1121528814138876018),(913,1085497268072161425),(915,9335137993614417010803),(927,491552),(931,14698463346),(934,9298280541963484291187),(935,563003285842886688),(955,8634112154473641828406),(961,8043600154838469697559),(963,416),(976,432),(1000,819735405792378934),(1005,927840490828922958),(1007,981864992377716826),(1014,945855989319712920),(1018,9187577556224219463794),(1019,458784),(1023,1135006073687965820),(1050,1080992019109970070),(1053,32342344752912628957028366),(1072,14697947250),(1074,134155586986098),(1086,1035926881885814886),(1091,1139547610761625714),(1092,1139534962686836850),(1109,128107802738802),(1118,166029074620433),(1125,1058459725644046478),(1127,9335137963375833579550),(1129,344102),(1131,3383599),(1133,6912663594),(1135,11437526324480443850790),(1141,3481959),(1146,13960339591),(1150,127008761307175),(1151,3547423),(1152,166033168457770),(1162,175925551767584),(1163,981898531575742554),(1164,1396182408629731366),(1165,1139543212648169641),(1167,1040455772025569414),(1171,1504245711217672223),(1172,171154380106678289),(1173,1139543212648366288),(1174,1099007517198532722),(1175,1139547610493132953),(1177,428),(1182,1135026963468754974),(1183,86322065752154),(1187,9298212975317508284491),(1195,3481903),(1199,15503843478),(1200,37782879903088132489469969),(1202,626472622171535567917967384691),(1205,3416445),(1206,136351656443961),(1212,113813212414094),(1216,74962293205176722878677106),(1221,139104932921458),(1225,130304208887976),(1226,1139531116543623282),(1231,8633787858466026315806),(1232,9335174030106943537182),(1237,9298140884735168348190),(1243,1116992773749678110),(1246,8855491084563197567006),(1250,3449203),(1253,101716705247376),(1257,1139547609687761010),(1261,113260301647887),(1264,9298275992726473170974),(1267,136903225057464),(1269,9298140911124588765262),(1271,1612345298024710199),(1273,129207784136843),(1276,11807033228536776048672),(1279,1139543212648317098),(1280,1080977170870697999),(1282,9298240006262598221958),(1283,1139544862318485724),(1287,15638012054),(1297,9187537010630480781426),(1298,1657393389933256784),(1299,114363102093451),(1303,120410617782426),(1309,10403102867),(1312,9187537018878160076914),(1314,1121530463741853896),(1319,1135041810433212531),(1321,1058473471284396146),(1325,819734300642762767),(1327,1612345298024603689),(1332,563003285842837578),(1337,1441220603993653277),(1341,1135033560404377661),(1344,12765709902292852490266),(1348,1139539913509298381),(1365,1058466322915647623),(1367,115462614106247),(1369,14295416946),(1378,136901345615986),(1380,136905372598441),(1383,1121528814205984976),(1384,1441214006856777753),(1390,9298244509318241714380),(1397,3691249689),(1399,4169450602750603288608),(1400,413),(1402,5534437603311664840718),(1407,9298240006267967471818),(1410,85214298890254),(1414,563003285842821152),(1417,1139543212648267957),(1419,16712007712),(1424,1360250921812328486),(1428,132506655146185),(1434,132506990485703),(1438,15503401095),(1446,9335137998015349203089),(1450,1228871),(1456,127008761258150),(1457,129207784546474),(1463,1139543212648186057),(1464,1121528812594897041),(1494,13208990287230585585702),(1500,113260302041103),(1501,129758144053347),(1539,819754099772031030),(1544,136904701190297),(1555,139104932528309),(1562,13892763783),(1564,262473513392650549699564290058),(1571,8043600130098720235574),(1582,10551947455322220896270),(1583,14698111123),(1584,810742502202261534),(1601,945855987910377618),(1602,129206643695786),(1607,1657391190910009447),(1609,8892141388778314014750),(1611,1121528814205984944),(1614,1139544862318485692),(1616,175929981067296),(1622,9298140884736309698590),(1623,927841589400092687),(1638,9298240006267967209642),(1645,124806650757288),(1648,9150404784419448447030),(1657,1035941176207327271),(1661,981897975645864011),(1665,98967590600800),(1668,8486186851288941322263),(1671,1117019163639873575),(1674,355805263430934550),(1683,175929444204576),(1696,1117005969499996192),(1697,1139539912234213546),(1713,66497856761726133561598092),(1714,936862535235256395),(1717,936862535503691847),(1721,1135020366264647741),(1725,1121528812259319953),(1731,123617277286604795088936994),(1734,136905372786872),(1749,1117005969499996217),(1759,13208386729564038815799),(1760,981883686357368922),(1764,9298086840441269624910),(1766,9298240005716868702286),(1789,932356183070220359),(1805,8855364983771751915550),(1808,1035927979517337616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1774001c3710005 0xb4c19581ff08d2 0x226444d887d0b6a 0x1cc408187eb10f6) (w 0x3442bf8af10d42 0x40e26d8093045e 0xcac2ee80030b99 0xe16986a10e62)) (q (w 0x162081c1030041 0x63213fc7a11016 0x102c40383e70702 0x21c657810d0716) (w 0xeac3ad827f00ee 0x202c3d98819102e 0x34404981030f9e 0x87c05281ae8207))) (q (q (w 0x133c0f588d30442 0x23ac3fe888f1146 0x194c0f788df08ee 0x138c2ee4281863a) (w 0x1cc405d82d3021a 0x16d418e89c515e2 0x192145c199010e 0x70414540658816)) (q (w 0xa0416982b50562 0xa060f7831d0ca6 0x1dc04684dd10a9 0x27bc13c8773069a) (w 0x222c3fc82430756 0x9bc23b88eb0502 0x156c023815e8487 0x1a0c29f8619002e)))) (q (q (q (w 0x117400c8278808f 0x167446f8269008e 0x267c0f781eb13de 0x27843e587c50f9a) (w 0x90c3d787bf0f86 0x2714329847711d6 0xec419a4019863a 0x9ac14485a50bda)) (q (w 0x74265415f8186 0x5d401e815f03e2 0x1cec499866b07a6 0xda418e89c50b3a) (w 0x2bc4398847711d6 0xa2424885a4803b 0x204135848f1012 0xda4061801d010e))) (q (q (w 0x205c67088110b3a 0x1ecc08388190eee 0x643e7880b101e 0xc7439888eb138a) (w 0x24c0818af108ee 0x7bc105401d81a2 0x13d201ec31d0ca6 0x30e0f789ef0352)) (q (w 0x115c527834d1759 0x40e0f780e708a6 0x41e1f6840b09d1 0x57e23b88eb0a91) (w 0x30c27082cf0409 0x204043848f0d76 0x9a40cc808d12ae 0x40c15a803d04ce))))) (q (q (q (q (w 0xc74329847711d6 0x6a601e81c103de 0x7ae1e980e904e9 0x1ec4268d7b0ed5) (w 0x21f40f581f1811a 0x7411780d10352 0x1f0a0d4c4db0126 0xc0c11b41eb84f2)) (q (w 0x1a840ca816b11a6 0x194c23b895715e2 0x7fc3df87af063a 0x82e11889aa840b) (w 0x8bc63080150409 0x6a43e181eb03de 0xad200ac4db0126 0xc7432980150022))) (q (q (w 0x1f0c63081ef0a4e 0x7426d822f0352 0x1940af40118126 0x1aec06184cf0eda) (w 0x70413482c9091e 0x23ac081803d056a 0x7bc18e865308ee 0x204046808700ee)) (q (w 0x1174023401580f6 0xadc05f828714be 0xdac1018497056a 0x1f642678dbf0996) (w 0x5442788571092 0x664043808d0102 0x23ac2f0857f03de 0x5618e865308ee)))) (q (q (q (w 0x39c2298a4f0209 0x6dc1d2404787a6 0x2bc00280090162 0x9244c9824b0002) (w 0xf9c0098593068a 0x21f4205825916e2 0x1ec0f8884d0ed6 0x540238077011a)) (q (w 0x11f420b8500800b 0x45c29e849d0c06 0xfb41c089ab0f7a 0x23ac0de826107d6) (w 0x1f343e284770e0e 0x2603b87c3133e 0x15542cb840d0415 0x324c1e883cf0a7a))) (q (q (w 0x9e40048bb90f72 0x36fc4f78507069a 0x1f0c3e2899f03de 0x11dc4758707000a) (w 0x24c00e80d10022 0x26657827e800b 0x301c1d5875b1af6 0x1ecc40587cf045e)) (q (w 0x296c20582608023 0x204413f8077195e 0x1ecc23b88eb0022 0x34400e8005101e) (w 0x16003809309b6 0x120c0e785410049 0x8d4059891510ce 0x31c11484b50532)))))) (q (q (q (q (q (w 0x6fc10e81870276 0x1c44350828511a6 0x7bc00280df15e2 0x1512008c199010e) (w 0x9ba009c0b51116 0x39c41a40118022 0x309c16485f5056a 0x194c0f785d303b2)) (q (w 0x141c4974015863a 0x225456885830f12 0x440d18555002a 0x2bc438886a1000a) (w 0x560ee8ccc8023 0x90200ec4db0449 0x2254499866b03de 0x4400a821d003a))) (q (q (w 0x942008c00509b6 0x195c69382cf04f6 0x1f0c3e381ef003b 0xa1400887af0f7e) (w 0x255c57886a1000a 0x160a008c53508ee 0x174c2aa85ff0a0e 0x180405188170346)) (q (w 0x96164880b0f9e 0xe04128818d03d1 0x5457f8309043a 0x232c40380251032) (w 0x2046578a5b0716 0x195c0068d2700ee 0x202c40787b31026 0x136c29a80110f9e)))) (q (q (q (w 0x1c443508005050a 0x4623b895715e2 0x88400ac36b0359 0x2cc0d78dbf0996) (w 0xb3c4fc82510792 0x75c1148d27016a 0x1c4435080df0af2 0x11dc475895715e2)) (q (w 0x6b40d7402583de 0x8840df850d014e 0x23ac6df836b09c6 0x11e0f784cb08ee) (w 0x196054808903f2 0x8d402380811871 0xb3c12882790166 0x1a8432b8d27016a))) (q (q (w 0x11dc4ab8af10e22 0x220c0b1404783de 0x1942f080470fe2 0x255c14281ef004a) (w 0x2262012c47711d6 0xb4c181817d0af2 0x1fac44a86571a4e 0x2bc438886a1004a)) (q (w 0xadc05e85a0804b 0x9e400b845d04d2 0x7bc6df850d04a2 0x1f0c3e387c5133e) (w 0x255c14280250f7e 0x2714329847711d6 0x359430c4025863a 0x18cc127834d07da))))) (q (q (q (q (w 0x11dc47586970e32 0x35ac265404780ee 0x1b4c13e83ed0702 0x15e440c8245144a) (w 0x1dc6578047102e 0x204432b800d0606 0x203c3d988130eee 0x4401287cf1016)) (q (w 0x11dc3d087110e0e 0x94a008c00515e2 0x56a012c47712ae 0xe2c107406585d6) (w 0x1dc184884d0256 0x19ac0f681e708c2 0x234c012873f019e 0x1fac00282851266))) (q (q (w 0x22644d87c310f6 0x2d8c0328aeb0f11 0x1426d8089043a 0x15940d140898022) (w 0x9bc00880050112 0x994179813a8113 0x1a8446d821d007a 0x9c201ec08915e2)) (q (w 0x12d416783091116 0x236c0df87f70e7e 0x6ec23b895703de 0x3ac0bb40938a6a) (w 0xa1401e80928153 0x236a01ec089000a 0xf44ff8093843a 0xf600884db0112)))) (q (q (q (w 0x15040f4867d1641 0x12241c08179031a 0xe2c205880707ce 0x21c0408caf0612) (w 0x1cfc404875b00ee 0x14d414283ab00b2 0x1e843d9880b0f9e 0x11dc4ab89330d96)) (q (w 0x203c00880051032 0x2cd40714089807a 0x94c0948077195e 0x327410e81a30bae) (w 0x22406f89ff0aca 0x136c01e847712ae 0x29201ec011000a 0xf4c10f822103ce))) (q (q (w 0x11dc4ab802504aa 0x3740f9815a8113 0xb443d283030f12 0x1fdc1ec873f0592) (w 0xa14044807b0ed6 0x6444d887b0fd6 0x224c3e18011000a 0x1f413740af807a)) (q (w 0x1fac1428089011a 0x1f0c44980af10f6 0x22601e8011000a 0x133c111823502d5) (w 0x123c33d86bb0186 0x2a4043808d08da 0x11602281bf03de 0x1f146df8507162d))))))) (q (q (q (q (q (q (w 0x1a8446d8279008a 0x194c23b88eb15e2 0xf400c8089063a 0x1144d040198022) (w 0x236c13c80e103ba 0x11dc4758af10d42 0x64300831d0ca6 0xf400880050112)) (q (w 0x87c05d81e88033 0x9412a83d30442 0xc744e2847712ae 0x150c13e84ca8113) (w 0xf9c1f48381069a 0x1dc6578a5b0816 0x1c1c3d082850112 0x1ecc407880b08ee))) (q (q (w 0xf400c88110eee 0x1600380050022 0x53c0b54011960a 0x13bc09b87a514f6) (w 0x1dac205829710be 0x14d4008807700f6 0x213444d87eb0afe 0x46002811f0926)) (q (w 0x226457885b50005 0x21f40ff8b0503e2 0x1fac43d889b0022 0x1426d822f0afe) (w 0x30d406984528007 0x1d9c08687728023 0x4200cc07b0eae 0x47c24b80e713e6)))) (q (q (q (w 0x1940ce8b628023 0x1e043ec810d10aa 0x124c00888571092 0x3ac07482630332) (w 0x1fda008c11f092e 0x13840868867011e 0xd341c089ef0386 0x102c14b83e907ce)) (q (w 0x98c08181bb0032 0x24cc365819900ee 0x125c075847711d6 0x43438288548033) (w 0x21243c087d90fb6 0x3ac008801910ae 0x66424b826301d2 0x1408f84930006))) (q (q (w 0x5e2001c4db045e 0xbd41c087bb127a 0x136c002811f0aa6 0xe82008c7c30126) (w 0x6745b185530462 0x4401084db13e6 0x1400189330d96 0xe0454088088007)) (q (w 0x1dc14b83e7100e 0x19ac365840b02ea 0xeac49988050eb6 0x202c3d988190926) (w 0x1408f80030f9e 0x245418281da8007 0x225432b813f044a 0x14d43f5887b1136))))) (q (q (q (q (w 0x2812008caf10d42 0x39c4f98c351476 0x151200cc11f092e 0x1f640ca863b122a) (w 0x7bc00c8a011092 0x5d407580810022 0x136c249849704c6 0x24cc3358005023e)) (q (w 0x11dc4ab8af10d42 0x46001831d0ca6 0x18ec48a830904e1 0x1f343e381ef032a) (w 0x443d787bf0f86 0x255c57886a10a6a 0xc18e865308ee 0x201c06a8afe8023))) (q (q (w 0x296c02088cb1012 0x20640068077195e 0x443e7880b0f66 0x136c00189330d96) (w 0x27fa001c005023e 0x1512008c4db033a 0x18ec48a82cb055a 0x21ec44a80199a4e)) (q (w 0x30d40e3403d8fd6 0x2a241098c5f05ea 0x4a020c4db13e6 0x31c0ca84b5122a) (w 0x98c01e81ef0082 0x11dc4ab8af10d42 0x3ac073831d0ca6 0x47c0018011092e)))) (q (q (q (w 0x8d41114013800a 0x154433e82510c76 0x4c6798a010fb2 0x255c07581750102) (w 0x11dc24b866b0d42 0x124c008893315e2 0xc29a8005023e 0x8bc65088ce8027)) (q (w 0x194c0ca801d0f8e 0x11dc18e86a112ae 0x1efc3d7853515e2 0x136c00987c303de) (w 0x10440b40138006 0x39c3fb86570146 0x2bc424b88050e22 0x180429a811f0926))) (q (q (w 0x203c3d9880b0f9e 0x1400180111026 0x142c0d640038026 0x13d2008cdbf0996) (w 0x1fc401889ef002a 0x4e0f7847711d6 0x13bc13681a510dd 0x1a84426803d0ed6)) (q (w 0x124c23b895715e2 0x24cc33581b904c6 0x236a00ac11f092e 0x23ac57886a1008a) (w 0x540ba865308ee 0x125c05d89330cd6 0xc18e89c5023e 0x2c5c0104031800a)))))) (q (q (q (q (q (w 0x11dc4758dbf0a0e 0xc01887c30f8a 0x122c09987a48063 0xe0448b86dd02f2) (w 0xf9c1f48a2704da 0x21bc01e840b09de 0xf608f884d0ed6 0x106300807d01c1)) (q (w 0x72008c1ef0021 0x2d4008887f032a 0xf40f780410026 0x5d405d80770102) (w 0x125c0dc849304c6 0x196457886a1023e 0x1b2c3d0869911fe 0xc744e286f51266))) (q (q (w 0x1fdc10380828023 0x36fc4e28017096a 0x234c10f831d0dea 0x1e8434c81ef032a) (w 0x7bc3d0865904aa 0x1ebc3df87c5133e 0xc430080110f86 0x10da008c003000a)) (q (w 0x195c155828d008e 0x271457886a11a4e 0xd5c0914013863a 0xf9c06f83a512ca) (w 0x9cc513816d07d2 0x4c40981410816 0x1d6c408880f0eee 0x1dc24988050372)))) (q (q (q (w 0x2ec2a8872b0d1a 0x5d418e89c5092e 0x1e8447f8005023e 0x443d987cf0006) (w 0x37ec27c40138c02 0x1b4c12785850702 0x1c4440982450aae 0x1c0c18e86f515e2)) (q (w 0x204440787770f0e 0x97a00bc81900ee 0x1dc00980170816 0x124c0ba875b100a) (w 0x1ddc3d9880f0372 0xc7447f86f50022 0x14001811f0f42 0x212400c88508007))) (q (q (w 0x125c07380eb12be 0x2bc4350808d010e 0x163d08659016a 0x4637e81cd039d) (w 0x211400080510f39 0x154417180b70242 0xb2c18185790022 0x349c25a8657122a)) (q (w 0x23442488511a82 0x23fc57887110d42 0x47c3d08659016a 0x13c4002847102e6) (w 0x117412840018006 0x65416982cf1116 0x196404388fd056a 0x13540a987a10d32))))) (q (q (q (q (w 0x23f4054401382e6 0x13543d086990026 0x23425640138156 0x5c00989f8802f) (w 0x2bc4350800102a6 0x162000c4d50006 0x27140c182af042e 0x4e1e987a1063a)) (q (w 0x4a00cc46104a9 0x3243de40018002 0x1ebc25a8253043e 0x1964578800309e2) (w 0x43e387c50f42 0xc623887b88027 0x4e00080030026 0x426a81530041))) (q (q (w 0x4e009803d8006 0x1f1c4ed8e1b031d 0x401e80130083 0x249a000c00308e2) (w 0x115c1a6809d188e 0x2012009c3d301ce 0x47c009803d88e2 0x24cc33586c302ea)) (q (w 0x440887b30006 0x4c2388cae8027 0x233a000c0030002 0x1342009c085096a) (w 0x271411a801d0552 0xb3c16586a10cb2 0x1e8432b831d004a 0x13c425a87f715e2)))) (q (q (q (w 0x1efc3d785350c02 0x4c3e380030002 0x1140098040808b 0x22a009c00308e2) (w 0x54425e86650d42 0x11622c81548083 0x31743ce814500c5 0x22c42286a10cca)) (q (w 0x1040738045019e 0x10600080130006 0x32740fe85b30c6d 0x2d343ed40458aca) (w 0x36ac391804501be 0x1040468bb910aa 0x159404280130006 0x6ac64240418002))) (q (q (w 0x174439389e700d2 0x46c2fa825d1396 0x54c64b8acf0a36 0x404285650082) (w 0x196400c40418006 0x4c00cc7a107a6 0x11e0098017008b 0xb8c09c81c91089)) (q (w 0xb2416782cb0022 0x195c38888ff02e6 0x2bc43d080050fee 0x1f6442485e109e2) (w 0x11c0228a01011a 0x4c00180010082 0x423880028003 0x202c3e780a68003)))))))) (q (q (q (q (q (q (q (w 0x4e3d98011900a 0x600184710002 0xaa410e8bbb0b39 0x1554302802504aa) (w 0x196409f87f70cae 0x1f1c18e89c50f42 0x13c400c87af0f9a 0x1e72012c0030002)) (q (w 0x36340fd82c914e6 0x10642b81010e9a 0xa022c5050f79 0x840128047822a) (w 0x30417740258032 0x73c00e85510552 0x157c16782cb0c0a 0x1fdc32b86ab0cb2))) (q (q (w 0x28043d08005027e 0x2343ec884909e2 0x276c5868844800b 0xc08e83ed0082) (w 0x215c3d086ab1772 0x23442b80050002 0xc29a80250002 0x276a002c025002e)) (q (w 0x178431d8309015a 0x1ee43e687af09e2 0x1aac50080210e22 0xc0008af10f42) (w 0x840128005008e 0x373409f4005800a 0x23450087d910ae 0x400184f10032)))) (q (q (q (w 0x117412b401d800a 0x2bd2012c2cb055a 0x1064338611070e 0x7410480170031) (w 0x1426a80010006 0x1f1c4de813e802f 0x143d7800309e2 0x6600b80010f9a)) (q (w 0xc00c82090041 0x5c000800509aa 0x1502000c00308e2 0x4a002c1cf01da) (w 0x600184710002 0xe1f9806f0979 0x49c247857b01dd 0x37c2bc40138172))) (q (q (w 0x60ab8000802f 0x220a00cc0870219 0x7627184e50b06 0x4ea023c39b0429) (w 0x2028c0f7038a 0xc2c2de4001800e 0x2444b640638932 0x75c2788d410fee)) (q (w 0x1be0a9820880cb 0x67a000c15d0001 0x246c5b7854f03be 0x336c2e585a30356) (w 0x2c4c11e8a070c42 0x159407f8149003e 0xb44402407d8002 0x10c3d040838f02))))) (q (q (q (q (w 0x22e03280268113 0x64c06780830fed 0x2ca42d1844e8107 0x23e11d836f06b2) (w 0x20c3bc80450f65 0xfa2022c15d02ae 0x247a041c3e7021e 0xa0c1aa8b610316)) (q (w 0x135c44486d5045a 0xcda048c00102ae 0x8b407e816906c2 0x135c048820d008e) (w 0x3c50740478002 0x1594386892b01ea 0x4a40d085e6801f 0x1d40078407030a))) (q (q (w 0x112007c0470002 0x40b8407588e2 0x2460c981570436 0x1e84388801d00b1) (w 0x109c557409395e2 0x2441cb81cb140a 0x27602280290002 0x55c21382391905)) (q (w 0x274051c4d90002 0x7440bd409d80ea 0x1c240e58aab03aa 0x4014839706fe) (w 0x1d4022809d0146 0x2bac0448788813b 0x7a42a240a38002 0x21c04082d90612)))) (q (q (q (w 0x1fdc32b803b0cb2 0x20643d083d305ba 0x202c3be880f100e 0x25a01dc0a30f9e) (w 0x232c04f84210fda 0x40ab807714b6 0x27e033810a812f 0x3a43c287930f12)) (q (w 0x1de457587b28153 0x3ac16785448157 0x14b2056c28d1a12 0x2d4056877d0212) (w 0x1c4432c8087003a 0x1fdc32b80930f06 0x55c01d8af10f42 0x40ab80270156))) (q (q (w 0xee04e80750122 0x55c05180a90f05 0x1dac5b8887c8147 0xf4c021819703e2) (w 0x2a63d088ff0002 0x301a012c2cf0049 0x40fb86e916e2 0x136404b801a815b)) (q (w 0xeac3ad8d7b015a 0x28c3e7880b0f42 0x35ec056401b82ae 0x24400d409782ae) (w 0x11403a803b013a 0x55c10d81570156 0x213200dc15d000e 0x43d084bd0086)))))) (q (q (q (q (q (w 0x11604681988077 0xf1203ac0010111 0x401c8427145e 0x8ac2b688868073) (w 0x4562833d0696 0xdf410c40898036 0x6dc10080d68123 0x400d8861084e)) (q (w 0x28141ca8a40813b 0xb411c8c1100d2 0x426b801b0dde 0x135c33987f50b8e) (w 0x2241ae40a38002 0x29c42b40898002 0x582053c88f0ffa 0xc426803b00ce))) (q (q (w 0x91c00080270002 0x28c04e81b5019a 0x1dc04140678112 0x9c13b809307da) (w 0xbb42fe85070002 0xe34562821102f6 0x19c0008607005e 0x232a055c0a30036)) (q (w 0x18e402f8113012a 0x24405587bd195a 0x16cc0bd82ed0bfa 0xcfc1c68a450422) (w 0x6c5628607005e 0x2240518001013a 0x11c4045405f80ce 0x22e02f80678002)))) (q (q (q (w 0x2466878d1510a9 0x2343478cf30569 0xb4c69383d70d42 0x16c01740918122) (w 0x1dc27c88cb069a 0x24a41ea86f90ee6 0x444c8d0f0086 0x232c2f3802e8087)) (q (w 0xad41598e2104ca 0xf5c35080770d1e 0x10c1698d270c62 0x40488111099a) (w 0x6b403b84b68087 0x13d41a6850b12f2 0x1a1437a866b09f2 0x343c43389010d02))) (q (q (w 0x16e1e488990ff2 0x22f403b80331c41 0x1a8446b825104a6 0x87402d82d31a4e) (w 0x3cc2668d43071a 0x39c55980650222 0x17c04e80010086 0x64440b40338116)) (q (w 0xcc3e7880b101e 0x180402f808b0a6a 0x7bc28480e48067 0x26dc3e187cb1a4e) (w 0x17c00080330f66 0x401340338116 0x22bc04f80748087 0x12d444c887710ce))))) (q (q (q (q (w 0xfe46c3851480b7 0x117c22d87f70cae 0x206440b874f161a 0x1f3c4058809100e) (w 0x10c019802100b6 0x55c04e805f0116 0x402380488067 0x10c044807c8087)) (q (w 0xcc007809d0066 0x10e000871c801f 0x116422804510bd 0x21f400a80510f49) (w 0x24cc335819918ba 0x2345b887da802b 0x288c02280151772 0x2a407380eb08a6))) (q (q (w 0x6c38284ff158a 0x3c01980430002 0xd1a004c009013a 0x15a43b5801584b2) (w 0x21ec3f5887d0756 0x41c5598082808b 0x66401b807700f6 0x194c37a804503de)) (q (w 0x10c499831d0da2 0x400d8ac50e0a 0x3c004809d0066 0x301c2b48014806f) (w 0xfb43ad8ac51592 0x201c40c8b0d0756 0xdc3e7880b1012 0x401980090036)))) (q (q (q (w 0xa42004c09d001e 0x31841d382330cde 0xb3c5628ac903c2 0x1fdc1b6828f0592) (w 0xfb4306896b0d42 0x32b43e6878715e2 0x1efc3d989ab0f7a 0x42f080090f5e)) (q (w 0x15fc04e85350036 0x17a2004c00f0066 0x249c423885713d6 0x1a5434886c112d6) (w 0x147c52981e5056e 0x16cc00582650aaa 0xd421d85470702 0x113407c8215125a))) (q (q (w 0x39c48f8981069a 0x8bc027802d0472 0xcc04e800109ae 0x185c0088009001e) (w 0x162005c00109ae 0x1e84008c1250032 0x201c40b88190216 0x16c3e7880b1012)) (q (w 0x24005800f013a 0x260ab80090042 0x2e00083a30035 0xfa004c0070011) (w 0x46403f400f8002 0x6c43081b70072 0x40c440158002 0x17144324019825a))))))) (q (q (q (q (q (q (w 0xd2a016c4d90002 0xce00081f7047e 0x35cc6e485bd10ad 0x109c01380a1109e) (w 0xd6007800108e2 0x1b6c43c813f10e5 0x3c01a80378fc2 0x3e00c801509e2)) (q (w 0x3ec0fa83b50961 0x109c0db835f01fa 0x4025801b10c2 0x3c01684d9002b) (w 0x37343178856806b 0xe0401786e3108e 0x28bc1a685b30906 0x1d1c43280530bde))) (q (q (w 0x426c804b084e 0xb401a812d0662 0x2b72016c00f0002 0x24fc51780731156) (w 0x21842138747002a 0x426c804b08ce 0x13640168033002b 0x131a007c009001e)) (q (w 0x336a016c4990616 0x1bc31e804d04b6 0x6c000851b026a 0x400780ca8067) (w 0x1a40b786ce801f 0x221c1e0898b0a42 0x17dc1a189d30362 0x400d80170b8a)))) (q (q (q (w 0x213c3ec8054806b 0x1fdc00186570e22 0x11c401380a715e2 0xd427880010bc2) (w 0x2401a80370012 0x1302001c11509e2 0xd600085ab028e 0x5f40f7813d00e9)) (q (w 0x255c043801d016a 0x24c16782cb0e22 0x1fdc32b8af108ee 0x136401a8001004e) (w 0x2400780030bc2 0x7dc042834a806f 0x251c49340398002 0x14ec12b403f90ae))) (q (q (w 0x33cc27c8a6902e6 0x2134422884f02c2 0xd3420b803f019e 0xec073845708a6) (w 0x255c18e86f50002 0x26201fc4770d82 0x223c3fe87ff0756 0x1f7c1c7806a8087)) (q (w 0x11624184891b82 0x2040df845d03b5 0x1642308251059e 0xa3c1b682910fee) (w 0x1140f1860d049a 0xe9c07580ed0086 0xbc0c288f50152 0xe40fb85e1007e))))) (q (q (q (q (w 0x1ba400d87050016 0x1b7c35087a10002 0x136423b895715e2 0xb2c14f80248017) (w 0x1fdc07580ed059e 0x21c44378075029a 0x255c005886b0fc2 0xdc3c3847712d6)) (q (w 0xe00780030012 0xb2428386a71a4d 0xce42aa81391316 0x17dc1a181b1110e) (w 0x400d80170b8a 0x2bbc01e400b9026 0x2c40c84890aae 0x2440888071026))) (q (q (w 0x5e000898a8017 0xcc3ad89610079 0x2c28d80171032 0x2e0048811100e) (w 0x5642858af10295 0xd440c84890aae 0x202c2f080011026 0x130200bc80f100e)) (q (w 0x358a012c0010262 0x1c408f806d038a 0x25c0858c07003e 0x7dc403801b0e0a) (w 0xeac3ad88190002 0x136400b880b0f9e 0x136400b80251022 0xc40488110016)))) (q (q (q (w 0x312001c009001e 0x2e001800108e2 0x643dc8cad15dd 0x26f4031879508e2) (w 0x1ef43e3800b0f9a 0x2e00480030f8a 0x1eec65680790061 0x1e5401987550032)) (q (w 0x2c09787cd005a 0x1f143de80010f5e 0xd2005c0090006 0x2426c85c510ca) (w 0x50c3e6400f8002 0x1efc3d787c7001e 0x243e287bd0002 0x5e04289a0801f))) (q (q (w 0x29a200ac7b3002a 0xa4426185370866 0x32b44d5874f06da 0x1bfc28c80150f76) (w 0x7840e78651074e 0xb2416782cb029a 0x1fdc4b586f512ae 0x1f343c3831d08ee)) (q (w 0x7bc007857f002e 0x1ef43e2800b0f86 0xc3d787bf0f66 0xe00480010bc2) (w 0x8c0c0400b80ce 0x3e00084270336 0x74c2b8849f0c41 0x3c4ca85af044e)))))) (q (q (q (q (q (w 0x3e0058001084e 0x11ba00ac4bd0959 0xe1c1838af5097e 0x22844338855011a) (w 0x39c25a888b0ff2 0x33ec5aa8384802f 0x5c438884713b6 0x11dc360801501ce)) (q (w 0x11c400780090006 0x514362808e8033 0x32bc402883b0f32 0x400d83b308e2) (w 0x3c40380091022 0x3e00580191012 0xc00083310029 0x406584710033))) (q (q (w 0x21540468040803f 0x5407384b51142 0x24007801f0006 0x2cf43e8401588e2) (w 0x59c0b2806101b2 0x69c3ad811f0366 0x6c657880512c2 0x41d984710912)) (q (w 0xc0c1858799100e 0x20644038489086a 0x544048811102e 0x24005800f003e) (w 0xac07e400b8006 0x109c1af80190052 0x2c26c801b0002 0x3e00080cb0012)))) (q (q (q (w 0x246419581ff0c95 0x5fc43b8d03029a 0x21ac3f0887110de 0x75c0758085002e) (w 0x194c57886a10076 0x83423b8957063a 0x29200ac4d90002 0xb2c0408075029a)) (q (w 0x1fdc00689151132 0x27e400e80b5096a 0x1a84000801501e2 0x11dc4ab8af10e22) (w 0x3c001800b0012 0xe1c06d8012801b 0x32bc402817507a6 0x11dc360880b0f9e))) (q (q (w 0x116c2ac809a8027 0xb6c02b805d191e 0x1fdc01383a705be 0x1abc00980f1005e) (w 0x1f3c30084d90002 0x201c40b88111016 0x19ac5788711101e 0x2400688091266)) (q (w 0x600780030016 0x42c14782cf0009 0x18443fb8075029a 0x21dc45088af10ce) (w 0x1a8444588990ff2 0x12d423b895715e2 0x3c000878712d6 0x16001800b0012))))) (q (w 0x206440380110215 0x1f3c4058809102e 0x3c00087a1000a 0x55c00180210006) (w 0x15d000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h24 h29 h32 h55 h59 h61 h95 h96 h97 h107 h108 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4034 u29 29),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z972 18),Z2034,Z3177⟩,⟨⟨(R u23 Z314 23),Z4144,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1285,(R (R Z2328 u111 111) u125 125),Z3539⟩,⟨(R u107 Z557 107),(R Z1498 u125 125),(R Z2644 u123 123),Z3801⟩,⟨(R u95 Z756 95),Z1852,(R Z2880 u55 55),Z3928⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4056 u29 29) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u23 Z1039 23),(R u107 Z2093 107),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,(R u82 Z1331 82),Z2364,Z3614⟩,⟨Z619,(R u127 (R u95 Z1592 95) 127),Z2681,Z3835⟩,⟨(R u32 Z791 32),(R Z1900 u97 97),(R (R Z2938 u59 59) u61 61),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,(R u82 Z1109 82),(R u98 Z2151 98),Z3318⟩,⟨(R u1 Z424 1),(R u95 Z1373 95),Z2448,Z3684⟩,⟨Z660,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3879⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z2990,Z3974⟩⟩,⟨⟨⟨Z275,Z4128,Z275,Z275⟩,(R (R Z1232 u87 87) u96 96),Z2241,Z3445⟩,⟨Z504,(R u32 Z1413 32),(R u34 (R u18 Z2551 18) 34),Z3759⟩,⟨Z718,Z1791,Z2776,Z3906⟩,⟨(R u82 Z914 82),Z1997,Z3071,(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4041 u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),Z2044,Z3197⟩,⟨⟨Z318,Z4148,Z318,Z318⟩,(R u18 Z1293 18),Z2332,Z3553⟩,⟨Z575,(R u32 Z1515 32),Z2652,Z3808⟩,⟨Z777,Z1875,Z2897,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4060 u29 29),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1059,(R u107 Z2103 107),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z385,Z4164,Z385,Z385⟩,Z1343,(R Z2376 u112 112),Z3618⟩,⟨(R Z639 u29 29),(R u32 (R (R Z1628 u24 24) u31 31) 32),Z2692,Z3847⟩,⟨Z795,(R u34 Z1906 34),Z2958,Z3958⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4106,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R u98 Z2163 98),Z3323⟩,⟨(R u65 Z441 65),Z1394,Z2459,Z3691⟩,⟨Z666,(R u98 Z1742 98),Z2736,Z3883⟩,⟨(R u82 (R u65 Z864 65) 82),Z1958,Z2995,Z3978⟩⟩,⟨⟨⟨Z282,Z4132,Z282,Z282⟩,Z1251,(R Z2297 u61 61),Z3464⟩,⟨Z518,Z1430,(R u98 (R u82 Z2577 82) 98),Z3763⟩,⟨Z722,(R u34 Z1801 34),Z2783,Z3911⟩,⟨(R u23 Z924 23),(R (R Z2009 u111 111) u119 119),Z3091,Z4004⟩⟩⟩,⟨⟨⟨⟨Z88,Z4045,Z88,Z88⟩,(R u82 Z1008 82),(R Z2058 u112 112),(R Z3201 u61 61)⟩,⟨⟨Z330,Z4152,Z330,Z330⟩,(R u18 Z1306 18),Z2341,Z3574⟩,⟨Z597,Z1533,Z2656,Z3826⟩,⟨Z782,Z1886,(R (R Z2907 u119 119) u128 128),Z3938⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4064 u29 29),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1072 u87 87),Z2117,(R u63 (R u32 Z3268 32) 63)⟩,⟨Z403,(R (R Z1363 u31 31) u59 59),(R Z2381 u112 112),Z3633⟩,⟨Z648,(R u34 (R u1 Z1663 1) 34),Z2697,Z3858⟩,⟨Z808,(R u34 Z1922 34),(R (R Z2964 u123 123) u125 125),Z3962⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4110,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R (R (R u107 Z2218 107) u108 108) u111 111),Z3328⟩,⟨(R u65 Z449 65),(R u32 Z1400 32),Z2511,Z3726⟩,⟨Z701,(R Z1768 u43 43),(R Z2751 u125 125),Z3895⟩,⟨(R u82 Z901 82),Z1971,Z3003,Z3984⟩⟩,⟨⟨⟨Z293,(R Z4136 u112 112),Z293,Z293⟩,Z1267,Z2307,Z3491⟩,⟨Z541,(R Z1442 u96 96),Z2594,Z3774⟩,⟨Z729,(R u34 Z1813 34),Z2793,Z3915⟩,⟨(R u23 Z936 23),Z2016,(R Z3096 u59 59),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4049,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1012 82),Z2070,Z3223⟩,⟨⟨Z341,Z4156,Z341,Z341⟩,(R u82 Z1323 82),Z2345,Z3579⟩,⟨(R Z615 u108 108),Z1545,Z2673,Z3830⟩,⟨Z786,Z1893,Z2912,Z3944⟩⟩,⟨⟨⟨Z185,Z4091,Z185,Z185⟩,(R u18 Z1094 18),(R u34 Z2128 34),(R u63 Z3272 63)⟩,⟨(R u1 Z417 1),(R u95 Z1368 95),(R u63 Z2396 63),Z3644⟩,⟨Z653,(R u34 Z1719 34),Z2710,Z3868⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1938 98),Z2971,Z3969⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4124 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1224,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3339⟩,⟨Z486,(R u32 Z1406 32),(R Z2537 u97 97),Z3739⟩,⟨Z713,(R u107 Z1780 107),Z2757,Z3899⟩,⟨(R u82 Z907 82),(R Z1984 u55 55),Z3013,Z3993⟩⟩,⟨⟨⟨Z307,(R Z4140 u112 112),Z307,Z307⟩,Z1277,(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨(R u107 Z548 107),(R u95 Z1475 95),(R (R Z2620 u55 55) u59 59),Z3792⟩,⟨(R Z748 u31 31),(R u98 Z1837 98),Z2802,Z3919⟩,⟨(R Z964 u87 87),Z2025,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4036,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z974 18),Z2040,Z3194⟩,⟨⟨Z315,Z4145,Z315,Z315⟩,Z1286,Z2329,Z3540⟩,⟨(R u107 Z558 107),Z1500,(R (R Z2645 u119 119) u123 123),Z3803⟩,⟨(R u95 Z758 95),Z1854,(R (R Z2881 u24 24) u55 55),Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4057 u29 29),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1048 u29 29),(R u107 Z2094 107),(R Z3228 u125 125)⟩,⟨⟨(R Z378 u24 24),Z4161,(R Z378 u24 24),(R Z378 u24 24)⟩,(R u82 Z1332 82),Z2365,Z3615⟩,⟨Z622,(R u127 (R u95 Z1595 95) 127),Z2682,Z3837⟩,⟨Z792,(R Z1901 u97 97),Z2946,Z3954⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4101,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1113 82),(R u98 Z2152 98),Z3319⟩,⟨(R u1 Z426 1),(R u95 Z1379 95),Z2453,Z3686⟩,⟨Z663,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3880⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),Z2991,Z3975⟩⟩,⟨⟨⟨Z276,Z4129,Z276,Z276⟩,(R (R Z1233 u87 87) u96 96),Z2242,Z3452⟩,⟨(R Z509 u66 66),Z1424,(R u34 (R u18 Z2557 18) 34),Z3760⟩,⟨Z719,(R u107 Z1792 107),Z2778,Z3908⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z2005 u111 111) u119 119),Z3085,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4042,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),Z2047,(R Z3198 u61 61)⟩,⟨⟨(R u23 Z319 23),Z4149,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u18 Z1297 18),Z2333,Z3559⟩,⟨Z592,(R u32 Z1516 32),Z2653,Z3813⟩,⟨Z779,Z1880,Z2898,Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4061 u29 29),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,(R u107 Z2106 107),(R u63 Z3265 63)⟩,⟨⟨Z400,Z4165,Z400,Z400⟩,Z1344,(R Z2377 u112 112),Z3619⟩,⟨(R Z643 u29 29),(R u32 (R Z1629 u31 31) 32),Z2693,Z3848⟩,⟨(R u32 Z796 32),(R u34 Z1911 34),(R (R Z2959 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4107,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1121 82),(R Z2166 u108 108),Z3324⟩,⟨(R u65 Z443 65),(R u32 Z1395 32),Z2460,Z3697⟩,⟨Z670,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2747 u119 119) u125 125),Z3884⟩,⟨(R u82 (R u65 Z866 65) 82),Z1959,Z2997,Z3979⟩⟩,⟨⟨⟨Z283,(R Z4133 u112 112),Z283,Z283⟩,(R Z1256 u29 29),(R Z2299 u61 61),Z3465⟩,⟨Z524,Z1436,(R u98 (R u82 Z2583 82) 98),Z3764⟩,⟨Z723,(R u34 Z1802 34),Z2787,Z3912⟩,⟨Z926,(R (R Z2010 u111 111) u119 119),(R Z3092 u59 59),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4046,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1009 82),(R Z2059 u112 112),Z3220⟩,⟨⟨Z331,Z4153,Z331,Z331⟩,(R u82 Z1316 82),Z2342,Z3575⟩,⟨Z612,Z1534,Z2665,Z3827⟩,⟨(R u32 Z783 32),Z1887,(R (R Z2909 u119 119) u128 128),Z3939⟩⟩,⟨⟨⟨Z172,Z4079,Z172,Z172⟩,Z1076,(R u34 Z2119 34),(R u63 Z3269 63)⟩,⟨Z404,(R (R Z1364 u31 31) u59 59),(R u63 Z2385 63),Z3635⟩,⟨Z650,(R u34 (R u1 Z1666 1) 34),Z2699,Z3860⟩,⟨Z814,(R u98 Z1932 98),Z2965,Z3964⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4111,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R (R (R (R u107 Z2219 107) u108 108) u111 111) u123 123),Z3333⟩,⟨(R u65 Z450 65),(R u32 Z1401 32),Z2512,Z3733⟩,⟨Z702,(R u107 Z1777 107),(R (R Z2752 u119 119) u125 125),Z3896⟩,⟨(R u82 Z902 82),(R Z1979 u55 55),Z3004,(R Z3985 u29 29)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4137 u112 112),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,Z2309,Z3493⟩,⟨(R u107 Z542 107),(R Z1443 u96 96),(R (R Z2615 u55 55) u59 59),Z3784⟩,⟨Z735,(R u98 Z1826 98),Z2794,Z3916⟩,⟨Z952,Z2019,Z3112,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4051 u29 29),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1021,Z2083,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z344,Z4157,Z344,Z344⟩,(R u82 Z1325 82),Z2361,Z3602⟩,⟨(R Z616 u108 108),Z1546,Z2678,Z3831⟩,⟨(R u32 Z787 32),Z1894,(R (R Z2933 u59 59) u61 61),(R Z3945 u29 29)⟩⟩,⟨⟨⟨Z186,Z4093,Z186,Z186⟩,(R u18 Z1095 18),(R u34 Z2131 34),(R u63 (R u32 Z3273 32) 63)⟩,⟨(R u1 Z420 1),Z1369,(R u63 Z2398 63),Z3651⟩,⟨Z654,(R u34 Z1723 34),Z2719,Z3873⟩,⟨Z830,(R u98 Z1942 98),Z2977,Z3971⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1227,Z2235,Z3341⟩,⟨Z489,(R u32 Z1407 32),(R Z2538 u97 97),Z3741⟩,⟨Z715,(R u107 Z1781 107),Z2762,Z3901⟩,⟨(R u82 Z909 82),Z1985,Z3015,Z3994⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4141,(R u23 Z308 23),(R u23 Z308 23)⟩,Z1280,(R Z2324 u111 111),Z3521⟩,⟨(R u107 Z551 107),(R u95 Z1476 95),Z2623,Z3793⟩,⟨(R Z749 u31 31),(R u98 Z1838 98),Z2804,Z3921⟩,⟨(R Z966 u87 87),Z2028,(R (R Z3121 u108 108) u123 123),Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4038,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z984 18),Z2041,Z3195⟩,⟨⟨(R u23 Z316 23),Z4146,(R u23 Z316 23),(R u23 Z316 23)⟩,Z1288,Z2330,Z3542⟩,⟨Z559,(R u32 Z1513 32),(R (R Z2646 u119 119) u123 123),Z3805⟩,⟨(R u95 Z767 95),Z1860,(R (R Z2883 u24 24) u55 55),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4058 u29 29),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1057,Z2096,(R Z3229 u128 128)⟩,⟨⟨Z380,Z4162,Z380,Z380⟩,(R u82 Z1334 82),Z2374,Z3616⟩,⟨Z631,(R u127 (R u95 Z1598 95) 127),Z2690,Z3839⟩,⟨(R u32 Z793 32),(R Z1903 u97 97),Z2947,Z3955⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4104,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1114 82),(R u98 Z2160 98),Z3320⟩,⟨(R u65 Z434 65),(R u95 Z1384 95),Z2456,Z3688⟩,⟨Z664,(R u98 Z1739 98),Z2732,Z3881⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1950 98),Z2992,Z3976⟩⟩,⟨⟨⟨Z277,Z4130,Z277,Z277⟩,Z1235,(R Z2247 u43 43),Z3460⟩,⟨(R Z510 u66 66),Z1428,(R u34 (R u18 Z2560 18) 34),Z3761⟩,⟨Z720,(R Z1795 u97 97),Z2781,(R Z3909 u112 112)⟩,⟨Z917,(R Z2006 u111 111),Z3086,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4043,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),Z2053,(R Z3199 u61 61)⟩,⟨⟨(R u23 Z320 23),Z4150,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u18 Z1299 18),Z2337,Z3560⟩,⟨Z593,(R Z1525 u29 29),Z2654,Z3816⟩,⟨(R u32 Z780 32),Z1881,Z2904,Z3936⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4062 u29 29),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1070 u87 87),Z2109,(R u63 Z3266 63)⟩,⟨⟨Z401,Z4166,Z401,Z401⟩,Z1349,(R Z2378 u112 112),Z3620⟩,⟨Z645,(R u32 (R (R Z1630 u24 24) u31 31) 32),Z2695,Z3849⟩,⟨(R u32 Z797 32),(R u34 Z1916 34),(R (R Z2960 u123 123) u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4108,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1126,(R u107 Z2211 107),Z3325⟩,⟨(R u65 Z446 65),Z1398,Z2488,Z3703⟩,⟨Z671,Z1746,(R (R Z2748 u119 119) u125 125),Z3885⟩,⟨(R u18 Z890 18),Z1962,Z2998,Z3980⟩⟩,⟨⟨⟨Z287,(R Z4134 u112 112),Z287,Z287⟩,(R Z1260 u29 29),(R Z2300 u61 61),Z3467⟩,⟨Z529,Z1440,(R u98 (R u82 Z2586 82) 98),Z3765⟩,⟨Z724,(R u34 Z1810 34),Z2788,Z3913⟩,⟨(R u23 Z934 23),Z2011,(R Z3093 u59 59),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4047,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1010 82),(R Z2063 u112 112),Z3221⟩,⟨⟨Z333,Z4154,Z333,Z333⟩,(R u82 Z1319 82),Z2343,Z3577⟩,⟨(R Z613 u108 108),Z1535,Z2670,Z3828⟩,⟨Z784,Z1888,(R (R Z2910 u119 119) u128 128),Z3940⟩⟩,⟨⟨⟨Z176,Z4083,Z176,Z176⟩,(R u18 Z1081 18),(R u34 Z2122 34),(R u63 Z3270 63)⟩,⟨Z405,(R (R Z1366 u31 31) u59 59),(R u63 Z2390 63),Z3639⟩,⟨Z651,(R u34 (R u1 Z1668 1) 34),Z2700,Z3861⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1936 98),Z2966,(R Z3965 u29 29)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4112,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R (R (R u107 Z2220 107) u108 108) u123 123),Z3335⟩,⟨(R u65 Z452 65),Z1403,Z2513,Z3735⟩,⟨Z703,Z1778,Z2753,Z3897⟩,⟨(R u82 Z903 82),(R Z1982 u55 55),Z3007,(R Z3986 u29 29)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4138 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1271,Z2311,Z3495⟩,⟨(R u107 Z545 107),(R Z1445 u96 96),(R (R Z2616 u55 55) u59 59),Z3787⟩,⟨Z746,(R u98 Z1828 98),Z2795,Z3917⟩,⟨Z953,Z2020,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4053 u29 29),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1023,(R Z2088 u43 43),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R Z347 u87 87),Z4158,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u82 Z1328 82),Z2362,Z3603⟩,⟨(R Z617 u108 108),(R Z1547 u96 96),Z2679,Z3832⟩,⟨(R u32 Z789 32),Z1898,(R (R Z2934 u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4095,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1103 82),(R u34 Z2134 34),(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u1 Z421 1),Z1370,(R u63 Z2402 63),Z3670⟩,⟨Z657,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z2978,(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1229 u87 87) u96 96),Z2236,Z3399⟩,⟨Z497,(R u32 Z1411 32),(R Z2539 u97 97),Z3756⟩,⟨Z716,(R u107 Z1789 107),Z2767,(R Z3902 u29 29)⟩,⟨(R u82 Z910 82),Z1988,Z3016,Z3997⟩⟩,⟨⟨⟨Z309,Z4142,Z309,Z309⟩,Z1282,(R (R Z2325 u111 111) u125 125),Z3524⟩,⟨(R u107 Z554 107),(R u95 Z1485 95),(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨(R Z750 u31 31),(R u98 Z1841 98),Z2805,Z3923⟩,⟨(R Z969 u87 87),Z2029,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z985 18),Z2043,Z3196⟩,⟨⟨(R u23 Z317 23),Z4147,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u18 Z1290 18),Z2331,Z3543⟩,⟨Z565,(R u32 Z1514 32),Z2647,Z3806⟩,⟨(R Z772 u111 111),Z1866,(R (R Z2884 u24 24) u55 55),Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4059 u29 29),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1058,(R u107 Z2102 107),(R u63 Z3235 63)⟩,⟨⟨Z382,Z4163,Z382,Z382⟩,Z1341,Z2375,Z3617⟩,⟨Z633,(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2691,Z3841⟩,⟨(R u32 Z794 32),Z1905,Z2948,Z3957⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4105 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1115 82),(R u98 Z2161 98),Z3321⟩,⟨(R u65 Z437 65),(R Z1391 u123 123),Z2458,Z3689⟩,⟨Z665,(R u98 Z1740 98),Z2733,Z3882⟩,⟨(R u82 (R u65 Z862 65) 82),Z1955,Z2994,Z3977⟩⟩,⟨⟨⟨Z281,Z4131,Z281,Z281⟩,Z1239,Z2276,Z3462⟩,⟨Z512,Z1429,(R u34 (R u18 Z2561 18) 34),Z3762⟩,⟨Z721,Z1799,Z2782,Z3910⟩,⟨(R u23 Z922 23),(R (R Z2008 u111 111) u119 119),Z3087,Z4003⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4044,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),Z2056,(R Z3200 u61 61)⟩,⟨⟨Z328,Z4151,Z328,Z328⟩,(R u18 Z1303 18),Z2339,Z3572⟩,⟨Z594,Z1532,Z2655,Z3823⟩,⟨Z781,Z1882,(R (R Z2906 u119 119) u128 128),Z3937⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4063 u29 29),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1071 u87 87),(R Z2115 u97 97),(R u63 Z3267 63)⟩,⟨⟨Z402,Z4167,Z402,Z402⟩,Z1355,(R Z2379 u112 112),Z3632⟩,⟨Z646,(R u32 (R (R Z1631 u24 24) u31 31) 32),Z2696,Z3854⟩,⟨Z805,(R u34 Z1917 34),(R (R Z2961 u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4109,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u23 Z1141 23),(R (R (R (R u107 Z2217 107) u108 108) u111 111) u123 123),Z3327⟩,⟨(R u65 Z447 65),(R u32 Z1399 32),Z2499,Z3725⟩,⟨Z695,Z1765,(R (R Z2750 u119 119) u125 125),Z3886⟩,⟨(R u18 (R Z900 u2 2) 18),Z1965,Z3001,Z3983⟩⟩,⟨⟨⟨Z288,(R Z4135 u112 112),Z288,Z288⟩,Z1265,(R Z2302 u61 61),Z3488⟩,⟨(R Z536 u43 43),(R Z1441 u96 96),(R u98 (R u82 Z2587 82) 98),Z3773⟩,⟨Z725,(R u34 Z1811 34),Z2789,Z3914⟩,⟨(R u23 Z935 23),Z2013,(R Z3094 u59 59),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1011 82),Z2064,Z3222⟩,⟨⟨Z335,Z4155,Z335,Z335⟩,(R u82 Z1322 82),Z2344,Z3578⟩,⟨(R Z614 u108 108),Z1536,Z2671,Z3829⟩,⟨(R u32 Z785 32),Z1892,(R Z2911 u128 128),Z3942⟩⟩,⟨⟨⟨Z184,Z4088,Z184,Z184⟩,(R u18 Z1083 18),(R u34 Z2125 34),(R u63 (R u32 Z3271 32) 63)⟩,⟨Z406,(R (R Z1367 u31 31) u59 59),(R u63 Z2392 63),Z3641⟩,⟨Z652,(R u34 (R u1 Z1669 1) 34),Z2706,Z3866⟩,⟨(R (R Z828 u96 96) u112 112),(R u98 Z1937 98),Z2968,Z3967⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4113,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R (R (R u107 Z2221 107) u108 108) u111 111) u123 123),Z3337⟩,⟨Z455,Z1404,Z2525,Z3738⟩,⟨Z706,Z1779,Z2755,Z3898⟩,⟨(R u82 Z906 82),(R Z1983 u55 55),Z3010,Z3991⟩⟩,⟨⟨⟨Z300,(R Z4139 u112 112),Z300,Z300⟩,Z1274,Z2320,Z3496⟩,⟨(R u107 Z547 107),(R u95 Z1474 95),(R (R Z2619 u55 55) u59 59),Z3789⟩,⟨(R Z747 u31 31),(R u98 Z1829 98),Z2801,Z3918⟩,⟨Z963,Z2021,(R (R Z3119 u123 123) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4055 u29 29),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u23 Z1027 23),(R u107 Z2091 107),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z349 u87 87),Z4159,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u82 Z1329 82),Z2363,Z3613⟩,⟨Z618,(R Z1548 u96 96),Z2680,Z3833⟩,⟨Z790,(R Z1899 u97 97),(R (R Z2935 u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4097,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1107 82),(R u98 Z2148 98),Z3317⟩,⟨(R u1 Z423 1),(R u95 Z1372 95),Z2446,Z3680⟩,⟨Z659,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),Z2989,Z3973⟩⟩,⟨⟨⟨Z244,Z4127,Z244,Z244⟩,(R (R Z1230 u87 87) u96 96),Z2240,Z3424⟩,⟨Z498,(R u32 Z1412 32),Z2541,Z3758⟩,⟨Z717,(R u107 Z1790 107),Z2768,Z3904⟩,⟨(R u82 Z912 82),Z1991,Z3017,Z3998⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4143,(R u23 Z310 23),(R u23 Z310 23)⟩,Z1283,(R (R Z2326 u111 111) u125 125),Z3536⟩,⟨(R u107 Z556 107),(R u95 Z1487 95),(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨(R u95 Z753 95),(R Z1850 u108 108),Z2859,(R Z3924 u29 29)⟩,⟨Z970,Z2031,(R (R Z3123 u108 108) u128 128),Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
