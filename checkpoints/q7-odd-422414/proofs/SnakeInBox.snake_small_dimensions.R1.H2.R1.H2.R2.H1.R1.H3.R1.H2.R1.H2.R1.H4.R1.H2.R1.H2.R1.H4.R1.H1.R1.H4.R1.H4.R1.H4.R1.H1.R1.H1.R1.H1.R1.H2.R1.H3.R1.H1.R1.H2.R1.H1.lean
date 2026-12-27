import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2400370 : Store4 := (node (node (node (node (node (lf 155655) (lf 3825541129) (lf 16309182611) (lf 3309863)) (node (lf 17043571204103) (lf 132504104607889) (lf 53332555767837) (lf 3482023)) (node (lf 100615985488019) (lf 136902151184553) (lf 1071983720075411622) (lf 117658348077086)) (node (lf 123705863954589) (lf 7047028745) (lf 16443662517) (lf 133053792796736))) (node (node (lf 1543626759) (lf 95668988559498) (lf 48934106488855) (lf 3277117)) (node (lf 10035389090457605750796) (lf 4094107701) (lf 1843423) (lf 83572547584016)) (node (lf 101715094462601) (lf 35738221977629) (lf 9150666052578913616040) (lf 1335397)) (node (lf 123708011454609) (lf 7315497035) (lf 136905573990584) (lf 126458199326806))) (node (node (lf 92919001325703) (lf 1360112928808026126) (lf 66526426882073) (lf 3359055)) (node (lf 14161207443) (lf 100617327796375) (lf 1013431976714698912) (lf 136349106503696)) (node (lf 10537361555) (lf 811075) (lf 1974385) (lf 12214362166)) (node (lf 1384611) (lf 183623408467982) (lf 3227907) (lf 16644874360))) (node (node (lf 13624270987) (lf 62126769446929) (lf 8265118743802991411352) (lf 3440993)) (node (lf 30238650327059) (lf 66524816023593) (lf 1612345848116297766) (lf 136349643374616)) (node (lf 1302559) (lf 1630279) (lf 7852679251) (lf 827450)) (node (lf 100617059377319) (lf 132505178546321) (lf 3522841) (lf 100617059377319)))) (node (node (node (lf 1335431) (lf 11342766217) (lf 7852466261) (lf 3506479)) (node (lf 25840603750407) (lf 8855301943827363070096) (lf 1843421) (lf 3309941)) (node (lf 118208171532423) (lf 9150418326558640242840) (lf 66528037642281) (lf 136350046027806)) (node (lf 106113677910161) (lf 13490512009) (lf 9150688575524852891828) (lf 15033983072))) (node (node (lf 11208302727) (lf 4094009357) (lf 1540278906820018198) (lf 3473729)) (node (lf 7674638256168252850312) (lf 12416622771) (lf 1826975) (lf 10939924496)) (node (lf 7969822190145161576596) (lf 35738222010417) (lf 7181262891) (lf 16107044899)) (node (lf 8265006124671490523280) (lf 14027432139) (lf 876603) (lf 136353804124246))) (node (node (lf 110512261177481) (lf 1071953480082866318) (lf 119311441764505) (lf 3162451)) (node (lf 29139004497941) (lf 101167352037526) (lf 106994141370980030466244642) (lf 10939990040)) (node (lf 711654513434574986) (lf 1859779) (lf 1657386792259289136) (lf 12214640694)) (node (lf 1482921) (lf 7584096337) (lf 3350935) (lf 136354877866086))) (node (node (lf 7453250302387237781643) (lf 106114751783081) (lf 9150593986187708924056) (lf 3539297)) (node (lf 47830836371463) (lf 101717107974297) (lf 128108608643239) (lf 13087506460)) (node (lf 157232243326990) (lf 127008023060679) (lf 134706483585203) (lf 16107044922)) (node (lf 127005875314855) (lf 1080978823225868432) (lf 3440927) (lf 127005875314855)))) (node (node (node (lf 1597579) (lf 15637881001) (lf 14564368595) (lf 3326259)) (node (lf 87420906365063) (lf 133602945179827) (lf 1810589) (lf 3424633)) (node (lf 7896026205551422750854) (lf 4094124059) (lf 132506789404841) (lf 1335354)) (node (lf 106113677893785) (lf 14564270217) (lf 1693419988130267192) (lf 868419))) (node (node (lf 11208417415) (lf 11879686285) (lf 999917878962176150) (lf 3178821)) (node (lf 1812127763) (lf 1499191) (lf 193520556802136) (lf 105562780467216)) (node (lf 1269787) (lf 106115288670369) (lf 16175177901) (lf 16643981347)) (node (lf 417827) (lf 14832771277) (lf 1999068) (lf 131956428636256))) (node (node (lf 2885804043) (lf 35737416622125) (lf 136904298930389) (lf 3424599)) (node (lf 954862087250813074) (lf 66524279136309) (lf 958565) (lf 13087473688)) (node (lf 51131384569877) (lf 1679555) (lf 132507057660081) (lf 131953610063926)) (node (lf 1876149) (lf 53331750395921) (lf 3547567) (lf 133057014022256))) (node (node (lf 112710479093899) (lf 132504104607919) (lf 14967005339) (lf 3457383)) (node (lf 100615582834835) (lf 136902151184567) (lf 131407143526567) (lf 10469851164)) (node (lf 8191075032088930599054) (lf 1035945575395639430) (lf 134156727763122) (lf 13087801408)) (node (lf 127005875298439) (lf 47834460741651) (lf 3178789) (lf 127005875298439)))) (node (node (node (lf 1105927) (lf 58827831894059) (lf 14564368533) (lf 3506487)) (node (lf 96217938911367) (lf 1482805) (lf 123709890863261) (lf 3187075)) (node (lf 10330573028832560971784) (lf 11584825526706189451290) (lf 132506789159081) (lf 1597603)) (node (lf 123708011454621) (lf 7181262859) (lf 136905641238713) (lf 16241942642))) (node (node (lf 1122313) (lf 1433647) (lf 53332287348821) (lf 3293509)) (node (lf 5570453523) (lf 1396146674501730326) (lf 123709890961569) (lf 126453501706256)) (node (lf 32437673615379) (lf 106115221553312) (lf 16175194343) (lf 11677810734)) (node (lf 1466531) (lf 15906480269) (lf 1949918) (lf 1876074))) (node (node (lf 10403029131) (lf 62125695688721) (lf 123709622395033) (lf 3244381)) (node (lf 17044108140551) (lf 66524279136297) (lf 2007269) (lf 15369175064)) (node (lf 990879889489084564) (lf 1876169) (lf 1085498367650955440) (lf 548922)) (node (lf 56628540203047) (lf 123709085556881) (lf 3457297) (lf 56628540203047))) (node (node (lf 918828891648401546) (lf 132503030833297) (lf 122060556288154) (lf 3309929)) (node (lf 118208171548823) (lf 106115288703129) (lf 1071984270166999206) (lf 10603487262)) (node (lf 999886538786652302) (lf 4899528713) (lf 13724904574675183108148) (lf 15369502784)) (node (lf 3825541159) (lf 14295916691) (lf 3309861) (lf 3825541159))))) (node (node (node (node (lf 9518817198302440800262) (lf 7046897705) (lf 1744981) (lf 3326247)) (node (lf 25840603766799) (lf 8855234388183685070992) (lf 53332555702301) (lf 3506545)) (node (lf 118208171532435) (lf 136902151184537) (lf 1908841) (lf 126454441230366)) (node (lf 88521357598865) (lf 14027399367) (lf 16712114389) (lf 136352327729216))) (node (node (lf 2617368583) (lf 1417261) (lf 1540279456911474758) (lf 3350935)) (node (lf 10035389090457605750792) (lf 7852204085) (lf 15101321431) (lf 85771570872336)) (node (lf 119309428072601) (lf 35738221912093) (lf 7315742819) (lf 15436374118)) (node (lf 8264866511433774596240) (lf 6241787981) (lf 136904768684216) (lf 14362165334))) (node (node (lf 110511187370119) (lf 131403519221903) (lf 66526963769417) (lf 3457359)) (node (lf 12013756563) (lf 101167352135846) (lf 1013431976446263456) (lf 85772107743256)) (node (lf 10537361547) (lf 1630403) (lf 1657386792527921232) (lf 13087719478)) (node (lf 1417379) (lf 1712209) (lf 3285391) (lf 15435907174))) (node (node (lf 11476885643) (lf 106114751783085) (lf 9150593986187843240088) (lf 3473761)) (node (lf 47830836371475) (lf 66524816023577) (lf 1612345848116068390) (lf 10940022812)) (node (lf 17044242358287) (lf 5839069255) (lf 7852679219) (lf 1876026)) (node (lf 96218610196615) (lf 132506252353681) (lf 3244315) (lf 96218610196615)))) (node (node (node (lf 1597575) (lf 15637749927) (lf 7852499029) (lf 3522863)) (node (lf 3154370575) (lf 1466419) (lf 1810645) (lf 3342709)) (node (lf 118209782210711) (lf 9150449853405299277976) (lf 108807456308923179341512744) (lf 12214255651)) (node (lf 123705863954577) (lf 14564335817) (lf 2039929) (lf 1597541))) (node (node (lf 10134610055) (lf 7315365933) (lf 122610110881943) (lf 3506497)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 14967038111) (lf 95667175669776)) (node (lf 7969822186296669536392) (lf 175926223011896) (lf 1941613) (lf 16107462768)) (node (lf 1335331) (lf 14832738507) (lf 16443613405) (lf 15369764960))) (node (node (lf 756688309946753158) (lf 1071953480082833550) (lf 123709622509769) (lf 3277139)) (node (lf 46731190542357) (lf 100617260679318) (lf 1035953273856082082) (lf 100065759117336)) (node (lf 1286173) (lf 696397) (lf 132507192107185) (lf 15369420854)) (node (lf 1876137) (lf 6510223377) (lf 3449251) (lf 16107044970))) (node (node (lf 86321394720907) (lf 97318524493969) (lf 14967087315) (lf 3342691)) (node (lf 47832447049751) (lf 136901614297269) (lf 131407277777095) (lf 117658213859356)) (node (lf 88521357615255) (lf 127008023044231) (lf 133605898215603) (lf 16241279034)) (node (lf 100617059360903) (lf 1080987069898653840) (lf 3473695) (lf 100617059360903)))) (node (node (node (lf 1335443) (lf 15637749897) (lf 16443416787) (lf 3359031)) (node (lf 96216999387271) (lf 133602945163411) (lf 15101305045) (lf 3449251)) (node (lf 1253401) (lf 3959840811) (lf 136904835915977) (lf 12885426211)) (node (lf 123705863938201) (lf 15638012041) (lf 1693419988130136120) (lf 1597546))) (node (node (lf 13355901063) (lf 15906250925) (lf 999917878962077846) (lf 3195205)) (node (lf 5570224147) (lf 31339772698647) (lf 193520556802128) (lf 13087408144)) (node (lf 17044376608787) (lf 12953518256) (lf 132507057627309) (lf 16644333688)) (node (lf 811043) (lf 15906513101) (lf 1933532) (lf 133055940280416))) (node (node (lf 5033287691) (lf 35737416622121) (lf 123709622493337) (lf 3473751)) (node (lf 954862087519248530) (lf 35737953558569) (lf 1876195) (lf 117657945423896)) (node (lf 121506840682637) (lf 1745091) (lf 1085498367919587536) (lf 133053121708086)) (node (lf 1026919682631073954) (lf 53331750363153) (lf 3383707) (lf 136355548954736))) (node (node (lf 95118293082253) (lf 132503030849681) (lf 122060556353738) (lf 3506535)) (node (lf 118207768879251) (lf 101717107875993) (lf 127008828350631) (lf 131951865233436)) (node (lf 999887088878043286) (lf 1646665) (lf 133605831098546) (lf 117660629778496)) (node (lf 6715398561535624495238) (lf 12470512450370236071954) (lf 3195173) (lf 6715398561535624495238)))) (node (node (node (lf 1006706695) (lf 96218878664843) (lf 16443482325) (lf 3522871)) (node (lf 711647915559436422) (lf 3825639475) (lf 15101304989) (lf 3219847)) (node (lf 101715094462613) (lf 35738222026805) (lf 136904835670185) (lf 14362001443)) (node (lf 106113677861009) (lf 12175328511995280900106) (lf 136905641107641) (lf 16644595832))) (node (node (lf 9740205152083120300038) (lf 1360113478899417126) (lf 53332287348809) (lf 3342661)) (node (lf 12013707411) (lf 1396146124410372118) (lf 123709890896033) (lf 9664544784)) (node (lf 32437673615371) (lf 581699) (lf 16175194287) (lf 131953073193006)) (node (lf 1859747) (lf 183623811153990) (lf 3162371) (lf 16108003440))) (node (node (lf 13624254603) (lf 62126769446957) (lf 136904298930329) (lf 3293533)) (node (lf 30238650343447) (lf 66524279136281) (lf 1892455) (lf 126454038577176)) (node (lf 990879889489084556) (lf 1745101) (lf 1085497268139327664) (lf 1597498)) (node (lf 88858040197222780681601030) (lf 132505178579089) (lf 3522833) (lf 88858040197222780681601030))) (node (node (lf 918828892453707914) (lf 106114751733905) (lf 120960373571738) (lf 3244397)) (node (lf 100615582834823) (lf 136902151184565) (lf 8781695141208057757862) (lf 100066161770526)) (node (lf 88521357631641) (lf 7047094345) (lf 16712114419) (lf 126456722931776)) (node (lf 2751782921) (lf 16309215443) (lf 3326245) (lf 2751782921))))) (node (node (node (node (lf 1138823) (lf 11879653543) (lf 6241820755) (lf 3359023)) (node (lf 2080514063) (lf 8855301943827497320592) (lf 1567303803253391388) (lf 3539313)) (node (lf 118209782145171) (lf 136901614182553) (lf 66528037642343) (lf 10604068894)) (node (lf 106113677910169) (lf 14564270279) (lf 16712114357) (lf 14362001475))) (node (node (lf 4764852231) (lf 4094009387) (lf 1540279456911474710) (lf 3375425)) (node (lf 114909770817677) (lf 7852236853) (lf 15101321375) (lf 86871082516496)) (node (lf 6789122479188201341064) (lf 11658617006051033448476) (lf 7315742795) (lf 868387)) (node (lf 8265006124671624773784) (lf 7315529805) (lf 942187) (lf 131955757547606))) (node (node (lf 92919001391241) (lf 792729753094504590) (lf 66526963769369) (lf 3490127)) (node (lf 14161240211) (lf 101167352135830) (lf 1013430876934635680) (lf 86871619387416)) (node (lf 10671579283) (lf 1663171) (lf 1657386792527921200) (lf 117659958689846)) (node (lf 1482915) (lf 6510223437) (lf 3293443) (lf 131956831289446))) (node (node (lf 13624369291) (lf 97318524526737) (lf 9150562459341049888920) (lf 3490145)) (node (lf 47832446984211) (lf 94300641405253634983526424) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 157232243359766) (lf 6912925767) (lf 134706483716307) (lf 15435874362)) (node (lf 127005338443943) (lf 1080987069898653896) (lf 3359007) (lf 127005338443943)))) (node (node (node (lf 1204363) (lf 12416589993) (lf 6241820693) (lf 3277107)) (node (lf 87420906365067) (lf 63225878470707) (lf 1810637) (lf 3252619)) (node (lf 118209782145159) (lf 4094124083) (lf 136905372803303) (lf 12215148598)) (node (lf 123708011454623) (lf 15638077641) (lf 66527500640313) (lf 1876163))) (node (node (lf 11208351879) (lf 11879686315) (lf 119311441649815) (lf 3522881)) (node (lf 1812111379) (lf 16443154611) (lf 1843297) (lf 100065222246416)) (node (lf 7969822190145161576584) (lf 175926223011888) (lf 13429720636300764741676) (lf 16241279011)) (node (lf 319523) (lf 15906480331) (lf 16376496348) (lf 126458870415456))) (node (node (lf 1138699) (lf 1071952929991475342) (lf 136903762043081) (lf 3342675)) (node (lf 86321931657363) (lf 1515577) (lf 827491) (lf 10201022488)) (node (lf 33537051025429) (lf 11953940565911115726914) (lf 132507191877809) (lf 126456051843126)) (node (lf 1482925) (lf 7583965201) (lf 3482023) (lf 16241279082))) (node (node (lf 95117487743115) (lf 132503030849705) (lf 14832787659) (lf 3359079)) (node (lf 47832446984199) (lf 106115288719529) (lf 131407277777063) (lf 123155772080156)) (node (lf 88521357582479) (lf 963880284776317062) (lf 134156727894226) (lf 16643981370)) (node (lf 127005875364007) (lf 1080987069898621072) (lf 3490079) (lf 127005875364007)))) (node (node (node (lf 1597587) (lf 8560118009301034123400) (lf 14832836821) (lf 3424567)) (node (lf 96217938927759) (lf 819754100241744018) (lf 123709890928797) (lf 3506553)) (node (lf 10330573028832560988180) (lf 3959840795) (lf 136905372803273) (lf 12886237248)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 1693419987324829752) (lf 16107724912))) (node (node (lf 13356032135) (lf 15906218125) (lf 999917328870719638) (lf 3227973)) (node (lf 3422773267) (lf 1396146674501828646) (lf 193520556769360) (lf 123154966773776)) (node (lf 17044376608779) (lf 12953518240) (lf 15906480301) (lf 11677417518)) (node (lf 1368227) (lf 15906611405) (lf 16376496348) (lf 136354475212896))) (node (node (lf 2885902347) (lf 35737416622097) (lf 136903762026649) (lf 3490135)) (node (lf 1237015) (lf 35737953558553) (lf 1908965) (lf 123155503644696)) (node (lf 720662262378037388) (lf 1679561) (lf 1085498367919587504) (lf 136351656640566)) (node (lf 1368103) (lf 62128917192721) (lf 3293449) (lf 136355683172466))) (node (node (lf 112710479126669) (lf 106114751766673) (lf 999920077649821850) (lf 3539303)) (node (lf 87421443301511) (lf 136901614297257) (lf 131407143297191) (lf 133051376877596)) (node (lf 999887088878043278) (lf 5436416071) (lf 2007157) (lf 123158187999296)) (node (lf 8486285992611741450374) (lf 133605092925651) (lf 3227941) (lf 8486285992611741450374)))) (node (node (node (lf 2617319431) (lf 95669055742114) (lf 14832803989) (lf 3211577)) (node (lf 783705509597364358) (lf 4094074931) (lf 14832803997) (lf 3416479)) (node (lf 119307280507029) (lf 35738222026797) (lf 8855486620552901755048) (lf 14362632278)) (node (lf 123705863905425) (lf 13758980235) (lf 136905574121688) (lf 123159664394326))) (node (node (lf 9740205152083657170950) (lf 1360113478899417102) (lf 66526963769431) (lf 3195211)) (node (lf 10403111059) (lf 101717107957927) (lf 1013431976714764496) (lf 131951059927056)) (node (lf 10404224881745549475850) (lf 614467) (lf 16040911023) (lf 12214288438)) (node (lf 434211) (lf 183623811153934) (lf 3187075) (lf 16241279077))) (node (node (lf 10403045515) (lf 35737416572945) (lf 136903761928345) (lf 3318163)) (node (lf 47830836387863) (lf 35737953542169) (lf 57731273252903) (lf 10201415704)) (node (lf 990878240020267148) (lf 1876181) (lf 1990771) (lf 14362001466)) (node (lf 88859811084653856798556166) (lf 132506252353737) (lf 3424537) (lf 88859811084653856798556166))) (node (node (lf 918828892453732493) (lf 132504104607913) (lf 122059885199514) (lf 3285391)) (node (lf 118207768879239) (lf 136901614280857) (lf 1044962122311188646) (lf 10603675678)) (node (lf 88521357631633) (lf 5436416009) (lf 136905641320661) (lf 12885770304)) (node (lf 3288670217) (lf 14430134419) (lf 3162407) (lf 3288670217))))) (node (node (node (node (lf 1204359) (lf 12416524455) (lf 7852433491) (lf 3457327)) (node (lf 3154255887) (lf 8855301943827497287824) (lf 15101305037) (lf 3277173)) (node (lf 100615985488007) (lf 9150449853405433594024) (lf 66528037642313) (lf 131951999451166)) (node (lf 123705863954585) (lf 15638012103) (lf 136905641074869) (lf 14362894422))) (node (node (lf 2617434119) (lf 4094042157) (lf 1540279456911376406) (lf 3440961)) (node (lf 7674638247921714299016) (lf 7852171285) (lf 1827031) (lf 9663963152)) (node (lf 7969714099905612644488) (lf 1581121) (lf 7181459531) (lf 1335402)) (node (lf 8265006124671624773776) (lf 6241755149) (lf 942139) (lf 133055269191766))) (node (node (lf 110511187435657) (lf 1071953480082866342) (lf 123709622509781) (lf 3539279)) (node (lf 14161436819) (lf 828762948696850582) (lf 1859683) (lf 10200834072)) (node (lf 10671579275) (lf 1728707) (lf 1657386792527724592) (lf 123157516910646)) (node (lf 1417385) (lf 6510223433) (lf 3326211) (lf 133056342933606))) (node (node (lf 13624500363) (lf 132503030849709) (lf 9150593986187843141784) (lf 3514795)) (node (lf 30238650327047) (lf 106115288719541) (lf 131407277777123) (lf 10469457948)) (node (lf 157232243359758) (lf 5839052807) (lf 134706483716275) (lf 868410)) (node (lf 100616656707719) (lf 1008921229187940496) (lf 3408159) (lf 100616656707719)))) (node (node (node (lf 1335435) (lf 15637815465) (lf 7852433429) (lf 3309875)) (node (lf 96216999387275) (lf 92487031319405306755432466) (lf 14832738461) (lf 3375481)) (node (lf 6715326495144419672198) (lf 4094124075) (lf 132506789404873) (lf 475171)) (node (lf 88521223381137) (lf 15638143177) (lf 1693419988130267224) (lf 15436636262))) (node (node (lf 13355835527) (lf 15906218155) (lf 999917878962176198) (lf 3547567)) (node (lf 3422724115) (lf 16443187381) (lf 53332555800657) (lf 9664151568)) (node (lf 7969822190145161560200) (lf 175926222979120) (lf 16175177933) (lf 16241680498)) (node (lf 352291) (lf 13758980237) (lf 1999084) (lf 15033253984))) (node (node (lf 1812062219) (lf 1450033) (lf 119311441666201) (lf 3359063)) (node (lf 99516339658901) (lf 35737953558581) (lf 860261) (lf 105563317338136)) (node (lf 51131384569883) (lf 1646787) (lf 132507057856689) (lf 12214681654)) (node (lf 1876141) (lf 62128917192781) (lf 3514795) (lf 16643981418))) (node (node (lf 95118293049483) (lf 106114751783057) (lf 14832787611) (lf 3424615)) (node (lf 87421443301523) (lf 106115288719513) (lf 131407143526599) (lf 126454307012636)) (node (lf 122606352326799) (lf 1035937878814244998) (lf 134156727894194) (lf 12885450816)) (node (lf 127005338427527) (lf 1728595) (lf 3522847) (lf 127005338427527)))) (node (node (node (lf 873787397950750854) (lf 32438747488267) (lf 16443449557) (lf 3473719)) (node (lf 96217938911371) (lf 1089970077883973778) (lf 15101305037) (lf 3539321)) (node (lf 10330573028832560988168) (lf 3959775259) (lf 136905372803241) (lf 1597475)) (node (lf 123705863938193) (lf 1663051) (lf 136905641238745) (lf 16241279043))) (node (node (lf 7305658333200028598407) (lf 1062946280693907596) (lf 1777753) (lf 3260741)) (node (lf 5570256915) (lf 1396146674501828630) (lf 123710025212113) (lf 15369109520)) (node (lf 32437673631771) (lf 12953452704) (lf 1080994217999302828) (lf 105564793733166)) (node (lf 1400995) (lf 14832738445) (lf 1958111) (lf 868453))) (node (node (lf 9597722763) (lf 62126769446959) (lf 136904298930377) (lf 3539287)) (node (lf 17044108140563) (lf 66524816023607) (lf 1941733) (lf 10201374744)) (node (lf 8117288054694580748428) (lf 1745097) (lf 1085498367919390896) (lf 12885426234)) (node (lf 30239724216359) (lf 132506252353741) (lf 3326217) (lf 30239724216359))) (node (node (lf 918820095555379338) (lf 132504104607917) (lf 122060556353690) (lf 3211625)) (node (lf 100615985504407) (lf 136901614297241) (lf 1071984270166999238) (lf 136349911810076)) (node (lf 999887088878010510) (lf 7047028807) (lf 66528305913909) (lf 12885729344)) (node (lf 3288670247) (lf 16309199059) (lf 3260709) (lf 3288670247)))) (node (node (node (lf 4764803079) (lf 94569476931722) (lf 1761367) (lf 3391803)) (node (lf 44533509398537) (lf 7852171315) (lf 14832738461) (lf 3383707)) (node (lf 119307817394327) (lf 35738222026781) (lf 9150634525732254580904) (lf 15033720928)) (node (lf 123708011454617) (lf 112163810721930) (lf 136905574121656) (lf 15369683030))) (node (node (lf 84122371432583) (lf 1360113478899384334) (lf 53332287348761) (lf 3342667)) (node (lf 12013723795) (lf 101717107957911) (lf 1013431976714764448) (lf 133050571571216)) (node (lf 10671595675) (lf 680003) (lf 131957436235950) (lf 105565330604086)) (node (lf 10773348927599370633250) (lf 183623811121166) (lf 3195139) (lf 16242221170))) (node (node (lf 11476787339) (lf 62126769446953) (lf 9150593986187843240136) (lf 3375457)) (node (lf 47832447000599) (lf 66524816023605) (lf 1612345848116297798) (lf 131951596797976)) (node (lf 990879889489035404) (lf 1026937276964864194) (lf 7852679267) (lf 15033172026)) (node (lf 88859811120682653817520134) (lf 123709085524113) (lf 3490073) (lf 88859811120682653817520134))) (node (node (lf 1171471) (lf 132503030800529) (lf 1810525) (lf 3457393)) (node (lf 118209782161559) (lf 106115288604825) (lf 1071984270166769830) (lf 105563719991326)) (node (lf 106113677910173) (lf 5973286921) (lf 16443662549) (lf 131954281152576)) (node (lf 7046832169) (lf 133605092909203) (lf 3211559) (lf 7046832169))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1cda3ebc3fb085d 0x1ac239bc25904c2 0x1aae39b86ab04ae 0x1cde19d834109bd) (w 0x1f660d681b309c1 0x19b23edc38b06bd 0x1a7c2f2466d8d3e 0x18923eec6250bcb)) (q (w 0x111436f47df8d3e 0x18b23f0c7d30f62 0x173c315462d8ba2 0x1a423f1c5ed065e) (w 0x1f9e31387e58d26 0x17bc2c985d10d2d 0x1fae227835e8fd3 0x19823f6c69f0c09))) (q (q (w 0x12d43f7c6910d26 0x163a3f9c5930fe3 0x179432f47f58a0a 0x164a3fcc1690fef) (w 0x197a348c5cb0d22 0x19b434747fb8d3e 0x19c62e686708ffb 0xb12302c7df0c09)) (q (w 0xea43ed47df859a 0x200632f84b48fff 0x19ea2f7c5d10bdd 0x14b629685f50d1a) (w 0xcba2fac1d90475 0x1a042f5467b84ae 0x75416548038c0e 0x201e0c58176900b)))) (q (q (q (w 0xad2404c10b02f1 0xe2c219480b85ae 0x200c0b3480d8706 0x20461548294901f) (w 0x15c2409c1ed09f1 0x1f740b448158af6 0x1c7400b47dd865a 0x199c33247878f0e)) (q (w 0x190a40cc62b102f 0x9f419c481b8d02 0x207e1ee84c2903b 0x1852322c6670c89) (w 0x1fdc25945cb8b96 0x187e34e861e8c2b 0x1a763b88715002d 0x1c5638f8789002d))) (q (q (w 0x1c463ad8711002d 0x17ec1a685c90c75 0x125c249835e8e3f 0x1e261198336892f) (w 0x11243f548218b66 0x1fae0f682468893 0x8fc303c5cd0c0d 0x13642d748238c52)) (q (w 0x522413c4d7104b 0x11ca414c011002a 0x184a415c345068e 0x1f9c2c9482d8d3e) (w 0x20c64168624905f 0x20ce26b84d90b59 0x17a4328c6930ca1 0x193a41bc427106b))))) (q (q (q (q (w 0x20e6347864f8d3e 0x5a41dc5cb0bd1 0x182a386c7430e1a 0x98c19b45d18ba2) (w 0x1d0e0f682ca8c17 0x1d5241ec48d06bd 0x20fe3a38745087a 0x17b2420c64f0cbd)) (q (w 0xb5c3da45cf8b9e 0x17ca2f6c7470eea 0x18760df861d0d36 0x17dc14785c30c19) (w 0x1e7c38e81d28b87 0x1e7e318834c8e3b 0x17260df85c90bf5 0x5ca2fdc09702e9))) (q (q (w 0x15ec2d040ef81de 0x134c26c856e9087 0x6d40dc82ca908b 0xd0c1a38434908f) (w 0x212e13883329093 0x138a296c52d037d 0x15ec2b7458d8b1a 0x190634f8640909b)) (q (w 0x213e1df869f8cbe 0x155a428c57b0b39 0x9dc19b48538a5e 0x215e41b816890ab) (w 0x21660f6853d09fd 0x1bba42dc1ed0499 0x1daa42ec765063e 0x140237ac6f5063e)))) (q (q (q (w 0x138a42fc3430692 0x1f8c0b448618a0a 0xb9630e82e48fc7 0x18764248847002d) (w 0x55a423c2ab01a5 0x13642b6448f891e 0x200c0b4486389a6 0x6d40fa4803847e)) (q (w 0x2196105855883eb 0x155c2aa838d0a3d 0x1c0c09b86ee90cf 0x13642cf46ef8eca) (w 0xe3c2ac486989aa 0x173433f486b8716 0x21be12a832e90db 0xcaa438c17b02e5))) (q (q (w 0x1a642dd48738c4a 0x6fc00185f110eb 0x8f4302832c90ef 0x16f42dd80028c0b) (w 0x174c30982b68b77 0x174e116821e8b7b 0x21e616a82d70dc1 0x164a43dc06708f9)) (q (w 0xe341f3487d85b6 0xcba43fc5550aae 0x1734314488185ae 0x15d42d845cd8cfe) (w 0x20f6245883c8cff 0x3040b9488388e6 0x221620b85888183 0x20c61958831056d)))))) (q (q (q (q (q (w 0x14da443c47f0cfd 0x14ac2d945518aa2 0x222e28785529113 0x11f2446c41b0b65) (w 0x1922447c345068e 0x224631886498d32 0x1652449c5750b25 0x15643bf48958a06)) (q (w 0x1cec12a86bc912f 0xfec23e46ab8d56 0x19be349866e8e77 0xd7a44cc41506bd) (w 0xd7a20bc4170722 0xd7a223c4470896 0x71c185444b88ae 0x227622085929137))) (q (q (w 0xa1614381c70509 0x7d2143c6070479 0x227e16582c5040e 0x1b2636886c9002d) (w 0x18c2368c5cb056d 0x18c61a6800310ea 0x132a43ac8110669 0x1bc0aa48a18a7a)) (q (w 0x7060e0801682ab 0xcdc19a820d0611 0xf761ee835e8613 0x12fa451c4c70add) (w 0x6fa3ffc4c10ffe 0xe2c25f471f8e3e 0x134c26548a58982 0x72c024835e8997)))) (q (q (q (w 0x72e1ea84b48093 0x10c2341c6670d05 0x106c2b648a787f6 0x12c220dc3f708ee) (w 0x12242d848a9887e 0x10d41c284309157 0x158c2e181be915b 0x20d421245c3853e)) (q (w 0x1fdc25848af82ca 0x4c423f81651163 0xeac23b48b388e6 0x3740b243ab88fa) (w 0x11cc032839e916b 0x20ec0b448b788ee 0x15a42c448b9856e 0x20bc19548bb855a))) (q (q (w 0x12fc0cb83e8905f 0xfa61ad8357097a 0x22f62db850d0ab1 0x109c420c8410969) (w 0x23060c88334917f 0xd7a3ffc5b70ffd 0x1562461c45908a6 0x165412788c58a06)) (q (w 0x112a463c2e3065e 0xf5c1ee444b88a2 0x11463fb84b487bb 0x2141e588c982ce) (w 0x233609b81649197 0x141422287f10b29 0x233e0c181768fe3 0x151a332c6830cc9))))) (q (q (q (q (w 0x4fc0ba46838792 0x234e1e484b291a3 0x235625a869f0775 0xada46bc28b056d) (w 0x23660b2883b9076 0x20d6212883502d1 0x59246dc45102c9 0x23760758837906e)) (q (w 0xce246fc3c70969 0x8140fa48e184f6 0x79c17982c891c7 0x18ee31d834c83cf) (w 0x1fec30948e5878a 0x195633386548c27 0x186a3fdc19d0985 0xcc218461b8c5e))) (q (q (w 0x9f41994033885e 0x23a621b84b091cf 0xb0c162803103e9 0x23b61b2842291d7) (w 0x1a22477c0eb02c9 0xd342bc86390cba 0x23ce28284de91e3 0x23d633086510849)) (q (w 0x167231ac6350699 0x15ec2d648f78a1a 0x147247dc83d11f3 0x3fc23448fd8416) (w 0xd3247fc42f086a 0x1fbc2c746398c72 0xef434f84b29203 0x1a042f581669207)))) (q (q (q (w 0x2141df86438c86 0xfcc448834c920b 0x241e42784b49123 0xada484c0dd117d) (w 0x122c2d6490b81d6 0x16543f3832a8917 0x130420a84c28fcf 0x243e24b85ac921b)) (q (w 0x59a488c2e3105d 0xc41614913810a 0x2ec4234915858a 0x132e0dd84ca8177) (w 0x7ca14bc1b9052d 0x13642c441f3836a 0xdc61a183708b13 0x8721b6c34306d9))) (q (q (w 0x6dc10f421d836e 0xdbe1a1836e843f 0x88214ac1b90529 0x135c29b4221836e) (w 0xe7e1a2839e8a6f 0x148228ec4d50a39 0x135428f452189aa 0x20460dc88108a3f)) (q (w 0x1aaa39dc4a70e75 0x136420b46ab864e 0x211e26c8884882f 0x22822e9c1b70ba5) (w 0x136445d48858376 0x142e267850a9143 0xe6a2bcc4d10af1 0x6c4147433d867a))))))) (q (q (q (q (q (q (w 0x76e0d681da851f 0x77a1cdc33f07e5 0x6b40ee41df835a 0x6ce0d984c883bb) (w 0x79a1f9c4d70aa1 0x6e443a41e781f6 0xd161a287fe8993 0x170a1f4c49507d1)) (q (w 0x1714001449589a2 0x170e2e380028aa3 0xa2dfc5bf0005 0x17c40df40038b82) (w 0x17162f981be8b83 0x6fa2e3c5f7037d 0x18cc1a641bf8bf2 0xd3631b834c8be3))) (q (q (w 0x17622eec6930bb9 0x199c2ef45d98d02 0x176e31785da8bbf 0x17f22f0c62f0bc1) (w 0x1a6c31e45f38d32 0x16fe34d85be8bef 0x17c22e2c69b0b89 0x1a3400145f18d36)) (q (w 0x17e634686348007 0xd322e3c67d0b8d 0x19742ea434d8cfa 0x17f632e865a8bab) (w 0x18e22a8c65d0aa1 0x188c2eb462f8cba 0x180e31186028baf 0x170a308c6230c21)))) (q (q (q (w 0x6d400b45c38c46 0x7160e28016836b 0x5a0ddc1bb002d 0x6dc00b41ab8356) (w 0x6e60dc8016836f 0x5a0e1c1c3002d 0x1c8c00b46238e42 0x18d639780168c67)) (q (w 0x5a31bc72b002d 0x1ccc00b46398dc6 0x196e39380168c7b 0x74a00bc6a9002d) (w 0x3c0e940098012 0x4e00981d2801f 0x6ca0e9c71903a5 0x132a0d9c4cd0682))) (q (q (w 0x134c44243418692 0x197620988a08997 0x6aa0ddc3490375 0x1e2c31141ab8e2e) (w 0x74e3c681d28c47 0x18ca1f9c3b307e5 0x1e6431a46338f1e 0x18de3ca86368c6b)) (q (w 0x18f231cc6e90c71 0x1e4c32d463d8f36 0x5e35980168cb7 0x204224ac1b10929) (w 0x240dc4667857e 0xc7c195467d801e 0x183e2a8860e8d03 0x11cc346c3ad0b65))))) (q (q (q (q (w 0x1a661ce84788d27 0x1a6e2c988390849 0x1aa639c85a90e69 0xada359c18708c9) (w 0x104c2b946e38c36 0x190c1e046e98ade 0x1c6629c85b88e2f 0x5a407480e30b85)) (q (w 0x15f62be88f68e43 0x1302391c86d0a8d 0x12641ec8727832e 0x140c0ea84fe8933) (w 0xf342a3472b86c2 0x190e32183bc8e5f 0xb12399c28b1145 0xb0a39ac2930202))) (q (q (w 0x14bc2d9473989d2 0x4c41f784768f17 0x22ba3c6c8b5084a 0x37c34d478f81ba) (w 0x1e5606f84248d37 0x6d23ccc52b0a85 0xb6c34d47ff805a 0x110406e88348d37)) (q (w 0x20d633f85929023 0x221632788758d1e 0x22862e286770a15 0x5da348c4410d21) (w 0x189446340918122 0x228e2f485e50fca 0xe5c45dc13108f1 0xcbc2e68548918f)))) (q (q (q (w 0x246617788c0922f 0xcd248dc02f0869 0x80c285491d85de 0x12ac07c8430923f) (w 0x127424f835e9243 0x155c1c68554893b 0x248e1408558871b 0xa8e2ca82a30af1)) (q (w 0x24962bf83f50ad9 0x15ba151c2a30b1d 0x842e149278b02 0x861df83bb00a6) (w 0x108c21380b30735 0xe6c010864c9253 0x2ce21184270166 0x247e2c7891f0b25))) (q (q (w 0x17e62fc86590909 0xce232cc4a70b71 0x14c19e492b8502 0x12c2029c3bf0776) (w 0x16ea1ddc32b1032 0x8431f492d809a 0x2ec095402180a6 0x14041c384f880a7)) (q (w 0x23d647a84b08c7f 0x12c2491c5031245 0x18540b2492f88fe 0x235e30d88d69263) (w 0x1302499c0c30589 0xfbc211493587ba 0x24e61cf8478926f 0xcca49dc4a90b71)))))) (q (q (q (q (q (w 0xd40f9493d85e2 0x250629785ac927f 0x24fe27c893f09ed 0xb2c16482a9052d) (w 0x251608381f11287 0xd7a4a3c51506bd 0xce222ac45d08aa 0xec43ed49498606)) (q (w 0x50423b47db882a 0x25361e188bc9297 0x16e24a7c4010ae5 0x206425a49518a7e) (w 0x22ee23f88ba9033 0x12a44a9c4f10b71 0x255e23f85b092ab 0x23e24acc5310b5d))) (q (q (w 0xfdc41e835f0a5e 0x256e107851c91f3 0x257628b850d03e9 0x1e524afc58306bd) (w 0x4d43904795887e 0x19942a3472182ce 0x258e06a816892c3 0x108a32ec65d0b69)) (q (w 0x1fbc25849658c9e 0x96c12f85c88fdf 0x25a6075816892cf 0x10c24b5c0c308ed) (w 0x117a4b6c3ff020a 0x1a224b7c35506b6 0x199425a49718c5e 0x10f425a45438a86)))) (q (q (q (w 0xfe61fc847692e7 0x12d24a5c4011295 0x19942a449019202 0x25de1ea81cb12eb) (w 0x16824bcc10102e5 0x36c45c497b8b0a 0x25fe11985ae92fb 0x25861ea89610395)) (q (w 0x13824bac9750969 0xebc03c44c7898e 0x26062818548875f 0x148e2af85230365) (w 0xeea2afc2e30ea9 0x170a4c1c44505c6 0x17024c2c1390276 0xcaa4c3c25104a6))) (q (q (w 0x214a16ec31b05ba 0x94c0df485387b6 0x3c386498984a2 0x1ab2386c74b0026) (w 0x24386498b8796 0x2636049824a8e1b 0x174e12585d30499 0x92a42bc0dd10ad)) (q (w 0xe7c23e498f84e6 0x1a7c1de49918756 0x118c1ab84669327 0xa8e4b882a288c7) (w 0xce2233c74b0e19 0xcd2386c27b05fe 0x9d419b474b85f2 0x16543fe84e292e3))))) (q (q (q (q (w 0x79412347fd8a0a 0xa7c3448578932b 0x265e41e84768d13 0x17444ccc1d5047d) (w 0x267629585469337 0x219e0e3826710cd 0xa524cfc0bf0371 0x26862b9856d055a)) (q (w 0x10c44d1c38506dd 0xff61fe89a5886a 0x15ca4d3c3fb0ae5 0x26a61fd856d055a) (w 0x15ca4d5c22510ed 0x26a61fd89a9052a 0xcb24d6c1ed0591 0x12440ad49af863e))) (q (q (w 0x26ce1b4835e9363 0x72410382970589 0x1aba4dac94303ea 0x21a43e049b784b2) (w 0x26ee15685ae9373 0x10ca4dec2770665 0xad2219c38f070e 0x268a4dfc625105a)) (q (w 0x268e21a8431005e 0x26d64da802d1285 0x14024e0c05f0441 0x11e24e1c02d005e) (w 0x1e1a4e2c13f0922 0x267a4e3c1070202 0x272616482c3020e 0x272e1af83f7132d)))) (q (q (q (w 0x16ca462c3c31189 0xf3448249cd8a6a 0x1a924e7c6af0dfa 0xefa4e8c0870116) (w 0xf342a449d386ca 0x150e1e4854293ab 0x12d235ac3cd0d69 0x215a4c9c3c91326)) (q (w 0x3ac21249d786ca 0x1c1c09b86f293b3 0x3ac45c47078ed2 0x27761fd856c93b7) (w 0x1efc00780090c69 0x14ac23f85b293bf 0x9a4131867c93c3 0x3c004871093c7))) (q (q (w 0x2640bb49e58ec6 0x51407749e781ea 0x6dc0da824681df 0x27a60e9800f0012) (w 0x924123805d0ffd 0x279600989e48fff 0x1a724f4c01313d1 0x1de4004800f0026)) (q (w 0x7ac07d82ca8d3b 0x219e29d886693d7 0x6da4f6c53b048d 0x14ec125821b0132) (w 0x5da4f6c26713da 0x48e25589210246 0xdb2490c7ef0b25 0x81c12349ef8c7e)))))))) (q (q (q (q (q (q (q (w 0x60c04849f1841a 0x1a7e34f84b493e7 0xb2a446c88d0b11 0x2740bc49f58186) (w 0x25961b2896493ef 0x5da433c53110cd 0x48a4fcc4a5030e 0xf2425a412381ee)) (q (w 0x27f6265856e93f7 0x147a4ffc3cd0fe1 0xf742ac44338866 0x280629c886a8a3f) (w 0x5a501c53d1349 0x281604c8095012e 0x281e17d83010011 0xd024fbc99f13ed))) (q (q (w 0x15ec2d74a098a72 0x16bc1da85369417 0x3044c84a0d8b62 0x2582060c00d0952) (w 0xf7c1af4a0f888a 0xc412543d987b2 0x267c2db80318056 0x16ca508c2c90586)) (q (w 0xe3c47e4a13907a 0xf247ec59f0b42 0xfb201ec37f003a 0x91a1f5c3eb06aa) (w 0xfb62db822f0466 0x2856125805f043d 0x83410381c713e2 0x1516282854493e3)))) (q (q (q (w 0x222643688890a8d 0x1552445c5391115 0x22da50bc50d0a72 0x16a43824a198942) (w 0x52250ec6fd1437 0x16943824a1f80ca 0x288e1ee84bc9443 0x147e51185b70a3d)) (q (w 0x16c2512c4970b61 0xf841af4a27907a 0x1a6e220869a9453 0x1b32515c2f10585) (w 0x168a516c76d0882 0x110436a4a2f85e2 0x10fc3da46d5887a 0x1b4a3dac6d50dc2))) (q (q (w 0xce2518c79d088a 0x28d61348a3385da 0x27d608089f512f1 0x138a51bc0c7052d) (w 0x51c0da44e386ca 0x28c43d44a39828a 0x18743c34a3b8f6a 0x216e29e885a947b)) (q (w 0x28fe3d7843f0db9 0x91a520c2630665 0x2fc14b405f80be 0x92a521c2c90586) (w 0xee403c405f80be 0x5640af85b300b2 0xd54461881e80b3 0x83c105824a80f3))))) (q (q (q (q (w 0x3c009865a82b3 0xc0417d87b9140e 0xd040f289e8940f 0x11842ce4a4589a6) (w 0xd6426c835d09aa 0x292629e85b8948f 0xd7a3a8c3c90ea1 0x111c26145878b0e)) (q (w 0x2936067812e9497 0x26c2527c08b02d1 0xbf452649b1827e 0xd242654a4d88aa) (w 0xfce11983f28997 0x1f5a1d7c05b075d 0x42c4e347d7894e 0x20262558808938f))) (q (q (w 0x1d2a4e2c4a91389 0x1b54518474b8322 0xf60fd803c8dab 0x23420fdc57f0915) (w 0x4c33e448b8952 0x158e2b186888cfb 0x27ca344c53d1329 0x12a407748d181ea)) (q (w 0x219e0e7886681df 0x22da4cac5b71405 0x1c4a248b79056 0x242621f8908928b) (w 0x23f247cc34711f1 0x51406048fd90d2 0x27ce0e88a4c8183 0x14da33ec1d30cf9)))) (q (q (q (w 0x21c1df4a03845e 0x2792518c3650796 0xac48d49e58ec6 0x1400381489237) (w 0x2936033821e8293 0x1a8a528c2e70665 0x135c2aa4a538796 0xac1644a5589aa)) (q (w 0xb240f688fc94af 0x296e03187fe94b3 0x148627c863f0a41 0x24ce080893312f1) (w 0x2976336836510c1 0x444e5883d0d31 0x297e07b81728d33 0x6d2530c4f10add))) (q (q (w 0x201a531c9c903d6 0x14143e74807812a 0x4c31e4a658f86 0x299e3e08009001e) (w 0x1f24f7c9ef0a01 0x1a60348475076e 0x1e1c4e384ab1091 0x104c218407d8016)) (q (w 0x104e2508478876f 0x1c421dcc3b900f5 0x3fc1624475802a 0x29a629885b28f0f) (w 0x2236298888d12b1 0x6ea535c077046d 0x134c004800f0026 0x29be00981b494db)))))) (q (q (q (q (q (w 0x1882538c1d3001e 0x9a419946218b8e 0x29d6282859094e7 0x226253bc3fb0065) (w 0x10c421a8849070a 0x29ee40b89fa94f3 0xb0a016c02d14ad 0x29743474a5783da)) (q (w 0x29f60f489ee94bb 0x2ca53fc3c3077d 0x23a42d140b386ca 0x2a06253836c91d3) (w 0x18e03180670e75 0x1b6400780130d91 0x1c7a36cc6d90012 0x12cc1d382290402))) (q (q (w 0x284051832d065e 0x10e42ec86250cbe 0x232c2f585e50876 0x1cee04283cb1226) (w 0x8041bf84390e3d 0x12d425983a70452 0x284051832d065e 0x17942ec86250cbe)) (q (w 0x2432d40a18bd6 0x8063dc8013001e 0x8a617981e10591 0x6de0098009036d) (w 0x15542ac852f07cd 0x54c052807686ff 0x8842ab85b3046e 0x441a881d30a62)))) (q (q (q (w 0xd7c2978a1280ef 0x1de2c2858300ee 0x54e2d7854f0b3d 0xd464f285a90401) (w 0x8020a9c1530665 0x4c1d3c9df0b4a 0x13642bd858507cf 0xccc13b88e702a6)) (q (w 0x153e2bd859e82a7 0x1c7e2d485a50ed5 0x1d9a3dcc5a90e79 0x1c7e38f87cd0b4e) (w 0x16e2473c5990b5d 0x130a25bc553096e 0x15362db83310a9a 0x153419b84bb0ab5))) (q (q (w 0x16bc2cd85b3096e 0x131225bc15311ce 0x16ac1ee851f0662 0x14bc225859d0b06) (w 0x12dc29881d309ae 0xcc60a982fb0602 0xcc42cc85151449 0x12dc26b853103a6)) (q (w 0xcc60a9830105f6 0x135c33e884d07cd 0xbec180853114da 0x169450343e782a6) (w 0x29b40dc884d13be 0x54c17d830103a6 0x112c41280088897 0xf9c0a9830105f6))))) (q (q (q (q (w 0x112c412800e8897 0x54c17d830107ce 0x16944ee87be8897 0xd742308a6d0402) (w 0xcc41ac84d50b3a 0x112c00984d90606 0xbee0a982fb0602 0x54c2aa859912b1)) (q (w 0xc061f382fb04ee 0xc06180853b0d51 0x902225c22114d5 0x1dac35f8219010e) (w 0x16943b344b78f9a 0x12dc262c5a70977 0x76415c86170c0e 0x1d942d387c6896f))) (q (q (w 0x169c3a944b7896e 0x5e406a84b70e7a 0x12da28fc057096f 0x8e428f82371382) (w 0x51c2aa85390b6e 0x8e40c4817f0896 0x9dc19b855b0762 0x3ac06d86d28763)) (q (w 0x147e24881a2896f 0x8dc41e80110441 0xec428f80a507c2 0x16bc2cc855b066e) (w 0x54c18182f1059a 0x282c13b81cf0662 0xc0411c83e705f6 0x1c52052c3e70b66)))) (q (q (q (w 0x88600780130012 0x1b3437e80dd0eb9 0x1b2c06e8744846f 0x3c00b42fb896e) (w 0x8863d582208603 0xfec1d58a7908ed 0xe3c3eb4331894e 0xe2c3eb43b1870e)) (q (w 0x22c3fc43e78706 0x22c1e044b791a6 0xae22a6c3650a3f 0x1444d5455381d6) (w 0xcda028c23f0476 0x15d439945558312 0x19bc2c8880b09c2 0x5ca2ccc7e50b96))) (q (q (w 0x95c196402b8056 0x185e04588028b37 0x1b4e12a80830fc5 0x16c2308c6110d15) (w 0x13542ce47158922 0x9bc19b459d89b2 0x1d160e6889a8e67 0x1a2a3a9c1ed07d9)) (q (w 0x110c46f468b92ce 0x8f401181de8887 0x9c0ee47ab8476 0x17042f987aa8f7f) (w 0x1f1e04a81748f57 0x18fc28089c306d9 0x18fe286859e8a03 0x2752375c1370dd5))))))) (q (q (q (q (q (q (w 0x1fc125482584c2 0x237e29d85b89137 0xd7a344ca150d11 0xf6c1f084550afa) (w 0xaa4425457d917a 0x151c4f084b2917b 0x18a4315886d102e 0x1d742d487a291cf)) (q (w 0x259e23585709227 0x153c426850d0681 0x270e2f281669383 0x27562f2831502c9) (w 0x5942f4830d0da1 0x275431246d18622 0x1e9e2d387a693bf 0x1d722f9c5f30b81))) (q (q (w 0x128423b49e18f4e 0x16842468454940f 0x114c1ec4a258af6 0x16c2535c4bf0982) (w 0xf243f84a838af6 0x16b41e18798950b 0x1e6621b8575097a 0xd7a543c38d1425)) (q (w 0xed62ab886b076a 0x21ae16c81d70569 0x15e2544c4a902f1 0x31c14a46878d0e) (w 0x2a3625481769517 0x1c02393c3e30e4d 0x10541da470185f6 0x2a3e24b84be876b)))) (q (q (q (w 0x2a462b684010529 0x155c2ac8533128d 0xf6e1ed8a288a67 0x266416445338a66) (w 0x1f7431280d50fda 0xc44cf4947865a 0x7b44d682c300be 0xa442c089668063)) (q (w 0x284602f8a109333 0x210c2a7838f12b5 0x2a0c1c7849c92b7 0x289a24ec8430a9e) (w 0xa444934a278a26 0x222e1f0888a9453 0x16442ca84090af1 0x143c1f085588813))) (q (q (w 0x144c22e85a28a1f 0x10dc4214a9385ee 0x253e149894e952b 0x75454bc0d50591) (w 0x6745354a9982d2 0x954043823c94d7 0x2a7616b832a9537 0x69a54fc2d70dc9)) (q (w 0x183c1474aa18952 0x2a8e04289688c1f 0x2202400c3cb1001 0x1fe425a488184aa) (w 0x38c09a8550954b 0x2a9e0b4816701d2 0xe00185e30279 0xd8c22183c7109d))))) (q (q (q (q (w 0xcec19f8428827b 0x6c405a860e8853 0xb4c12e832e816b 0x193c49b847a8bc7) (w 0x12d446a865f072e 0x3ac41d88ee8c1f 0xc9631083249077 0xa1a310c0830fb9)) (q (w 0x2762143c5eb0652 0xa1c4b4484f8c9e 0xa1e075808b1172 0xd8c21d83c7117d) (w 0x75402a824086c7 0x188612a86209553 0x25ca555c43d0961 0x1af2529c6f714a6))) (q (q (w 0x20c2556c3cb0792 0x1182557c2d501be 0x16842cf8415071e 0x2ac64c987ca88c3) (w 0x157e43c855f0d95 0x107c17d80df0d89 0x1b2e06e8a4e8d8b 0x6de0e9800f036d)) (q (w 0x168243cc4d70b5d 0x8f2559c58505fa 0x221c2584ab5844a 0x18ac3f288170b26) (w 0x9fc33e4ab78c4e 0xa7c05a4ab984f2 0x15d423f89209577 0xd2422a4abd8b66)))) (q (q (q (w 0x16943e84abf8ada 0x16943be4ac18f96 0x16943d747818f02 0x21c30247b38f66) (w 0x20644404ac384aa 0x1c8c2f54ac58796 0xf24473867a8e47 0x231425a4ac784ae)) (q (w 0x1a0e12b8682918b 0x2b2631a85a50cb5 0x3c565c1b50585 0xf243bf4acd8012) (w 0x1a0c33288d2959f 0xb7c11283248ccb 0x21bc196823d05c2 0x142112c62d0ba2))) (q (q (w 0x38407382b30ba2 0xf2425984b70cd2 0x59c295872280a3 0x14423f814f0b66) (w 0x239c16782d3065a 0x95c1e4808b158e 0x3862db8a8680a3 0x39e24184810c75)) (q (w 0xb22159c47f0965 0x110a25bc6691336 0x59c31785e50cbe 0x22c190814f1312) (w 0x892391c4810906 0x2194164422584aa 0x21962db82f304fe 0x1bf2050c2cf0141)))))) (q (q (q (q (q (w 0x284369499b8952 0x3ac4b483cb04aa 0x1c3c3ac87610d5e 0x5844e8873d0ebe) (w 0x2a1e187823c8143 0x181c35d82550c42 0x3ac4b485eb0b52 0x1d3a568c16113a2)) (q (w 0x2845688ad38b52 0x286a56ac9130143 0x2b544cd8ad78952 0x14344744ad58d52) (w 0xb342e4876501ce 0x200c3f181d703b2 0x75e3b087590e1e 0x764259894d0ec9))) (q (q (w 0xca42e4855301ce 0x1da40eb824f04a6 0x1c3c190832300a2 0x3ac1b187610eb2) (w 0x179432f85e90b96 0x2392028c08b12d2 0x39c25884b30872 0x94412982cf0b92)) (q (w 0x197c02887dd0656 0x25a41b185e50c4a 0x1d84373808b01d6 0x1cf437e870f0eb2) (w 0xc3c186828680a3 0x237454a87cc83af 0x15f43e1428786ca 0xa1c3c987cb0f9a)))) (q (q (q (w 0xb3443486f1026e 0x1f74195824f04ae 0x169c2f2862503ae 0x3ac04589690b52) (w 0xb3e56982879436 0x60c0c786a900a2 0x1d1c143875e86c7 0x60c0c786a906c6)) (q (w 0xeea143c91315aa 0x12521b1c43d05ae 0x19442c989d90172 0x17a412882530fca) (w 0xb5c4b487e313b6 0x3ac3b6808b087a 0xcac16b87ce8777 0x75c2d485e50c4a))) (q (q (w 0x75e1dd808b12d2 0x276c36889d510e5 0x75c2f6875f0116 0x172407341d781d6) (w 0x12c417082df04a2 0x189432f832b065a 0x4dc09e81670bca 0x20fc372808b063e)) (q (w 0x1d043a3873d0eaa 0x244c0eb87490e16 0x2b540c78183143a 0x1df20ebc6a9050e) (w 0x75c143c7570b52 0x47c25b84b483af 0x12ec3b54495886e 0x12542d0857b096f))))) (q (q (q (q (w 0x21c1e5825505ee 0x125635486af03ae 0x19141df872111c9 0x185c30484210b9e) (w 0x10e421d808b047e 0x257400585328873 0x10e412782570ed2 0x290c0ea820b13ca)) (q (w 0x16844218ab30b06 0x1aa42db84370b46 0x1d6438782f710d2 0xf1c07344398ec2) (w 0x205c39084b50962 0x7e4172443b8b9e 0xcbc11f83210646 0xb96304862b065a))) (q (q (w 0x290c3b281d509c5 0x210c55985030a1a 0x1d9225dc2f70b46 0x18fc281856d098e) (w 0x21a42bd854f11f2 0x117416481d5096e 0x95c3b484bb023e 0x10e421d867305ca)) (q (w 0xbdc2c582b10226 0x1b9c3b087590e1e 0x60c37e808b031e 0x75c48984950d52) (w 0x145428b8076892b 0x21a42db85a30b42 0xc4439d407785ee 0x1afc39687970f7a)))) (q (q (q (w 0x251c2d3831b1506 0x16c225bc16113a2 0x1dc22e837f0b2e 0x124425b824f0d56) (w 0x58417b85b7034e 0x244c0eb84950d52 0x11ac2468abe80ef 0x1bd454188430af6)) (q (w 0x21a404589470b4e 0x255c258437f85ee 0x179421b865f096f 0x1f440b388430af6) (w 0x10dc25b44bb8e0e 0x1f3417b88430af6 0x1bc225bc5e50cbe 0x12dc263c167026e))) (q (q (w 0x63c04585a70b52 0x12540eb86a900ee 0x1eba03bc49515ae 0x12de3af84958b52) (w 0xc5c4e1407780ee 0x138e19686050c4a 0x19a2286c5ef154d 0xf2c0a584b5044a)) (q (w 0x1c3c0b086af034e 0x12c2112c08b0ec2 0xb2407380d50ff2 0xb3417081d50b92) (w 0xcbc11f83210646 0x190453f4517865a 0x142c32f855906ca 0x165425886770a06))))))))) (q (q (q (q (q (q (q (q (w 0xc8419487230b8a 0x10ec34a813d0b6e 0x95c127843d0116 0x19a2299c25304a2) (w 0x172407384b10a1a 0x14cc19582df1312 0x95c12882530ed2 0x10ec31586090a2e)) (q (w 0x4f4112818f0dce 0x1d643b0843d0116 0x896489876d0e1e 0x14362f58607150d) (w 0x1436286831102cd 0x2744271816113a2 0x16a435d457d82c2 0x8942be82550bdb))) (q (q (w 0x15f635481d700ee 0x138a286c08b0a19 0x1bc2271c50d0116 0x182618f850d8b52) (w 0x24a230bc5a90f9d 0x2624324862f0676 0x133c2c7433b930e 0x4dc18c463f89a2)) (q (w 0x18fc19d81af0362 0xe8c09e86f10902 0xcac25884b505be 0x1f9432886250cbe) (w 0x179c2f485e50c3e 0x169c2d484c7087a 0x138c304808b0c2e 0x1aa4112857d031e)))) (q (q (q (w 0x12dc03b81d71226 0x2a840bd8a1a80ef 0x286a0d8c0771336 0x1dc4cd81b10306) (w 0xb341644077850e 0x6c611f832f03aa 0x251a03bc4a700ed 0x168a0ebc08304aa)) (q (w 0x89621b84af1302 0x56a18ccab50649 0x106405d433b80e6 0xa05dc12d024a) (w 0x18942f2816700aa 0x1f7419680e901c6 0x4c18044198c0a 0xab433e43018012))) (q (q (w 0x188c12a82e4895f 0x5e31c80170356 0x245416480290175 0x10ec31540bb81f6) (w 0x131e53487a48357 0x115402385870b41 0x127c2d8457d93e6 0xbf617e85850afa)) (q (w 0x146c09680090221 0x16842c1835f008e 0x2b22023c4550b46 0xd1c00880151342) (w 0x2b022bec3490016 0x14ac29885878d06 0x14ac2c345e78b66 0xc141d345878a5e))))) (q (q (q (q (w 0x179c2d98587008e 0x17ac4368295102a 0x4c40a0847102ce 0xbf4354808b02c2) (w 0xe9e24888330afa 0xbf4023807502b5 0x584248833b1066 0x1d422a812e808f)) (q (w 0x3340098157008a 0xcec41982fd008e 0xa3431a40478922 0x2407588b9109a) (w 0x29b4009867d001e 0xb3418289e508ce 0xbf41d3833b008e 0x15f424888330142))) (q (q (w 0x244c35480770116 0x146c33e88ea808f 0x28617b88691526 0x4b2146c0cf0249) (w 0x2a4c1c988eb0582 0x168c2d0858306be 0x4b617b886908aa 0x257a182c49f1399)) (q (w 0x2acc2d185a10142 0x28617b886908aa 0x168c421820b1485 0x16606780588677) (w 0x290c00780090369 0x33e43488430676 0x153a19dc67d1599 0xb1416482970416)))) (q (q (q (w 0x7040388157023a 0x21a4067833b03ce 0x492067c49f05ee 0x3c400982c90412) (w 0x290a067c0cf019a 0x71c182812d093a 0x4b617b8869039a 0xb2400480290519)) (q (w 0x2b2a0abc0fb03ce 0x50c0a0828d8372 0xbdc43480ce8283 0x33c17e8058819f) (w 0x4b405081570282 0x16624882f710d2 0x33e38885a90cb5 0x4b60058011002a))) (q (q (w 0x11e03b804700b2 0x188446584211209 0x1ab44c5831f026e 0x1441678ad10dca) (w 0x11c48986a902c2 0x1cec0a784b280a3 0x75c1728321102e 0x1abc37382550796)) (q (w 0xac438787590ec2 0x290a02cc16113a2 0xe3450b88fb03ea 0x16dc0e681c70a62) (w 0x12343c5414190d2 0x28617b81410142 0x2840088015002d 0x1a8c09b81670b9e)))))) (q (q (q (q (q (w 0xdfc12782550d56 0x58408989d100b2 0xbdc158858b0d52 0x2840088474802f) (w 0xb9412782570ed2 0x1b9c04584390876 0x44c38787590ec2 0x1aa400b82b10b16)) (q (w 0x95c0b084ba802f 0x1643c980a080b3 0x93c04585a70b52 0xbdc05d801706fe) (w 0x1aa403b804700a2 0xeec39e40179226 0xcac4ef8830808f 0x16a43e782d70da2))) (q (q (w 0x1aa40238ad301d6 0x2adc19740479226 0x16625785b080a3 0x18b42e885170631) (w 0x9fc2c089e480ef 0x140c2d285590ed6 0x14c42ba858f0ece 0x16cc2d886af0ed2)) (q (w 0x11fc1e183cb0792 0x19a434b84b1096a 0x14416f82e100ee 0x1d843ac870f0b6e) (w 0x6ac19640518116 0x4f421e80510832 0x1c3c3ac87610116 0x17bc4b1886480a3)))) (q (q (q (w 0x14c434b83c313ca 0xa942d985930fe6 0x1b9c19284910532 0x1d6438785330652) (w 0x94421e808b0ec2 0x1abc12b876904a6 0x2aa42a8407784aa 0x35407480e30592)) (q (w 0x17442f7816702d2 0x140c205858e8143 0xf0c1e285590c5e 0x19a434b84b1096a) (w 0xb3416f89890142 0x22c09e843d0b6e 0x23142ca40bb849e 0x189c31587e5102e))) (q (q (w 0x1da403b80bb0656 0x10f4028824f04ae 0x1c3c3ac87610eda 0x138c35440518b6e) (w 0x1aa430b805080ef 0xf1420585f88177 0x15d43f481668283 0xca424885b10622)) (q (w 0x53e045843d0c12 0x102c2118365123d 0xf140738485080a 0x19a434b84b50962) (w 0x17f405086770cae 0xb7c4c485c50b92 0x94412b843d059a 0x286045813d04a6))))) (q (q (q (q (w 0x10ec25a81410961 0xcac417862b102e 0x22c09e843d0142 0x16a439287910f6e) (w 0x14405d8077029e 0x1aa44898017008e 0x11e2db8852802f 0x5e25b84a7002d)) (q (w 0xef2028c5b70a01 0x5c4cd40778a52 0xd040f881ba8143 0x190432780b28177) (w 0xb5c21e85948167 0x50654f86f6827b 0x2ac05480570771 0xd943b2414f8aae))) (q (q (w 0x6ae24885b282af 0x5e05080171435 0x3c00480130c6d 0x5e25480168143) (w 0x75e2b68a8b0add 0x1ac2128c4a70ee5 0xf0c1e5855704f2 0x16a43ab42798b6e)) (q (w 0x5e00b877d002e 0xe6c28580b910d5 0x17c4151864b0cee 0x159c2cf42cf869a) (w 0x1dfc298827885cb 0x8b40db42798792 0xbf609b8166845b 0x11740eb81c90a39)))) (q (q (q (w 0x294421857b0a9e 0x9dc1a843198606 0x644460833705fe 0x22c17e43258e96) (w 0xbf63b387050de2 0xbe41bfc85506a1 0x1bf21c6c33505fe 0xbf42d4873d12d2)) (q (w 0x1f0c51886ba8727 0x1d9451886ae874f 0xe9e1d385a90773 0x244c1c985eb1036) (w 0xe340cd89d1094e 0x20841a84325864a 0x230424882ff0777 0x236a20cc74b0322))) (q (q (w 0x3ac1e4843d026e 0x1f2c3e787050de2 0x22fa21cc7670e9e 0x3ac1b283c9087a) (w 0x1d943b4876d0dfa 0x106421c85a90e7a 0x12a419284a71226 0x1c7c1a083190d52)) (q (w 0x240f94319802e 0x13e2192c5b70a42 0xbfc19c820f040a 0x11ac4d044398b6e) (w 0xc940f98821000e 0xcd418182f90a42 0x16dc21c893f09aa 0xc9630b876c83e7))))))) (q (q (q (q (q (q (w 0x10f419283031085 0x11441c94439886e 0x29b221dc9d1155a 0xcd419b82f904ea) (w 0xe340f9843b0e1a 0x10e425484190d52 0x109c1ba82ce83e7 0x120407589d90852)) (q (w 0x12c4529898b0746 0x194432f863f096a 0x179419287e50b96 0xe4c2a080a50bd2) (w 0x7cc0cd89d10876 0x12a44898439143a 0x1aa400b8419094e 0xc6426d871f0aba))) (q (q (w 0x190403b823c83e7 0x1de334865f0ba2 0x17b435742cf896a 0xe36569873c8633) (w 0xe4e3b482190f95 0x232a0f9c1f3096d 0x1e8c378843d026e 0x1d9c3e787050d76)) (q (w 0xcea214c4a70833 0x1e1a19dc1d30026 0xcca029c0ff00a6 0x10ee00b81f305de) (w 0x119e2c089990b61 0x9dc13e871f06a2 0x10ee00b81f30876 0x21b432f822511a5)))) (q (q (q (w 0x4dc2f585e51196 0x1bc417e842904b2 0x1d9c3e587050d76 0x96421c82ce844b) (w 0x16a43b486af0eba 0x10ec55682250e3e 0x24740c2819b13a2 0x5c17788c10d52)) (q (w 0xa0a00bc4a703e6 0x16ca0f9c1c9039a 0x66c49542258566 0x10a604586fc859f) (w 0x1da221cc1850669 0x5c25b443b936e 0x245407881b4802f 0x1a8a238c2c50586))) (q (q (w 0x1d7223ac6af026e 0x160450644858dd6 0x47c164449d839a 0x12ee23085b0893f) (w 0x9ec13a833b0b0a 0x135649e83350346 0xcd419982810345 0x146e413833a8a2f)) (q (w 0x1142050c7bb0141 0x160e36585338792 0x22c1e481371191 0x161e36186df0d9a) (w 0x161c2cfc5831581 0x9ec28d846713c2 0xcd419981a304ea 0x8e400b8a3b0a2e))))) (q (q (q (q (w 0xd943e24517895a 0x22c2c188570b43 0x145c52384d48b4b 0x13562568239002e) (w 0x145e3b485a90f95 0x5c2c385c58b06 0x3822c3c4ad0472 0x73c13b85310eb6)) (q (w 0x3822f3c3510b52 0x73c13b85310f26 0x28ec2c385e70402 0xbb42568239002e) (w 0x38626a82e705e2 0x12d423f83c9098d 0x59c2f2865f0962 0x38438e808b090a))) (q (q (w 0xb9c17882ed1476 0x12b411c801709aa 0x151a070ca1d094e 0x2ab43f944c784b2) (w 0x13540ca83ba89ab 0x1f4a1ddc5b10aea 0x28ec37087a90b06 0x5c51d83bb095a)) (q (w 0xd421ddc4ad0472 0x12442d983bb0a62 0x13560ca89708777 0x1354298827710fd) (w 0x1db2182c5b7060a 0x129c1dd44d5888a 0xb3417382f105da 0x2a6411f43bb81c2)))) (q (q (q (w 0x8922c1c5d10bde 0x12b41828233155a 0x1b0422286a0844b 0xc1625884b30796) (w 0x16c42c3c5810e3d 0xc142f6c47f0bcf 0x5c14180a50a36 0x19a411284ad0472)) (q (w 0x8961998335032a 0x168c2d9899d0fc1 0x12d4259843708fe 0x89413e820f155a) (w 0x27442c186690d0a 0xcd41998195049e 0x12b411c80170776 0x25da070ca1d01c2))) (q (q (w 0x1b2c12842258a0a 0x19a4182c5ef0507 0x11fc54187808777 0xc2c13c83bb0966) (w 0x8e400b86cf0d3a 0xf2444b451b895a 0x12d22c1c5b70786 0x1e0c22285830776)) (q (w 0x1b3c17a820d0422 0x8462568239002e 0x84428d82af0e29 0x1e02108c0e10dfe) (w 0x11142d887830af6 0xeec25984b508fe 0x1bfc13cc6cf04f2 0x12b411c801701c2)))))) (q (q (q (q (q (w 0xeee2f684b085eb 0x10dc222897b0f05 0xa0c2f2865f0776 0x5c07086ff0d9e) (w 0x84610884ad0472 0x14641af84030bf1 0x1ac413f8583008e 0xf241e583c70efe)) (q (w 0x1de425a84b1078a 0x11e3b887770ede 0x11c128c43f04a1 0x84434e83050cd2) (w 0x1bfc367814b05ea 0x12b411c801701c2 0x52e12884b4808f 0x12b411c801704f1))) (q (q (w 0x179432f83ba8423 0x8e400b86cf0506 0x94607086ff095a 0x1e0c13cc2eb12f5) (w 0x1b3c1288437088a 0x12b411c801701c2 0x160c109814e84a3 0xf2c3bf86b104fe)) (q (w 0x52c2db83c30792 0x179432f82510d3a 0x11c0d282110506 0x5c07086ff0d9e) (w 0x1552023c4ad0472 0x1adc18040e184ea 0x11e25480468297 0x1b320a7c4d50d99)))) (q (q (q (w 0xe6a0d2c6fd0d96 0xf243f040018002 0x84625684b10966 0x77a109c2ed1039) (w 0x2ab4552425183ee 0x1184541427f93a2 0x54c2cf82838af6 0x10fc20f8113095a)) (q (w 0x1c642e242eb85e2 0xbd61938047087e 0x1694180c9bd06a1 0x8e417a88eb0522) (w 0x11fc3f74305887e 0x14c42ba85b3113a 0x10fc192835112b2 0xeec21f85a48777))) (q (q (w 0xc1416682e705ea 0x6ac0d142eb85d6 0xcd419982750466 0x17bc327878c8357) (w 0x15d444e86970d1e 0x223217ac0dd0b62 0xbac38f4305839a 0xeee04589d685d7)) (q (w 0x100e3b285a90f85 0x9f413f44d586ca 0xbac176833304f6 0x269213ec43f01ba) (w 0xd61648435006a 0x11fc0b287f70421 0x15ca175c4730262 0x1556515851b89e2))))) (q (q (q (q (w 0x1f5a172c4e705c9 0x10d2275ca2f09d6 0x160e16484f589ea 0x165c160842d09f9) (w 0x155417289dd09d6 0x146c16142e587f6 0xbae175847c885b 0x572275c4f30869)) (q (w 0xd6c234406f80de 0x146e278834089e7 0x1556082810d0375 0x165e1d5839d1165) (w 0x28f22cfc08b1325 0x2a922d1c94303e2 0x1e942d2c08b0792 0x17b611c853e8b8b))) (q (q (w 0xc9c02385f18b72 0xafc4d389128bf3 0x16e45048a290602 0x284a2fec327008e) (w 0x14c413b855b101a 0x1ea43cd8a670866 0x256213bc0a50f82 0xd441668531157a)) (q (w 0x15d44ac43018602 0x19f4004889e8867 0x17f418082768c13 0x16e45048a290a72) (w 0x22da13bc327008e 0xfec4d381b90b2e 0x20ac489810d020a 0x179432f84b108fe)))) (q (q (q (w 0xd2180c0d5149e 0xc0448985fd87f6 0x282429c827705da 0x9de19380470b72) (w 0x3c0e9800914dd 0x9f413b871e8603 0x185e052832484ef 0xb2213bc277088a)) (q (w 0x153c276828305ca 0x11dc032899e85cb 0x20ac1fd842d05d6 0x12c423f810d01aa) (w 0x171452785e50cbe 0x11c2dc82e501aa 0x1c72216c4ad064e 0xfec2c141ab8356))) (q (q (w 0xa442dc81ab0b07 0x10b416481e9058a 0x6ae1938047095a 0x272c20b83e7014d) (w 0x9d4036806500c2 0xbac2cb842f0ae2 0x134c277855514da 0x16e44d383fb0692)) (q (w 0xafc2e2827f01aa 0xb9c193804701aa 0x1b60d582ed05e2 0x180412082510479) (w 0xe6433485510ba2 0x22c1e4859f096a 0x1e8c06b80d90432 0x1e143d285c50eba)))))))) (q (q (q (q (q (q (q (w 0x249423440d98e36 0x10c421a838509de 0x364128c3fb0433 0x136c0d582f100da) (w 0x9f408984ad0562 0xc9c02385b904ee 0x3664bf8a0c80db 0x1b603682770bf1)) (q (w 0x10c421a838508d1 0x9d62bd88fc8357 0x1d943b489ff0d5d 0xb94192427d8eda) (w 0xc9c02385b9095a 0x9fc178832484ff 0x1b42f884450226 0x1c7c13b8327008e))) (q (q (w 0x9de2d387d480db 0x9fe42383b70b11 0x14a036c06d1439 0x10c416483f50412) (w 0x16a436e405381fe 0xede03683998d9a 0x1b603689190731 0x256c13a849f1291)) (q (w 0x17f21f3c2ef1086 0x10dc029441781fe 0xd1c41e8a8280a7 0xf9c28984e70ada) (w 0xf9e177854f0af6 0xbbc4dc8617064a 0xc9c02385b9076e 0x16a420b8418885b)))) (q (q (q (w 0x10f434f44178b16 0x3fc1984419874e 0x232a234c131090a 0x1064234875d00a6) (w 0x1d8c35789e50796 0x14e45048a29082e 0xbbc03682cf137a 0xc9c02385b9076e)) (q (w 0x3fc2c14053885a 0x14ca167c5b905de 0x244c3e582fd087a 0x66c35742fd8b52) (w 0x1dc12782590672 0x1d741e4843d096a 0xbf43b487670852 0xedc177806d059e))) (q (q (w 0x14c2168327008e 0xb3e12c897680db 0x16e411c806d0a7d 0x14e0298327008e) (w 0x1c7a036c2770ed9 0xf9c2dc405380a6 0x28720a9c2ef02a6 0x66c470405380a6)) (q (w 0xbf6407823c84ef 0xede32083b90eb9 0x24ea1dcca3f0f45 0x51c0ba441794c2) (w 0x7c44e4442d811a 0x41c0484469851a 0x9f613e86cc8123 0xfec0a388630661))))) (q (q (q (q (w 0x27602e809c890b 0x127e00381f513e9 0x5da299c14512f1 0x14fe085849f136a) (w 0x29da2c1c0870d81 0xac43624589894e 0x1f6008807c8b2f 0x143a2e2c53d1025)) (q (w 0x294182450f8a72 0x10b6254842c860b 0xc203cc34f00f1 0x16dc50840318a7a) (w 0x124e24985b08be3 0x14fa2fec4cb1489 0x18fc15144ab8956 0x1f600a807c8547))) (q (q (w 0x1e229fc4a5100d 0x15fc249407986b2 0xed652a83b48927 0x6da30bc3cb0779) (w 0x258435741b7845e 0x964112461f8ed2 0x1d943b686af044b 0xedc40046218ed2)) (q (w 0x7cc52843b78d5e 0x1f2c11287c283e7 0x8962d483250d76 0x185e35780870c2d) (w 0x16a435d80871561 0xfbc03483970c2e 0x244c4478425051a 0x12d432f86410c9e)))) (q (q (q (w 0x3540b6816b020e 0x17e40f482c9155a 0x5fc11c81c7043a 0x28ec19380470312) (w 0x14c39a84ad030a 0x89431040698e3e 0x61451d818903d3 0xe5210ec4ad00a6)) (q (w 0xefc025822586c2 0x140a386990a06 0x1da423482cf010e 0x1cd43b1875b0d5e) (w 0x197c32084ad07d6 0x1a62025caad096a 0xefc01c8147044a 0x21c05184690a06))) (q (q (w 0x1f2c3c9824f059e 0x16a419981cf0d76 0x176c320804b06a2 0xfac25a86690cbe) (w 0x1cd4034821d155a 0x1c7c19380470312 0x14c0c28a3b08c6 0x27fc3e14039895a)) (q (w 0x16a435d87cb0dba 0x96430f404b864a 0x1f2a034c6af0ed2 0x1a42d486bb098e) (w 0x1fcc2ba85af0a56 0x12d4331886d064a 0x62401c82cd155a 0x12b402981851476)))))) (q (q (q (q (q (w 0x1aec1e584188073 0xedc2d483251226 0xc9c02381890e32 0x12b402981851476) (w 0x8740f98038843b 0xe602981890472 0x61401c82f10505 0xe638f8053095a)) (q (w 0x1d9c03485250c2d 0xcf42fb85fe80d3 0xe841b381df042e 0xef41df823f047a) (w 0x9642848961010e 0x16a435d87cb059e 0x1904192891300d2 0x12d4334865f0ba2))) (q (q (w 0xac40f484db155a 0x77e48e8a3a80d3 0xcd20f4c27b1465 0x77c034421785ce) (w 0xd42034c039095a 0x85c03488550426 0x7a41a840698072 0x85c029806901c2)) (q (w 0xb944ad40698072 0x294434833907ce 0x16e401c806905e2 0xc9c02384ad0e3e) (w 0x3406189f68073 0x42c12885f880d3 0x16e42568053030a 0xe419380470e3e)))) (q (q (q (w 0xb1451b803483bf 0xbb443c8608843b 0x26ea10ec27f043a 0xb9c52882c50a96) (w 0x8762dc8305043a 0x87449283fb0355 0x77c0c284ad0682 0x11c01c80530216)) (q (w 0x77c38c8239064e 0x1a20efc327008e 0x107c03e8297000e 0x7cc08582f1058a) (w 0x9d2034c189014a 0xb2403485b905ca 0x6140ef82f1014a 0xc9c02384ad0472))) (q (q (w 0x1a602980390216 0x12ac4da82ed1265 0x4a03ec10b02ee 0x7a417781ab06ba) (w 0x27449980c501c2 0x107c03e89450b46 0x5cc0bb805d042e 0xb430e407d8216)) (q (w 0x5cc0bb805d1266 0xfec48d402d8216 0x5cc0bb805d0c3a 0x86424f405d8216) (w 0x1f42dc805d07fe 0xb417782ed0216 0xe4034802d05e2 0x8e4256804700a6))))) (q (q (q (q (w 0x63425b402d864e 0x11e50e8039805a 0x1aba029c02d0f65 0xb425b40698b4e) (w 0x11cc1498a1e80fb 0x11d204ec57308ee 0x11043c788110106 0x30c05e82ca82ef)) (q (w 0x1941a084f10376 0x11dc239809d0292 0x12241cc817707de 0x67c2dc8913064a) (w 0x1c7c03e81990342 0xa0a01cc039008e 0xbc4434805302a6 0x206c4e940478072))) (q (q (w 0x54e1a3856c80a7 0x1c7c42184b91505 0xe6023803905e2 0x11e261890d08c9) (w 0x24d20bbca2d0eb9 0x1b720efc4bf08a6 0xcd20f4c7a30882 0x20820f9c03905da)) (q (w 0xb425b83510912 0xb601c81f3042e 0x148201cc4890981 0x1d7a0f9c1ed0a7a) (w 0xc210cc75d087a 0xc60f6853d10be 0x8761a1835311fd 0x272112c3fb08e5)))) (q (q (q (w 0x21ea128c3fb0912 0x223c122828d07de 0x5ac0b68107084a 0x78432782c901aa) (w 0x244c1a8865f04d2 0x12dc0c48aad096a 0x29040c681851476 0x25441a08a290e6a)) (q (w 0x51c531416b8e3e 0x9a412181d302ea 0xd04514816b0672 0x290438f85b90e6a) (w 0x12c13e416b92a2 0xb340c68189096e 0xd42025c16b05de 0xb9c176804b0c16))) (q (q (w 0x91a025c95102d6 0x1e9c10c416b942a 0x1b63d9806d087a 0x22fa0b6c2cd05e9) (w 0x1d7c0bac3650792 0x16a40ba87ae83a7 0x7841a841d383a6 0xe641778a410592)) (q (w 0x100c0e980d501ba 0xd045148913143a 0x8643b642438a2e 0x16a421e87ae848f) (w 0x90c12383251226 0x104c52682448487 0x9a40f0813100fe 0xfbc1a888af1022))))))) (q (q (q (q (q (q (w 0x5b406e809d1482 0x244c50e83990912 0x67c0cc8a29064a 0x12c38f82430682) (w 0x16a40f4416d92a2 0x5b40bbc177064a 0x254438f8243033e 0x9a419c404b8096)) (q (w 0x182c51a835082db 0x12c10b89510487 0x6540c4809c8097 0x12d42588aad08fe) (w 0x163c34a8817096e 0xfec4ee85050aea 0x12c1a083250806 0x90a04ec5170e3e))) (q (q (w 0x254404e8243842e 0x278c10a867c813b 0xd0c52083b10712 0x10c415f82c106de) (w 0x269c2c487d710c6 0x1c7c4b68a2907f6 0x10dc4a8804b0682 0x94438f409d813a)) (q (w 0x6340258341042b 0x2544121809d0332 0x1f603e86a88097 0xd040c681990429) (w 0x27603e86a9005a 0x274109821706fd 0x12e02588df0096 0x13bc03285550869)))) (q (q (q (w 0x1224128847708e6 0x1c7c2dc809d87f6 0x6340cc86a9005a 0x27d2109c07d0096) (w 0x42c02e83ff09ea 0x1aa401685b9013a 0x1c7c03e804b0426 0xcdc1f985b2805b)) (q (w 0x84c016849b0982 0xb60258a4900fa 0x872025c3c91201 0x17a02ec34f068e) (w 0x8240fa409d83c2 0x82653d862a83eb 0x16d204ac095119d 0xb8c1cc42138a56))) (q (q (w 0xfbc23f88f4842b 0x1c7a10bc47d08f2 0x10c4489421d87f6 0x29a121c437087a) (w 0x1872053c8e303ea 0x197a0fac145138e 0x11fc258825192ca 0x244c0e9840284eb)) (q (w 0x202406a80f71476 0x2544256809702f2 0xa943458408812f 0xb342c8832b065e) (w 0x13344a182c90aba 0x1f6443088f303aa 0x148c2a2427b8a0a 0x19ac0ed825b09c2))))) (q (q (q (q (w 0xb8416f85c10bfe 0x16542dd85bf0b86 0x1cdc3ec863f0fea 0x1984336886d0fca) (w 0x9f6282865f0cc6 0x1340ba80e901c6 0x87421a417593f6 0xe6407f827b06c2)) (q (w 0x165417181751226 0x3411c82b10a0a 0x197c33686690c5a 0x100c4fd86610fca) (w 0x90a0bac287143a 0x244c1cc80ff043a 0x25c0ba843d088a 0x15c204bc951005a))) (q (q (w 0x9f44fd417587ea 0x74c50e80e901c6 0xac44898239095a 0x35407f82ea81c7) (w 0x287438f83fb132a 0x25440a380650b72 0x10f407140e9812e 0xa1c0a380e91226)) (q (w 0x254404b804d005a 0x253c38f40978806 0xff2074c34101c7 0x3a40674105820a) (w 0x124423b4097812e 0x25e04b851683a7 0xc920aec2ab02b9 0x5ec52f4097812e)))) (q (q (q (w 0x276136809c8487 0x4aa13dc2ad0b61 0x109a13ec3850712 0xd941f080a7152e) (w 0x1f942c982cd074e 0x197c33086410c9e 0x100c354843d0962 0x293c22288b0814f)) (q (w 0x35407f8a1d0732 0x29c48983311012 0x6e42ba806100b6 0x15cc2b6847f1396) (w 0x11dc1d5886308fa 0x3a43548341111e 0x29e13a847880b7 0x12628c80490729))) (q (q (w 0xc2c47585310cb9 0x3dc231804906a2 0xe9c2a68a1d02f2 0x108c1e186531036) (w 0x1a641b883650c1e 0x223c2568061073a 0x20cc1cb86a91452 0xfec48980a708da)) (q (w 0x25c016840307de 0xd42024c3410836 0x124053c1c30382 0x16c1fd8913087a) (w 0x28a4447809701d2 0x25c46f83410e3e 0x107c0a381f48093 0x30c062857280b7)))))) (q (q (q (q (q (w 0xfbc23f8472818b 0x194432f84230962 0x22c0b385e90bca 0x4c40328147143a) (w 0x1242018365019e 0x7d63548913087a 0x19a42f781651439 0x11141cc42758962)) (q (w 0x29e406a80ff04ea 0x194239847f091a 0x269c02d88630372 0x12b40fa805d07f6) (w 0x1c7c1a080c50262 0x12604b88df0092 0x104a02dc5031049 0x15fc0ba405d873a))) (q (q (w 0x5d61ce847281ff 0x7d61a38343085d 0xc2a13ac14507f1 0x6e414682cb01ee) (w 0x6d60e281c1036a 0x208a02ec14700b9 0x22da0e0c67b04ae 0xecc2d9417582ea)) (q (w 0x9fe1308916838b 0x22da141c5970e01 0x1cba146c35b07ee 0x7d44d9429784c2) (w 0x544d042ab8fae 0x199a00ac349068e 0xbfc0b642bf817e 0x1d2c3058a6d02db)))) (q (q (q (w 0xf7c3fd42c18322 0xb3e139850e8593 0x1cca172c7190681 0xf3448b4195832a) (w 0xbd60f7898c85d7 0x1662182c0db149d 0x984175433385ae 0x21413087e285d7)) (q (w 0xcf62ee86268673 0xd0e3e187f10db9 0x1bea0a9c34902a5 0x223a141c2fb0506) (w 0x2140b442fb9052 0xd7604a86a886a7 0xefa1b3c07f0fc5 0x239c197436f8116))) (q (q (w 0x416253810486e3 0x18c21bfc1f90475 0x4521c2c40d015a 0x26aa19ec67b067a) (w 0x2c402a802703f2 0x5a40b3823f047a 0x9e15085ef0ba2 0x1eaa02ac81910dd)) (q (w 0x9c19640b186fe 0x592013c62d065e 0x2b606b8115015a 0x35e31685d10361) (w 0x22720d8c00d14b5 0xb8c2f487e50cfe 0x17a43f2883483f3 0x826104867a847b))))) (q (q (q (q (w 0x102c15383cf11e1 0x164c25a84b10a0e 0x18ac3f288170b2a 0xb8c33d833d0c4e) (w 0xcf61e48906854f 0x198c43682130d05 0xa3a109c3c9096a 0x10921bfc5790c22)) (q (w 0xe2634783ef0c9e 0x20ea1cac2e90589 0xf6426043a1826e 0x171435443a78316) (w 0xf3e40f8a8e876f 0x1c5a1efc52f116d 0x11cc4cb83970262 0x20f413a43e19056))) (q (q (w 0x1a04376427586be 0x16b21f3c7750ebe 0x10fc10b43df87be 0x1440ac84f887d7) (w 0x29ca028c5b70a42 0x14e42ac415985da 0x22c01342ed8a22 0xfd620e80d287e7)) (q (w 0x210a017c02f06d9 0x234c3ce43f988aa 0xb221fec47f0912 0xb26535849708b2) (w 0xffe0e685851419 0x2282204c4a10591 0xe0c01741ff83fe 0x794176824b09f6)))) (q (q (q (w 0x39a017c53b0a22 0x158449442ed8bae 0xe0e3268423080e 0x82203c5a70e79) (w 0x2cc211834b07e2 0x197c2d486410c9e 0x1e7a010c365096a 0x11da059c3d107a6)) (q (w 0x1d5a1a5c473143e 0x8ea1e8c76d05ae 0x7f401d423b84ae 0x7f61c7851c8077) (w 0x18121c7c2350b65 0x1ea1e9c2fd0622 0x11405480ab00ae 0x15e12b84e2808b))) (q (q (w 0x22d203dc8410849 0xfa41f240a983f2 0x4a41c888988157 0xbb401e4129824a) (w 0x28c25984b506f2 0x176440b823f077e 0x18a431587ed0c82 0x248201ec3cb0c4a)) (q (w 0x193c3ca40a38aea 0xbb652786a883f3 0x954041882310dd 0xf961cb88ba8723) (w 0x19f21dac7db0769 0x1ad43d843e984ce 0xbdc52343f1955a 0x161c2d7440d90d2)))))))))) (q (q (q (w 0x1066520833a8827 0x28a20dc5b70cb1 0x106c51d8419059a 0x11fc209841905de) (w 0x209c0ac85af0b66 0x106e235856c8833 0x9a40f0c1e102d5 0x283c36c42698b6e)) (q (w 0x9bc17780a10296 0x27a419d824f04e2 0x127438f40a18b6e 0x284173884b0297) (w 0x106426b852b02b2 0x16ac068806e8143 0x6c438f856f0dd2 0xd040e68011001a))) (q (q (w 0x8bc124816f0346 0x26c30585b704c6 0x98c117824902de 0x18da037c60b0b6e) (w 0x3a431986c9150a 0x7ac124806f011e 0x8bc16682ef057a 0x98c1f685310ea6)) (w 0x16dc20c80a11482 0x6f864a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,163425615864559321056148537350),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(10,16309051574),(11,123160269013145),(16,18943588268311194510422005431646044183),(19,8782530966338704686193726175043598),(21,8191075032088930541703),(22,136354341593271),(23,72846304045474636931391657),(24,1040432681274704047),(25,999917878962176135),(26,69521425950599285541626006),(28,123709957996704),(29,9740205157030922625030),(30,53337301812010431235794183933822902286),(34,4219246330294658387534535309074577),(35,614086269754220192650973413528),(36,74961887318280646809296993),(37,4464634545523873554520),(40,614090803558139192279955792038),(41,1914086472320417806),(42,29319698112935438443733009),(43,508942495980576799),(44,1026941673333424296),(45,1657452763560812561),(46,1013430876196036747),(47,1071953480082833547),(49,133605092581515),(52,9664618512),(54,1117025763528982617),(55,74961665961860862768963681),(59,13023883245182758805518),(60,8892344075503443116185),(61,3579064714901121007638),(62,123158255820974),(72,8191178615430451437703),(74,8191142586083274047633),(75,74962256289212361784475745),(78,8892402600856377434251),(81,9039449585005080805432),(82,16712081601),(83,873797293555400838),(84,66495384582719346110054425),(85,594278322209923965346588983453),(86,86448526675474818955157523),(88,411078048925822023393198867443441444667426),(89,117269494288329120636485649),(90,282270278373146871828672757766),(93,1022417731935420554),(96,10738720915),(98,133605830647955),(103,9799024774),(107,130872972157190267312922638),(108,16376529073),(112,106114483216529),(113,15168102547),(115,123314123386407213708361757),(116,15436538003),(119,87971601784979),(127,133605092925618),(130,1035946124077326470),(145,64987511270063823201181838),(148,4624936620792319960538468557439124),(150,195),(158,113643491624268673533354039),(160,9150404801458388541468),(164,86871888846983),(165,1966261),(167,1116976276981882938),(169,16376553667),(170,6383294111765882896523),(171,126449676247098),(172,106115154436265),(174,8117382642381584810124),(181,1071953480082882726),(182,869290946692645017),(186,122060556353675),(187,136353804386393),(202,106114617417873),(210,10552249262471710720047),(213,614085967522769794793001386134),(217,194621209395299),(218,614076899472173896322188918918),(219,1067478468093370536),(220,873796743799586950),(221,124804368777350),(223,14905419600110310195234),(224,4169256925423617753102),(225,873793445264703622),(226,14765662413),(229,1585329197751664657),(233,122059884830874),(235,1099011914909270196),(237,10846928735012546469894),(238,10847144907794660253702),(239,596756016009306079610210091161),(240,8781474434586324074665),(243,100616656593031),(244,963853891262038105),(249,74962256293718160435437736),(250,122060287959235),(252,15237447501882203758617),(253,16309387477),(254,1080992019110371496),(255,2271889873848535090615370587144226),(256,98967590600810),(260,4169401058205087760431),(264,12987624852550708895836),(265,73752592072844901972713519),(266,83571004416057),(267,67102836166825372690341910),(268,1008923972396064826),(270,1761491),(271,11544125578),(272,1008905284121591904),(274,1094496770007425226),(276,824254950418882710),(278,1026919682966642856),(283,963857191876902935),(285,11142342363015744405542),(286,1292654047455281208),(289,8191178614880561479833),(291,1117015867252219962),(296,1589827299216908370),(308,8228117152219601928361),(314,68916962991246878165950611),(315,869295894494912657),(316,136903694672053),(317,14765433011),(318,7416487435122425118868),(319,4169432579004432842769),(321,963870386419859479),(322,1080969475564880016),(323,1572928),(326,133605562745045),(327,11289920815357093109778),(330,100067639189650),(331,1657386792527601681),(337,7626485626920758319577906935300162),(339,164715609380834053907656073093647085805590),(341,601708682971492773926331384012),(345,193528878342224),(351,12416606359),(352,1022423230030520473),(356,8412728729586524954769),(359,1085494517279613073),(366,1441187618846318617),(370,16175096030),(373,508963936860045329),(374,157241839968278),(378,8781690607368437637255),(381,122058878206108),(382,1771099123350428139534),(384,1026919682631073959),(386,1288059733152096281),(388,9150454355355659141272),(396,1179664),(402,2031736),(408,1094500068206264470),(409,1042418959786412277015595376678),(412,4169256925422543880209),(413,8412544060560386654376),(414,508960090112966670),(416,1884387),(417,569498361717041313238466822200),(418,72241730450702581410390176),(421,8191345276104387821714),(422,14794739153262386675778),(424,12081004712),(425,157232243326993),(430,8191070525190499868718),(433,36573585126071831024336951),(435,5276061569846257901590),(438,117661167575174),(439,1504246260704862239),(440,4169401053807041249328),(447,35365286459710967164330002),(449,15054083459546891345990),(450,16617236399593237087901235419493253126),(452,1697973063901700118),(454,1490998),(455,14765367437),(456,2398328957002448101393),(457,131948911910955),(458,824258249557745814),(460,1245208),(461,1522279351851835410),(463,13691871370),(464,26296313544650701335158813),(467,564568668182832005451393261713),(469,122059885224090),(471,111611974123661),(472,133606300901577),(474,72846562308902719162171568),(475,1044962122311065646),(476,1008923974476578905),(477,3800425643783286415385),(487,72846193360510995777732768),(488,1116998264596930615),(489,19647221500737045271928846),(492,8412728724089973784721),(493,8892357580805304238225),(494,8892357587952331268290),(495,1099010815129518290),(496,564567761414635275583008006158),(498,122052032421915),(499,11806925119054230061112),(500,72846193157825370428661928),(501,67102836166825372622725142),(504,131956428898385),(505,1072086299601892661888882589727),(506,995394484165582994),(508,75264598415563367214678169),(510,1585388579231506518),(511,16712073397),(513,1884262),(515,12214755382),(516,1026944423118971025),(518,1121522216330772663),(521,1933493),(523,9003105609685251973279),(525,1099011914909606109),(532,86865311293455),(534,87971601719435),(537,16174653557),(540,106115221414041),(541,1080943079298834479),(545,193522167455817),(547,8412728726839155589314),(548,8412692696941886718105),(549,584369360253537471239447249034),(552,157786428866640),(554,9187505488733100589209),(560,75264635291046463315312792),(561,1117015867454570648),(563,133605629550773),(564,69822624248208381566926986),(568,7158165463548002771082),(578,1094492917622554763),(581,87971601817742),(583,7563885732483294199948),(585,16309297365),(586,15033172027),(587,1026944424931295426),(588,1013431975707648145),(599,1103507265045233832),(603,1835104),(605,9187577550176100221080),(610,115),(612,869294795654430866),(613,16040878255),(618,15435751495),(625,292766414593712159),(629,69823841904471627846181014),(633,9150593986187239162008),(640,8781690634858845749391),(645,13282160193960348811304),(646,10469466140),(647,1085494517279621265),(651,1966192),(653,16040878247),(655,1504242962169978911),(662,269902968788123804504984715298),(665,999899733328912531),(667,131957301805228),(671,1013406134097330321),(673,508966138500882520),(674,13577348635934797389872),(678,12322888959833321889823),(679,136905507012792),(680,14942159955973048975366),(681,11437373169657520111647),(682,1022435325195247754),(687,1116992773347090489),(689,222109201236019),(700,1675403390463148084),(702,1597622),(705,1116971880478531599),(707,2007221),(708,133605160050823),(710,108203325431494843432378406),(717,1441214007528095791),(718,16711983320),(719,4169401058205691666463),(720,1080990361923018823),(722,4169401058203879596054),(733,14351864145614343323654),(734,1860017436120989718),(736,14315123789751604543522),(737,15089733908562725388294),(739,14794739135668052885538),(740,15089887040847405711394),(741,3449143),(742,3023169),(743,3514655),(744,3547439),(745,1071952929722843274),(746,3318025),(750,3449113),(751,3514649),(752,3547417),(753,1441187618577784849),(754,3383583),(755,1802421),(758,131957436235823),(759,3547423),(760,67404772608979124358602918),(761,10884029392041627942946),(762,11142297321521979711530),(765,8191142586633432547467),(766,8375632554165831827623),(769,3350823),(771,3481903),(773,106114617548960),(777,2892087),(778,157786428899408),(781,3547447),(782,67103315912804819283296390),(790,3547457),(791,14942313105852063088706),(797,15052993570294320398402),(798,1116972981198831736),(799,206716307021912),(800,3383631),(801,360328654200455182),(804,3187027),(807,3383639),(808,3449175),(810,3514711),(813,80273610948714),(818,4169450602750603173935),(823,3449191),(824,3481959),(829,1441214007528063023),(832,1441187618846343197),(835,1801504180029521972),(836,71939609455562242936610982),(837,112736502093620529255030818),(838,14765629643),(840,15532703509395867631641),(841,122060556353741),(844,8966144562597096276107),(845,4464634531228745654297),(852,1425454),(857,614086269569752754112901161119),(869,1288077325338140697),(873,2398328957001978265617),(874,1008923974476701785),(881,1950089428668399638),(887,1035914786183626779),(899,1080950782457413659),(904,80273610948666),(907,333304857412976654),(908,16175128798),(911,242),(915,8892344075504718160017),(917,1071983711954198567),(921,106114617442449),(924,8597223194669492920498),(929,1040432131183337622),(930,1116998273120706712),(933,106115020071065),(936,1080963972637270070),(937,8744797145060078903469),(964,130305081319584),(967,3247018815222519644185),(970,12618009843415447429145),(972,911191879182738430190909456473),(985,16242180192),(986,1117015863091470423),(988,12214689846),(991,10847144907794660253719),(995,8191142586633432547473),(1003,133605160050886),(1007,100617260548153),(1010,3449209),(1011,4464580488581832212536),(1013,8781690611216795689130),(1014,3383599),(1016,36574175471427284195803161),(1017,4464634536726706651192),(1018,13872496542763753201752),(1022,36574175471422335722389542),(1023,71938244396500788295458962),(1026,100617260548135),(1029,11437526296992653131814),(1034,136905506832562),(1035,3514721),(1037,3481935),(1040,120959232483488),(1042,1657386792259166225),(1043,229),(1045,14899970243),(1046,3383607),(1047,4464634531777360658488),(1048,2398346976349900914710),(1049,1876188),(1051,3247018808625449877526),(1052,3088727),(1053,3209985700644520189978),(1054,125359158264002),(1055,9150593984536427307062),(1057,136905506881720),(1058,16309330098),(1060,122060220686486),(1062,136905506963634),(1063,15237406969485557424159),(1064,136905507012824),(1066,132504104575136),(1068,1044962120432017583),(1069,1040432130981970062),(1070,1035913683047817277),(1071,130857387450534),(1075,1117025214175502509),(1078,3481969),(1079,1441187618644942865),(1080,8191070527389791625366),(1082,1855604000876593208),(1083,2028404384168011861222355525255174),(1086,13872496542762075086873),(1088,11806461178466844139537),(1089,8412715212191110332610),(1090,1544855626588028984),(1091,958557),(1092,1914150795495473200),(1093,1085497268072161425),(1096,282280555201983913344918634514),(1097,1693488158186602552),(1098,1693481561116835896),(1101,1071953480082833423),(1102,13872496542762007986201),(1105,710650429112027053534472577049),(1106,1013431976714641568),(1107,1094496769738989718),(1108,1585320401323089945),(1109,1999073),(1110,999917328870744214),(1111,3247018815222519644182),(1115,122060556353740),(1118,1085473625216540847),(1119,3579064714900986707990),(1120,106115221397657),(1121,8412728726838417309849),(1123,122060555247643),(1124,3579064711049407315982),(1125,436897544447148049),(1126,1288061931101593622),(1128,999886538719502471),(1129,193521630584924),(1130,436897547735875654),(1131,1950157048700657686),(1132,2066283061724846440470),(1133,3579064711049407315990),(1135,16175055023),(1142,1540287703315832914),(1143,1288077325875011610),(1144,289712427268365160154757873716),(1147,1121530463808970968),(1148,9187573055923261432008),(1152,4464634540575601393744),(1153,436899746759131150),(1156,3579060207452397232153),(1157,11437373169657520209951),(1159,9003074082841747325122),(1160,4464634531777360658457),(1161,1753174),(1168,4464634536726975152184),(1169,8892402614601480544361),(1170,133605831139541),(1171,133605830860978),(1174,14352192925980401221638),(1175,193528878342232),(1176,3579082725447916797974),(1178,596756016009306079611418329248),(1179,1540347076943732806),(1180,999920077246775434),(1181,1949855),(1182,136902151168176),(1184,134156593627341),(1189,1094496770006950035),(1191,133605830877331),(1193,127008828539047),(1194,127008828088479),(1203,1099011914708263090),(1204,1288077325875011598),(1205,999920077649633427),(1206,8966117537701804040339),(1207,1117015867454570701),(1209,1585333595798167632),(1210,4169432588351825379376),(1214,2066283061724846432270),(1217,4464548965583463874585),(1218,123615100291544634567647238),(1220,122105197422654854925770786),(1223,8892402596457726746766),(1224,122059884806282),(1225,508960090112999438),(1227,8412715212190976065690),(1231,873796744135131270),(1232,1094498968359321746),(1233,8486502191235264069775),(1234,8486502191235264069766),(1235,133605831139506),(1236,1094498968694866066),(1238,1040432681274695830),(1239,1441187618846277661),(1240,87971601817740),(1247,1445686270402904102),(1248,1121529914052772018),(1250,13557293213),(1254,14765629613),(1255,5829819707765664727066),(1257,1504258906229702670),(1260,12617969311018801094687),(1262,134156727894231),(1266,98967590600762),(1267,8191142586633432539271),(1268,71939498793112749145948328),(1269,824256600088977543),(1270,72844938756707060769087634),(1271,8781690634858845749382),(1272,130854300278953),(1276,1013397337601654926),(1277,193521630584920),(1278,9003105614084372316335),(1279,36574175471427282584936465),(1280,1085494518353567920),(1281,131957301805227),(1282,788217355763310608),(1283,123709823795354),(1284,16175194339),(1285,16712098028),(1289,129757674537154),(1292,1013430876531949762),(1294,1294366),(1296,10604142622),(1297,596756016009306079611686912194),(1298,75264598415572713063514265),(1299,9187577555125043757250),(1300,133605830877365),(1301,1121502422369714342),(1302,1116976276444995642),(1308,873790147602374790),(1309,1117015867252736089),(1312,106115221545133),(1316,15503966383),(1317,564568668182809485254904529056),(1319,157233317142550),(1322,132507124932784),(1323,1040432681274720431),(1324,75264635363083714307678358),(1326,13909390029261233643558),(1329,58639691477383589835980938),(1330,1117019159009247337),(1334,124806650757288),(1336,8412526040113757872262),(1338,13872496542763753201720),(1340,68916963067816319242567830),(1341,235852828254296),(1342,71939609680763665520074886),(1343,183632468164622),(1344,122608969900166),(1345,16712098012),(1348,87421510402190),(1350,87971601760398),(1352,9003105606936741445811),(1357,1360122824748253201),(1358,1441218405574606903),(1361,1288077325875011601),(1365,1585333595798208599),(1367,3210026235790281293849),(1369,136903694655641),(1372,8892357563211104788625),(1373,289712426013869455805281026054),(1377,292766964282376209),(1378,36573585108045337215754257),(1379,508960088569348143),(1383,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400370,get4 s2400370 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400370 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x462047c2910729 0xbc452040a18bc2 0x882068c4b700de 0x1ecc068815908ce) (w 0xab452c806e8233 0xb9c08c82c5117a 0x1be037811882b3 0x1614215811f0975)) (q (w 0x564173806f04f2 0xcea08cc2e7066a 0x46406882f1081a 0x344253806f04d2) (w 0xf341df406f80fa 0x34606f842680fb 0x7844f44119887e 0x5be2bd80d882b3))) (q (q (w 0x19ea017c26d005d 0xd9449b41a3937e 0x78634885e88363 0x54608a81510655) (w 0x1b020dbc4d7036d 0xff43d241eb810a 0x18ac3278817084a 0x13b40fe42218c4a)) (q (w 0x210c2a780a50416 0x24ec01682f11456 0x146c2dc41fd8952 0x12a438f884d0417) (w 0x15cc1c4889c845f 0x105c27882638aea 0xa9c3af42699276 0x9be3ac87610ed2)))) (q (q (q (w 0x5dc48980d504d1 0x7f414382e30216 0xc9416280f70732 0x9a638f82c3045e) (w 0xd04131c2630add 0xc940bb82e304d2 0x3dc4898399045e 0xb0c16280d50216)) (q (w 0x9a638f81fd050e 0x81c185820b124d 0x9a438f81fd0952 0x7fa138c1130b16) (w 0x9e620785790d16 0xcbc08a82dd063a 0x15743b387250656 0xab61b982870e3e))) (q (q (w 0x45411382a504f1 0x16a4387832b065e 0x164c31f8595055a 0x193c31685e10d1e) (w 0xa1c38f855d0cae 0x248424a427986e6 0x1c6452486a904de 0x11dc2ba847f0912)) (q (w 0x9e421283ef0ae2 0x134c0dd81470d32 0xb3414384a90aba 0x244c080810704d2) (w 0x7f413882cb0216 0x98c1a084db0e3e 0x9c4165810b1226 0x40613482cd0e3e))))) (q (q (q (q (w 0x18404689c50351 0x2ec51c817902e6 0xd04455840103e2 0x160449381530ae2) (w 0x12a416582070616 0x2ee134871f03fa 0x35408581770201 0x2ee2c581130176)) (q (w 0x12fa080c495048d 0x44e25481870912 0x162c489843d0201 0x25b4019861c8203) (w 0x44c080848507f6 0x3dc254871f086e 0xfec27583408067 0x25541a041a9934e))) (q (q (w 0x15ba131c71f0ae6 0x1a3c2c985750416 0x9a416684a90c9e 0xe6407b82cb0066) (w 0x1ec2105c71f0176 0x15bc2ba89210e32 0x11e40e0847f12a6 0x5cc03f8061030e)) (q (w 0x1aa451c81b502f2 0x7f425481ed03e2 0xb2c0ea858b059a 0x82c21184d501ee) (w 0x98c1a383ef0802 0xb2c01981a91226 0x12a405d839901ee 0x9a438f81fd050e)))) (q (q (q (w 0x197c45483e68067 0x10dc11084250c9e 0x124406a88511226 0xfbc1fd847f0912) (w 0x16c4165853909ce 0xe642dc83410ae2 0xbdc426857b045e 0x9a41668033064a)) (q (w 0xce38f84a903fa 0x53438787590005 0xc4402780bb8036 0x5a40568117022a) (w 0x18b42f785e10656 0x37445784250cae 0x534387800282e7 0x454188804f0036))) (q (q (w 0x5940b480ad022e 0x20bc34b85ef0bc2 0x15d42bd83250b26 0x5cc1f7833f0ae2) (w 0xcc50e871f01ba 0x13418880ba8037 0x5940b48117022a 0x2b416580d50aaa)) (q (w 0x20bc34b85ef0bc2 0xc2c19282070b26 0x15c42ba82af0af6 0x6c48989a707f6) (w 0xcc50e871f050e 0x1ba05dc2cd0732 0xbc4037c02d0942 0xda441e8174829b)))))) (q (q (q (q (q (w 0x7d426983410376 0x129c4b685890fae 0x5e638f89a707f6 0x16741a48a270681) (w 0x5dc426857b10a2 0x53405d843702f2 0x1ce41a040bb8e3e 0x1c7c0a6c54f109a)) (q (w 0xb8c00d41a98176 0xe6448981770037 0x6a40378287064a 0x1aa433d85168383) (w 0x18b4197824f0062 0x10dc2ba85930d2e 0xfec0bc83410ae2 0xa1c17181c1134e))) (q (q (w 0x1c7c0d4832500de 0xb920d4c0bb0732 0x6c48989a7094e 0x6e1cc81a90e3e) (w 0x70621b817902ed 0x70400d806f050d 0x2ec0d489c1064a 0xbdc0a6401b8e3e)) (q (w 0x15c205dc01b0e3e 0x5a0a6c57f07ee 0xe4a0d4c4a114ae 0x706120823f04ae) (w 0x6c0d489530585 0x159450c41f18682 0xd2438f83550b62 0x27341af41fd8912)))) (q (q (q (w 0x12242698349040f 0x20f410341fd83fa 0x402103c4d30692 0xd440fe843702f2) (w 0x5340f882f305d2 0x6c05d83250e3e 0xa9439481fe82f3 0xcbc19585950cf6)) (q (w 0x1d0c31687e50d52 0x12c406a86690cc2 0x11b423f8913042e 0x15c42d883fb08de) (w 0x88c26d84d10aea 0xdcc1a0871902f2 0xd440fe84b7040e 0xbbc14382f305d2))) (q (q (w 0x5340f882cd0036 0x82e38f80bb064a 0x11fc2d88565116d 0x81c1aa820b1242) (w 0xc9416681fd096e 0xba41a881790176 0x5340f8801b05e6 0xd9c12641798e3e)) (q (w 0x70c02f821b049e 0x1d0c4f580d501e2 0x5e42db801703da 0xba4143835103fa) (w 0x7c416682ef05e6 0xcc50e83490682 0x5e638f814d0036 0x27453882670ab1))))) (q (q (q (q (w 0xb0c1e185170a06 0x12d44fd858f08e2 0x221432f868f059a 0x15bc26c85750c9e) (w 0x15cc23585b7068e 0x2ec1928101096e 0x6c00b89eb134e 0x1c7c0bc8a290942)) (q (w 0xd943a1840283e3 0x7c4212842301aa 0x6c25080170202 0x15cc1f780bb064a) (w 0x1c7c0bc89a71226 0x141452e859083e3 0x145c20182cd03aa 0x237c3a182c50596))) (q (q (w 0x15bc2ba80bb064a 0x1c7c0bc89a71226 0xb34402839083fb 0xb41438033143a) (w 0x7c40fe86a90176 0xe442c68422840f 0xfcc0ea86570cea 0x1d84103870f058e)) (q (w 0xc6412a84e30eb2 0x6c0198a1d0592 0xd1c2b784d9064a 0xb4143857307de) (w 0x7c40fe86a90176 0x269c489840306ca 0x12c2103c71f02f2 0x197c0b383c107ca)))) (q (q (q (w 0x194c32785ef1036 0x12dc08084230cae 0xc942018365040e 0x269c489857307de) (w 0x22c05d871f02f2 0x7f43548033143a 0x231c1e0420783e2 0x194c2f7881b02ce)) (q (w 0x13da105c4230cae 0x163c28b85030a72 0x86e32f868f13f6 0xe5c2cf87190a2d) (w 0x17940b3813108f2 0x22c10583610436 0x69c44581c08417 0xb1c09485d103aa))) (q (q (w 0x248425882cd0cd2 0x20f424885ab07ea 0x404105847f091a 0x253c192801b096e) (w 0x15bc26c85751452 0x244c2b983ef068e 0xa1c38f8179134e 0x287404580bb005a)) (q (w 0x7c40fe86a90066 0x1f7c2c94129840e 0x108453f84bc834f 0x191c34b81a7086e) (w 0x1c3c3ac876107e6 0xb2418c825509c6 0x287404581290912 0x15d4192801b0066))))))) (q (q (q (q (q (q (w 0x15cc1a3856f09b2 0x1c7c0bc89a71226 0x1aa405d802d050e 0x7060f880d503fa) (w 0x4a2103c5310a2d 0xb34369831907b2 0x5340198a1d058a 0x15cc1a3856f09b2)) (q (w 0xb4143871f02f2 0x7f435481c10176 0x10dc0d3420b83e2 0x17a424484bd0fca) (w 0xcc50e8a4f0252 0x15bc2ba80bb064a 0x1aa40e0871f02f2 0x4a610581f103fa))) (q (q (w 0x122425e811f0071 0xdb41c383b6823f 0x193c2f7821b149e 0x40402484250cae) (w 0x244c192811f096e 0x40403d40fb81f6 0x17aa08fc913096e 0x145c13083531112)) (q (w 0x12241ec83dd0632 0x4a407d83c3023e 0x7c401682870382 0xc9400d8033143a) (w 0x15d44d3814d0176 0xfbc1a3856f09b2 0x6e38f81790ae6 0xd7a016c14d0e3d)))) (q (q (q (w 0x20ac452802d038a 0xce24488330942 0x213a05dca830e3d 0x143437340fb87de) (w 0x1d4035839e8253 0x1d6254853280d7 0x89204ec53b0139 0x15ec2b6414d894e)) (q (w 0x176243805c82f3 0xbd2082c0070209 0x128401c41a78a7a 0x70652a83b48073) (w 0xe9a0e2c8271425 0x128c52541f1894a 0x7fe26781fe83fb 0xf2055c3570155))) (q (q (w 0x1114153403d810e 0x1262c580488417 0x9d210dc4a70555 0xd6c05542218952) (w 0x7742d2850a8157 0xe6c05c82bb09ba 0xd3430186790c96 0x120c20280e70c5e)) (q (w 0x2aea111c3770962 0x154c48585930046 0x13c4b44023809e 0x2bc1bf40038006) (w 0x45415b829f081e 0x110406f82db10fa 0x1a3c32b861b0bc2 0x4fc43842258c9e))))) (q (q (q (q (w 0x24bc25b422f8952 0x15d411fc8ab0b62 0x4ac21b82418b26 0x98e07a800701a6) (w 0x27140ad806b075d 0x1ae09f849102f6 0x1f9440b81c704c6 0x83419786270c56)) (q (w 0x1aa131c325049e 0x2b1418c406b838e 0xe425b896f008a 0x279c35481c7064a) (w 0x117a022c4370952 0x49c02280330716 0xb407a801b071a 0x2640f18244808b))) (q (q (w 0x1f9440b8240824f 0x1aa444086270c56 0x60c0808319024e 0x1ac0698045030e) (w 0x140e3821f04c6 0xc9416b802d000e 0x81a022c01b071a 0x25bc40b844b0396)) (q (w 0x34c440812b0c56 0x5ec25b81010632 0x1c00281870306 0x1ae11c832501ea) (w 0x34c248838f1361 0x3d4003806b024a 0xd943fe851680d7 0x7540f7840310ce)))) (q (q (q (w 0x4ac22f827d006e 0x8bc4fc80d30202 0x3d4003841f0132 0x10cc2c94037864a) (w 0x4ac0c18437050a 0x5ec4d84099824a 0x189c3f2809901a6 0x1ac1278231065e)) (q (w 0xc1c1a880370d52 0x1c193841f008a 0xc9416b802d01ea 0x145a01bc01b071a) (w 0x243c4a084b70396 0x1f9441e85930aea 0x11631588170c4e 0x1ae21b81130201))) (q (q (w 0x1aa413089ed0a2d 0x14d40228881065e 0xc641a881cf06be 0xa4021803f0082) (w 0x2c0168007006e 0x1ac00d838d05ae 0x16d2014c41f064a 0x2c41e871f0b02)) (q (w 0x61c01c403783a2 0x27f414487fe807f 0x12dc10986a9012a 0xecc1d68479007e) (w 0xd7c4a08517006e 0x1c19384a9107a 0x7440e480f50016 0x73410f871f0b02)))))) (q (q (q (q (q (w 0xd940ff4037800a 0x108c2ca83230e1e 0x1f94195832f0d02 0x197c330862d0c9e) (w 0x2714094823f0cd2 0x1429b8541073e 0xa640e6841f00d6 0xdcc1aa871f0b02)) (q (w 0x10e31785628083 0xfbc01b80410825 0x1ac01485810ae2 0x1c7c192802d05ae) (w 0xa600d838d083e 0x15ec47c845d11ed 0xfe42468212806f 0x1aa40058209059a))) (q (q (w 0xdc28b84a91492 0x15ec2b8884d0682 0x44a01bc71f108a 0x289c428404188b6) (w 0x12dc01b8045886e 0x15ec42283410082 0x2c38f8029109a 0x193c32f823e8053)) (q (w 0xe6421f8795006f 0x1c7c1f7857b071a 0x10445584b68083 0xa438f857b0ae2) (w 0x178c2e340418036 0x1d84147862d0c1a 0xc84191831f0d2e 0x15d4094889d105e)))) (q (q (q (w 0x15c40d680b9027e 0xfbc15c82b708ee 0x7c4212882d0632 0x1224419888510ea) (w 0x37c254871f0aba 0x6c1c6839905aa 0x5dc005802d064a 0xb620f80290082)) (q (w 0x11dc0a8813f0251 0xfbc23f862d0bc2 0x227434d89210d2e 0x1ae16a80df0952) (w 0x186c195830d056d 0x109432b82250c5a 0x1ac2ba857107de 0xc940bb802d096e))) (q (q (w 0xe6406f82d50082 0x107c38f855d0052 0x18ba014c01b071a 0x102c1bd81bf0eb2) (w 0x7dc186829d0746 0x18fc2c98595035a 0x1a3c15c82b70962 0x195c327861b0cbe)) (q (w 0x12b420f811f084a 0x1702016c227087a 0x1c3c3888041925a 0x1c94020865a80d7) (w 0xc62020c06b0b52 0x12a412e825306ba 0x2714030817080d7 0x1c44094814302f6))))) (q (q (q (q (w 0x186254831b0642 0x2663db85a90ec1 0x18b4195802d065d 0x10f416b84250cae) (w 0x1e442d48758805b 0xe8c20588f08173 0x164c25884b506ea 0x193c3f288170846)) (q (w 0x10f431286270c56 0x89c035804081a7 0x1574069832b065e 0x10605c80990e3e) (w 0x13f42e1804d0375 0x140c1d184030c76 0x75426e836106ea 0x108c2ca84b1096a))) (q (q (w 0x193c3f28817056a 0x18ac2bb829f105a 0xcac41786250c4e 0xe6402081bd00c2) (w 0x35406f80e501da 0x1c7c1f78401005a 0x10f416b80b90132 0x4a418f87108083)) (q (w 0x5d423b813f028a 0x15d4417892108fe 0x1c7c21e80410ae2 0xc9416b80290952) (w 0x29a020c01b071a 0x281c0ba8581028a 0x1224415871f0ae2 0xcc01f404d8952)))) (q (q (q (w 0x2214212403f830e 0xe640bb80df00c3 0x122402683ef007e 0xc9416b8041096e) (w 0xa400d838d083e 0x85c2368a82807f 0x115425b839901be 0x144c428843708ae)) (q (w 0x6ec0a3869906aa 0x21142b883410802 0xfc426857b002a 0x6c1c6871f0052) (w 0xdec02140298952 0x1a6c2ca82b70816 0xe8c05d832505b6 0x1a3c25884b508fe))) (q (q (w 0x195c327861b0cbe 0x37c05c80990f2a 0xfe21f801b071a 0x4641bc80af1121) (w 0x193c08b8115056e 0x1a5c34785e10c36 0x24842c983a3080a 0x15c416d85750fe6)) (q (w 0x26438f855d064a 0x6c1c680df0172 0x2054020c3ef087e 0xfe38f803f07de) (w 0x2ec00a88451449 0x10e00d871f0606 0xa1c01f84390731 0x1e242d7404d8052)))))))) (q (q (q (q (q (q (q (w 0xbe449083510aea 0x11fc02682cd05fe 0x10c192843d030a 0xa4143803f0732) (w 0xbfc17c8350809b 0x134410833500d7 0xe640148287030a 0xcc01c403f807e)) (q (w 0xfc25b818d0067 0x242a014c029050e 0x195c11283150c36 0x157402089d90f1e) (w 0x287400d838d0e3e 0x36201fc58b0052 0x215419b847f0146 0xfc1cc806b1042))) (q (q (w 0x1361668033096e 0x1c7c052816f066d 0xc9421e804c80d7 0x13601984b700d6) (w 0x16c4237846d042d 0x1ae21e871f0ae2 0x15ec05d804308c1 0xb6c01f40438e3e)) (q (w 0x1360268334807f 0x1aa051c43d1241 0xc94051857512ce 0xa450e80eb0e3e) (w 0x12dc23f801b071a 0xfaa035c2cd0912 0xe64237846d08d6 0x1ac2bd83030ae2)))) (q (q (q (w 0xa450e80eb0e3e 0x122425b801b071a 0x137404181dc80d7 0x180415d858f0632) (w 0x154405a85750336 0xb4416c85710732 0x1c3c1f78041004a 0x109c09a81330046)) (q (w 0x23bc4b488cd13b2 0x17bc30d864f0fca 0x12c4334865f0cc2 0x1ac0218325087a) (w 0x122424884b70252 0x107c38f855d08fe 0x287407580b9009a 0x8e00d838d0052))) (q (q (w 0x164c10180010445 0x12d424080b30c92 0x163c4ec84270962 0x1f942e586510cbe) (w 0x4a455185e90bca 0x15740cd81910632 0x3ac05c80990e3e 0xfc1c64001887a)) (q (w 0x2ec192843d0036 0x16ec059403f8046 0x12c425a80810902 0x1c3c2f7865f12d2) (w 0x4d409986570c9e 0x3ac4578425026e 0x15c42ba80008083 0xc64094804107de))))) (q (q (q (q (w 0xfc1cc819b0322 0xe34026871f087a 0x287405c80990036 0x8c05d83250052) (w 0x2a8c2ba81e08003 0xa450e871f0ae2 0xe6416d81a10632 0x13400084b7033e)) (q (w 0xe3401180bb064a 0x4dc112403f8036 0xfc1f788af084a 0x6641cc81770252) (w 0xc9400084b7033e 0x287407580230176 0x157400d804d071a 0x6014841f0e3e))) (q (q (w 0x145a011c44102e5 0x18421b8a230672 0x8c1cc819d0632 0x128424480331066) (w 0xfbc1fb802d096e 0x2874075871f068e 0x6c1c682d70052 0x22da016c001050e)) (q (w 0x122423984bd0752 0xb421b81010942 0xa7443b4033883e 0x2dc0278025035a) (w 0x2764213822703ee 0x23bc4b482b9056e 0x17bc30d864f065e 0x164c34b868f0c5a)))) (q (q (q (w 0x15c42ba8033105e 0x26438f82d7005a 0x3ac00082870172 0x6c1c68029143a) (w 0x3ac01b84248003 0xfbc022871f0af6 0x5442285710682 0x4192884d0af6)) (q (w 0x6c38f838d143a 0x16dc45b40018052 0x962508a22802b 0x6ea014c36b0375) (w 0x265c441839d017a 0x10c41a083690436 0x269c2c487d703ea 0x211407f84a707f6))) (q (q (w 0xb638f80011226 0xa2019c24f1135 0x12141988435028a 0x52014c3fb094e) (w 0x561fd814d0d1a 0x12dc1cc82db1241 0x11fc24684890892 0x15d41c685b9002a)) (q (w 0xb42b88349086e 0x211425383fb134e 0x1c7c00d80011226 0xfec40a8324802b) (w 0x5438f80011226 0xf5c2088a18802b 0x12844158833126a 0x24f4037401b8072)))))) (q (q (q (q (q (w 0x1bc0b7871e805b 0x294037402d805a 0xb8c3b6402d805a 0x64430540378d9a) (w 0x1c006809a8073 0x1061e8873c807f 0x27fa021c2e30fe1 0x9841b8404585b6)) (q (w 0xd042fe8688809b 0xfa2030c1c70b6e 0x20b443a406b84da 0x132037c80b05ae) (w 0x6c42b6404d87aa 0x7045008a090eca 0x193c1978681049e 0x4a4334865f0c5a))) (q (q (w 0xe6448984911152 0x11742268287096e 0x122442882cd086e 0x1c7c2a7857b014a) (w 0x20628a834f08fe 0x54c04dc8271079 0x1c7c04080a78af6 0x2ce053871e815f)) (q (w 0x1343548a050489 0xa4c15e82870cf6 0x3741c68a1d005a 0x18b432784250f2a) (w 0x10fc45486690cbe 0x29e2026c2cd002a 0xafc026891307f6 0x145c00a835908fe)))) (q (q (q (w 0xd54501857b01b2 0x122425b80af0166 0x1182026c71f1416 0x12242bd854f0762) (w 0x9640708318816f 0x2b1c2a38a1d050e 0x292435483c90d96 0x21b438f8a0b0a56)) (q (w 0x22a433486630bde 0x5e453c83411226 0xb3415f804d07de 0xd6423f8399016e) (w 0xd5405785370a2e 0x122425b80150166 0x5e2026c71f1416 0xa5428984010682))) (q (q (w 0x11741fc82f710a2 0x2bc00a83ff009a 0xd641aa857b02a6 0x2a42026c71f0166) (w 0x2be38f80150682 0x19a411b86e30e79 0x234c166845d057a 0x1da42a7885109fe)) (q (w 0xa2c3af80810a26 0x5424480a70952 0x13425385b708fe 0x244c1b081570e3e) (w 0x1da2059c04d094e 0x144c05740b78792 0xfe44288ab305ee 0xf2448486cd08ba))))) (q (q (q (q (w 0x1d7c04086fd0ed2 0x122424680a70952 0x13425389130166 0x1c7c2bd87630eb6) (w 0x115406e8398815f 0xf2409b88511262 0x1ebc3e581290a26 0x12a40408341143a)) (q (w 0x1224248848d014e 0x15ec0a9841b09a6 0x134253891308fe 0x2a0c05785a90e3e) (w 0x9444fd404d8e3e 0x10f42c489128103 0xf8c05540a7886e 0x12640fe844707b2))) (q (q (w 0x2be32383be8157 0xc22059c28b0029 0x230c08940bd805a 0x21402985ea81a7) (w 0xe12029c3530796 0x250449c40d986fa 0x12a4015848a81c3 0x20c013402b827e)) (q (w 0x20cc02c408384aa 0x1f244b987ac80b3 0x95c4ba40e58f42 0x3d636a891081db) (w 0xcc401481451351 0x1aec130877c81ff 0x40c0a381ba8227 0xfec07f83ab0212)))) (q (q (q (w 0xa5207fc4d3094e 0x62c3e3410382ba 0x2ae0cb80aa8213 0x128403c849703bd) (w 0xb8c222805480f3 0xd9421e842680ab 0xe5c23f89028233 0x11ca08fc47d08ee)) (q (w 0x17941cb865f0566 0x47c09881670c86 0x4961d2852c823f 0xae2093c53b131d) (w 0x1104068412b85b6 0x4ce154874281a3 0x87c0e180f10e89 0xa440354135805a))) (q (q (w 0xa1a035ca570062 0xc0b24145805a 0x5364d3871e8007 0x5461b283cb117d) (w 0x281a0a9c5391275 0x9ec14a80c3018e 0xf3a0abc0150912 0x6e24484a10036)) (q (w 0x7120aec4d9095d 0x281a0b7c3550a5e 0x15cc38f41718912 0x1284244882a82e7) (w 0x5e60a385fa82ef 0x1f2a0bdc5b70fd5 0x18541a9418d94ca 0x62435741998796))))))) (q (q (q (q (q (q (w 0x1c7a0cfc429010e 0x15b438f41a18522 0x6f62b8871e8363 0x1c7a0dfc5670e3d) (w 0x159438f41c18ad6 0x73e1fb871e838b 0x1c7a0e8c5690e3d 0x124c38f41dd8526)) (q (w 0x786492871e83bf 0x1c7a0f1c1fb0e3d 0x252c38f41ef8fae 0x7d64d4871e83e3) (w 0x1c7a0fbc9dd0e3d 0x268438f41fb9416 0x18e031871e83fb 0x1c7a0ffc3310e3d))) (q (q (w 0x28a438f42039086 0x75e0eb871e840f 0x1c7a036c55d00d9 0xa3438f40c5818a) (w 0x85e199871e8427 0x1c7a10dc41b0e3d 0x29c38f40298052 0x87e453871e814f)) (q (w 0x1c7a07fc0ff0e3d 0x23c38f406b80d6 0x88e1e488d4811f 0x1142112c35509e5) (w 0x6c2113c6cb087e 0x404480423187de 0xad211bc325096e 0x3a11cc2b70f7e)))) (q (q (q (w 0x7fa007c2f905fe 0x7d40a680c5017e 0x209c0bb8408817f 0x5413d829483eb) (w 0x1c40c8848e847f 0x50c41380110892 0x140878111023a 0x4844604011805a)) (q (w 0x1c60168005021e 0x1c40978155001d 0xb4002810f0322 0x2302007c8270022) (w 0x14087800f0236 0x2aa007c143005a 0x209c1a24011904e 0x4e413801280e3))) (q (q (w 0x220a004c8270011 0x209c1ec40ab904e 0x44641389e8821f 0x2ae208dc82703fd) (w 0x209c1ed411d904e 0x4be41383e08243 0x10220aac8270441 0x209c11641ff904e)) (q (w 0x56641381588443 0xa2116c8270601 0x209c0124029904e 0x34e41380d2804b) (w 0x6a03cc82700f1 0x209c035401b904e 0x2fe41380be80d7 0x45a095c0df0255))))) (q (q (q (q (w 0x3661d1811501b2 0x17bc197803302d1 0x4842ab40338c5a 0x4625180108483) (w 0x6aa122c10f0979 0xada0d5c431082a 0x2aa128c5cb0166 0x30c1b581b900ca)) (q (w 0x87408d88ad086a 0x1962538849002a 0x232212cc4a1096d 0x9763e486ef087a) (w 0x190432f89730649 0x9764e9825c84c3 0xd9409b8021106d 0x1abc35386a3087a))) (q (q (w 0x97404281eb0d72 0x129c48982610172 0x7ae25083f10952 0x1a9421e802102a1) (w 0x1c0c37e87090df2 0x12a4253891303d6 0x54605c84a107e2 0x288412e808500d1)) (q (w 0x1c1c46586bc83d7 0x216402d814484c7 0x25a41b0840700b7 0x98c034808500fa) (w 0x19a433185ef10da 0x7ac510806d096a 0x244c130891307e2 0x96400b84a9094e)))) (q (q (q (w 0xe32034c4a107e2 0x1f44b4836100b6 0x21413085ef10da 0x287428b86690cc6) (w 0x5c21e84b50632 0x9641f8806902a2 0x129c48984a10952 0xb3444a405b864a)) (q (w 0xd841c6806b10b2 0x17bc4b4825d077e 0x1f9432f86410cd2 0x1a621e84b50cc2) (w 0x287403480850631 0x16c25080170952 0x129c489832504b2 0x16c1e5831880b7))) (q (q (w 0x5202dc04d04b2 0x344c840698186 0x1f1a034c0c700d2 0x2e42a8406d82fa) (w 0x30e05c834c80fb 0x2612063c0b90c5d 0x2e415141458172 0x39e05c80e682a3)) (q (w 0x9a05ac0b90169 0x2e410540278172 0x8605c802082fb 0xf20f5c0b907e5) (w 0x2e4041403d8172 0xe05c80028107 0x6f205cc0b901b1 0x3662ba866911ae)))))) (q (q (q (q (q (w 0x87a105c4a11149 0x1294084421f894e 0x6e0bb801a8213 0x1322006c00d001d) (w 0x5dc069400f805a 0x1860e4806081a7 0xeea0dac02d0369 0x7b401941c9887e)) (q (w 0x976128866084b3 0x1e2130c21d08ed 0x24c0934079830e 0x4040ff81e88127) (w 0x61e2ba8230824f 0xa0f4c7f511da 0x45c0568427003e 0x18642ef85cf0caa))) (q (q (w 0xea001c0db1216 0x25200fc37d013e 0x1cc0af403b8952 0x2561e4811e80e7) (w 0x114204fc8390b25 0x124417d40ad887a 0x4cc4d6415f9056 0x8c61e188a28267)) (q (w 0x4e06680730025 0xda4079809b0695 0x129c10e81ef043e 0x1f9421b859280e7) (w 0x6ec0dc814c819b 0x9341068220829b 0x7c411f41bb8496 0x81410784fe83df)))) (q (q (q (w 0x54077800e840b 0xd0405f420d830a 0x1ca110c02d041f 0x8fc006809b089e) (w 0x19407e80f3133e 0x8340168793002a 0x5c0f7400d8442 0x88623f802d095a)) (q (w 0x884305816d0401 0x88623f85e70322 0x16c421e82cd1125 0x2ec10087cf1482) (w 0x17a43f2847f0bce 0x1d9c11086f1119a 0x1d3c00687a301d6 0x8061068705005a))) (q (q (w 0x16c52480530f85 0x80417f82770d76 0x343d180eb0442 0x834382802d0e9e) (w 0x544b5823e8403 0x194423f842507de 0x88437888cd0bd2 0x343d180eb0ece)) (q (w 0x834382802d0e9e 0x8062568201002e 0x80421e80bb0f9d 0x80600687a308fe) (w 0x1aec0cdc19b0e65 0x343d180eb0332 0x834382802d0e9e 0x19a42f782ed0402))))) (q (q (q (q (w 0x343d180eb0962 0x834382802d0e9e 0xc0c10141998402 0x343d1843d0f9e) (w 0x2fa006c199086e 0xee401685b90996 0x4620ccc00d095a 0xadc3e186190caa)) (q (w 0xb6c00a828b1492 0x1b743d180df0f9e 0x806016874f001a 0x1f2c15b861313f5) (w 0xb6c00a88df0516 0x1d3c00686dd0f9e 0x35410f4203805a 0x13410081990406))) (q (q (w 0x80c06a80648403 0x237c3e583c90686 0x12b43e7846305b6 0x3436e802d0e9e) (w 0x66602682010332 0x36625880d90145 0x1bc404281950d75 0x54145897d0742)) (q (w 0x1d9c02687cf05b6 0x129c25487a30e0a 0x1b74016874f0332 0x2cc46c4195801a) (w 0x2e2059c0db05b6 0xae425a84b1003a 0x17742e5865f022e 0x111416d85e90bca)))) (q (q (q (w 0x1c94059813b060a 0x1f3c0ca86a90f6e 0x1d3c38280db009a 0x1d9c00686dd005a) (w 0x740bf80bc803b 0x76378800d009a 0x74059c4910bcd 0x3140fe401d8de2)) (q (w 0x19408d821d0682 0x1d3c06a80df0f46 0x2e600686dd005a 0xe041d180c30d0d) (w 0x21f42ca80cb0192 0x45408b84b50962 0x20b42ef88170d1e 0x131414582b70c32))) (q (q (w 0x2f622282db002a 0x1343e7801d0172 0xb43a7800d0dba 0x13451d400d8f6e) (w 0x22fa00ec4a1094e 0x129c48940b98042 0x1ac4f8830a8187 0x3160d0802d0b6e)) (q (w 0x1aa43658231044d 0x31600e85b7018a 0x5f433482590d51 0x16dc062851713f6) (w 0x5404c82e3003a 0x15d404f40c581ba 0xd0420181b10232 0x37401183ef018a))))))))) (q (q (q (q (q (q (q (q (w 0x12a400e82e3143a 0x131419280c3050e 0x12443764023805a 0x8e01184b6813f) (w 0x36432f83ef03f1 0x16f443a40c38962 0x31600a847f0516 0x30a064c0230719)) (q (w 0xc94141855f018a 0x8c48984a90192 0xa061c01d094e 0x3414585a90e1e) (w 0x287400a8099017a 0xc9406182db050e 0xa0c489801d0192 0x12dc01184a70952))) (q (q (w 0xe02683990942 0x7601981d50571 0x16dc004822d13dd 0x6841614009894e) (w 0x8e00181ed05d2 0x79c04e80f1019d 0x16ca019c0030452 0x6ec4d6409d8ea6)) (q (w 0x36407d865e8187 0x16dc30d801c818b 0x9b4030802e803b 0x86c2d8402f894e) (w 0x9cc12040618b0e 0x73c0de40c98b6e 0x26c2c3812100b2 0x1660e685b70ab2)))) (q (q (q (w 0x5ac02c84e900c1 0x7342db82cf04e6 0x16c00b80230afa 0x1d0a011c14b0006) (w 0x1660e1813503ba 0x24c0ac805f02f6 0x7b442f806b04e6 0x69c02c40618b6e)) (q (w 0x99402f85f102f6 0x217c03081f314da 0x32202cc5b703da 0xc00b853103c6) (w 0x5c2db82730222 0x29b4004405f8006 0xb5c12e89fa8013 0x145c080838d01d6))) (q (q (w 0x15f402f8a1d064a 0x129c489801700b2 0x12a4143800300b6 0x5aa011c04d0046) (w 0x16dc0e381e504d6 0x12da02cc003002e 0xc02d80590046 0x27202fc0b30047)) (q (w 0x2400180170922 0x8fa030c02300be 0x56a01fc4a9007e 0x16dc0c780130ffe) (w 0xfc2d981b70006 0x6dc11982350492 0x5c2db84910b66 0x24030857d0006))))) (q (q (q (q (w 0x16b2004c02300be 0x2a041aa85370922 0x6a401881bf040a 0xbcc0f3803314fa) (w 0x5c0e384a70b6e 0x7142d840138006 0x9340a1806708f6 0x4c248803f0ba6)) (q (w 0xbc028802300b2 0xc00b81e5094e 0x2602680090b6e 0x4e20180530631) (w 0x145c019886706a1 0xd9410388bf0792 0x5c1928403087a 0x129c1a089130006))) (q (q (w 0x2040c382368047 0x219c28b83c90a0a 0xc942018351087a 0x8c06a8229011e) (w 0xd044898003002e 0x8e25b8009094e 0x3ac00e86570231 0xc94201838d05ae)) (q (w 0x244c0018017050e 0x28740118009094e 0x2602684b70952 0x761e580ad06a5) (w 0xc00b819b00b5 0x57400a40238012 0x64416081d702da 0xc00b874b0072)))) (q (q (q (w 0x12840118009005a 0x7b409980c28007 0x5e00187188013 0x25ca004c53d0011) (w 0xc2dc402384ba 0x2a741288626805f 0xc442f488ee8063 0xce16b803104a2)) (q (w 0xe63b68aab0ebd 0xfe42d80670ba5 0x174a028c53d0d51 0x14f40f6885b00c6) (w 0x47c03f84290d52 0x14e0018161043a 0x14f40f6803f08f9 0x1aa403f813107de))) (q (q (w 0x16940b488db00f6 0x47a01fc0030792 0x2403f85010382 0x26001853d03da) (w 0x1aa40458257004d 0x17bc01f80d50012 0x91c4b980150cd2 0x1da41e480531226)) (q (w 0x1d84387875f002e 0xc5244009864a 0x7c40ba814c804f 0xfe001821d0922) (w 0x9c35480570a2d 0xca004c0170012 0x46c489403381d6 0x53c01f807280a7)))))) (q (q (q (q (q (w 0x94202cc437014e 0x27ec032866101aa 0x10439e857d00b2 0x244c075802280b3) (w 0x1043b483c900b2 0x2419281610e7a 0xc440184023802e 0x19414580d511b2)) (q (w 0x1661c682d7002a 0x16448980330719 0x12dc00483250046 0x6b411d87288013) (w 0xce001815e8047 0x3ac21e80c51555 0x26004828680b3 0xcc10e86931431))) (q (q (w 0x8f202dc0030912 0x17e0d28a2d006e 0xf3414b85250779 0x1a1402f81ff0632) (w 0x1c3c3b381eb0c8e 0x145c045805704ae 0x1aa400b83250132 0x122402d80271226)) (q (w 0xa1c0b080330012 0x5e21b82448013 0x49202bc0030e4d 0xca42a285490456) (w 0x1b6c28282df05c2 0xb8c36f86d70d8e 0x29d43cc859480b7 0x189c31487e510da)))) (q (q (q (w 0x18600185050656 0x65c087820b008d 0xc24d81ff0022 0x18e00188de808f) (w 0xc0b881d30dd9 0x1ae244809e80cf 0x1ce001810d0091 0x46c0b8875f041e)) (q (w 0x2aaa040c131043a 0x16c4327847f0cbe 0x26441f781d111da 0x10f43b28131002a) (w 0x12400280811226 0x20c323408f8006 0x6741cb86af0a3e 0x122400d847900be))) (q (q (w 0x18c354808f0ebe 0x1c3c3b0813102c2 0x1db4040891306ca 0x6e00180090eca) (w 0xf2419e8163117d 0x7442d84083887a 0x1d7c0b88489002a 0xd9400d87690106)) (q (w 0x20448987650262 0x11da00dc0090eda 0x16423f85b103a2 0x1d7a02cc003002a) (w 0x244c3b6805902ae 0x20400d80410e7a 0x6e09880090eda 0x38202cc0730235))))) (q (q (q (q (w 0x544c8849103a2 0x4c402480050de2 0x20600181370b52 0x1bc402b8ac30631) (w 0xc94040806b096e 0x4dc2d480630d52 0x20a040c3170622 0x58437786f306ca)) (q (w 0xf240b1807a8107 0xb840ed407b9326 0x19c4195854d09ca 0x194c0d9862d1036) (w 0x23b433586010cae 0x1f142d0814500fa 0x4e409d807b0e52 0x74c23c83ef072e))) (q (q (w 0x6448980830922 0x4c40248059014e 0x16600182b1026e 0x1c403081930429) (w 0xc28b85b9096e 0x11e403581290806 0x164033806b039e 0x4dc2d48131064a)) (q (w 0x2404080030622 0x14a02cc01b098a 0x1b9441880d501d6 0x12440f740538282) (w 0x14a033c00300c3 0xc54188805900c2 0xc098801b026e 0x14e1ea827e8037)))) (q (q (q (w 0xc0b981750371 0x164244875e80b3 0xd0410e810d00e6 0x1861b0812e80b3) (w 0x16445684350136 0xcc03186a90116 0xc10e876d02c2 0x1ee001809480d7)) (q (w 0x4624480110695 0x2094357807b0ebe 0x5840b385eb10da 0x88c3af407d8006) (w 0x5241b08397008e 0x269421a84370156 0x78408d821f115a 0x214357834100b2))) (q (q (w 0x1ac3b4850500fa 0x584019821d020a 0x11e00187650eda 0x1240e481e70d99) (w 0x17a02cc0030eca 0x1643af848903ea 0x140c2ad853113ca 0x2a6c26f824f0d5e)) (q (w 0x81c294852705fa 0xdbc1e183410ece 0x17ac33786071036 0x22c0b387170bd2) (w 0x1db40b080630d52 0x1d94023891306ca 0x150c292822280b3 0x17e0018049014e))))))) (q (q (q (q (q (q (w 0x12240fa80a90731 0x273c3b3805f0ebe 0xd9402c87690a0a 0x1db43b280471226) (w 0x11fc030404782c2 0x1cc25888ad086a 0xc10e8049014e 0x122402b834a80b3)) (q (w 0x95435d8059096e 0x179432f832509c6 0x1aa42d4816102ce 0xc082821d00c6) (w 0x15e03186a90116 0x17e1e9830f0659 0x7d423f8aab096d 0xe5c1cc83ef08e6))) (q (q (w 0x49c2a683bb11da 0x95435d83250806 0x206c312865f00be 0x17a42f585e50ca2) (w 0x584019800902ce 0x244c03186a90b52 0x1aa402b808b0006 0x2400d804700c6)) (q (w 0x1fd4244801680af 0x78402c8575096e 0xc201834103ee 0x244c09381e8802f) (w 0x197c41286bb002e 0x17943f2865110da 0xd040b385e90bd6 0x29c02540178806)))) (q (q (q (w 0x12da025c003012e 0x7dc2ba804b0022 0xc941a08033043a 0x46001851701d2) (w 0x7d425b83c90041 0xd9441b80dd0732 0x1aec0088913024e 0x6343928017010a)) (q (w 0x15c19284030a2e 0x6c00480470b52 0x460b084c50066 0xa2c16b883b1225) (w 0xc9400a838d017e 0x2400d80110682 0x4600180348013 0xfbc489843d11d9))) (q (q (w 0xc24881d304c2 0x260048286802f 0x6e169825f065d 0x55a010c04d0011) (w 0x1944894035805a 0x12da023c0d501d6 0x12e2d4800d801a 0xd2c140850f0135)) (q (w 0x1da41e58319007e 0x1ec08f80fd01e6 0xc0b0821d00ca 0x14e44918150807f) (w 0x1abc1e180b7080a 0x744b984250746 0xfc48982470072 0x94422182db0d9a))))) (q (q (q (q (w 0x197c025876d0ebe 0x17a42f287e50ca2 0x9c3548a4f0116 0x5842628033006a) (w 0xb41c6804d008e 0xae414d80b4803b 0x13c0ec80890576 0x52c03482948067)) (q (w 0xfe001802d002a 0x186c0b2803302d1 0x14ec12540338bde 0xaec354807f03aa) (w 0x17bc30d803302d2 0x4c08c82810cae 0x1343b6875f0eca 0x3ac00a828b007e))) (q (q (w 0xd0426280bf1226 0xb4025873d003a 0x7616d85948027 0x4e01681570025) (w 0x2872019c00302f1 0x11fc108403f8026 0xa407f80f9116e 0xc05f821d0682)) (q (w 0x30400780148053 0x53c0e5400f807e 0x1d92023c7690d5e 0x1b34357876d008a) (w 0x13e1b280b8808b 0x6240c2804b0089 0x11628b800f007e 0x11c21d819f00ed)))) (q (q (q (w 0x6140c483f10b52 0x3c52486a9007e 0x1340018045001a 0x743b64045896e) (w 0xc25e401d8d9a 0x12e0018472808f 0x7c202bc003116d 0xc4d140598006)) (q (w 0x18600188d080bf 0x122034c0030121 0xc04b40498006 0x1ce001824280d7) (w 0xf7a03bc0030425 0xc0d5407b8006 0x1b6001806c80fb 0x244a001c00304c1))) (q (q (w 0xe6405e80bf01be 0x29404c83250252 0x6141a08045005a 0x3e007803f02fe) (w 0x14e4009893b1439 0x3e25b8045001e 0x1aa2009ca630d51 0x14fc3544027804e)) (q (w 0x11603186a8807f 0x1aa201dc03b0d51 0x1b435440638212 0xce01986a880db) (w 0xb400787b90019 0x344395812a801b 0x1db43668a2d003a 0x3601a800c801f)))))) (q (q (q (q (q (w 0x14142ca8a7b0d29 0x19ec10b8626803b 0x3415880410eae 0xb60ec876d0a0a) (w 0x68a01ac43d009d 0x76401685f50626 0x19ec31287ed04ae 0x1abc28282ea8103)) (q (w 0x1da2041c7650ed2 0x6bc01140858412 0x205c05b89728047 0x2fc489813d0d2a) (w 0x1d5c20183410a0a 0x13415883250ed2 0xec3574089801a 0x244c123800f0396))) (q (q (w 0x20b432787e5102e 0x1894313862b00ca 0x1d5c018832b01aa 0xac402083250ebe) (w 0x3402680090dfa 0x1984014400f80a2 0xac403280d504a2 0x96c2f94029809a)) (q (w 0x186c00d832f0472 0x1fcc33482a50c5a 0xa412380b713f6 0x1bf404484db001e) (w 0xc9414580090082 0xac43af8015009a 0x343ab87610e1e 0xac40ab400f8ed2)))) (q (q (q (w 0x212007c00f0037 0x1bf43b28029048e 0xac40048041005a 0x343ab8769001e) (w 0x14ac332402d8ebe 0x10605d81fb08fe 0x1da40068757005a 0x3e00d875f001e)) (q (w 0xc7c094813f00d9 0x14c08086bb0fce 0xb5c0c680bf0102 0x145c2d48403143a) (w 0xd041438325096e 0x34004800f0562 0xa540e683ae805b 0x271402c806d0206))) (q (q (w 0xc62028c491027e 0x3541cc81cb0076 0x18ac0188aaf102e 0x1443788681063e) (w 0xa2c00785a90a2e 0xb5c0148913002a 0x824158800d050e 0x287416b80290202)) (q (w 0xa1c19284b70a2e 0x1340068009005a 0xa60068286801f 0x2872007c01b001d) (w 0x3a004c00d0012 0xac4033401b808a 0x11fc40b8aaa805b 0x404405806f0c32))))) (q (q (q (q (w 0x100c05f81d91226 0x6c01482b10682 0xc600a828b096e 0xb5c417888706c5) (w 0x2f41cc40518052 0x2403280d501f2 0x16601681290132 0x143c0aa809b047d)) (q (w 0xac42be800f02de 0x11fc40b803880cf 0x474197827b0c56 0xa40078067049e) (w 0xf2007c0150012 0x220412a83cb00aa 0xb5c00d800f0632 0x244c09480990052))) (q (q (w 0x12dc016803100b2 0x244c0808051063e 0xb4094803100b2 0x55c1928029096e) (w 0x82007c04d0562 0xea00dca1d001a 0x35c057402181ee 0xc6007838c805b)) (q (w 0xe6402980210631 0xc941e480430a0a 0x2c00982cd0806 0x6c0358005000e) (w 0x13401380310052 0x741668010800b 0x343bd80a7043a 0x1ac085800d0f06)))) (q (q (q (w 0x10dc1668208800f 0x42c10e821f0022 0x1400d8031000e 0x17b40174007809a) (w 0x13c020883e8017 0x1cf438587510e9a 0x1314007800d0e7e 0x760038913000a)) (q (w 0x2b3c3bd80350f05 0x8600687570e26 0x8643b2850501d9 0x1842c140278eda) (w 0x1cc201ac43d1476 0xd402780ed0a0a 0x95c0838365005a 0x8bc02d40358792))) (q (q (w 0x18b4436859b10ba 0x16a433486630412 0xd43e480e5087a 0x41c01083c9004e) (w 0x244c00284c500d6 0x13400d801d000e 0x760858064800f 0x86003801b0062)) (q (w 0x1aba013c08d1511 0x1fc0438a8d0306 0xdc4b9866901ae 0x244c3b68219010a) (w 0xc41e4801b04ae 0xd600280210052 0x11a403f81471511 0x77433482cd01ae)))))))) (q (q (q (q (q (w 0x44b987930412 0x244c19285a90202 0xc41e4801b04ae 0x1400380210052) (w 0xc3c0584001806a 0x166c01182a1063a 0x19a4267862d0ba2 0x8244fd80ed006e)) (q (w 0xf2400080f70f6a 0x136c00d800f0062 0x95c0108913000e 0x145c02680050052) (w 0x160a380268003 0x55c000c001096d 0x41c0a381b4800f 0x4a007c03f00c6))) (q (q (w 0xb3401b80d300ba 0x3c014876d0106 0x6c003834101c6 0x17344d740138002) (w 0x4a45328113104a 0x8600685a90632 0x604019802b0369 0xa401080128047)) (q (w 0xd040718023001e 0x5dc000801b000e 0x1e02685170002 0x1d421680690369) (w 0x2c003400f8316 0x1c43598046800f 0x15c02583550752 0x122400e85b103a2)))) (q (q (q (w 0x2400a802f03be 0x13400380310002 0x3bc024863c8003 0x3dc0c18061000a) (w 0x9541e5802c800b 0x221400b4007810e 0xc9425b840305c6 0xc51d82870732)) (q (w 0x4fc039800d0922 0x15a001c01b0062 0x17c091807d044a 0x42c10f821d0022) (w 0x3d2004c01b0062 0xe0a005c983110e 0x25cc3f9865f0c9e 0x103c05086688023))) (q (q (w 0x39c06388a90146 0x441e283c7003e 0x94c4c485c90baa 0x11fc03d401185c6) (w 0x164c45483ef0aea 0x193c3f2881711da 0x431286270c56 0xcbc38780108027)) (q (w 0xc8c1908013063e 0x141cc82e30016 0x6408380070632 0x100c080804906ca) (w 0xa1c1928099096e 0x400680450252 0x244c001801b0062 0x15d406640038012))))) (q (w 0x1dc2d88627004a 0xc94171848910de 0x11418c8399050e 0xc4006800f00f2) (w 0x54c00080030036 0x4b4026801b0002 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h16 h39 h55 h59 h61 h93 h94 h95 h109 h117 h123 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400370 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z984 18),(R u109 Z2109 109),Z3505⟩,⟨Z305,Z1228,Z2342,Z3830⟩,⟨Z550,Z1438,(R Z2646 u123 123),Z3970⟩,⟨Z807,(R u34 Z1815 34),(R u126 Z2998 126),Z4076⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1075 u93 93) u117 117),Z2179,Z3602⟩,⟨(R Z377 u16 16),(R u18 Z1299 18),(R u127 (R u109 Z2411 109) 127),Z3895⟩,⟨Z599,Z1512,Z2699,Z4003⟩,⟨Z823,(R u34 Z1911 34),(R (R Z3120 u123 123) u128 128),Z4118⟩⟩,⟨⟨Z175,(R (R Z1155 u31 31) u55 55),Z2233,Z3680⟩,⟨(R u65 Z447 65),Z1381,(R Z2485 u128 128),Z3916⟩,⟨(R u109 Z651 109),(R u34 (R u1 Z1669 1) 34),Z2859,Z4036⟩,⟨(R u82 Z901 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3321,Z4150⟩⟩,⟨⟨(R u65 Z233 65),Z1202,Z2271,Z3760⟩,⟨Z524,Z1412,(R (R Z2616 u55 55) u59 59),Z3938⟩,⟨Z724,Z1746,(R u61 Z2918 61),(R Z4057 u93 93)⟩,⟨Z948,Z2056,Z3439,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z999 82),(R u34 Z2131 34),Z3542⟩,⟨Z317,Z1234,(R u126 (R u109 Z2358 109) 126),Z3848⟩,⟨Z556,Z1444,Z2665,Z3979⟩,⟨Z811,(R u98 Z1829 98),Z3015,Z4086⟩⟩,⟨⟨(R u65 Z117 65),(R u18 Z1093 18),(R (R Z2196 u47 47) u59 59),Z3617⟩,⟨Z404,(R u82 Z1316 82),(R u127 (R u109 Z2424 109) 127),Z3899⟩,⟨Z614,Z1617,(R u61 Z2720 61),Z4009⟩,⟨Z829,(R u98 Z1932 98),(R u63 (R u61 Z3139 61) 63),Z4122⟩⟩,⟨⟨Z186,(R Z1179 u95 95),Z2253,Z3697⟩,⟨Z471,(R (R Z1392 u95 95) u123 123),Z2513,Z3921⟩,⟨(R Z665 u93 93),(R u98 (R u65 Z1695 65) 98),(R (R Z2884 u55 55) u64 64),Z4042⟩,⟨(R u82 Z907 82),(R u39 Z2019 39),Z3328,Z4156⟩⟩,⟨⟨Z244,Z1213,Z2275,Z3764⟩,⟨Z530,Z1423,Z2624,Z3948⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1780,Z2948,(R Z4061 u93 93)⟩,⟨Z952,(R Z2060 u103 103),Z3463,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1011 82),(R u98 Z2145 98),Z3561⟩,⟨Z331,Z1265,(R u126 (R u109 Z2365 109) 126),Z3860⟩,⟨Z564,(R u61 Z1457 61),Z2680,(R Z3986 u93 93)⟩,⟨Z815,(R u98 Z1840 98),(R (R Z3093 u59 59) u64 64),(R Z4093 u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1114 82),(R Z2219 u123 123),Z3632⟩,⟨(R u1 Z417 1),Z1341,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3903⟩,⟨Z618,Z1649,(R u126 Z2794 126),Z4013⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4137⟩⟩,⟨⟨(R u1 Z206 1),Z1184,Z2261,Z3719⟩,⟨(R Z509 u66 66),Z1398,(R u34 (R u18 Z2561 18) 34),Z3927⟩,⟨Z690,(R u98 Z1731 98),Z2901,Z4046⟩,⟨(R u82 Z914 82),Z2026,Z3339,Z4162⟩⟩,⟨⟨Z282,Z1217,(R u109 Z2315 109),Z3789⟩,⟨Z541,Z1427,Z2633,(R Z3956 u117 117)⟩,⟨Z772,(R Z1798 u103 103),(R (R Z2961 u123 123) u125 125),Z4066⟩,⟨Z963,Z2068,Z3488,Z963⟩⟩⟩,⟨⟨⟨Z88,Z1038,(R u98 Z2158 98),Z3578⟩,⟨Z343,Z1288,Z2370,Z3866⟩,⟨(R Z591 u16 16),(R Z1468 u31 31),Z2692,Z3992⟩,⟨Z819,(R u39 Z1868 39),Z3112,Z4098⟩⟩,⟨⟨Z141,Z1129,Z2224,Z3639⟩,⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2474,Z3912⟩,⟨Z630,(R (R Z1657 u95 95) u128 128),(R u127 Z2837 127),(R Z4029 u117 117)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1950 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z225 65),Z1192,Z2267,Z3745⟩,⟨Z517,Z1403,(R u98 (R u82 Z2587 82) 98),Z3933⟩,⟨(R Z720 u94 94),(R u98 Z1737 98),(R Z2910 u128 128),(R Z4051 u93 93)⟩,⟨Z935,Z2052,Z3395,Z935⟩⟩,⟨⟨(R Z296 u66 66),Z1224,(R (R u109 Z2326 109) u125 125),Z3799⟩,⟨Z545,Z1432,(R Z2642 u123 123),Z3961⟩,⟨(R Z776 u95 95),(R u34 Z1803 34),(R Z2990 u62 62),Z4072⟩,⟨(R u18 Z972 18),(R u109 Z2097 109),Z3495,(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z985 18),Z2117,Z3506⟩,⟨Z308,Z1231,Z2344,Z3831⟩,⟨Z551,Z1439,Z2647,Z3975⟩,⟨Z808,(R u98 Z1826 98),(R u126 Z3003 126),Z4077⟩⟩,⟨⟨(R u1 Z100 1),Z1076,(R (R Z2191 u47 47) u59 59),Z3613⟩,⟨(R Z378 u16 16),(R u18 Z1303 18),(R u127 Z2414 127),Z3896⟩,⟨Z610,Z1514,(R u61 Z2705 61),Z4006⟩,⟨Z825,(R u34 Z1916 34),(R (R Z3122 u123 123) u128 128),(R Z4119 u117 117)⟩⟩,⟨⟨Z176,Z1165,Z2240,Z3684⟩,⟨(R u65 Z449 65),(R (R Z1389 u95 95) u123 123),(R Z2486 u128 128),Z3918⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1689 65) 98),(R (R Z2880 u55 55) u64 64),Z4037⟩,⟨(R u82 Z902 82),Z2011,Z3324,(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1210,Z2272,Z3761⟩,⟨Z525,Z1413,(R (R Z2619 u55 55) u59 59),Z3942⟩,⟨Z735,(R u39 Z1751 39),(R u61 Z2919 61),(R Z4058 u93 93)⟩,⟨Z949,Z2057,Z3445,Z949⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1000 82),(R u34 Z2134 34),Z3543⟩,⟨(R u39 Z320 39),Z1235,(R u126 (R u109 Z2361 109) 126),Z3849⟩,⟨Z557,Z1446,Z2670,Z3983⟩,⟨Z812,(R u98 Z1836 98),Z3071,Z4089⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1094 18),Z2203,Z3618⟩,⟨Z405,(R u82 Z1322 82),(R u127 Z2427 127),Z3900⟩,⟨Z615,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2753,Z4010⟩,⟨Z830,(R u98 Z1936 98),(R u126 Z3220 126),Z4134⟩⟩,⟨⟨(R Z188 u66 66),(R Z1180 u95 95),Z2254,Z3703⟩,⟨Z472,(R (R Z1393 u95 95) u123 123),(R Z2537 u117 117),Z3923⟩,⟨Z671,(R u34 Z1723 34),Z2889,Z4043⟩,⟨(R u82 Z909 82),(R u39 Z2020 39),Z3333,(R Z4158 u117 117)⟩⟩,⟨⟨Z275,Z1214,(R u109 Z2303 109),Z3774⟩,⟨Z531,Z1424,Z2626,Z3950⟩,⟨Z751,Z1792,Z2958,(R Z4062 u93 93)⟩,⟨Z960,(R Z2061 u103 103),Z3464,Z960⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1012 82),(R u98 Z2151 98),Z3572⟩,⟨Z332,Z1277,(R u126 Z2367 126),Z3861⟩,⟨Z565,(R u61 Z1465 61),Z2681,Z3987⟩,⟨Z816,(R u98 Z1841 98),(R (R Z3094 u59 59) u64 64),(R Z4094 u117 117)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1115 82),(R Z2221 u123 123),Z3633⟩,⟨(R u1 Z421 1),Z1349,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3905⟩,⟨Z619,(R (R (R Z1654 u94 94) u95 95) u128 128),Z2795,Z4014⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4138⟩⟩,⟨⟨(R u1 Z207 1),Z1187,Z2262,Z3721⟩,⟨(R Z510 u66 66),Z1399,(R u98 (R u82 Z2577 82) 98),Z3929⟩,⟨Z712,(R u98 Z1732 98),(R Z2906 u128 128),Z4047⟩,⟨(R u82 (R Z916 u66 66) 82),Z2029,Z3341,Z4163⟩⟩,⟨⟨Z287,Z1218,(R (R u109 Z2323 109) u125 125),Z3791⟩,⟨Z542,Z1428,Z2636,Z3957⟩,⟨(R Z773 u95 95),Z1799,(R (R Z2964 u123 123) u125 125),Z4068⟩,⟨Z964,(R Z2089 u45 45),Z3489,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1052,(R u98 Z2160 98),Z3579⟩,⟨(R Z348 u103 103),(R u18 Z1290 18),(R u126 Z2371 126),Z3868⟩,⟨Z594,Z1501,Z2693,Z3995⟩,⟨Z820,(R Z1877 u45 45),Z3113,Z4100⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1151 u31 31) u55 55),Z2228,Z3641⟩,⟨(R u65 Z440 65),(R (R Z1367 u31 31) u59 59),Z2476,(R Z3913 u117 117)⟩,⟨Z632,(R u34 (R u1 Z1663 1) 34),(R u127 Z2841 127),Z4030⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3317,Z4146⟩⟩,⟨⟨(R u65 Z227 65),Z1197,Z2268,Z3747⟩,⟨Z518,Z1404,Z2594,Z3934⟩,⟨(R Z721 u94 94),(R u98 Z1739 98),(R Z2911 u128 128),(R Z4052 u93 93)⟩,⟨Z938,Z2053,Z3399,Z938⟩⟩,⟨⟨(R Z298 u66 66),Z1225,(R (R u109 Z2327 109) u125 125),Z3813⟩,⟨Z546,Z1433,Z2643,Z3964⟩,⟨Z804,(R u34 Z1811 34),(R u126 Z2992 126),Z4073⟩,⟨(R u18 Z973 18),(R u109 Z2102 109),Z3496,(R u18 Z973 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z997 82),(R u34 Z2122 34),Z3536⟩,⟨(R u39 Z309 39),Z1232,(R (R Z2354 u45 45) u62 62),Z3832⟩,⟨Z554,Z1440,Z2652,(R Z3976 u117 117)⟩,⟨Z809,(R u98 Z1827 98),(R u126 Z3004 126),Z4081⟩⟩,⟨⟨(R u1 Z101 1),(R u18 Z1081 18),(R (R Z2193 u47 47) u59 59),Z3614⟩,⟨Z394,(R u18 Z1306 18),(R u127 Z2418 127),Z3897⟩,⟨Z612,(R Z1525 u62 62),(R u61 Z2708 61),(R Z4007 u117 117)⟩,⟨Z826,(R u34 Z1917 34),(R u63 (R u61 Z3135 61) 63),Z4120⟩⟩,⟨⟨Z184,(R Z1176 u95 95),Z2242,Z3686⟩,⟨(R u65 Z450 65),(R (R Z1390 u95 95) u123 123),(R Z2487 u128 128),Z3919⟩,⟨(R u109 Z657 109),(R u98 (R u65 Z1692 65) 98),(R (R Z2881 u55 55) u64 64),Z4039⟩,⟨(R u82 Z903 82),(R u39 Z2013 39),Z3325,Z4154⟩⟩,⟨⟨(R u65 Z238 65),Z1211,Z2273,Z3762⟩,⟨Z528,Z1418,(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u39 Z1763 39),Z2946,(R Z4059 u93 93)⟩,⟨Z950,(R Z2058 u103 103),Z3460,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1007 82),(R u34 Z2135 34),Z3559⟩,⟨Z328,Z1248,(R u126 (R u109 Z2363 109) 126),Z3854⟩,⟨Z558,(R u61 Z1454 61),Z2678,Z3984⟩,⟨Z813,(R u98 Z1837 98),Z3091,Z4090⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1103 82),Z2205,Z3619⟩,⟨(R u1 Z411 1),(R u82 Z1323 82),Z2435,Z3901⟩,⟨Z616,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2778 u62 62),Z4011⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1937 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4135⟩⟩,⟨⟨Z194,(R Z1181 u95 95),Z2257,Z3706⟩,⟨Z486,Z1394,(R u34 (R u18 Z2551 18) 34),(R Z3924 u93 93)⟩,⟨Z677,(R u34 (R Z1729 u2 2) 34),Z2895,Z4044⟩,⟨(R u82 Z910 82),(R u39 Z2021 39),Z3335,(R Z4159 u117 117)⟩⟩,⟨⟨Z276,Z1215,(R u109 Z2307 109),Z3784⟩,⟨Z532,Z1425,Z2627,Z3952⟩,⟨Z755,(R Z1794 u103 103),(R (R Z2959 u123 123) u125 125),(R Z4063 u93 93)⟩,⟨Z961,(R Z2062 u103 103),Z3465,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1021,(R u98 Z2154 98),Z3575⟩,⟨Z334,(R Z1282 u93 93),Z2368,Z3863⟩,⟨(R Z588 u16 16),(R u61 Z1466 61),Z2690,Z3988⟩,⟨Z817,Z1850,(R (R Z3096 u59 59) u64 64),Z4096⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1121 82),(R Z2222 u123 123),Z3635⟩,⟨(R u1 Z423 1),(R (R Z1363 u31 31) u59 59),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3909⟩,⟨Z620,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u126 Z2799 126),(R Z4018 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4139⟩⟩,⟨⟨(R u1 Z211 1),Z1190,Z2265,Z3722⟩,⟨Z512,Z1400,(R u98 (R u82 Z2583 82) 98),Z3931⟩,⟨(R Z718 u94 94),(R u98 Z1735 98),(R Z2907 u128 128),Z4048⟩,⟨Z917,Z2031,Z3357,Z4165⟩⟩,⟨⟨Z288,Z1222,(R u109 Z2324 109),Z3792⟩,⟨Z543,Z1429,Z2639,Z3958⟩,⟨(R Z774 u95 95),(R u34 Z1800 34),Z2965,Z4070⟩,⟨Z966,Z2093,Z3491,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1071 u93 93) u117 117),(R u98 Z2161 98),Z3582⟩,⟨(R Z349 u103 103),(R u18 Z1293 18),(R u126 Z2374 126),Z3875⟩,⟨Z595,Z1502,Z2696,Z3996⟩,⟨Z821,(R u109 Z1887 109),(R (R Z3118 u123 123) u128 128),Z4115⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1153 u31 31) u55 55),Z2229,Z3663⟩,⟨(R u65 Z443 65),Z1369,(R Z2482 u128 128),Z3914⟩,⟨(R Z643 u45 45),(R u34 (R u1 Z1666 1) 34),(R u127 Z2850 127),(R Z4034 u93 93)⟩,⟨(R u18 Z887 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3318,Z4147⟩⟩,⟨⟨(R u65 Z231 65),Z1199,Z2269,Z3756⟩,⟨Z519,Z1406,Z2604,(R Z3935 u117 117)⟩,⟨(R Z722 u94 94),(R u98 Z1742 98),Z2912,(R Z4054 u93 93)⟩,⟨Z940,Z2054,Z3434,Z940⟩⟩,⟨⟨(R Z299 u66 66),Z1226,(R (R u109 Z2328 109) u125 125),Z3823⟩,⟨Z547,Z1436,(R Z2644 u123 123),(R Z3965 u93 93)⟩,⟨Z805,(R u34 Z1812 34),Z2994,(R Z4074 u117 117)⟩,⟨(R u18 Z982 18),(R u109 Z2103 109),Z3498,(R u18 Z982 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z998 82),(R u34 Z2125 34),Z3540⟩,⟨(R u39 Z310 39),Z1233,(R u109 Z2357 109),Z3847⟩,⟨Z555,Z1442,Z2664,Z3977⟩,⟨Z810,(R u98 Z1828 98),Z3007,Z4082⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1087 18),(R (R Z2195 u47 47) u59 59),Z3616⟩,⟨Z402,(R u18 Z1308 18),(R u127 (R u109 Z2420 109) 127),Z3898⟩,⟨Z613,Z1606,(R u61 Z2717 61),(R Z4008 u117 117)⟩,⟨Z827,(R u34 Z1923 34),(R u63 (R u61 Z3137 61) 63),Z4121⟩⟩,⟨⟨Z185,(R Z1177 u95 95),Z2250,Z3688⟩,⟨(R u65 Z452 65),(R Z1391 u123 123),Z2488,Z3920⟩,⟨(R u109 Z659 109),(R u98 (R u65 Z1694 65) 98),(R (R Z2883 u55 55) u64 64),Z4041⟩,⟨(R u82 Z906 82),(R u39 Z2016 39),Z3327,Z4155⟩⟩,⟨⟨(R u65 Z239 65),Z1212,Z2274,Z3763⟩,⟨Z529,Z1421,Z2621,(R Z3945 u93 93)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u39 Z1764 39),Z2947,(R (R Z4060 u93 93) u117 117)⟩,⟨Z951,(R Z2059 u103 103),Z3462,Z951⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1009 82),(R u34 Z2137 34),Z3560⟩,⟨Z329,Z1260,(R u109 Z2364 109),Z3858⟩,⟨Z559,(R u61 Z1456 61),Z2679,(R Z3985 u93 93)⟩,⟨Z814,(R u98 Z1839 98),(R (R Z3092 u59 59) u64 64),Z4092⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1109 82),(R Z2217 u123 123),Z3620⟩,⟨(R u1 Z414 1),(R u82 Z1329 82),Z2446,(R Z3902 u93 93)⟩,⟨Z617,(R (R (R Z1631 u16 16) u31 31) u64 64),(R u126 Z2793 126),Z4012⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1938 98),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),(R Z4136 u117 117)⟩⟩,⟨⟨(R u1 Z205 1),Z1182,Z2258,Z3716⟩,⟨Z497,Z1395,(R u34 (R u18 Z2557 18) 34),Z3925⟩,⟨Z681,(R u98 Z1730 98),Z2898,(R Z4045 u117 117)⟩,⟨(R u82 Z912 82),Z2025,Z3337,(R Z4160 u117 117)⟩⟩,⟨⟨Z281,Z1216,(R u109 Z2309 109),Z3787⟩,⟨Z539,Z1426,Z2632,Z3955⟩,⟨Z759,(R Z1795 u103 103),(R (R Z2960 u123 123) u125 125),Z4065⟩,⟨Z962,Z2064,Z3467,Z962⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1037,(R u98 Z2157 98),Z3577⟩,⟨Z340,(R Z1286 u93 93),(R u126 Z2369 126),Z3864⟩,⟨(R Z590 u16 16),(R u61 Z1467 61),Z2691,Z3990⟩,⟨Z818,Z1852,Z3111,Z4097⟩⟩,⟨⟨Z139,(R Z1126 u94 94),Z2223,Z3637⟩,⟨(R u1 Z424 1),(R (R Z1364 u31 31) u59 59),Z2463,Z3911⟩,⟨Z621,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2802 u117 117),Z4019⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),(R u127 Z3260 127),(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1191,Z2266,Z3724⟩,⟨Z513,Z1401,(R u98 (R u82 Z2586 82) 98),Z3932⟩,⟨Z719,(R u98 Z1736 98),(R Z2909 u128 128),(R Z4050 u93 93)⟩,⟨Z922,Z2051,Z3359,Z922⟩⟩,⟨⟨(R Z295 u66 66),Z1223,(R (R u109 Z2325 109) u125 125),Z3794⟩,⟨Z544,Z1430,(R Z2641 u123 123),Z3959⟩,⟨(R Z775 u95 95),(R u34 Z1802 34),Z2981,Z4071⟩,⟨(R u18 Z971 18),(R u109 Z2096 109),Z3493,(R u18 Z971 18)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z1074 u93 93) u117 117),Z2170,Z3591⟩,⟨Z372,(R u18 Z1297 18),(R u126 Z2375 126),Z3881⟩,⟨Z598,Z1503,Z2697,Z4000⟩,⟨Z822,(R (R Z1901 u103 103) u117 117),(R (R Z3119 u123 123) u128 128),Z4117⟩⟩,⟨⟨Z172,(R (R Z1154 u31 31) u55 55),Z2230,Z3670⟩,⟨(R u65 Z446 65),Z1370,(R Z2484 u128 128),Z3915⟩,⟨(R u109 Z648 109),(R u34 (R u1 Z1668 1) 34),(R (R Z2855 u103 103) u117 117),Z4035⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3319,Z4148⟩⟩,⟨⟨(R u65 Z232 65),Z1200,Z2270,Z3758⟩,⟨Z522,Z1407,(R (R Z2615 u55 55) u59 59),Z3936⟩,⟨(R Z723 u94 94),(R u98 (R Z1745 u66 66) 98),(R u61 Z2917 61),(R Z4056 u93 93)⟩,⟨Z941,Z2055,Z3437,Z941⟩⟩,⟨⟨Z300,Z1227,Z2329,Z3829⟩,⟨Z548,Z1437,(R Z2645 u123 123),Z3966⟩,⟨Z806,(R u34 Z1814 34),(R u126 Z2997 126),Z4075⟩,⟨(R u18 Z983 18),Z2106,Z3500,(R u18 Z983 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
