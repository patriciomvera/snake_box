import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16107044950) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11611234445) (lf 7852466261) (lf 3424567)) (node (lf 9731956875) (lf 7852204085) (lf 105181121517887267174711324) (lf 3228009)) (node (lf 32437539397651) (lf 1135011022027194524) (lf 130307900137643) (lf 10201251864)) (node (lf 30239724216359) (lf 129207314784459) (lf 70926889558077) (lf 11677777966))) (node (node (node (lf 4764917767) (lf 15033319520) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 52232641372183) (lf 3547567)) (node (lf 9731956873) (lf 1396146124410372118) (lf 139103053652125) (lf 3482023)) (node (lf 14698373275) (lf 1859779) (lf 132507057873101) (lf 113260167282716)) (node (lf 3825606697) (lf 14832738507) (lf 1139544861982818492) (lf 16107044918))) (node (node (node (lf 756688309946753158) (lf 15704408170) (lf 756688309946753158) (lf 756688309946753158)) (lf 3288670225) (lf 14564368537) (lf 3539279)) (node (lf 12013756563) (lf 1414163272302936090) (lf 63229100089443) (lf 3539325)) (node (lf 1286297) (lf 56630687948871) (lf 13577380161132188991536) (lf 12483584058)) (node (lf 58827026571307) (lf 113813011087502) (lf 3350935) (lf 704579))) (node (node (lf 11476885643) (lf 63225610018867) (lf 990912328639266970) (lf 3539291)) (node (lf 47832447000599) (lf 68723570860085) (lf 1612345298024710182) (lf 9664380944)) (node (lf 1368227) (lf 15638143177) (lf 68727329415221) (lf 16107044899)) (node (lf 129205167022219) (lf 63228026200147) (lf 3227941) (lf 13825130574)))) (node (node (node (node (lf 1597575) (lf 14630559834) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 14832804051) (lf 3391803)) (node (lf 11745239183) (lf 16443154611) (lf 123709890977949) (lf 3359083)) (node (lf 50031738724379) (lf 175930450870328) (lf 129207784521898) (lf 15369175064)) (node (lf 56628540203047) (lf 129207314768011) (lf 14020102025498824900700) (lf 138550143057966))) (node (node (node (lf 13355786375) (lf 15704342629) (lf 13355786375) (lf 13355786375)) (lf 792729753094504590) (lf 12617996332616565440534) (lf 3260741)) (node (lf 1204243) (lf 3825655833) (lf 6510338139) (lf 3473779)) (node (lf 1286173) (lf 1745091) (lf 139104396091597) (lf 10469810204)) (node (lf 11879653543) (lf 1062970472097464460) (lf 8658067553) (lf 113262180548666))) (node (node (node (lf 2885804043) (lf 16912449650) (lf 2885804043) (lf 2885804043)) (lf 132503030849709) (lf 1008925627771322520) (lf 3408215)) (node (lf 1220629) (lf 846779546229620890) (lf 125359560868002) (lf 3441023)) (node (lf 1843353) (lf 113812943986823) (lf 16175169712) (lf 13825761358)) (node (lf 58827026554891) (lf 5302198289) (lf 3514795) (lf 15033983072))) (node (node (lf 15944059559947) (lf 63225878470707) (lf 1810525) (lf 3408225)) (node (lf 10268893331) (lf 8389107765) (lf 13282128667113555558440) (lf 128652524994576)) (node (lf 368681) (lf 1663051) (lf 16980549813) (lf 16912449571)) (node (lf 8633913990596238000266) (lf 63227757748243) (lf 3162407) (lf 15369617486)))) (node (node (node (node (lf 1335443) (lf 131956025983066) (lf 1335443) (lf 1335443)) (lf 1433647) (lf 16443482325) (lf 3522875)) (node (lf 13892706443) (lf 16443154581) (lf 121510733389981) (lf 3506539)) (node (lf 12550643867) (lf 1597507) (lf 62129722712109) (lf 10201481240)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 139104664527069) (lf 13825065014))) (node (node (node (lf 11208417415) (lf 933989) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 53332287348809) (lf 3211591)) (node (lf 3422773267) (lf 12416524441) (lf 6376087631) (lf 3342709)) (node (lf 10537361549) (lf 1745101) (lf 8855504637150434525356) (lf 131951865233436)) (node (lf 11879653513) (lf 43435743043599) (lf 1056865) (lf 12483076154))) (node (node (lf 5033517067) (lf 132503030833297) (lf 12765570287955625001034) (lf 3539287)) (node (lf 99516071190675) (lf 846779546229620890) (lf 958565) (lf 83572547584016)) (node (lf 15100780689) (lf 1646665) (lf 64329148424243) (lf 14631067738)) (node (lf 90068884532266470469812234) (lf 7584096333) (lf 3277079) (lf 1597542))) (node (node (lf 918828892453707914) (lf 102816485367955) (lf 53332555816989) (lf 3309923)) (node (lf 31337759301653) (lf 95509714816837451367415836) (lf 15638012073) (lf 85772107743256)) (node (lf 1417385) (lf 58829979639883) (lf 2007225) (lf 11677491246)) (node (lf 4094009387) (lf 119860996235458) (lf 3359023) (lf 13825359950)))) (node (node (node (node (lf 1543626759) (lf 15369764960) (lf 1543626759) (lf 1543626759)) (lf 1360113478899417102) (lf 48934106587159) (lf 3408193)) (node (lf 113811198697607) (lf 30239992635415) (lf 139103322218701) (lf 3309933)) (node (lf 12550627475) (lf 811075) (lf 68727060930605) (lf 95667980976156)) (node (lf 95668720124038) (lf 761933) (lf 139104597410012) (lf 827446))) (node (node (node (lf 13745036271623) (lf 16107044966) (lf 13745036271623) (lf 13745036271623)) (lf 7583703087) (lf 53332287234073) (lf 3408207)) (node (lf 14161191059) (lf 33539064422427) (lf 8657838169) (lf 3219847)) (node (lf 1269911) (lf 1630279) (lf 7584194665) (lf 11678277678)) (node (lf 15637749897) (lf 13893189830) (lf 3219847) (lf 12483182650))) (node (node (lf 13624254603) (lf 1080961229026295952) (lf 121510733439131) (lf 3391835)) (node (lf 1237015) (lf 4094124077) (lf 2007269) (lf 9664118800)) (node (lf 319523) (lf 7047159881) (lf 1666395641519685682) (lf 835619)) (node (lf 129205167038635) (lf 7584096273) (lf 3490077) (lf 933955))) (node (node (lf 43431850270727) (lf 4094074931) (lf 53332555767837) (lf 3457383)) (node (lf 10330573028832560971784) (lf 139100906021021) (lf 1630362445917470794) (lf 10200989720)) (node (lf 1876141) (lf 99739700883462732043010058) (lf 16443580633) (lf 119858445107246)) (node (lf 7315267629) (lf 1744981) (lf 3522863) (lf 827478))))) (node (node (node (node (node (lf 1138823) (lf 933974) (lf 1138823) (lf 1138823)) (lf 15906218155) (lf 5973385237) (lf 3473719)) (node (lf 113809185431691) (lf 7852236853) (lf 123709890978005) (lf 3260777)) (node (lf 50029725442067) (lf 4094107697) (lf 129758144512202) (lf 119856968712216)) (node (lf 56628003282983) (lf 129207314800843) (lf 68727329366109) (lf 128654538260526))) (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 96218744414351) (lf 12617996333166656897094) (lf 3178821)) (node (lf 11879456911) (lf 1515577) (lf 8265136760400524181660) (lf 3359091)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 132507057873069) (lf 10469687324)) (node (lf 7046832169) (lf 15906480331) (lf 1056863) (lf 933942))) (node (node (node (lf 900812294115631238) (lf 138554169589866) (lf 900812294115631238) (lf 900812294115631238)) (lf 7583703081) (lf 15101272265) (lf 3162451)) (node (lf 14161240211) (lf 1414162721943142426) (lf 106993846205060452603936802) (lf 3359103)) (node (lf 1286289) (lf 47834057990151) (lf 132507057856689) (lf 1597475)) (node (lf 58827831877675) (lf 6510207053) (lf 3416479) (lf 1597526))) (node (node (lf 13624369291) (lf 63225878454323) (lf 120960977617050) (lf 3244381)) (node (lf 47832446984211) (lf 33539064438813) (lf 1908841) (lf 119856431841296)) (node (lf 1400995) (lf 14564270217) (lf 13724904574675183108148) (lf 16107462768)) (node (lf 6862972516324592599178) (lf 63227623530515) (lf 3260709) (lf 119860592590926)))) (node (node (node (node (lf 1204363) (lf 15369715802) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 16443416787) (lf 3440955)) (node (lf 13892722831) (lf 12685090997) (lf 139103053766869) (lf 3391851)) (node (lf 50031738707987) (lf 175930450870320) (lf 1941613) (lf 10201382936)) (node (lf 56628003266567) (lf 8043708269824413548682) (lf 14020102025498824900668) (lf 12482723894))) (node (node (node (lf 10134610055) (lf 15705350250) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 1777753) (lf 3293509)) (node (lf 1812127763) (lf 3825639449) (lf 6510338135) (lf 3506547)) (node (lf 10478020865789331144716) (lf 1679561) (lf 139104396091565) (lf 15369207836)) (node (lf 12416524455) (lf 1695823) (lf 1056893) (lf 12482953274))) (node (node (lf 5033287691) (lf 97318524493969) (lf 1794139) (lf 3424599)) (node (lf 15944596496403) (lf 103366643826858) (lf 827491) (lf 3473791)) (node (lf 1843345) (lf 113263121064130) (lf 16175136944) (lf 704547)) (node (lf 58827831861259) (lf 7584096335) (lf 3547567) (lf 1597541))) (node (node (lf 24740957921293) (lf 63225610002451) (lf 53332555817045) (lf 3490145)) (node (lf 10268893319) (lf 4094009373) (lf 13282160193960214593576) (lf 131951059927056)) (node (lf 10773348927599370633250) (lf 50033081294923) (lf 1135041811574325428) (lf 16912769148)) (node (lf 8633913991695749628042) (lf 63228026183699) (lf 3162411) (lf 13825261646)))) (node (node (node (node (lf 1597587) (lf 14630666330) (lf 1597587) (lf 1597587)) (lf 26941189349415) (lf 16443416725) (lf 3277117)) (node (lf 113811198697611) (lf 9002857885867424759956) (lf 139103053766813) (lf 3539307)) (node (lf 14698127515) (lf 581699) (lf 68726792478797) (lf 138548666662936)) (node (lf 96218610196615) (lf 630859) (lf 139104664527037) (lf 704566))) (node (node (node (lf 13355901063) (lf 1876082) (lf 13355901063) (lf 13355901063)) (lf 3288719405) (lf 53332287348761) (lf 3260743)) (node (lf 5570453523) (lf 101716906541208) (lf 6376054863) (lf 3252619)) (node (lf 12684861595) (lf 1876173) (lf 9298226494919463764140) (lf 10469916700)) (node (lf 15637815465) (lf 52232104501263) (lf 3162371) (lf 12483084346))) (node (node (lf 9597722763) (lf 132503030800529) (lf 12765570287955625000986) (lf 3178841)) (node (lf 117108525703317) (lf 102816283967642) (lf 1876195) (lf 85771570872336)) (node (lf 15100747921) (lf 7047028807) (lf 63228563054643) (lf 15033172003)) (node (lf 102816082665643) (lf 6510190609) (lf 3375385) (lf 15705071722))) (node (node (lf 918828892453732493) (lf 98968060313746) (lf 51133398294557) (lf 3359079)) (node (lf 31337759301641) (lf 103916399665309) (lf 1080992018976014504) (lf 10200834072)) (node (lf 1482921) (lf 50033081278475) (lf 1908953) (lf 13087653934)) (node (lf 7315234859) (lf 981901281160872082) (lf 3408175) (lf 138552290541646)))) (node (node (node (node (lf 2617368583) (lf 15033221216) (lf 2617368583) (lf 2617368583)) (lf 1360113478899384334) (lf 52232641470535) (lf 3473729)) (node (lf 13892968591) (lf 1396146674501828646) (lf 123709890863261) (lf 3342701)) (node (lf 14698111123) (lf 1630403) (lf 110016382146554406048989228) (lf 10469425180)) (node (lf 1384489) (lf 893005) (lf 139104597409980) (lf 1876022))) (node (node (node (lf 40133852274697) (lf 933990) (lf 40133852274697) (lf 40133852274697)) (lf 62125695688721) (lf 12691760790363645214744) (lf 3440975)) (node (lf 10403111059) (lf 32439015923739) (lf 12987084341976450695256) (lf 3375485)) (node (lf 1269903) (lf 47834058006599) (lf 62129722695729) (lf 442403)) (node (lf 8560118009301034123400) (lf 113813011087502) (lf 3285391) (lf 138550948364346))) (node (node (lf 10403045515) (lf 1080961228892078224) (lf 121510733373595) (lf 3440987)) (node (lf 47830433718291) (lf 4094124061) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 352291) (lf 14564270279) (lf 1666395090623021106) (lf 1335398)) (node (lf 102816082649227) (lf 1728595) (lf 3522845) (lf 1597554))) (node (node (lf 43433863553039) (lf 7852171315) (lf 68725987057741) (lf 3506535)) (node (lf 10268876937) (lf 139100905971869) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 1876149) (lf 99740291179273090748661770) (lf 16443580601) (lf 123156980039726)) (node (lf 7315365933) (lf 5973385299) (lf 3309875) (lf 1876054))))) (node (node (node (node (node (lf 1204359) (lf 16912449622) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 7852499029) (lf 3522871)) (node (lf 9731956871) (lf 12416622771) (lf 123709890977997) (lf 3309929)) (node (lf 32437539397643) (lf 175925887434800) (lf 129758144512170) (lf 123155503644696)) (node (lf 56628540153895) (lf 120410416439435) (lf 68727329366077) (lf 131953073193006))) (node (node (node (lf 9597689991) (lf 835685) (lf 9597689991) (lf 9597689991)) (lf 792729753094504590) (lf 12617996333166656897046) (lf 3195205)) (node (lf 11879456909) (lf 3825655861) (lf 9298154428528259072156) (lf 3391859)) (node (lf 120409073868939) (lf 1646787) (lf 139104127639757) (lf 119857237147676)) (node (lf 7046897705) (lf 15906611405) (lf 25636634718) (lf 16912449590))) (node (node (node (lf 900812294652502150) (lf 16107061360) (lf 900812294652502150) (lf 900812294652502150)) (lf 7583703057) (lf 15101272217) (lf 3277139)) (node (lf 14161436819) (lf 103916399648939) (lf 106994141352965631956762658) (lf 3383707)) (node (lf 1843357) (lf 56630687883271) (lf 16175169768) (lf 1597603)) (node (lf 32438747488267) (lf 5302231057) (lf 3449251) (lf 14631329882))) (node (node (lf 13624500363) (lf 63225475784723) (lf 120960977551514) (lf 3318163)) (node (lf 47832446984199) (lf 68723570860061) (lf 62129454243881) (lf 123154966773776)) (node (lf 1466531) (lf 15638012041) (lf 13724936101521842143284) (lf 933923)) (node (lf 8633913991695816810658) (lf 63228026216531) (lf 3309861) (lf 123159127523406)))) (node (node (node (node (lf 1335435) (lf 14630568026) (lf 1335435) (lf 1335435)) (lf 15906218125) (lf 14832836821) (lf 3473723)) (node (lf 113811198713999) (lf 12685058197) (lf 121510733455517) (lf 3441003)) (node (lf 50031738707979) (lf 175930450837552) (lf 68727060930667) (lf 128653061865496)) (node (lf 56628540137479) (lf 8634004080183119200394) (lf 14020102025498824769596) (lf 548918))) (node (node (node (lf 11208351879) (lf 16107044965) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 53332287348821) (lf 3342661)) (node (lf 3422740499) (lf 3825541145) (lf 6510338127) (lf 3277173)) (node (lf 10478164998020038606868) (lf 1745097) (lf 132507057627309) (lf 10469818396)) (node (lf 15637749927) (lf 5302214727) (lf 8657969249) (lf 119859250413626))) (node (node (lf 2885902347) (lf 132503030849705) (lf 51133398278171) (lf 3473751)) (node (lf 29139004497941) (lf 103366643826842) (lf 860261) (lf 3506559)) (node (lf 10537345169) (lf 109964519030918) (lf 132506990739632) (lf 1335382)) (node (lf 90067113590792198824411146) (lf 6510206993) (lf 3383707) (lf 1876163))) (node (node (lf 774704907479523466) (lf 63225878437907) (lf 53332555817037) (lf 3514795)) (node (lf 83573018345606) (lf 8389107757) (lf 16175145161) (lf 9664610320)) (node (lf 1384611) (lf 58829979623499) (lf 2007273) (lf 11677384750)) (node (lf 1417261) (lf 102157552558725185994768402) (lf 3244331) (lf 128656685744206)))) (node (node (node (node (lf 873787397950750854) (lf 138553095848026) (lf 873787397950750854) (lf 873787397950750854)) (lf 26941189349391) (lf 9003002018649834406036) (lf 3350935)) (node (lf 11745222791) (lf 31339772796967) (lf 139103322218709) (lf 3178861)) (node (lf 120407060603019) (lf 614467) (lf 68726792478765) (lf 10469269532)) (node (lf 95668787273890) (lf 6241755211) (lf 139104664395965) (lf 14630469686))) (node (node (node (lf 13356032135) (lf 16913309820) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 48934106505241) (lf 3342663)) (node (lf 10403094675) (lf 1531963) (lf 1843297) (lf 3449251)) (node (lf 14832345243) (lf 1876181) (lf 9298240007367613317292) (lf 138548935098396)) (node (lf 12416524425) (lf 12322848423038629232654) (lf 3187075) (lf 128655343566906))) (node (node (lf 10403029131) (lf 797232803100295312) (lf 12765570287955624935450) (lf 3211609)) (node (lf 810733705035423890) (lf 1548349) (lf 1908965) (lf 10939924496)) (node (lf 123155772539024) (lf 729161) (lf 1666395641519816786) (lf 15033720928)) (node (lf 129204361732267) (lf 7584096329) (lf 3522841) (lf 16107044931))) (node (node (lf 1171471) (lf 1482805) (lf 68725718605853) (lf 3408231)) (node (lf 10330573028832560988180) (lf 139100906021045) (lf 1925227) (lf 10939990040)) (node (lf 1876137) (lf 58829174300683) (lf 1908921) (lf 113261375242286)) (node (lf 4094042157) (lf 116562394103954) (lf 3440943) (lf 14630469718)))) (node (node (node (node (lf 4764852231) (lf 128657893703776) (lf 4764852231) (lf 4764852231)) (lf 1360112928808026126) (lf 52232641470487) (lf 3506497)) (node (lf 7600842263877932630150) (lf 1396146674501828630) (lf 139103322218653) (lf 3285391)) (node (lf 12550627467) (lf 1663171) (lf 110016824881924623227781164) (lf 102265050841116)) (node (lf 3288670247) (lf 630797) (lf 139104597278908) (lf 835638))) (node (node (node (lf 84122371432583) (lf 16912449638) (lf 84122371432583) (lf 84122371432583)) (lf 3288702993) (lf 12691792317210304249880) (lf 3457359)) (node (lf 12013723795) (lf 1414163272303001642) (lf 15101305049) (lf 3391869)) (node (lf 1237135) (lf 56630151028807) (lf 7584194609) (lf 1335350)) (node (lf 1400875) (lf 13893189774) (lf 3293443) (lf 13825065027))) (node (node (lf 11476787339) (lf 1466419) (lf 120410684874907) (lf 3473755)) (node (lf 30238247673863) (lf 8389107771) (lf 1612345848116297766) (lf 13087408144)) (node (lf 417827) (lf 15638012103) (lf 2007157) (lf 15704342563)) (node (lf 129205167055019) (lf 50033618231379) (lf 3178789) (lf 16912449603))) (node (node (lf 43433863536651) (lf 4094107701) (lf 53332555702301) (lf 3178857)) (node (lf 7969822186296669536392) (lf 139100905906333) (lf 1630362445917274154) (lf 13087473688)) (node (lf 1026919682631073954) (lf 120410416455883) (lf 134155989614776) (lf 11677769774)) (node (lf 11879686315) (lf 7852433491) (lf 3359031) (lf 835670))))) (node (node (node (node (node (lf 1335431) (lf 123159932829786) (lf 1335431) (lf 1335431)) (lf 11879686285) (lf 14564368595) (lf 3359035)) (node (lf 113809185431687) (lf 12685058227) (lf 139103322218715) (lf 3342697)) (node (lf 50029725442059) (lf 1441222253529727024) (lf 129758144315562) (lf 10201374744)) (node (lf 30239724199943) (lf 129206509461643) (lf 68726792364093) (lf 11677876270))) (node (node (node (lf 11208302727) (lf 1876070) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 12617996333166656798742) (lf 3227973)) (node (lf 792713258540826760) (lf 3825655849) (lf 9298167940976408625308) (lf 3424627)) (node (lf 8043618171440365453450) (lf 1679555) (lf 139104127639725) (lf 123155772080156)) (node (lf 7046766601) (lf 15906480269) (lf 8658067569) (lf 13087752250))) (node (node (node (lf 1812062219) (lf 138554572243056) (lf 1812062219) (lf 1812062219)) (lf 97318524526737) (lf 14564270233) (lf 3359063)) (node (lf 7748434236364146507923) (lf 103916399583387) (lf 106994141370980030466244642) (lf 3408255)) (node (lf 1253521) (lf 98530627489893313900199942) (lf 132506990739632) (lf 13825064995)) (node (lf 58827831894059) (lf 6510207049) (lf 3482023) (lf 15033172035))) (node (node (lf 7453250302387237781643) (lf 32439284424723) (lf 120410617757850) (lf 3375457)) (node (lf 10256777027746147745798) (lf 4094074909) (lf 57731273269289) (lf 9664512016)) (node (lf 1859747) (lf 1044953874296258696) (lf 16980549845) (lf 1335410)) (node (lf 8633859947400709554314) (lf 50033618214931) (lf 3326245) (lf 13825253454)))) (node (node (node (node (lf 1597579) (lf 128657491050586) (lf 1597579) (lf 1597579)) (lf 8707709976289488486540) (lf 16443449557) (lf 3506491)) (node (lf 11745222795) (lf 16443220149) (lf 139103053766861) (lf 3457387)) (node (lf 10537361555) (lf 1441222253529727024) (lf 62129722712141) (lf 131951596797976)) (node (lf 88858040197222780681601030) (lf 8634058123378647646346) (lf 14020102025498287898684) (lf 1597494))) (node (node (node (lf 13355835527) (lf 16108003440) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 48934106603545) (lf 3162439)) (node (lf 5570224147) (lf 12416622745) (lf 6376087639) (lf 3309941)) (node (lf 10478164998020038606860) (lf 1876169) (lf 139104127393965) (lf 128653330300956)) (node (lf 12416589993) (lf 5302214671) (lf 1056881) (lf 123157785346106))) (node (node (lf 5033385995) (lf 132503030849681) (lf 50033349713947) (lf 3490135)) (node (lf 46731190542357) (lf 103366643761306) (lf 893029) (lf 3539327)) (node (lf 15100780697) (lf 113263053914246) (lf 64329148555315) (lf 14630469667)) (node (lf 90068884478223274941366282) (lf 7583948817) (lf 3375377) (lf 835651))) (node (node (lf 918820095555379338) (lf 92487031319405306755432466) (lf 68725987057755) (lf 3162467)) (node (lf 1253401) (lf 8389107741) (lf 16175145129) (lf 138548129792016)) (node (lf 1482915) (lf 58829040082955) (lf 2007257) (lf 102266258800686)) (node (lf 3288703019) (lf 120410819158163) (lf 3309867) (lf 131955220676686)))) (node (node (node (node (lf 1105927) (lf 15033213024) (lf 1105927) (lf 1105927)) (lf 1360113478899417126) (lf 48934106587207) (lf 3375425)) (node (lf 13892706439) (lf 31339772698647) (lf 123709890928797) (lf 3244397)) (node (lf 120409073885339) (lf 680003) (lf 68727060930637) (lf 10940022812)) (node (lf 92370185240710) (lf 7315497035) (lf 139104127525053) (lf 15033172022))) (node (node (node (lf 7305658333200028598407) (lf 15704342630) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719377) (lf 53332287332377) (lf 3162443)) (node (lf 12013707411) (lf 33539064487979) (lf 6510321753) (lf 3187075)) (node (lf 14832607389) (lf 1026937276964864194) (lf 1974385) (lf 11677319203)) (node (lf 15637881001) (lf 113813078204559) (lf 3195139) (lf 131953878499386))) (node (node (lf 11476770955) (lf 1080961229026328720) (lf 12765570287405265141786) (lf 3359067)) (node (lf 954862087519248530) (lf 4094124085) (lf 1941733) (lf 95667175669776)) (node (lf 1335331) (lf 860233) (lf 1666395641519816754) (lf 1335397)) (node (lf 102815948431499) (lf 6510157841) (lf 3375389) (lf 16107724912))) (node (node (lf 43431850270731) (lf 3825639475) (lf 68725987057749) (lf 3424615)) (node (lf 10330573028832560988168) (lf 139100906021037) (lf 59930564976683) (lf 95667712540696)) (node (lf 1482925) (lf 58829979607051) (lf 1777849) (lf 11677646894)) (node (lf 3288702989) (lf 119860928987282) (lf 3457327) (lf 15033172054)))) (node (node (node (node (lf 2617434119) (lf 131956428636256) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 47834326425623) (lf 3522881)) (node (lf 10035244958226898321416) (lf 1396146674501730326) (lf 139103053717661) (lf 3375473)) (node (lf 14698111115) (lf 1728707) (lf 139104396091627) (lf 13087506460)) (node (lf 7046766631) (lf 7315628109) (lf 139104060407996) (lf 15704342582))) (node (node (node (lf 92919001325703) (lf 131957099724906) (lf 92919001325703) (lf 92919001325703)) (lf 7583703085) (lf 15101272277) (lf 3490127)) (node (lf 14161207443) (lf 1414163272303001626) (lf 15101296856) (lf 3416479)) (node (lf 10335993998) (lf 56630687899719) (lf 7584161841) (lf 12482723875)) (node (lf 32438747504683) (lf 13893157006) (lf 3326211) (lf 13826023502))) (node (node (lf 13624270987) (lf 32439284441139) (lf 120960977617098) (lf 3490139)) (node (lf 47830433718279) (lf 33539064504349) (lf 1612345848116068390) (lf 113259361976336)) (node (lf 811043) (lf 13490512009) (lf 68727329415253) (lf 15704809578)) (node (lf 129204361715851) (lf 63227757764691) (lf 3195173) (lf 16913031292))) (node (node (lf 43433863536647) (lf 3825639445) (lf 68725987057693) (lf 3211625)) (node (lf 1269787) (lf 851282596235411612) (lf 1630361895557480490) (lf 113259898847256)) (node (lf 1368103) (lf 129206509478091) (lf 2072701) (lf 15369355310)) (node (lf 12684992683) (lf 5704933397) (lf 3408183) (lf 15704342614))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212e12282390dad 0x17d2426c6c50ce5 0x1741de484f8d6a 0x214e362861690a3) (w 0x187a42ac08d0779 0x914186461f8b96 0x216636285f090af 0x216e2e686c30b49)) (q (w 0x169433386c50d85 0x217e362860690bb 0x5ac31586650bc9 0x19e2431c32310c3) (w 0x219e27088658b8e 0x117a434c8530be1 0xc84281486b8706 0xce41dc486d863a))) (q (q (w 0x21c602d83bc90df 0x8ba439c38508ca 0x62410b487583ba 0x21e611c830c90ef) (w 0x21ee40884710e61 0xf0243ec6cd0b49 0xb6c398487f8672 0x220e04d822c9103)) (q (w 0x221625484ab0fe9 0x22143fb84af100d 0x221e0e38218910b 0x166a444c2dd060d) (w 0x185a445c1ff0406 0x147c2a2488d90be 0x1c841c1872e911f 0x147c28148918e4a)))) (q (q (q (w 0x225604d87e09127 0x225e3e1874d0029 0x1874335c66d0cd5 0x18f6350863c9133) (w 0x18fa44dc4450af9 0x1714300463f8cda 0x1af435f8618913b 0x195a450c30b113f)) (q (w 0x229633388a38d8a 0x18222e4c5c90c1d 0x172432f460f8d7e 0x229e2d887ae8b93) (w 0x22a62d885ab1045 0x16c440348ab829e 0x1f143a88014915b 0x205425788048ea3))) (q (q (w 0x1dac3ef8014915f 0x1d543e480149163 0x1e9c3a080149167 0x1b2636485a48e83) (w 0x22d624c8495066d 0x22de3bc809b0fc5 0x22e625884b30fe9 0x86c45dc5c70bed)) (q (w 0x2443f2461b8c36 0x24400a48bd9166 0x12ac3e1874d0fc2 0x12cc3fb48bd917a) (w 0x22f645e88bf895a 0x23063f2809b0ef5 0x12ac3f0809b0eed 0x12bc3ca48c39182))))) (q (q (q (q (w 0x12bc40548c58f26 0x47c00a48c78ff6 0xc7c22f48c98236 0x1b142fe48cb863a) (w 0xa7c467c617119b 0x135c26c859891a3 0x192e35a864a91a7 0x52323c6c50c8d)) (q (w 0x1b2a39ec78f0e7a 0x17de2d285f70d42 0x172c2fc48d58436 0x235e325863a8bf3) (w 0x1af246cc48f066d 0x26c09f48db8d7e 0x237e04d822a91bb 0x23863fd874d02f9))) (q (q (w 0x5f2471c6230645 0x179a3b5c8350ed6 0x21822e0c16b0b82 0x118a13fc32304fe) (w 0x226418545e7817e 0x2266090813e90c3 0x23963d784ab0f55 0x48408e81190ea1)) (q (w 0x474047813e91cf 0x47408c801491d3 0x1e5c468830e91d7 0x23be30d830a91db) (w 0x1924478c6bf0cb1 0x23d645a84be91e7 0x137c47bc8650c99 0x213e427860091f3)))) (q (q (q (w 0x18ea47dc31b0699 0xf94406463b8d6a 0x1cd247fc83b11fb 0x1b0a480c2dd05b6) (w 0x1b0e2d2830b10a6 0xb6c396490385de 0xb6c3dc49058f66 0xbbc3c449078e66)) (q (w 0x1dcc00a49098e32 0x1d2400a490b8e72 0x130440e47498f7e 0x1b3633686cc921b) (w 0x201a487c3610a95 0x2446393882308ea 0xb02489c6c50d11 0x1ebc39382e5038e))) (q (q (w 0x245607f81210226 0x97413482cd0f5d 0x246611b830c922f 0x168c11b861b0619) (w 0x1a9a48ec1891237 0x2486305891f8d6a 0x142c2868547103d 0x1b1636286a29247)) (q (w 0x151a492c50b0a91 0x214c34449278a16 0x6bc12a46898612 0xc6c18e83b890a7) (w 0x163444f83089253 0x1e540c4880c9257 0x24be35f85fe925b 0x232c2338113094d)))))) (q (q (q (q (q (w 0xc7418f83270652 0x14342a488009263 0x135c29949338a16 0x24de01983be926b) (w 0x24e6142828b0599 0x62449dc22d0ef5 0xda443f493d82fe 0x1a2c33c84f909c2)) (q (w 0x17fc30185c30b8e 0x248e491893d053e 0x5f249fc5a30619 0x48449c822f03fa) (w 0x5fc0c487af0ef6 0xa8c14e829f04d2 0x25060d788190eaa 0x10842ad829909c1))) (q (q (w 0x19cc3518941083a 0x24fc30b85cd0bfa 0x1a8e25582a30462 0xb744a0c6170611) (w 0x48433987af0b9a 0x364210813f09c2 0x1304351893d1246 0x1e5c40d88210fca)) (q (w 0x168c2558823103a 0x221445f85750546 0xc2444682be8ce7 0x48447282dd04d2) (w 0x22142d1813f01fe 0xb3405e82728d47 0xb743d581211272 0x2382491c74d05aa)))) (q (q (q (w 0x8b411781d3035e 0x1eac3bb81211272 0xa7c134817f0312 0x185c2e685fd053a) (w 0x1a8c06c89230612 0x1ff440188050f26 0x221415185a30ce6 0x874427829a8ce7)) (q (w 0x1b82351c269038e 0x1e4c0c4808b1236 0x1d415187fd0fc2 0x1382427c8bf1186) (w 0x1a9433c855b0836 0x17fc30185c30b8e 0x79a491c29b0837 0xb34169894383fe))) (q (q (w 0x1ebc491825d128b 0x25c459811b0d46 0x1f9426081890122 0x20743cb881b1042) (w 0x84442784ab0eaa 0x221433980751186 0x2512339c2a3117e 0x22143f281210122)) (q (w 0x2512427c7550966 0x23ae048809711d6 0xb34169805d1285 0x1f9425888069287) (w 0x250c3e488eb0242 0x1adc2d949438eaa 0x5ac00085dd128f 0x252e0e081c91293))))) (q (q (q (q (w 0x208435189430f5d 0x250e12e821100ea 0x13340b5851109d5 0x15541ff80f8929b) (w 0x69c272851d0abe 0xc8c21b894d02d2 0x72427d84ff06de 0x16dc2e8800101ce)) (q (w 0x1774311867d0d2a 0x18cc2da85b90b76 0x841a3862f0c62 0x1384266831306a6) (w 0x180433b829f09ba 0x17142e9868b0d4a 0x17cc2fa85cd0b86 0x130425584ad0be2))) (q (q (w 0x1ea404586da81cf 0x239c04286e281f3 0x12a407c82d30242 0x8740de891b095a) (w 0x1a8c135826101ce 0x39e12e815d00ea 0x1fc4045891b0dd9 0x1d44a184ad01ce)) (q (w 0x1fb447587b481cf 0x1d7c42084ad04d2 0x844073881d0fa6 0x248c3fb40e784ba) (w 0x39c410881d0982 0x138c2a5880081f3 0x130437084dd0476 0x8c43f088030116)))) (q (q (q (w 0x69e16a830882d3 0x180c2e3867902d1 0x3e425584ad0436 0xa6c30085c50bea) (w 0x1ba2073c07501ce 0x1d43f6808b1236 0x39e07c80e7095a 0x230207cc6bf0d49)) (q (w 0x12b44614169917e 0x39e073816982d2 0x39e073818902d1 0x974134884f0f5d) (w 0xdbe073881a82d3 0x1f843d5809b11d5 0x12ac256874d0f86 0xdbc25587fc87ff))) (q (q (w 0x71c10e40e781ce 0x16de255879286df 0x185c48c45b981ce 0x39c2dc87968b77) (w 0x8440b487f681cf 0x20843cb88bf1186 0x1a9435f867482d3 0x10842ad84e10b73)) (q (w 0x106c150441d883a 0x62420ec41d0837 0x207426081690f2e 0x208445f88c30fee) (w 0x185c18544219036 0x17c439185cd05de 0x1b8411b821b0282 0x230c380808b0312))))))) (q (q (q (q (q (q (w 0x1ff415488050fc2 0x12b407380750b46 0x152a073c4210956 0x21a418545d189de) (w 0x8dc16e85d38432 0x1e4a317c1c70b46 0x39e21084ab01ce 0x10862da85b30001)) (q (w 0xef22d9c1890ff9 0x24cc2c745b5870a 0x200a318c5a30d76 0x19e6150863384d2) (w 0x18c42f98231042d 0x181c30485cd0b86 0x18c60e381890582 0x4fa33ec035077d))) (q (q (w 0x24ea2f3c11b0bce 0x22cc3728031046e 0xb3439380bd0286 0x24fc18482d505de) (w 0xa7c2fe85cd0c2e 0x1f942d182a90b6a 0x48409f80d9117e 0x16d445946a3910a)) (q (w 0x1c14352c0e901d6 0x2214090813f0d46 0xc2a351c8bf0fca 0x168c11b8915111a) (w 0x13fc2608820909f 0xda430685c70d1e 0xd40de83c10582 0x213c3bd822d0456)))) (q (q (q (w 0x3fc08f811b1166 0x51c37286a5027e 0xb7445f87e5110a 0x1e5c49e86a30f5e) (w 0x17f42e68940909f 0xaa4070888d853e 0x1ebc16e884f0e0a 0x1fdc2d1893d0d46)) (q (w 0x7f40f446a38f2e 0xafc1348820909f 0xc2c30b85cd0c0e 0x230607f87970b46) (w 0x2302475c6bf0be5 0x1dea460c2dd0462 0x23b40bf8189045e 0x1c142da82a9109e))) (q (q (w 0x230409f80d90d4a 0x22142d182b505ba 0x1e5c45f87e50eaa 0x4dc25348c18462) (w 0x22cc195832d0bce 0xb341df803311f6 0x17342fe829d04ba 0x16d4154893f0c2e)) (q (w 0x4fc06c86a50e0a 0x8c446087af0242 0x208c44280e70d46 0x1e5c45f87e5103a) (w 0x19f411746a39036 0x6f40e387770d4b 0x8b2460c6070582 0x8dc07e8777004e))))) (q (q (q (q (w 0x51c2a386e10ae6 0x142c28687011002 0x163c06482a90462 0x1aec09683090616) (w 0x23042e685d70c2e 0x3263c982dd0b46 0x2306117884f0459 0xc43fe86310eee)) (q (w 0xb7423f87930192 0x44c00a88e50e46 0x3fc08f81210236 0x20143a687ff0ce6) (w 0x1a8c25588bf0fc2 0x326442893101ce 0x16d40bf884f045d 0x18c615a874d0cf2))) (q (q (w 0x225a339c409094d 0x4fc07580e90b6a 0x23b62d98776909f 0x17342fe86790c62) (w 0x168c118830b0c2e 0x5fc11688ec8c63 0x185c2e685fd0cf2 0x168c16e86310612)) (q (w 0x50c37046318552 0xbbc11b89158e46 0x173430b8309061a 0x251412e829d0bfa) (w 0x246e3a685a30eee 0x17341668617034d 0xa7c07685fd017a 0x3642d1817f0062)))) (q (q (q (w 0x14341278800834f 0x11a409b858f02aa 0x225a491c2d50b46 0xb3449185e7126e) (w 0x17f435e829d04ba 0x185c30c85cd0b86 0x69c1168231061a 0xaa431887ab1236)) (q (w 0x1e4c42787010b6a 0x1f84064813f01b2 0x1a8c25587ff100a 0x39c2d188bf110a) (w 0x5840b1822e8193 0x652318c8c101cf 0x484231419582c2 0x213e0c4829e8d47))) (q (q (w 0x163a2e5c5cb0c21 0x11fc17285030a16 0x1fec40287230992 0x24c408984ab0b46) (w 0x1f82308c8850192 0x32430888850706 0x1aec0b184ab095a 0x140a308c6070b9a)) (q (w 0xe0c3fd88c18992 0xb942c7850b0fc2 0x12ac25685a308fe 0x248e15487009237) (w 0x246c40249338282 0x32449889330e46 0x36414e88850956 0x9a40b18611027e)))))) (q (q (q (q (q (w 0x17fc30385cd0d76 0x872308c6090b86 0x12ac25688c30b66 0x18242e185f3037a) (w 0x2012304c61100ea 0x9a430482bd05ba 0x2302304c1bd0956 0xb3409b84a7074a)) (q (w 0x119420483f5018a 0x1eac1c1812108ce 0x22143fd87c30fc2 0x184625584ad0192) (w 0x1842460c0d9027d 0xef2304c1630c12 0x18243c946118136 0x25c1de46098956))) (q (q (w 0x12ac30488029237 0x24ee26485088c13 0x624270493d8706 0x1d3449e87e0927f) (w 0x12ac25680c90ff6 0x1322256c9310c12 0x2212304c16709a6 0x18c28444ad895a)) (q (w 0x22fc3f2493180c2 0x6f4160493d8706 0x181e2e6822f0c0e 0xef24a0c3831235) (w 0x22fc3f289438706 0x25c25688850192 0x47c45988bf0fca 0x253644284ad0236)))) (q (q (q (w 0x253e02e805f0a11 0x20643aa87c91275 0x22fc3f280c90706 0xb3249dc4ad110a) (w 0xe940f184a7026e 0x24ec30485030406 0x119c23280c507de 0x25c1c18091117a)) (q (w 0x32445f87e50136 0x221425687550f92 0x2fc1fa493b929a 0x24ec25687c9027e) (w 0x253423384650812 0x12b4442893d110a 0x12ac3f040c98192 0x22141c184ad8fca))) (q (q (w 0xf643f7493b917e 0x253628f8504927b 0x16624a8c55d0aad 0x104425149538aba) (w 0x77411549558b3e 0x25564aa859a92af 0x25662ae82d50b39 0x16624adc6170619)) (q (w 0x16dc3cb495d8a3e 0x257e03a82188b6f 0x119c18f86090a11 0x18224b0c8851276) (w 0x221449d8467063e 0x165c16681e292c7 0x25844b185030a4e 0x119445e8011018a))))) (q (q (q (q (w 0x24404b809b08ce 0x221449d80c90276 0x236624588d8917b 0x22f41de496188be) (w 0x22fc25648bd9276 0x22ca45ec8bd095b 0x24ee01988970956 0x258e18488cf0539)) (q (w 0x25962aa850b12a5 0x1a3a4b3c12308c5 0x25ae30689698d42 0xa3c2cc496d89fe) (w 0x824115496f8b3e 0x81411549718406 0x25c42cf897383fe 0x25d60d4822a92e3))) (q (q (w 0x8bc0d48031032d 0x18411749778456 0x9a415f49798c62 0x13f44b582c092f7) (w 0x25f635f868a92d7 0xef4256497f8bfe 0x183416d82c09303 0x13fc4c1c68f0b8e)) (q (w 0x206c4c083690982 0x71c089872701fe 0x22f440e89790ef6 0x221409f812111ca) (w 0x5449d80351042 0x12b41c287550bce 0xefc4c0831d110a 0x1dea4c2c4ab095a)))) (q (q (q (w 0x106c0bf81890c62 0x206c41082690982 0x36445e881d070a 0x261422d813f0f2e) (w 0x12ac25688851302 0x24ec1df441b91ca 0x4fc1c28987817a 0x26044c2845b1313)) (q (w 0xb324c5c4ad110a 0xe142cb8987930e 0x116c09f80c9095a 0x106c4428981130a) (w 0x55412580a6931b 0xefc49d835f01d2 0x1c40be898b128a 0x22f42cd82f705ea))) (q (q (w 0x1d54256838506fa 0x12ac40c88d90926 0x116c09f80c9063a 0x106c4428981130a) (w 0xa24139435f931a 0xd7c2ca82cd017a 0x261422d813f0836 0x221406484ab0eaa)) (q (w 0xe144c3435f9302 0x22144c08121027e 0x4844c4441b895a 0x1d5625688851302) (w 0x24ee07580e90029 0x5540d3824b0459 0x1d544a2893b1246 0xbdc17a82f911c2)))))))) (q (q (q (q (q (q (q (w 0x48409f87930836 0xe1418e88bd0192 0x1d3444284ad1302 0x18c447641a786be) (w 0x13fa125c67902fe 0x1304401441b8982 0x1d5627f86798ffa 0x170e2ff85c30d16)) (q (w 0x6f40e389770eed 0x22f43ff83690b86 0x26043a681a711ca 0x3643c9824b06be) (w 0x22142568981070a 0x69c472835f117a 0x1ddc33e89788497 0x1b822e1c7ff038e))) (q (q (w 0x1a3c3aa48ed828e 0xb54160860d0b8e 0x1d3408d80150b86 0x2214256831d070a) (w 0x2394125813f01fe 0x22f41af87ff034e 0x13f22e3c98106d2 0x171c2cf850b1306)) (q (w 0x116c00a87230b86 0x4fc07f811b0226 0x1d340d388e50496 0xda41c2835f0ffe) (w 0x22142568981063a 0x1a320d3c8bd0192 0x155427c86a70d6a 0xd7e24981548497)))) (q (q (q (w 0x11922e1c5cb0579 0x3bc04580c906be 0x25c00a88850236 0x1f0c25680910e9a) (w 0x23ac345435f834e 0x183627f82190b8f 0x1eac16782f902a9 0x230c06481bd038e)) (q (w 0x22c45e87ff117e 0x1d3404b80150236 0x1f0c0d384ad0122 0x180414d40c9910a) (w 0x19e43ff45c58b8a 0x8dc3064601917a 0xd7c1b480c90c02 0x22f43ff807501de))) (q (q (w 0x22c37088bf1186 0x1832064c1a7095a 0x31423383690cf2 0x185c18582db07fe) (w 0x168c10c85f10b9a 0x1fdc45e87ff00ea 0x1b8445f88c3046e 0x46c0a087230116)) (q (w 0x2443a68097002a 0x22143e181a7095a 0x86a064c0c90e02 0x185c2e685f10b66) (w 0xb3c3c982d50616 0x3240de81c70f56 0x54370811b046e 0x1f0c04880970116))))) (q (q (q (q (w 0x230c25687ff0e9a 0x22f42d188bf110a 0xb4a064c1a700ea 0x142c27c40ef8242) (w 0xc7418f846686bf 0x12b635b864287ff 0x130420e45f18c46 0x230c0c481691042)) (q (w 0x12ac40e84b3034e 0x136a0b4c8bd0192 0x1adc31b41a789c6 0x206c0b485b6883b) (w 0x12fa064c0c90956 0x26c4854169890e 0xe0c23345b7812e 0xb4c0b189448c03))) (q (q (w 0x18de2d188568c1b 0x190e3c282370dd5 0x190a345c2110472 0x14342c746439096) (w 0x1d3622e813e8d4f 0xcda35ac6b50ced 0x103419b4755890a 0x2216221833690af)) (q (w 0x196245ec35b066d 0x120c3aa4659925e 0x9640b88256917f 0x9664b284f884af) (w 0xf02461c96909f9 0x1bd400a43c18136 0x1aec2c746f58dfa 0x251c31148e58b9a)))) (q (q (q (w 0xe4311c3230002 0x3dc06780cb0076 0x5b400a403981ea 0x1b8c1e788108077) (w 0x1f8c25787e0819f 0x12cc3f440f59172 0x8c42a640f78ff6 0x23ae207859882db)) (q (w 0x248e3e184b30f7d 0x24be3f684b30ffd 0x24ee37084b30dbd 0x25163ba84b30eed) (w 0x251e40084b30fdd 0x25963d584af0f59 0x25e63fa81090e45 0x9a441d81890f0d))) (q (q (w 0x17342fe829d053e 0x17362d1830d0c2e 0x17f63fe84af1019 0x26063bb84af0ef1) (w 0x260e38084af0e05 0x26163b682a90ded 0x261e40084af1021 0x1192430c8610975)) (q (w 0xee24c4c48f0702 0x121c2ce498b8706 0xa74467830c931b 0x119c1d08462919f) (w 0x217642e84ba931f 0x11444c8c8f10d8d 0x16a423789938b4a 0x196414e49958952)))))) (q (q (q (q (q (w 0x19661f2826908a6 0xdae1b583730c45 0xe324cbc20b0b31 0x2666231845f00c6) (w 0x266e2d582ef0611 0xb32299c3a50a65 0xaec2ad499d8242 0x239432b42bb89fe)) (q (w 0x143427c465788a2 0xf9c1ee862291cb 0xf9e21f888487bb 0x152c2a282090a65) (w 0x1a3c350865c910b 0x1a8627f84510d1f 0x267e144828f0595 0x8ba4d0c46f08a9))) (q (q (w 0x18c438497592ea 0x114c45284ba90e3 0x268e2928502914b 0xf2c3c249a586fe) (w 0x18b41e38322934f 0x1694366864e9353 0x26ae36385a48d9b 0x1c624d6c47f10b9)) (q (w 0x11bc238878905f2 0x1af435f89aa935f 0x11bc42e49b18b12 0x1af435f86c69367) (w 0x18b631683228d7b 0x163a35fc091027d 0x20c1de46c7913e 0x26d6336864e913f)))) (q (q (q (w 0x1af62d286bd0b1d 0x26de07081490ded 0xb0c4dcc5cb0d9d 0x188430249bb8b4a) (w 0x169414e86cf0c0b 0x1dcc39c88c8937b 0x232617282be8e73 0x1dba4dfc14b04a9)) (q (w 0x51c36b49c18596 0xd324e1c6f7079a 0x27021a6c3b91236 0x12fa4e0c2d505ba) (w 0xc8a4e2c337074a 0xdfc1a646278c4e 0x121422f49c7866e 0x18ac19149c98702))) (q (q (w 0x1b2e36585a48c57 0x136c270819f09d5 0x17c62f883229397 0x273626d84e30a89) (w 0x119a32fc66d0cbd 0x26e42d249cf824a 0x151433d81a69373 0xe2a327c64f0cda)) (q (w 0x2746282850300ca 0x19da4dcc9b9057d 0x2644229463b8c76 0x25c1df46778b4a) (w 0x274e27185469323 0xb1616281ff03c5 0x18224eac2a90619 0x5840cc46098642))))) (q (q (q (q (w 0xfce18f83f28333 0xd3a2b5c4d90ad5 0xc6c1a5434f8636 0x9ce0b282728697) (w 0x7920f1c16303c5 0x58c0f441e582c6 0x79e0b181e683d3 0xfc21c5c31d0715)) (q (w 0xc7c1fa43f1863e 0xfde18f83f687eb 0x7aa0cbc161032d 0xc741c741eb82c6) (w 0x14c626b8530871f 0x13ca1c6c31d0719 0x135c29a44f389aa 0x16de04885b68a6b))) (q (q (w 0xb12264c1670991 0x56c0e742c582ca 0xdee18a837a839f 0x7421bcc31506f1) (w 0x133427441d182b6 0x13ae26684ea89d3 0x158a2b2c4d10ac9 0x574137456389a2)) (q (w 0x63e0ac818e84df 0x146a28ec4cf0a39 0xc5c1f6451b899e 0x7360ad81cc87db) (w 0xd1a0c8c1590321 0x57c26243478626 0x130e0af84c2898b 0x2682263c15f098d)))) (q (q (q (w 0x39c4bb49a18952 0x16d604885b481cf 0xdaa4a5c15b1295 0x16c4430436b862a) (w 0x25de25489b290c3 0x22921eec31707b9 0x16ac48148a58952 0x16f62de80009207)) (q (w 0x5aa000c5bf0001 0x177c0b545bf8bba 0x177e2f0816a8bbb 0x5aa2f0c5e302d5) (w 0x1894191416b8bca 0xc8e31483228bc7 0x17622d2c6cf0b49 0x18842ea45d98cda))) (q (q (w 0x176e31085da8bab 0x17a22f2c6b70cdd 0x1adc2f545e98d6e 0x177635c85dc8bd7) (w 0x1a022f1c6b90bc5 0x1acc2ef46218d66 0x189635986268bbf 0x1782313c69d0d05)) (q (w 0x1a7419145e18d3a 0x16f633285bc8647 0x2314c6650c55 0x58400a40018c2a) (w 0x5be0b7801482c3 0x520b3c1670029 0x58c00a415782ae 0x5960b2801482c7))))))) (q (q (q (q (q (q (w 0x5230ac7570029 0x1d9c00a462b8eb6 0x19b63b180148ccb 0x52337c7170029) (w 0x1b5400a46818ebe 0x1e003817c802b 0x5f2006c00d02f9 0x1d140be40118022)) (q (w 0x131618c84c482fb 0x131a261c3190985 0x132c26244c78632 0x130e26584c2898b) (w 0x1322263c4cb098d 0xc840b344c98642 0x55e3a1815682cf 0x5f230ac7cb0c29))) (q (q (w 0x1f44315417d8f9a 0x19963ed86648c57 0x19ba336c7d70cd9 0x1f4c340466f8e3e) (w 0x5636e80148d03 0x25da341c5ab1111 0x12bc32c469d8b52 0x1ace47b84da8cb3)) (q (w 0x59235bc1091191 0xc2235cc00d000e 0xdc44c946cf85b6 0x1c5e1d285488dab) (w 0x1832030c06103cd 0x185a3a2c00b0186 0x16f42fd475790b6 0x1d6e1be834c8bf7)))) (q (q (q (w 0x115a3afc8d70769 0x17c1c7476391e6 0x24d23b3c3bf0772 0x1f362a2854b0412) (w 0x1e1447289690d95 0x82c29848898f06 0xbb42e048c98b3a 0x212c484830a91af)) (q (w 0x25de363830a91ef 0xc324c9c05d03cd 0x26164c289b38eae 0x3400880071215) (w 0x2766002812693af 0x1e0c3c2850d0d79 0x276e32186c28d7b 0x276a4eec05106f1))) (q (q (w 0x277e0a581451212 0x266a4f0c61f0611 0x185c0a486f70552 0x12543c4876d10b6) (w 0x1dfc19b84970e32 0xcdc24189810ee6 0x19ea4f1c7730efe 0xd0426d84510cbe)) (q (w 0x24942c749e586e2 0x26ac48188db0462 0xc3a4f4c90913cf 0xefa360c6c10c3e) (w 0x17c00189eb91f6 0xd344f7c38f13db 0x1adc2a8845293e3 0x278c25f46b78b1a))))) (q (q (q (q (w 0x27ce285850293c7 0x16724fac40b0b39 0x80c29a49f785f2 0x27ee281850913f3) (w 0x5824fec0e10849 0x15742aa49ff805a 0x280e31486849403 0x1a62502c0010d0d)) (q (w 0x1932503c51b0c52 0x108c27c8a0992d2 0xf941b883410982 0xc04889ea9417) (w 0x21c448d890a941b 0x145c4314a0f88ba 0x10fc4f145178a32 0x14663b9877f066e))) (q (q (w 0x159c464c8c90b31 0x28462b3859893c7 0x1ada4fdc38313f5 0x167a35bc4750212) (w 0xe842814a13851e 0x275e3bf89d6942b 0x26be23489af0b3d 0x23c421183ad08a1)) (q (w 0xf9436489ab0c96 0x127c2508336942f 0x1524102859e893f 0x286e2e0869a9433) (w 0x13e2475c40d11d5 0xaec22b46898d12 0x16340fd851a943b 0x50448441fb8b12)))) (q (q (q (w 0x287e1ae85448a37 0xd0c21380190769 0x5b60b6830a8687 0x118a510c3a30719) (w 0x198c2404a238226 0x2cc1f644818c4a 0x140a059c5570aaa 0x1a5a1f6c5210702)) (q (w 0x170434346218c42 0x18a434c81fa8cc7 0x17c62f880b283f7 0x1a6616982f703cd) (w 0x2896167828704e5 0xd844474a2785a6 0x119406183f49453 0x12141c089c91457))) (q (q (w 0xb7436149c98662 0x28be1a08422945b 0x249a3a2c0c50e89 0xf6c2ac492789c6) (w 0x28ce1c684649463 0x26641fa800b0186 0x147c30489d0946b 0x288e1ed8a2293a3)) (q (w 0x192c23f84230e32 0x28de1a086c910ba 0x50438c847f13cd 0x28dc21986f70a36) (w 0x269c3bd87890f02 0xa8c184451b8ef6 0x270e21989c293cf 0x123419b4a3990ba)))))) (q (q (q (q (q (w 0x11a451c4a3b8922 0x14241d289f89473 0x28e428d49f98a06 0x17b40e7451b8ef6) (w 0x146c3bb45df8bbe 0x1524118830a8a37 0x269c28f859f05aa 0x223a2f6c5a50c3e)) (q (w 0xf2c3c289a789da 0x1dcc28d85ed11b2 0x146e3bc877b0efe 0xda42f6c58309f1) (w 0x44c25684650166 0x12dc38c88e3146e 0x1dc43be847f08ee 0x1b2448f84c10ef2))) (q (q (w 0xf0c1e389ab12fa 0x1c644f48788895b 0x1b5c25689e98286 0x1552256c789079a) (w 0x11941ed83690bda 0x11fc38c811308c6 0xf2c25687848bdb 0x1c62256c7830f02)) (q (w 0xf3436b847f0286 0xf2c3c2878913d2 0x1e1a4f4c3cd0dae 0x12b628d877b095a) (w 0x266451bc5290b31 0x156c2ab83db0aba 0xf6c1b482589473 0x1db212cc46308ca)))) (q (q (q (w 0x964090876f04d2 0x26ac48f897d1472 0x1e143c084c10d92 0x1e0c1d587730796) (w 0x1dec25687790f0e 0xa8c18644ad8a36 0x146e2c882310afa 0x1e1427685450a96)) (q (w 0x11a442e83cb0856 0x27a446c85a50c3e 0x1dec3bf8773095a 0x14842a244ad8ef2) (w 0x28e6276833693d3 0x11062238441066d 0xc22515ca2b08bd 0xb741854a3d85ba))) (q (q (w 0x268e1c089a2947f 0x29062b482f50b39 0xb2c16780c104e5 0x1c6442589029487) (w 0x12b2522c1450296 0x8c44c24a47897e 0x2926276854b0292 0x1e245248a450f09)) (q (w 0x1de452384850a32 0x17ac0e64a45895a 0x247c2aa4a478b7e 0x5a45224a498d92) (w 0x69a522c779095a 0x1e042a683410982 0x1c644ef89030462 0x1e0c36486b5028a))))) (q (q (q (q (w 0x10fc51583a30f12 0x1dfc1f389c9090a 0x29143bb87790ee6 0x276a0d3c787095a) (w 0x15e416a814b02da 0x28ac1d185990b3e 0x121442d8617034e 0x12b452283e7087e)) (q (w 0x5b63bf87730ef2 0x5b423789c3142d 0x1ddc3bd87890f0e 0x12b60d7854a834f) (w 0x270e2a2852313ae 0x167a4edc28f0ad5 0x108a4efc52705fa 0x1ddc1f28341096e))) (q (q (w 0x5b443e89b50ef6 0x223a522c7810f0e 0xf2c26f878509c6 0x10b4055836b003e) (w 0x114c22884290862 0x1df41f28341142e 0x21f432f89b50e6e 0x1e1c0b686c90d6a)) (q (w 0x69c3c08a450eee 0x7f412a41a78ef6 0x291623484be942f 0x292e19683310a31) (w 0x21f44da89b70851 0xf943c0876d0682 0x1ddc0d3878702da 0x72c1f58000834f)))) (q (q (q (w 0x26bc316876f143a 0x1dc43be846d08d6 0x13e428584ff0e6e 0x26de1a0877687d7) (w 0x25f427c850b139a 0x1b244d588890d6a 0x1e1c3c487810982 0x5b40d3878306e2)) (q (w 0x272c310851c939b 0xd5c1cd853903e6 0x25f426d84f909fe 0x26dc36489ab0d6a) (w 0x27342bf87810982 0x1df40d3878306e2 0x21820b6c78702da 0x277c38c41a785ba))) (q (q (w 0x28ba310c46908e2 0x12ec3bd486187ca 0x26de215885b0cce 0x188a4e6c6cd10c1) (w 0x117a239c10708e6 0x166a4efc3a50746 0xda44374a1d8a56 0x1ade17286b6945f)) (q (w 0x228c2118a2f08a1 0xcc45154a2f8c8e 0xd32526c9fb13f2 0x21aa527c3b906b6) (w 0xdf45154a51880e 0xf6c39c846694a7 0x295610181e28e73 0x295e04380831215))))))))) (q (q (q (q (q (q (q (q (w 0xdee471841d06f5 0x9ec2b24a598726 0x296213dc5550ab6 0x114c218842d009e) (w 0x29664518a2f08a2 0x21fa4fec43313f9 0x278c19b487f80ea 0x296e1988a5293c7)) (q (w 0x284646c8a11066d 0x216c30b853f0619 0xf441bd4a5d8546 0x293252fc453009e) (w 0x24244bb4a4d8706 0x10b452f845094c3 0x26ac42e88f10862 0x5b43b8877d0f0a))) (q (q (w 0x15742be4a5f87ca 0x1aec18685890546 0x152c1188a590c2e 0xd3428184ed0a16) (w 0x1dd43b8877d0ee6 0x296627a877702da 0x7ec11885850615 0x14dc285839b0a92)) (q (w 0xcc01480fc83f7 0x9c42db4a6391f6 0x140429189c113ae 0x295a4e0c2dd0ede) (w 0x275c12a829304e2 0x2704282854903b2 0xcdc0698a63077e 0x15d42b684ed09de)))) (q (q (q (w 0xdfc3bf84c90ee6 0x34e16e876f05aa 0x15742be82af1385 0x195c2c4890901a6) (w 0x1bdc218842d03f6 0x19a435d89fd0976 0x23c4451861f0c96 0xda422886610cb6)) (q (w 0x1dd43b8877d14b2 0x1db43bf84c902da 0x1ddc27a8a5f07ca 0xbd44eb40d38f12) (w 0xe1c445859b03c6 0x140c282856d09de 0x297c069851f111e 0x1dfc264816d0eea))) (q (q (w 0x10a2069c4f50eee 0x238c210834501ca 0x1144135836d06ee 0x23c4218842d0ab6) (w 0x26ac42e864b123e 0x34c3c184c10d92 0x1cdc3b8877d07ca 0x34e3bb876d0f02)) (q (w 0xbcc4e1856b0af9 0xb342cb89fb094e 0x78c0918467018a 0xd7402e890b1456) (w 0xef448d832b065a 0x80c3b9834d0772 0x7ee1c185090a06 0x1dd2149ca3b08c9))))) (q (q (q (q (w 0x1dfc264816d03f6 0x1e1c4db80d30ef2 0x28042be41fb8ef6 0x1b2448f8a5d0e72) (w 0x136c0b687751236 0xd341dc835d0672 0x1e1c0b687750ee6 0xbce36486b50f02)) (q (w 0xc8c20b86ad04f5 0x12ec29c842d09b6 0x142c2878a1106a2 0xdf444484f90f12) (w 0x1dfc3b982f306d2 0x5b43ba87710efa 0x247c35a84c10eee 0x199c4d5897d0d92))) (q (q (w 0x1e1c3c1878110b6 0x146c3e642f38f0a 0x13b450f8a2b0a96 0xd341dc832b065a) (w 0x9842ab43458ee6 0x144c314816b0ac2 0x61419f83f90f12 0x137426d83371422)) (q (w 0x7cc2a284e309da 0xdf427c84ff0a16 0x1dcc179834506d2 0x1cdc3b8877d0efe) (w 0x13043bb816d0eea 0x25f4364891f0d6a 0x1e042d2861f1356 0x1de40fd87870f06)))) (q (q (q (w 0x1dec4db876d01a6 0x214428440d38f0e 0xbce2068a5083f7 0x11941a2c0c3141d) (w 0x17021b6c38310d6 0x136a264c23f0486 0x158a287c5390672 0xefa289c6290d5e)) (q (w 0xe8442b451b80ea 0xa0c20085128ac7 0x195e1ae83b88a27 0x1622334c3870779) (w 0x1512289c58f0a26 0x13b43e645898746 0x23ac19b4739866e 0x1f3242bc51f1452))) (q (q (w 0x147c2a4490b8b12 0x136c27187cc936f 0xefc1de833906fa 0x34c234836c9383) (w 0x118a1b6c16d0eea 0x72c27f49c387de 0x25f407c85ec93af 0xe0c3c184c11356)) (q (w 0x11fc38c811308ca 0x34c237877908d2 0x1e040b687750ef6 0xefa2f6c7890f0e) (w 0xe1c0f14a018116 0x18844d785030a0a 0x26d435543878a3e 0x26be19c8a008c43)))))) (q (q (q (q (q (w 0x26d41ec84230dae 0x18241c3878510fa 0x34c2f6816d0eea 0x1e1c3bb83e50ef6) (w 0xddc00043878ef2 0xcfc056862d07d6 0x1094211855b0042 0x26d432f897d01f2)) (q (w 0x1e04260887d1356 0x1dc43be83870f06 0x11ac23685ed0e6e 0x1ddc1f2877b01a6) (w 0x1dec25b87790f0e 0xdb61b680ad81a6 0x1e121c3c11b0b6d 0x136c27185390a8a))) (q (q (w 0x13e41df850b0672 0x1b244be86b5070e 0xda43c184c11356 0x11a422f846310d6) (w 0x2b40b6877501a6 0x9621f5c7870f02 0x26ac4be80f9068a 0xfac1b687830982)) (q (w 0x2b42f680d308d2 0x1e1c3c0816d0eea 0x34e1a483be815b 0x108a1a2c3e50849) (w 0x23cc214436d87ca 0x51405643eb88a2 0xce4366836c8a73 0x1524321808b077e)))) (q (q (q (w 0xc2c2c782310a16 0x28bc30b86bb1212 0x1dd4215877707ca 0x1e243bc847502da) (w 0xb022dbc5390e32 0xe841a645c98b92 0x12fc25285ed8656 0x1dd40568a4b0b6e)) (q (w 0x16de29c877302da 0x169430f814b11ed 0x1b363c28539015a 0xd841ad898b0f99) (w 0x121452946d78a32 0x2b452586cd0dae 0x1b362db816d0eea 0x6f41de8387059d))) (q (q (w 0x222427d876f06d2 0x143426082d505ca 0x25f452687830d7a 0x1c643c086091356) (w 0x12fc3c284690a72 0x1b34056816d0eea 0x29820b6c7890b6e 0x15142a5850b0462)) (q (w 0x14640b6878909da 0x1b3425f8469090a 0x1e1c29c80ad0b6e 0xf9c2428a2a82db) (w 0x52c4258984870f 0x111405685198f0a 0xb543614539815a 0x151411885790b42))))) (q (q (q (q (w 0xf9c45a85290a92 0x5b43b9877f0886 0x28a43b345b7815a 0x14e235ec32b06b6) (w 0x52428c45398b6e 0x54c4c24519815a 0x14ac118857d10a6 0x13b42a2854b0b22)) (q (w 0x1dfc29c84bf116a 0x14640b680ad0ee6 0x5b63c485ab015b 0x214a28cc1090cb1) (w 0x14e62c8857d0296 0x13b42a2854b0a56 0x19662e582c08b6f 0x1b3619b83a50a89))) (q (q (w 0x26fa36bc5b10159 0x6cc2bc85a1040a 0x1e1429485490a8a 0x110c1f388b50b5e) (w 0x1dec056877f0ee6 0x1e1238cc16d0dae 0x1dfc45a85af0b6e 0x2b438c84bf0ee6)) (q (w 0x2b636b877b02da 0x5b619b84071331 0x15122dbc0c507e9 0x1b5e29485990af2) (w 0x114a38cc2090b35 0xf343c847378212 0x16fc2f581d08edf 0x1dce1ec86d88ee3)))) (q (q (q (w 0x1e420d3c46f034d 0x100c13f47758796 0x4b40d081f7073a 0xf3c3d041f7825e) (w 0xe760de821884ff 0xb4a201c3cd0db1 0x1d5c341477983ba 0x1df6172858e8eaf)) (q (w 0x1e823bac7750f41 0xb4a3b9c7970ee6 0x50c38d477f83c2 0x1e4a3c0c6d908e2) (w 0x3a437c87838866 0x21ae0a184029097 0xba418482810b19 0x8cc11a85be8b1b))) (q (q (w 0x126c24b83369113 0x147224dc4bf092f 0xaac18448f78736 0x8d40b5490985ae) (w 0x48423349858466 0xb3c14382d2941f 0x28ee0738898945f 0x1e6c008800d0e79)) (q (w 0x7741674a4b800e 0x46c074813e949b 0x25d40cb822e94a3 0x295e143859c94a7) (w 0x117a3aac40d0ea9 0x89a52cc4650186 0x27a41f34a5d83d2 0x1034203846293d3))))))) (q (q (q (q (q (q (w 0x298604d83be94bf 0x1d7e1a0875f10c1 0x1d8e1f2876310c1 0x299622b88f30845) (w 0x1cf2533c03514c1 0xe2a534c11d0232 0x29ae28485050746 0x1a9604d86a514a5)) (q (w 0x292a536c24f121d 0xe8445e4a4b8f36 0x65a45ec3bd077e 0x4740f341ad835a) (w 0x3041654a6f8596 0x8142a440c1859e 0x29ce46c846294e3 0x86253ac28904e5))) (q (q (w 0x23944114a778bf2 0x168c154896294f3 0xa1e143830092c7 0x233a4b1c2db12c5) (w 0x234418648cf8552 0x29ee05e816491a3 0x223253ec0650c21 0x22362d182db0552)) (q (w 0x252253fc3cf0dc9 0x76c5134a8183e2 0x233e2d188ce9507 0x2a160b18161045d) (w 0x2a1e18d831d0781 0xc2a468c2a911a1 0x3844464a8985b6 0x2a2e0c4821a911b)))) (q (q (q (w 0x29562848a550a05 0xeea546c5c709f9 0x156a547c31b063a 0x60c4a44a9187b6) (w 0x22843534a938316 0x9a42ac48a185de 0x2a5e2f585be952b 0x156254cc4e309b9)) (q (w 0x17e410b4a9b81f2 0x2a7e134829a953b 0x85a4eac23913a9 0x132c4a4486990d2) (w 0x9a415e4aa18632 0x135c2a2882e9547 0x233414d4aa589aa 0x16544ed4aa78c2e))) (q (q (w 0x276e10585348b2b 0x28fa554c1b101f9 0x18bc4234aab846e 0x1edc3758785107e) (w 0x46c05f813e8f0b 0x44c2498464955b 0x1a6634c82cc955f 0x97442c839d05a5)) (q (w 0x168c4ea88cf0c2e 0x1024232439d8472 0x3b24e7c9cf07ea 0x257a558c0030016) (w 0x10241fa495f837a 0x2ad60c4881a9567 0x1f363e6835d077d 0xcb424589f514e5))))) (q (q (q (q (w 0x1d409f49f587fe 0x97c17082bc956f 0x168c07088d085c3 0x1b8c4c1823711a3) (w 0x12bc064814b0292 0x14be297859e9573 0x2ae24b1c26912c5 0x2ae646285fd0312)) (q (w 0x23ea55dc4c1101d 0xd6c47d4abd86ba 0xe3c19588fa957f 0x258c4b282d303ba) (w 0x36409c83bd1026 0xefc0198a7b118a 0x260c3e288b9116e 0x3240a287250292))) (q (q (w 0x3d455c8981095e 0x5fc30386168273 0x168c16d888d0612 0x130440946078552) (w 0xc3430b891309fe 0x6f40ee8231101e 0xd42fe822f045a 0xaa4303896511ce)) (q (w 0x260c0a287250b46 0xda41df80c90292 0x4fc07f80f5077a 0x22e425788b70272) (w 0x12bc3ca8ab91302 0x181e558813e8273 0x22dc1de813900c6 0x12bc07a8ab91172)))) (q (q (q (w 0x252209cc0c90292 0x155a034c06900d6 0x13b42a2406b8982 0x14141d18508911b) (w 0x207c1e686ea916f 0x17de2fb821c9173 0x1e5a46ac18911a9 0x25961e58949956a)) (q (w 0x119255ac2ef0e4d 0x1fda55cc381090a 0xf2c41c4ac18796 0x2b1623f84ba9587) (w 0x211a563c5230a09 0xd041da4ac98b5e 0x1f82565c7ef1072 0x276c1674acd8796))) (q (q (w 0x16924edc8b70a0a 0x2b3e16e85c38b86 0x7360e685bd0bdd 0x20cc00680070cc9) (w 0xf3c2a487a08bdf 0x89c02d89fe95a3 0xf3436d405b8456 0x167c3d249ff8f52)) (q (w 0x16a569c46908ea 0xfca56ac2cf0182 0x1a9a22cc4590812 0x1b0617784750d82) (w 0x2b5e0748119027d 0x2b66047809502dd 0xb2a56dc0c508cd 0x6ac1134add8516)))))) (q (q (q (q (q (w 0xbdc5214adf835e 0x754293850495c3 0x2b8e04a813e83ab 0x2b960e98973059d) (w 0x24f256ec28515b9 0x11c439a493d879a 0x4644594ae788de 0x1b6a574c7af023a)) (q (w 0x1c82575c14707b2 0xf2c4084aed8796 0x147c2a34aef8fc6 0x2bce1e586ea95e3) (w 0x2bd6233898f0719 0x4fa57bc121059d 0x27409f4af994f6 0xf343714afb94f6))) (q (q (w 0xf2c37f4afd8fc6 0x1c9423f881495ff 0xf643764ae795ce 0x2c0e13982d29603) (w 0x14c2582c4c10f39 0x9c41644b07874a 0x2c260ee8a6a8593 0x29fe3f28a7f103d)) (q (w 0x29fc49e8af30dbd 0xcac19684a4927b 0x24465738910894b 0x29fe2cd8b070b39) (w 0x8b2553caa7060d 0x151a573c02b0062 0xd044e54af3835e 0x8b402e81e8960f)))) (q (q (q (w 0x6bc0d5817115be 0x147c509895c8357 0x1536276854c9427 0x2c2e2b482f50b35) (w 0x18656e80611271 0x152a586c4171395 0x147c2cd4b0f849a 0x2c4e2fc86509623)) (q (w 0x118a58ac37108a9 0x18ec26d4b17822e 0x12d406481a68c77 0x86402382c0834f) (w 0x2c660e3885910be 0x26ca58dc1c709f5 0x1b2a58ec5b10552 0xfaa433c4c110ce))) (q (q (w 0x16e42ad4b1f87ca 0x10cc3f045b989b6 0x10cc3864b218dfe 0x10cc4104b23903a) (w 0x1741134b258e22 0x18842ad4b27845a 0x1f32310c3e5068a 0xe3c1de47cd8656)) (q (w 0x2a1c3a44b298656 0x76c53d4b2b82c2 0x167a596c2cd059e 0x10442ca4b2f85fe) (w 0x30e06184588b2b 0x65a22cc4d70a65 0xc742b14533806a 0x28fe2d58a3e8ac7))))) (q (q (q (q (w 0x1a9a35cc0110d71 0x12bc1a246a78b4e 0x21862588860868b 0xc22550c15f1541) (w 0x232c4cc4b318b62 0xc5618a837a9333 0x22f21bdc4b11399 0x56c0e648bd881a)) (q (w 0x273619a89f4839b 0x1d6a1a1c4b30685 0x16ac495475b8656 0x145e26785169257) (w 0x1d8a192c32513a1 0x12bc53247638962 0xfae25783ea93a3 0x2a4a2c6c5ab0b19))) (q (q (w 0x16bc36049f582b2 0x28d64658a348d83 0x21721c3c43f070d 0x12cc4f24a658b62) (w 0x1414032838a93cb 0x5f435c4a938a06 0x12ae25589fc8d73 0x2aaa1b6c4af06d9)) (q (w 0x2c54149fd8b56 0x27562d789d49507 0xc9236ac4b10da9 0x12cc3af43258656) (w 0x28b62d58a2c8ebf 0x1b02555c5ab159d 0x12bc58f46c1848a 0x282e2598a0a959f)))) (q (q (q (w 0xe3a58fc2db0d85 0x152a031c06308b6 0x1d44604b33849e 0x2cde2348462966b) (w 0x276259cc4c109b9 0xd40d649d98006 0x1fcc1e686ee9677 0x1b4c1e68720967b)) (q (w 0x2d0610181e8967f 0x2d025a1c3db08c1 0x137a5a0c227164e 0x135c2a34b458682) (w 0xd0441e4b4789aa 0x2d042a44b498fe6 0x2d3659488fa9697 0x1941de4b4f94c2))) (q (q (w 0x140c03281e296a3 0x198c2744b538a0a 0x2d5604b80d289d3 0x14d25abc099126d) (w 0x2a1229ac505116e 0xd143fb4b598022 0x13fa5adc821100e 0x14ac2a44b5d86e2)) (q (w 0x116622c854896bf 0x29a038c3a700e1 0x2ec16643a7811a 0x2d86295859e8177) (w 0x83a5b1c3e50aa9 0x440b0406f80de 0x2d961e786d282c3 0x56c02881f1148d)))))))) (q (q (q (q (q (q (q (w 0x184e2f0861280a3 0xee232bc65709e5 0xef2523ca4f0636 0x2b6c1664a4f8442) (w 0x3340344adb8246 0x32e097812d0196 0x8aa066c11708c9 0x1324316412d849e)) (q (w 0x253e4a78874825f 0x2d9e29a82090a09 0x2cda5b4c36908cd 0xc6c1a64b3787b6) (w 0x15f25b5c3831316 0xa722cac595097a 0xbd41664b6d84d2 0x2dc61b4861096df))) (q (q (w 0x8ec0c482ef11dd 0x1c2439c870f0df2 0x1d438985a30dfa 0x22c368809b0dee) (w 0x9144bb423b8e16 0x1c3c368850d05de 0x1c3411d87cd0296 0x1bc42d184690706)) (q (w 0x1c2424183370912 0x121c38984850dfa 0x1434386423b8192 0x142c2a285070e1e) (w 0x6f430c88db0b1e 0xbbc11b85d30616 0xd7403a808b0da2 0x18441dc83bd0dee)))) (q (q (q (w 0x1bc42d184690476 0x1c2424183370912 0x121c38984850dfa 0x1c0211dc9830192) (w 0x8ec244c6ff0966 0x186e30d83068477 0x1c2400680110de9 0x167237bc709000e)) (q (w 0x1c0b14977932e 0x1c3a449978022 0x2dce3f48011001a 0x2dd63f581890f21) (w 0x2a360e38a8d110d 0x1384150841f0ab5 0x135426b854496ef 0x25ae0e3896a96f3))) (q (q (w 0x20325bdca0309d5 0xdc44034b7d8982 0x25fc14d4b7f8fca 0x9a426081891636) (w 0xe5c1fe8a0292ff 0x155c1a981a309d6 0x137427084ff0ab6 0x13040e3897f042e)) (q (w 0x180c4b488651176 0x9a414d85ff01f2 0x6f411345ff8312 0x7ac037460382fe) (w 0x1e2c0e3879e80df 0x22cc23887509407 0x1c4594b818cde 0x8aa5c1c00d0022))))) (q (q (q (q (w 0x2e16001802d03d2 0x18aa5c1c8191705 0x209c0068011000e 0x17be00885ee970f) (w 0x12fa54eca9d0b49 0x169c3654b89893a 0x85c0248a809717 0x8e41854a818436)) (q (w 0x2e3e13382a0971b 0x1340e74b918156 0x22a20e7c2bd057e 0xf9454a4b938ad2) (w 0x1c8c249859c952b 0x20da5cac8050fea 0x86c443879f0312 0x1d5e2d58756972f))) (q (q (w 0x2e6615782b116e5 0x4b25cdc1490191 0x172422a412d8112 0x2e760c9822c8b93) (w 0x18a25cfc5ab0b1d 0xba446b4ba188ee 0x2e8e0de84fc91af 0x18b20e8c04903a1)) (q (w 0x86a5d2c47b08ee 0x2e820e8c21703a2 0x7c0c8447b88f6 0x2e861ed85548323) (w 0x13ea44fc385113d 0xe0c52c4ba792d2 0x2eae0de8ba69753 0x2e2e2868ba71715)))) (q (q (q (w 0x2eb64b4892509f5 0x238232cc6590b49 0x152a5d7c24d0492 0x3fc46e4bb1835a) (w 0x2db415f80d91767 0x2ed613488cd10be 0x250a4d0cb711341 0x3fc09f4b718136)) (q (w 0x2ee60a586e0976f 0xf9c2858a450b1d 0x1f0c3fd89c90a0a 0x2bd42608a909777) (w 0x4fc0478bbb0ffe 0x3d406c80ff037a 0x2db415f82bd0192 0x1b1442d8bb511b6))) (q (q (w 0x185c30c88cd10be 0x9a416e85ab0612 0x18243fe87931006 0x5241e687f69523) (w 0x2eee3f080890dc2 0x2ef60de82310455 0x2e6e5cd8aab145a 0x26c5cd4bbb9776)) (q (w 0x1c0440182691776 0x1e4c3d58a910552 0x2b062228ac09523 0x13de2c784f708a9) (w 0x2e6e04d83cd0fc1 0x15225ddc3650a95 0xb40d64bbf8b2e 0x2f0629483e6835b)))))) (q (q (q (q (q (w 0x15925e1c4710e6d 0x17a42df4bc587fa 0xac4277857c978f 0x118c2ae8a309793) (w 0x13b42a5498d931a 0x2f2e064885a9463 0x1fda5e6c617028a 0xc325e7c5b1028a)) (q (w 0xaa45e78231179a 0x2e6c1164bcd8e02 0x16943028a9f02fe 0x50c06487f70dc2) (w 0x2e6e40182a9028a 0x1e4c0a08701179a 0x185a5e6c7ab179e 0x16c41188a891796))) (q (q (w 0x1c8c3d581490fee 0x147c1c64bcb979a 0x119412d808f0746 0x3240a5813f0b32) (w 0x169407f897901b2 0x200c4bd8bb516da 0x81417f8173051e 0x233430f8a91100a)) (q (w 0xaa4182861710be 0xb6c5e587010f26 0x8c43d58bcd0e46 0x25e44c680c8851f) (w 0x9a44bd85a501fe 0x2a44402828f1006 0x185c362885f0c3e 0x1c043c982a9060a)))) (q (q (q (w 0x2f3439182db1796 0x25e2147c2310f56 0x25ec26080ff04b2 0x244c42f87fd1006) (w 0x1b1650987ff0d8a 0x23824c6cbc1097d 0x2004124824d0d8a 0xa3c39182db0b5e)) (q (w 0xc1430b8a91100a 0x2f2c38087930552 0x1eac5e6872305b6 0x19e40e7428f8462) (w 0xf6c2df855b0bd6 0x25e41848463054a 0x187c2e580f901fe 0x26ac4dc8241047a))) (q (q (w 0x200c13486c30b4a 0x5240a380c90dc2 0x8443c9874b0ff2 0x1eac5e6872305b6) (w 0x2a7c30182bc839f 0x233442f880304d2 0x1c0415483090c2e 0x1c8c16d8793039e)) (q (w 0x73e14787ab179a 0x1fdc400898d0a91 0x1f0c3fd85b10b5e 0x73c1478a91100a) (w 0xa3e13489b8839f 0x17ae38083d911d9 0x1b840de80890455 0x1b0c2e58245057a))))) (q (q (q (q (w 0x180e40182690b4a 0x127406482311365 0x5045cd87008d8b 0x50438082a90d8a) (w 0x2a4440287930f56 0x6f455146c5839e 0x2984299822f1006 0x1b841e687e10136)) (q (w 0x217c3c9824f049a 0xb6c3fb830b0c2e 0x8c43d586c50e46 0xaa45da880291db) (w 0x1b843f081470e02 0x23b440083d90796 0x1e4c3fb830b0c2e 0x1eac362872305b6))) (q (q (w 0x25ec40148ed8462 0x2a244c6c61710be 0x8c4476848712f2 0x73c54888050f26) (w 0x1eac362872305b6 0x2d045c28bb091db 0x20042a4851f0a56 0x2a4440287930c06)) (q (w 0x32447687ab05b6 0xc2a301c6c50e46 0x28c44008245131a 0x25e4370872305b6) (w 0x180c45a84870296 0x1f0c3fd86c511da 0x2a4440287930f56 0x26341824603839e)))) (q (q (q (w 0xb6c11887010552 0x1c8c4bc8a310292 0x200424e88b5090e 0x180c2d885af0fee) (w 0x1e4c3d587c30ff6 0x73e0e78a91100a 0x28b2171c2e30b7d 0x7ec52a46038472)) (q (w 0x51c38041fb8706 0x27f418486e10552 0x16ac2d2861f05ba 0x13841a984ea8d8b) (w 0x2e444dc48ed89ba 0x25e62d2860504ce 0x1eac06486c51009 0x1b160e787770f26))) (q (q (w 0x1a0a4c6c2371771 0xe9419b49b390d2 0x2c6a544c549121e 0x16fc3388515098a) (w 0x9a413384210b7a 0x244c58c82bd05c2 0x185c0c3818110be 0x71c16e86831366)) (q (w 0x139c1d9834685c3 0x18d426384dd09c2 0x16f400085bf0ce2 0x213414f80190842) (w 0x9a412f8267119a 0x186c30b81c5037e 0x1d5c34189b3154e 0x97e0c482dd0b56))))))) (q (q (q (q (q (q (w 0x17cc30786330579 0x5243804267842e 0x1f0412f83478552 0x13d4402874b0ff2) (w 0x97e3c987fd131a 0xb82133c2dd04cd 0x26341338189068e 0x1b1412f87ff038e)) (q (w 0x1e4c3a587f90f82 0x1eac40281cf0eee 0x99e0e385c284bf 0x8e42718af11001) (w 0x8410d84df0462 0x6fc0b585bd0032 0xaf415087ff038a 0xa94401826904ce))) (q (q (w 0x181435a8b31054e 0x25e4307861f0bf2 0x1f044d585a50d92 0x16c4064874b0ff2) (w 0x1eac3c981890fee 0xb8612f81cf0eee 0x156a183c213060d 0x130c1d9c557178a)) (q (w 0x16fc2e085e50d62 0x131615382a50987 0x6fc26283070535 0x3e430f8605057a) (w 0x99c4d585a50c1e 0x1d2c3fc880304d2 0x73c3bb87930f56 0x16c4064825f0afe)))) (q (q (q (w 0x2292170c2e10fee 0x15945ca8401080a 0x16f405785590aba 0x1ac40e282b90032) (w 0x5ac2e082170436 0x2a7c15082a70606 0x17e4302880304d2 0x6244d585a501f2)) (q (w 0x15fc3a587f90f82 0xb543fb85b10192 0x1ff416d82d705b2 0x1ddc3c987ab05c2) (w 0x85a00cc25f039e 0x51439141bf837e 0x2a22170c2db04bf 0x16cc54f4307881a))) (q (q (w 0x26341828617119a 0xd1c17087930eee 0x73c3c987ab1006 0x13bc47040198032) (w 0x178c32a843a839f 0x7f4104850685c3 0x152c2968a38868f 0x71c15e443b8a92)) (q (w 0x94c12888e0898b 0x139e260855a898f 0x14b615b88f709f5 0x223a2b2cb2714b9) (w 0x286c28e45b38366 0x179635883b28b87 0x13fa30dca010dc1 0x18ce26089ab12fa))))) (q (q (q (q (w 0x18d62e0868711d9 0x1956391814f0e01 0x27ba338c3251169 0x17ec13746c58d7a) (w 0x13e027831484df 0xb3416981ff0601 0x17ee04c822c862b 0x10a23abc9d3103d)) (q (w 0x9ba3d5c313062e 0x18b2137c15d0162 0x217e218842d07a6 0x229615382410619) (w 0x3f2178c61305e1 0xbbc39046138856 0x1fb41e5883e91ef 0x26361a0893e92f3))) (q (q (w 0x8ba129c2530ba1 0x11fc59e49b38132 0xd9402149d3967e 0x1fc41e686ec86cb) (w 0x16ee42d85ba9437 0x1b422d3c5a7103d 0x8aa51cc6d90552 0x1fca123c1d3048e)) (q (w 0x1b0a52ec8470796 0x344cb4a898472 0xd04433499782fa 0x20cc2f74a918312) (w 0x8dc03d85d28bdf 0x2a9e27785449547 0x288603285011441 0x2d605a841301ad)))) (q (q (q (w 0x35e377846f0dc5 0x104e39882ef108d 0x1fda578c4210d29 0xbf45b04b198b62) (w 0x217e2e0885e964f 0x26ac478839308a9 0x21e4209446d88da 0x8dc36c44138612)) (q (w 0x13e1c9804e9663 0x162a5a0c3c71749 0x16bc5444b618502 0x2e461e587b69513) (w 0x26525a2c1891689 0xd042704b9587ca 0x3c009862a9737 0x2e465c887a89763))) (q (q (w 0x19b25dac4930b3d 0x2f0600680070022 0x2f1613483e50ab5 0x218a5e5c5b1163d) (w 0x218e3b0882d0faa 0x13fa5afc20516bd 0x4342de4bcd9226 0xf7c3114bcf8216)) (q (w 0x2f460fe89968c47 0x62459c4bd38366 0x16b42d4884697ab 0x1edc0e3883e8b5b) (w 0x34003875097af 0x20bc5e04bd98022 0x2f6e1a088389783 0x1cc25ecc80b17b1)))))) (q (q (q (q (q (w 0x1c2a5eec84708fe 0x2b0c3f54bdf8866 0x2d4e28f8b529587 0x2c5c16689cd0b6d) (w 0xefa2dbc1170926 0x10442b540838106 0xf5421b862c8ad7 0x7842844be187a2)) (q (w 0x5f4003816097c7 0x1c6453f4161801a 0x2f961c18a548e33 0x14225f3c50d1361) (w 0x19cc2334be982c6 0x27e4515467388ca 0x20021c0c3310702 0x1ffa4fcc70f0866))) (q (q (w 0xe840314beb9646 0x1c6106807080c7 0x2f0a05ac2910169 0xc9c3ad420d8952) (w 0x2ee05e80ba8523 0x13a2193c5af10f1 0x133c50344a9899a 0x133e26785c289d3)) (q (w 0x10ea149c3ff0525 0x12cc548443b82f2 0x16de17c85b68b87 0x2c523adc9431381) (w 0x12bc31044b18962 0xc1e5a38306895f 0xe0221dc2510875 0xcc4519438187da)))) (q (q (q (w 0x102657a83f50812 0x188637184710da5 0x79a43cc203132d 0x143440e49c183fa) (w 0x28ce0848734940f 0x109c1a283411019 0x1eae3d587c09523 0x203258ac20b0a69)) (q (w 0x10a5a3c72d0212 0x293c2834bbb9776 0x2fb624a84be9787 0xefa5f7c48708bd) (w 0x5043374b4d969a 0x34606880fc97e3 0xa4a575caeb0f6d 0x2a1c5424115822a))) (q (q (w 0x2a1e04481548527 0x19b2434c8690615 0x1c3a5f9c11d0232 0x124c2314bf5828e) (w 0xfec13b812e97ef 0x217423689b907aa 0x2f2c084820d0612 0x216c30b82db08e2)) (q (w 0xc22097c87d0cbe 0x57c2ad420d96c2 0x194428427782ba 0x139e1f284e690a3) (w 0x2d4a4dcc1410e21 0x1a625b0c94d03fe 0xa2452b4bf982ca 0x295e50f83b88513))))) (q (q (q (q (w 0xbfa465c8cb17d1 0x13045ae4be98516 0x2ff604683be97f7 0xf9a311c3e90c45) (w 0x26c1494bff86fa 0x2c09289ce8527 0x273e0208366824b 0x28aa4e1c11b1385)) (q (w 0x952600c3310746 0x2f3430b4c0383ba 0x2ffa4fec9fd038e 0x2443344bcd863a) (w 0x2486490897a8cd3 0x1e2a5ffc3850249 0x1e7c36c876d0c5e 0x18be064814b0f4a))) (q (q (w 0x1fca02ac05500d9 0x26c5294c058966 0x3026001838e980f 0xe3c1db88710c0d) (w 0x1d448e4c0b8ece 0x231430883bd1302 0x32409c814b0dc2 0xd9c0d88040923b)) (q (w 0x301440240418a96 0x1c8c25987208363 0x200c25987f0980b 0x303e05e88dc981b) (w 0x3844b1839d0f75 0x201439a88490f12 0xe7606481450f4a 0x233a3c4c2ef0d4d)))) (q (q (q (w 0x12cc3c848cf81c2 0x6144684c118f26 0x13b444245178a2e 0x11a449786a7128e) (w 0x1faa353c1b101ee 0x1ef43a387e10a2e 0x7744a24517848a 0x145c2598aa30032)) (q (w 0x14140de888d128e 0x236c2c7850b0d4e 0xc242af85610c32 0xbbc15483511256) (w 0x6c46088c0d117e 0x3dc4918c051276 0x8ec07a84870c12 0x5240a285a308d2))) (w 0x1ea228bc0c90296 0x6425980e112c6 0x4b39822 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1523798),(28,3122240455364105195389349438561857214248787978),(29,873791246241448070),(32,596757224602989713222991478918),(39,32040223946947669726396443),(40,247610677466957843638193053736),(42,774704908217745549),(45,7158129430352400441490),(48,8633918501343362138284),(49,128657693171867),(52,16616688715103144019930474951534026758),(53,13651113095330943262770),(55,321265438430319699119964784956359499186314),(56,130302598029450),(65,113812742217867),(86,11677712430),(89,916177787583101432530488442964),(90,134700644655253),(93,103366643605651),(96,103366643761299),(97,14832787611),(100,1835103),(101,3166841946425577600608726120151796729356886022),(102,990912328102273181),(103,1080983767000760399),(104,65288783476244755810246792),(105,113812943519879),(107,9298140877039728304144),(115,96218677174414),(119,120409074057386),(122,14631419999),(123,15369617503),(124,3416435),(138,8412701696994047139979),(146,120410080764043),(150,132502896590993),(151,21269940092461194381818278452522139677),(156,14630510679),(171,80273610948643),(176,1026919682631073959),(177,873792345753075846),(178,873796743799586950),(179,124804368777350),(180,139103322202328),(181,14905419600110310195234),(182,4746648414411405742712282722926786),(183,873797843311214726),(190,107214464712872),(199,10846928735012546469894),(200,10847144907794660253719),(202,11678318759),(203,11275657350),(204,11678310534),(211,4612122917624927969328),(213,1053944579802652841),(214,15637733519),(216,138552290541663),(223,11142099159290017587238),(230,163425616307353245215308726278),(231,1085495615381930070),(232,747805852612901954708832616486),(234,1139539913509036205),(241,837765199746654346),(242,1053944579064430763),(243,1053937981860438154),(244,1053944578930204810),(245,1053944579064422538),(251,3166841946426044125748030028604974470801891354),(253,8670987648569691291822),(262,114859759356126424738529333),(285,121506236194840),(291,842269349196734606),(293,35063092006408789468790858),(297,16174620817),(299,131953275027600),(300,7505387898412236316570225952514146),(303,15100198940),(307,38689574254271261716135983),(311,282270278373146871828672757766),(313,12081062034),(315,203417369329699),(317,112443752373284640605765714),(319,131946697375761),(323,1135011021960085660),(324,139102986346675),(327,38689869402176441069002778),(328,14698537165),(329,932341339932147846),(349,7505387856700126030729720984199195),(354,851278747542053002),(356,6936818044362321772691),(368,247614909629780805311978291224),(369,960671695881713977011655163933),(376,2515266397298923014271456770277404),(377,1058466323519676623),(387,1085489020795371696),(394,9298001285247925452954),(401,14794739153262386675778),(402,9335137998014477091017),(403,175929444204591),(417,103375480398456633684475911),(418,12618090910408166268950),(419,129206173704365),(421,13826064583),(422,113813011103938),(423,13826056326),(431,1630433364417462346),(434,1049431081818857606),(437,2028466290842674116885172300431366),(438,12618090910408166268998),(439,11142315338119445266446),(444,12175256455500821782538),(445,38689869442725882091987023),(448,1135036313882026189),(451,8412728727938801418434),(453,981897982156300426),(454,1053955576194228362),(455,1053962173263995018),(462,623974373755140578103376683022),(467,7637744776267170939016),(473,112443752373284640605503538),(480,113813011087535),(494,2028466291749516060052333485178886),(499,1026944424662892738),(501,27808651550416138681237526),(502,1085496717980950733),(504,14631469267),(505,119860996235410),(506,14228807826),(507,14631461010),(511,14698438810),(513,79171347406902),(516,8634062628074497917066),(521,96723363809133164656787503),(525,13355960682153647882282),(526,3187019),(528,14351864145614343323654),(541,1085484071449370769),(544,1026940025743884441),(556,9298244509317503254700),(566,4722803383716654194714),(569,136128400889713847613745612530154444308486),(573,122408351372412926619615298),(576,2515266406971510306941989988876316),(580,113259898986520),(587,8412728729037172129949),(589,8412728726288393060509),(591,9335079443521531822237),(594,1135028616763613340),(596,31738066224962816010682402),(597,12618009843415447429145),(598,132506721919145),(599,34760233285634986286137366),(600,12765628834750780792858),(601,7600896291127320354841),(609,503638508409663170661393010583121042931746),(610,11585037196439035723823),(611,1085466478122246230),(612,15089945614031377539106),(615,307042983687456028022492430370),(627,111829881547431942942285874),(628,277331515939597768003812868140),(629,1621357445551554600),(633,131957033337000),(635,517286689427102108695301729244003095109658),(647,13208765035231608365154),(649,517250467903342506548398626695164291776578),(651,14832746591),(652,2332704912893443004169322554957846),(653,13893156879),(654,13429788193594314162220),(662,60487216347533177735584826015986638892),(663,1139531665762648237),(664,1080994218401956012),(665,13356040359),(666,9298240006267967209642),(668,5132036483428493455404894975803564),(678,132506990485680),(689,1026942225639629000),(690,8633913992795529773222),(693,138554908582068),(708,132506722083019),(710,1711543788650594357),(714,1044958823440687288),(722,28992077918),(723,1080987064529297504),(726,138554572284001),(729,1139543212647915689),(730,14698537099),(731,139102919286941),(732,34760454700612563551961138),(733,576512433108410385),(734,14942159955973048975366),(735,14315123789751604543522),(736,15089887040847405711394),(737,316947410622438421332469669935),(738,1896046233139953702),(739,2973999),(740,232760536037143348928926007322),(741,3547451),(742,52591778300353541946343446),(744,16174678185),(745,4722636725238720970766),(746,3547417),(748,3514653),(749,3547421),(750,14499591230488700059682),(751,2150183021712667094620374800023562),(752,14794739135668052885538),(753,14499591248083033849922),(754,123324084749816303177859122),(755,120960977100942),(756,3186983),(757,62128917233688),(758,121509928083650),(759,98967590600818),(760,503637179181652529255754080857739783372866),(763,4722789847075960176654),(764,3547439),(765,932341891634348167),(766,14630568031),(767,19109924334234076596652248870003597359),(768,1058466323049865370),(769,563012082136997935),(770,3547447),(771,84672597049483),(772,227),(774,8633918497494601515146),(775,3416379),(776,13893189807),(777,6789090952341407989849),(778,80273610948709),(781,113812741734416),(783,3547457),(784,8043483056850581823504),(785,19109680895795185690677187267669344262),(786,14647165200672710262850),(787,3285353),(788,14942313105852063088706),(789,80273610948710),(790,15052993570294320398402),(791,76170960549713328654958606),(792,8633913992245169733770),(793,38689869460746878073782314),(794,59485224696296469153607600217912557602),(795,1441214009541328913),(797,1508763056686776390),(798,3481935),(799,3514703),(801,131953073455153),(803,3383639),(805,3449175),(807,12655551931824233791558),(810,123700829716504),(811,1080992017566744744),(812,4722789854223926640666),(815,3514715),(817,13318999609771288756258),(818,80273610948722),(820,15772278923),(821,3514721),(822,1080944184179867760),(823,702641815480746012),(824,5132046387855612801639658347413698),(825,76170591763467142023053466),(827,4722789871818260496410),(828,7181459542),(830,113810661818503),(832,1053922586415644778),(833,1441220604195176496),(836,38689611206327096018698296),(837,131951059410991),(839,2974043),(844,76473192009122789901680778),(846,68725987041368),(848,264948790558054204299589271594),(849,120960977617083),(850,13892968618),(857,1544791853705740358),(858,3449191),(859,63145348290971402350547985950191345693),(860,1026919683100868776),(862,9335137988668561154249),(863,113809789468811),(864,37783101309053011734274065),(865,70375052902448),(866,626470506293092331032474648779),(867,11843386224800560807996),(868,28186771550),(869,28455207006),(870,72846340947973834312057026),(871,1441222253462618141),(874,4722848418613416312911),(875,1139543211641610445),(890,684627416971264024),(891,810742502202212376),(907,132505983885488),(908,9335151511563211866289),(923,104575551798932480008347677),(924,76171219020332837369381058),(926,80273610948662),(928,837749804301860922),(930,1053958323832209555),(932,927821796849270862),(934,986404330495197326),(936,981864992377716826),(938,68917073748282960992862402),(939,8707872105871979651168),(941,886441239347285044121161228386),(943,284757342233196325944452268046),(945,284757342233196325944452268058),(947,1053962173465329862),(949,1135006073687965820),(951,113256207663121),(952,2150183023526277184971203076702218),(953,131956428898358),(954,131955220553782),(956,1058448728716075162),(958,114852675792881974466011165),(959,1058448728715903115),(960,436900297252978704),(961,53332287078425),(962,5111761502068101349323393093853198),(964,14020088508102268911645),(981,188022797131798),(998,9298244509316563935374),(1061,680124364347875382),(1062,3383655),(1063,11437445227251558113302),(1064,13892935819),(1065,833263249520951440),(1066,113813010899089),(1067,76473450479740094625972418),(1068,3383599),(1069,27717009502),(1070,576514084926357592),(1071,16617317561422626187907447355697545233),(1072,103367400792108542938767439),(1073,594245071879327059109264850984),(1074,3481959),(1075,38689869460746878073749542),(1076,4722636725238720970790),(1077,86318172987446),(1078,15839617219),(1079,13893189703),(1080,13892804747),(1081,120960977592459),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,1067478468093370536),(1085,8855419025868775497821),(1086,28723642462),(1087,113813010046991),(1088,1080949679992578107),(1089,113811266068646),(1090,9298244509318241878237),(1091,11142315338119512449038),(1092,14315123789751940145186),(1093,139104596893867),(1094,16175169737),(1095,139104396075240),(1096,7490080713748104462364),(1097,1139543212648317130),(1098,96216864702542),(1099,80273610948694),(1100,120409073827982),(1101,1099005867528224921),(1102,3449143),(1103,120410415964299),(1104,38690238422652148917862429),(1105,3383643),(1106,1441222253194059793),(1107,123157785616442),(1108,16913268865),(1109,138549002444929),(1110,123159933100122),(1111,138553095848031),(1112,1134987379708313724),(1113,1008886590141939808),(1114,9335079445721964413122),(1115,129207784546474),(1116,1080987065535823951),(1117,3481903),(1118,8412710712440109154446),(1119,8412728729038447247554),(1120,10335928343),(1121,1914089222441615402),(1122,14630510646),(1123,15369715807),(1124,9335151511563212128460),(1125,581900130890490747562029564038),(1126,3383607),(1127,3505273217412321640473),(1129,16980418780),(1130,38689426680315922522431502),(1131,15089999657227509891106),(1132,9335079443522806939842),(1133,3416445),(1134,113811198787734),(1135,113811266068650),(1136,98967590600790),(1137,14315123807345938333762),(1138,13356005721448725102666),(1139,102814740168794),(1140,102816082477195),(1141,139104060383445),(1142,108816532138533191453835302),(1143,4722636725238720937998),(1144,3416411),(1145,2842967),(1146,9335079445721628868802),(1147,927827293534535741),(1148,1544791853705510950),(1149,13423403142),(1150,981847947531182163),(1151,119853613244499),(1152,138548934582331),(1153,68725785362461),(1154,102265051201597),(1155,102265051299901),(1156,1441222253462593561),(1157,1135039612953886923),(1158,8634085096041432768608),(1159,132505715417264),(1160,1135030266030686301),(1161,3383659),(1162,5771591696),(1163,67706782567808519551508531),(1164,1441222253261217809),(1165,13893189767),(1166,8043712772317817593912),(1167,3449203),(1168,13688002049638943612954),(1169,13826023519),(1170,16174678125),(1171,132502963200105),(1172,1695939),(1174,119852807610407),(1175,128656685744223),(1176,129207784136843),(1177,86317434609719),(1178,1135037413930401964),(1179,113809588076679),(1180,102816753819802),(1182,131956429406352),(1183,13208332681418425950255),(1184,129207314800775),(1185,129207314800782),(1187,131955220676703),(1188,123151745146919),(1189,2170465435547780508135207559380998),(1190,1139543212648317098),(1191,8670987630975357599883),(1192,1666466560019808306),(1193,139104060407925),(1194,76473265962754263198695580),(1195,1058448728581857422),(1196,139102985822269),(1197,226507985715248),(1198,1139544862318485724),(1199,1360181105307025455),(1200,76472970792326687528386754),(1202,1008868444239945767),(1203,990912328639144083),(1204,3481963),(1205,32644945066126123295170586),(1206,1418692713071067178),(1207,139104060407989),(1208,1139531663749259406),(1209,103915594293390),(1210,96218677321870),(1211,139104597278893),(1212,1080992567254663265),(1213,11585073225236054728730),(1214,3416427),(1215,284758853980834193189330411567),(1216,119858445148206),(1217,119856968753176),(1218,14905419600110645796898),(1219,131956025983071),(1220,1139539913039519898),(1221,129207314800838),(1222,108202661326189092844003375),(1223,120410617782426),(1224,13893156999),(1225,1053937981860438159),(1226,563003285842837578),(1227,1026919682631098536),(1228,8634067138824709456076),(1229,175930249510941),(1230,120409141239986),(1231,134702725243050),(1232,104579721136910600143331354),(1233,1139539913509396685),(1234,1139539913509298381),(1235,139104396075209),(1236,123314123386402266375880770),(1237,27918336094),(1238,4722929486155689426973),(1239,13892722759),(1240,4722929496601989464156),(1241,932341341542989959),(1242,3514711),(1243,139104396075184),(1244,10537025560),(1245,4722789853673566847002),(1246,4722789852024635015190),(1247,1013407234615771304),(1248,1053939631262097546),(1249,120960977641619),(1250,71637267540893067799756994),(1251,8670996651920655450306),(1252,129207717552333),(1253,891425031278863905493223014470),(1254,1139531116543705242),(1255,574469467639158560255265341574),(1256,27506309415048039130251290),(1257,9298086840444423774301),(1258,1441214006856900633),(1259,13355924648406880313355),(1260,981886983818403975),(1261,76171182131347188388020378),(1262,12175256455500821782571),(1263,130306826453197),(1264,238052857839672),(1265,626470204061682465020520759490),(1266,2170475350252355925755882562535503),(1267,175934276632636),(1268,72846451646456524242100418),(1269,113812876411014),(1270,113813078212747),(1271,8634058125027982270664),(1272,8634058125027982246082),(1273,129207784521837),(1274,2089335797133173826439968242941962),(1275,1139544860908806301),(1276,1080947480969617497),(1277,76171182131347190535807180),(1278,37782879907582384925958161),(1279,927843787484176442),(1280,13893157009),(1281,1053944571010342955),(1282,13318846477486608433158),(1283,8634085101539662078048),(1284,2974039),(1285,284758853980834210783664201807),(1286,13893173387),(1287,120410617757883),(1288,76473265980769211464089794),(1289,1139543212648267957),(1290,1062978719844114637),(1291,797232803033186448),(1292,1139543212715376813),(1293,113259362271329),(1294,1139544862318100653),(1295,132506990485703),(1296,130305953980587),(1297,120960977182803),(1298,842271548018737298),(1299,102815746965650),(1300,1139543212648243401),(1301,120960977633482),(1302,68725785452592),(1303,102816485294234),(1304,16174882992),(1305,9297861642867312123931),(1306,8634067138824843673804),(1307,1139544862318362829),(1308,83572547854352),(1309,986391134476779662),(1310,1441222257891827768),(1311,175930249535536),(1312,139102986395829),(1313,103366643843242),(1314,15101263965),(1315,14564319434),(1316,4722888963654916227154),(1317,98967590600758),(1318,1058449279075868826),(1319,932356185419800747),(1320,120406792102030),(1321,96218677100678),(1322,8670987639222433071242),(1323,1085497266461556937),(1324,120960977551507),(1325,120960977592525),(1326,1135039061318140001),(1327,120411087610010),(1328,13893157039),(1329,7969894269181756645524),(1330,53332622934104),(1331,113811198894215),(1332,102814740168758),(1333,8670987648019868237962),(1334,1085486820698218641),(1335,70729097265498520043225243),(1336,132506990387373),(1337,76472970792326687394119834),(1338,16443138194),(1339,1950085030084952078),(1340,896344759033901351275193958474),(1341,873796744135131270),(1342,113811198926987),(1343,9335151511563211866284),(1344,3367548648892260790728930442054176270729756678),(1345,102816082509963),(1346,7158124910807975280774),(1347,1008902534268649615),(1348,62128715694127),(1349,11142297321521979711502),(1350,32644945066125572801159182),(1351,13893132430),(1352,846816877571543629023542894614),(1353,8707921672962785788108),(1354,111829918476942290041921591),(1355,11031603344631304355874),(1356,1612416766616289318),(1357,1878064824006098994),(1358,4722789847626051567654),(1359,11437499272096421175334),(1360,29922832695026112912244742),(1361,4722722300228710776849),(1362,1876080),(1363,16175169705),(1364,65288783458239153595138196),(1365,563001634427650090),(1366,120410684416142),(1367,139102919409821),(1368,10201784459),(1369,14832787602),(1370,1008892086827352125),(1371,10335993871),(1372,1058469622188712090),(1373,8634058074443668545626),(1374,15637995654),(1375,14564253830),(1376,977365239362928719),(1377,131955220594785),(1378,106390195055573523063570461),(1379,1085496717980573866),(1380,138554572284028),(1381,827016489392373914592583696398),(1382,113257281757270),(1383,34760011924705551143452694),(1384,1062946274384723985),(1385,8707709930654252056605),(1386,7158183480145401471146),(1387,102814606057614),(1388,873797845257437327),(1389,986399381686542483),(1390,102816753819818),(1391,101716571013289),(1392,1139513522142945450),(1393,96217603424391),(1394,842269349196808334),(1395,96768768532615),(1396,1008891537675518010),(1397,1080966175418753082),(1398,927827292729384988),(1399,1080983771161567322),(1400,13466420430076284846086),(1401,1085497268139139241),(1402,8634062630277010899082),(1403,120409141239978),(1404,7158142929604531273862),(1405,510089935692546072168654520454),(1406,981897978128900186),(1407,927825093706129432),(1408,79172488536161),(1409,842272097774551186),(1410,63229100056630),(1411,7302553856236453113800483941245000),(1412,71032730812578761746538634),(1413,139104060137653),(1414,59822521190289023908253565546727628872),(1415,132506721837225),(1416,1139544862318485692),(1417,2810159),(1418,76171182140359338062487722),(1419,990912328639144093),(1420,15033442390),(1421,13355929156955920621615),(1422,436900844592824345),(1423,576512433309745181),(1424,927825092632322126),(1425,8634085116382599127127),(1426,1008889887065841751),(1427,1139543211641249949),(1428,8634058125027780444298),(1429,6457112607209724887118),(1430,58639839069350577686372486),(1431,76473265944722270892425372),(1432,79168461479983),(1433,132506721837201),(1434,10334953487),(1435,120406858768467),(1436,13208386729564038815782),(1437,15637995687),(1438,1135020365459718241),(1439,927827294809759772),(1440,123315045737123898500702274),(1441,990912328102002771),(1442,108202698242195238399959087),(1443,981870487519322139),(1444,1135020364117237831),(1445,8892384588107202551974),(1446,8634058125023820988550),(1447,70730204160213283748528262),(1448,113810930253963),(1449,76473450479738993033724076),(1450,13893181575),(1451,113811198763143),(1452,4624869764775942602002249773301894),(1453,12618581872587074895894),(1454,13355924648408021327914),(1455,139104395698349),(1456,76473450479738993235148974),(1457,13651113095330339184727),(1458,702640714290946076),(1459,9298240006267967250602),(1460,120410617364555),(1461,129207314800840),(1462,11437499272096421175318),(1463,1139513522210095258),(1464,129207314800815),(1465,927840490828922958),(1466,113254932537383),(1467,61484056675248051194533220460253298726),(1468,1974501),(1469,277330306792417224490123542568),(1470,981847947866824794),(1471,8265123242997524987979),(1472,67707889381477186628796509),(1473,1008905284121591904),(1474,70729023428980979902242951),(1475,98967590600806),(1476,139103322177693),(1477,4612194984015730294826),(1478,1441222257086529583),(1479,11437247068317056942099),(1480,1080977172749623354),(1481,134705208270977),(1482,4612203985716957077578),(1483,11142887295272188502030),(1484,927843239607869518),(1485,13208332681419566997542),(1486,792729753027199111),(1487,1711436585126035516),(1488,1666447868389384290),(1489,1630397080600928330),(1490,123315045737123898500644930),(1491,1914089222441812010),(1492,1058466873409659027),(1493,1914123857125269602),(1494,15680817926927519858730),(1495,1085466478122491990),(1496,13087326310),(1497,113811198754843),(1498,1139540462795194525),(1499,10067492891),(1500,15100198928),(1501,8892123369431062618246),(1502,96216797290539),(1503,1139543211708489904),(1504,1080962878159519856),(1505,8707921662516351344815),(1506,111829881506892948957519927),(1507,10884029392041627942946),(1508,1099010814726447257),(1509,436900844861259805),(1510,8412728727938801459403),(1511,122407096840672632358789126),(1512,1026919682966642856),(1513,1049464069583937707),(1514,108203104088588605979025455),(1515,8855491099955487432747),(1516,981883686357368922),(1517,1080925489059192903),(1518,9298239962829606887517),(1519,684603224963620951),(1520,123314603015266129202921497),(1521,1058470170803527819),(1522,71032730817082911062605962),(1523,38690238436166247341867100),(1524,851282596570955932),(1525,1053965468308422745),(1526,139103322177749),(1527,1139534415481422026),(1528,689131016598634524),(1529,1080966725309087856),(1530,131951127035928),(1531,1139531116342124698),(1532,5132029044302060292531397067882630),(1533,109412029908202684592807978),(1534,113812742463633),(1535,120410416308363),(1536,130306893635789),(1537,71031291781874734907850896),(1538,113260167421980),(1539,113811198918790),(1540,1053962173263995015),(1541,8634058125027982270616),(1542,13825359967),(1543,932343540901691539),(1544,13825204278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244c0d8850d09f9 0x15bc4a386170b32 0xb540de85490612 0x1d1416682d30442) (w 0xda41fa80c5155a 0x48423284631802 0xaa44e4892f0966 0x1224606843f07ce)) (q (w 0x3d44918c051822 0x168c28b84bf01ee 0x3d60648149028a 0x3240a483a11815) (w 0x247407a40f781ea 0x6cc0fe8c028363 0x12262a485050a8a 0x22bc17786c71335))) (q (q (w 0x168c244850b0a3e 0x51439180190296 0x21a2259c1390192 0x6f40ee87770312) (w 0xbbc2c7850b0a0a 0x51439180190b46 0xd2452945178192 0x157e04d8a6103ba)) (q (w 0x97428285970595 0x62410b829b037a 0x201445a855f0eee 0x216446688db0a2e) (w 0x91431b86170c32 0x6c407b84b3130e 0x231c00c86e10552 0x18243c987fd1252)))) (q (q (q (w 0x11a407a814b0272 0x3de06481490476 0x14ca0d8cb790e71 0x12ce31881e902e2) (w 0x2b94180828b0b29 0x237405e84b3059a 0xd7422d8a53150a 0x26c53086110692)) (q (w 0x3dc2da8487028a 0x2f607a89290192 0x173438e87890f69 0x1e14317839d01c2) (w 0x236c0a280750276 0x52c321830d0c32 0xe7600c80c90b46 0x1ed43db87890f75))) (q (q (w 0x13044fe45178e3a 0x1e8c3ce86d90eda 0x145c2e687a50f3e 0xda422d813f01b2) (w 0x11a40a2839d077a 0x186446d81490476 0x24a40d88643061a 0x3dc24384850906)) (q (w 0x3242d1814b01ea 0x20043c48804873b 0x1e8228bc7230ffe 0x1e943cf871b0f12) (w 0x183412e8517119e 0x186446d839d0242 0x11a40a285a3061a 0x190c0a485b50476))))) (q (q (q (q (w 0x121424189290362 0x52c07a80f7090e 0x22843d0439d8192 0xaa43d2879f0e36) (w 0x5142d18643073a 0x52411d84690296 0x121424189290362 0x32407a80f7090e)) (q (w 0x116c01988dc8477 0x298430880bd11f6 0x2f607b80f50476 0x58c429859515b5) (w 0x29541ae8a310406 0x184448d85090a06 0xe0c4c589fb16d6 0x16d43048929017a))) (q (q (w 0x52c07b8487090a 0x260205ec0f50192 0x136c0c4833914c2 0x17f427184c109ba) (w 0x236c2c7850b0a8a 0x185c30c8987109a 0x11d4177899b0d82 0x200c3fa80f50b46)) (q (w 0x4e437081450e46 0x260c46282a90296 0x291a07bc0c90292 0x20142b785990746) (w 0x1f0c3ff83e701ee 0x12fc07a8139118e 0x1a2207bc0c9017a 0xbbc154850d0982)))) (q (q (q (w 0x234c413882f0ed6 0x1c245bc882b1066 0x5d40bc879b0e56 0x28ac1b48bcd02f6) (w 0x5240a285a301ee 0x2f425f843f01ea 0x231c4e340f78192 0x4e41c18a2a8273)) (q (w 0x10fc22180f71252 0x32407a80bd097e 0x3260ed8a52817b 0x3d641787d7066d) (w 0x136426a82b30af9 0x2a4a07bc17b02ea 0x2f442d41398a3e 0x1fcc25888148477))) (q (q (w 0x28cc40a439d9086 0x168e59e88228abf 0x28b22e6ca5d1045 0xb942e445fd817a) (w 0x1eba30cc0bd0212 0x6242fb462f8796 0xd1c38b45f7817a 0x281c40f43478742)) (q (w 0x1a2603d80148c6f 0x2172353c5910a89 0x2f436146c1817a 0x1b1e47b87f28d87) (w 0x1b6238bc5ab1029 0x2e7239cc6e70312 0x6f41684785849a 0x1ea431787b68f7b)))))) (q (q (q (q (q (w 0x18de31b88228c5f 0x58a426c5ab1591 0xb5456a41db83b6 0x1e8242cc3090462) (w 0x208a42dc8390312 0x1b222d3c5ad0b4e 0x216418645ad817a 0x19de05e86768d93)) (q (w 0x108a42cca87027d 0x2f425d4423817a 0x115605e84548977 0x1142229c0bd08a5) (w 0x2f42134451817a 0x10a605e8428884f 0x115a212c0bd0849 0x2f41da4457817a))) (q (q (w 0x217605e8902876b 0x1692450c0bd1379 0x2f44d545a5817a 0x21f605e887c915f) (w 0x26ea365c0bd0d95 0x2f435b48c5817a 0x2b605e80ac8d6f 0x2b2a350c0bd0d41)) (q (w 0x2f455548c7817a 0x1cde05e8736919b 0x2922433c0bd10cd 0x2f453248cf817a) (w 0x236e05e8b1c91a3 0x26c247bc0bd163d 0x2f42e44903817a 0x247605e8b8a8b93)))) (q (q (q (w 0x99a27bc0bd09ed 0x2f43014267817a 0x18ce05e86328c07 0x2352491c0bd1539) (w 0x2f423648d5817a 0x196605e865888db 0x2a22495c0bd1795 0x2f4147492f817a)) (q (w 0x24ee05e8be6851f 0x2b124a2c0bd1521 0x2f44d64947817a 0x1eae05e87aa92c7) (w 0x4ba2ddc0bd0b75 0x1e41ee40bd817a 0xdc41da83c500ee 0x41c13740778682))) (q (q (w 0xa7425882db031a 0x18144788305053e 0x1dc32086390c3e 0x20c41b8834107d6) (w 0x4fa03bc7650fb2 0x2ca4428887101ce 0x38403b87f10136 0xabc41d87a30e22)) (q (w 0x1bb413a88030546 0x93442085ef0afa 0x14ac2c88b330462 0x13b45188733111e) (w 0x204c1a88443111a 0x20cc24388b5093a 0xe8c4f740778fb6 0x14e203cc549069a))))) (q (q (q (q (w 0x824276844300ee 0x15cc2c4407788d2 0x16ac424412f87ce 0x223403b84be84df) (w 0x23d203bc4431462 0xf9a1eec8330fb6 0x1dc45a83dd0dae 0x1de13787db1066)) (q (w 0x109a1eec5730a89 0x16ac4024539936a 0x20f435984228b13 0x2de45e646399692) (w 0x4c402a4641948e 0x15241d480a5040e 0x4c62d587a480ab 0x20f2359c5ab0e25))) (q (q (w 0x23e421148f58b56 0x20d62d5883491f3 0x18623efc5ab0fbd 0x184412a461988ea) (w 0x1fcc03d86ee9303 0x18ec1da49838b56 0x16ac3f9463b8682 0x26ae2d58842930f)) (q (w 0x273a4d6c1090b91 0x941b3434f869e 0x22fc25f4025805e 0xb60168196805f) (w 0x15f2017c641005d 0x6b411549b193d2 0x74c10741ad844e 0x26f650d88209377)))) (q (q (q (w 0x10de21b84390c59 0x1cca21ccb011041 0x8324e7c84905de 0x8365d285c111ae) (w 0x1992254c1a50951 0x1fc24f4c0eb01d2 0x4743bf49fd8772 0x163c11d86ba8eff)) (q (w 0x28b60de8658940f 0x112283c5250a0d 0x71c462404586c6 0x167c53882fe86c7) (w 0x28ce1778b8c85ff 0x262a283c37f0a0d 0x67446b4a4986b6 0x119252ec30d0612))) (q (q (w 0x2fc57a4a658242 0xce45304a718246 0x2a2609d83be950f 0x276e282852313b5) (w 0x19da548ca4508a1 0xf9422b4a9387ca 0x2aae34784f8953b 0x2b2490c9211529)) (q (w 0x29044704ac5849a 0x13044f24ac98032 0x22a2565c7d313cb 0x1f7c0974b01828a) (w 0xd34454884d106a 0x2c7645487df0886 0x18e426085031085 0xf9441e860909c6))))))) (q (q (q (q (q (q (w 0x1d541d287170a8a 0x1624221842b00ee 0x213441a87df07ce 0x23e23aacb1d1152) (w 0x11840bf871707ca 0x23c02b83f5045e 0x29403682550016 0xea427184ef040e)) (q (w 0x1dc2a280550a92 0xf9c2c4843f0856 0x22a442688350fbe 0x282c1c3871680ab) (w 0x15428585211086 0x10ac03b883d1692 0x2c744c38b010b12 0x20d43ef83e70eaa))) (q (q (w 0x147202ac8a9109a 0x7cc024805795e2 0x25f41a184f909fe 0x19ec33a863f136a) (w 0x18e426d863b07d2 0x210c260854509c6 0xe44215853700ee 0xda44c387dd0ed2)) (q (w 0x1541d18b49107a 0x213441a87df07ce 0x1b658e88a90b12 0x157c3dd814b0911) (w 0x1b44e487170ec6 0xda41d1883d0c12 0x2c0458e898700aa 0xf9c2c4842b00ee)))) (q (q (q (w 0x22a442688350fbe 0x2ab41fa40558b56 0x2962b9890a80db 0x5cc0d7856b1361) (w 0x28c1108a16840f 0xe0c4a183878a12 0xe1e1c383bc8723 0xea6051809b04a9)) (q (w 0x1f7c10385450412 0x20d425f854b110a 0x1186454884d00aa 0xefc299822f137d) (w 0x81c1c3850108c2 0x152c2a288850412 0x20d425f86090fbe 0xe1e454884d00aa))) (q (q (w 0x52435980e10261 0x1c5c2348339159e 0x1f7c1a688bf06d2 0x15403b8835097e) (w 0x16241c384ed1152 0xaa414f4461909a 0x4c42b5c18901c2 0x52404d86b3015a)) (q (w 0xefa31cc8a911ea 0x1984302863908c2 0x1c5c1b483e508a2 0xe1c27688bf069a) (w 0x20d43ef84bf08d2 0x154454884d00ee 0xe841c543878b12 0x3840a486b28717))))) (q (q (q (q (w 0x16ac3dd44619152 0x172c4bd81308c73 0x1cd42af87370cc2 0x1c5c1f285ab1202) (w 0x157e454884d00ee 0x8dc10c8b130851 0x1bbc4c1813101c2 0x16ac0a4814b0d66)) (q (w 0xe1c4c388f50682 0x213403b858907ca 0x142405681bd1152 0xe2c2af86391612) (w 0x12fc1c3860908d2 0x22a42c4871700aa 0x2f8c2af86388c77 0x1c5c2308acf06d2))) (q (q (w 0x4c4454884d00ee 0xd0430484690c76 0x15445484bf11ea 0x157e2c48387130e) (w 0x15425f848300d9 0xaa435944839152 0x182c44e8b6d0292 0x120c23380ff0586)) (q (w 0x11843048509037a 0x4c431c82690b12 0x213445480770abe 0x9c29983668263) (w 0x26fc4544461832e 0x21d428081308907 0x81c2308483045e 0x13b44468a310a46)))) (q (q (q (w 0x12fc3ef855f117e 0x213402a88a9106a 0x26aa098c8a9028a 0x22fc38b83e513ca) (w 0x1f7c44284e309da 0x11a41c389870b12 0x1dc41a84bf11ea 0x120e42680551152)) (q (w 0x28c40128207069d 0x125c0a888ab09da 0x28c0a4834e8b13 0x13b45188025040e) (w 0x4c42c4855f117e 0x20d43ef84bf0906 0xe1c02a88a9109a 0x340038b5880ab))) (q (q (w 0x29c02c8070801b 0x93c1d340a7877a 0x81e2d88b828263 0x207a1c3c2db0e4d) (w 0x81a1d3c5b10b5e 0x157e145848396be 0x207441085ff0f2d 0x16c440b87c71036)) (q (w 0x9522ffc0ad0b13 0x5e4103460b96be 0x1f2231cc17b02ea 0xbdc103463b8b62) (w 0x19d602a8b0b0b36 0x21441c78a4f03cd 0x15424c867b83fa 0x18ec2f6867a8d67)))))) (q (q (q (q (q (w 0x15b451b45ed8d66 0xe9c29485450d67 0x17b402a84bf0cf6 0x79453e81e88e2f) (w 0x1cd607f845283cb 0x1cde0f3899316a1 0xd323aac5b11035 0x214429484ed071e)) (q (w 0x1f1e2a4854b1252 0x1cda3eec5af1089 0x1f7e02a888b0c22 0x16bc40083e51021) (w 0x10a400f8a04906b 0x21944da84e11396 0x1a8435486ab06ee 0x20fc41c84c10aaa))) (q (q (w 0x1d843ea882d1022 0x157441a85af1002 0xd4405487dd0fbe 0xce448d834d02c6) (w 0x24a44288767071e 0x12fc24c8469037a 0x15438b87c7074e 0xac41578996803f)) (q (w 0x1edc16d85c88d43 0x17262d788110e62 0x204439881090f6d 0x18441b485af0b92) (w 0x1541d3849d08d2 0x10a22e4c1bd03ba 0x52419c870f01c2 0x192c22883690772)))) (q (q (q (w 0x85c2f985f511e2 0x204441c87a10312 0x2b434585af1002 0x11a43ee88350b92) (w 0xe9c00f81bd097e 0x1c5e44689c68b93 0xda44d68489114d 0x1c9c45686090a06)) (q (w 0x11a424f88b505aa 0x1c5c2b3895d0b36 0x21b42d8888d037a 0x7c02a85c90a3e) (w 0x207200fc5c916f2 0x2b7452145c98b62 0xa8c2c488a70f8f 0x12b627784ac8fbf))) (q (q (w 0x152c29484ed13e1 0x213649489b70a92 0x166a2afc55f00a9 0x15ee42685430af6) (w 0x1d9c299809b045d 0x1514295852904aa 0x7c2af857b111e 0x14ce2568055109a)) (q (w 0x1d9c1a4c349180d 0x2234295851f04aa 0x14cc25f8499116a 0x24a45bc801f095a) (w 0x2082299c055109a 0x13ec260857b8b62 0x229c2e481c70eaa 0x22ae2d887969153))))) (q (q (q (q (w 0x1a4c2fc82170312 0x93405681c71152 0x229c10385c90eaa 0x16442c98a43097e) (w 0x147c2a1857d0ad2 0x154118850b0a56 0x167c4b7848291eb 0xe8425f848380aa)) (q (w 0x13bc4f6894d071e 0x22342a2834d0c12 0x24a4426853311ea 0xef2299c01f00aa) (w 0x83c037805300b2 0xd742be85950b22 0x12644948767116a 0x2b840bc84bf093a))) (q (q (w 0x14cc1d3801f04ae 0xd2445a405380aa 0x7c02989290ece 0x14cc1d384bf0932) (w 0x1412029c05502f2 0x14c29380598c12 0x2f02029c055003e 0xb6c490406f8b5e)) (q (w 0x290c3d087b70212 0x13c42be85950aba 0x200440880f50e62 0x7c029806f0b5e) (w 0x1f7424e8499092a 0x14cc1d384bf00aa 0x2b43218a8a80a7 0x114433085f911be)))) (q (q (q (w 0x16bc40887a11072 0xda41ae83bf00ea 0x96c2be865709e6 0x14c0b981770ad2) (w 0x11a400f87dd106a 0x14cc1d38055097e 0x1f7428c87b680a7 0x1c3c3d080e10596)) (q (w 0x7c142828b055e 0x200402982a308d2 0x12742d787311022 0x14cc02a83a7097e) (w 0x2b4302884e803f 0xda421486110ca2 0x1f745678839106a 0x1c3c1b380e10672))) (q (q (w 0xac40da81b70f42 0x204407a801f1782 0x125423485af1002 0x14cc1d384bf0932) (w 0x7e02982a300aa 0x14cc1d381490565 0x7c0b8817700a6 0x14e13487b6803f)) (q (w 0x7c02a8169074d 0x229c0d585fe80df 0x35420a41ab8546 0x13bc256857c81ab) (w 0x7c0b48154836b 0x298c4c841b780aa 0x10541f7816f036e 0x157c103828d05f6)))))))) (q (q (q (q (q (q (q (w 0x16744bb8873036a 0x5a431d832d0ace 0x6de02a801f00de 0x83e5c982af0af9) (w 0x83c10384ad1551 0xedc03642b18a96 0x1405f82b10082 0x13b423183f50172)) (q (w 0xdf419b888d0a56 0x18ec0db8b791456 0x1bc02a801f02d2 0x9601280d280db) (w 0x940b7803b040d 0x13b4295806d0236 0xdf41c28337111a 0x18ec5bc81b71456))) (q (q (w 0x15400f806f02d2 0x2144049806680db 0x152a033c38510e2 0x14ac2c881b51302) (w 0x1b446c84ed111a 0x15400f81690c76 0x18c20dbc06f16f2 0x6dc22d83b71272)) (q (w 0x954157804100ce 0x6d42be820708c2 0x147c2a5802500e6 0x2234276852b0b22) (w 0x1b446c848f0926 0x1bc5bc81690c76 0xe9a00fc055003e 0x110c00f40258886)))) (q (q (q (w 0x81c5468ac48083 0x15417d82f9114e 0x15bc2ce40678462 0x243c249806700db) (w 0x14ac1b480750a16 0x9402a83610a8a 0xefc4c585c902aa 0x7c020844706b6)) (q (w 0x19e256855e8083 0x941dc80410d79 0x10600f805506b6 0xcdc2038a8914e5) (w 0x1045bc801f06fa 0x2b2037c31d00aa 0x7a44b58073845e 0xd42e486a3114e))) (q (q (w 0x1bc1db843f157e 0x14ac53982d501fe 0x23ac203859d0a16 0x2de446c8337081e) (w 0xda402a8041003e 0xe0c1c2837d063a 0x121c46983e680df 0xc741be806f074e)) (q (w 0x28aa037c055003e 0xe9c0dbc487087e 0xac60378055003e 0x258452c840707e9) (w 0x7c0db863b11b2 0x2de403780550082 0x24a41a6406f8562 0x3d2158c041036f))))) (q (q (q (q (w 0x254c2aa40f58b5e 0x36c010805685f3 0x11441cf81c10392 0x13e427f834506da) (w 0x1aac4b489b50cbe 0x168202bc3e50d52 0x15142bc84ef0c16 0x7c02a8529109a)) (q (w 0x10fc1d341c980de 0x1541bf885701ea 0xac418e8041003e 0x27440198bb28693) (w 0x10ac5308339157e 0xd9e2bd83e506c3 0xac418e812f003d 0x2b402b82f8825f))) (q (q (w 0x20fc3ea87610afe 0xf94260836107ca 0x20e4387883f0fba 0xe8c09788011022) (w 0x1542b1834907ce 0xda403780410856 0x11142d782b1063a 0x15e2d78aa5003e)) (q (w 0x27b41c783670391 0x2c6445685630692 0x7c02b83a70c72 0xac41b4806f0082) (w 0x1062d78730803f 0x1c3a02bc5af1021 0x16bc400406f8b5e 0x7260a5801e825f)))) (q (q (q (w 0xda44b581310159 0x142c44f845f00e2 0x234127822880e3 0x1c40568045004e) (w 0x142c23180ff12d6 0xf6c4d78422804f 0x9c36240458856 0x13e4346864b008a)) (q (w 0x2c6452381e506d2 0x142c31d88d30882 0xb5452088a70a52 0x17242bd84c105f6) (w 0x2e4c2ce87550a3e 0x154241852b040e 0x72400f83a704a6 0x29c01483be804f))) (q (q (w 0x27b41f7816f010e 0xcdc1a6884d082a 0x9c2be84ed0a86 0x167403382fb051a) (w 0x14ac29482071726 0xe9c31d82530906 0x154469801f0392 0x2b439b87de804f)) (q (w 0x165c2c8824f0afa 0x223421d854b111e 0x15446c848b09da 0x14dc31d8639003e) (w 0x1f7c2be4045874e 0x147c2cb85430bda 0x2e4c12780ad0a6e 0x1144268251040e)))))) (q (q (q (q (q (w 0xe9c00f825300aa 0xe3c0f1894c80cf 0xd344f683a10c12 0x81c033888d1616) (w 0x1144268251049e 0x94c31d802700aa 0x229a022c01f074e 0x264c0b78a8d0592)) (q (w 0xda422d8075010e 0x1af41dc83bf0106 0x165c19b85c906b6 0x15428585290a3e) (w 0x10ec10382310c72 0x93c0568253081a 0x9c31d8045060e 0x1141ee83a7003e))) (q (q (w 0x1d9a00fc1c9074e 0x3024523402786ba 0x12c2022c767157e 0x16c43f240678cbe) (w 0x142c3274071803e 0x13041a08a0b10c2 0x9ec202824a8107 0x13e4346891f089a)) (q (w 0x29e2d88816810f 0xe9c21580831631 0x4c6456857b00e2 0x5b646c86d702d9) (w 0x56418b83e91409 0x108c4e5807d0036 0x192c35a8887042e 0x22a4349868d0bf2)))) (q (q (q (w 0x29c1d38537038e 0x17242bd84c1056a 0x72603887550682 0xe9c0f1ca6d02a9) (w 0x7c51a8493088e 0x2b402a832d0656 0xd441188b190392 0x243c446850b0856)) (q (w 0x1542e4813102da 0x18ec31c83a7003e 0x15cc44741318eaa 0x4c61d380550262) (w 0x72655385790ce9 0xe9c02a851f111e 0xe9c0e4854483cb 0x22b4505857a8393))) (q (q (w 0x8a658c80710856 0x67c33f81c10bb9 0x13844e584fb02b2 0x67e432896909b6) (w 0x36457b89931131 0x2b40cf864d084e 0x14dc215827503c6 0x2c641a080a7074e)) (q (w 0x1542db835100e2 0x67e2e4857b0982 0x9340f380650249 0x165c0cf82071486) (w 0x14ac285801f146a 0x1541d385290882 0x49619686390c76 0x243a0cfc5911469))))) (q (q (q (q (w 0x142c114816d024a 0x229c0f285c90392 0x7c02a87550262 0x49631d8639074e) (w 0x4c609287d307cd 0x49400f87bf07cd 0x72621f812482db 0x2ec20f1c4871469)) (q (w 0x243e187c50106 0x10ac0b683e70262 0x2182041c12500ee 0xf94413845111e6) (w 0x20ac405846906e2 0x20c3f488d30ff6 0x10ac00f805503c6 0x20e09280770392))) (q (q (w 0x15404184990dad 0x22d44ae4083824a 0x223c43684d50af2 0x110c02a80830a3e) (w 0x16bc41c4083824a 0x6c05881cc8263 0x12bc27f82bb03e6 0xd0450584e1008e)) (q (w 0x1f5441c88c70982 0x19344b488650c7a 0x1924478845701f2 0x16bc1b883e5084a) (w 0x1f74108842b003e 0x2eda058c083025e 0x4c43af876300ea 0x10ac3ee80b101b2)))) (q (q (q (w 0x2c61b88083025e 0x1bac03d875f0fb9 0x2b409885af0296 0x4bc21583710162) (w 0x1662058c1250106 0x12641d1816d8ade 0x49421f802501ea 0x1264515808300aa)) (q (w 0x494012843f01ea 0x15404180b100ae 0x7c2d787ee8163 0x20fc292816c8393) (w 0x10fc07a84990b5e 0x2c402a8125004a 0x12fc012c0830392 0x6341b54083874e))) (q (q (w 0xa7414f842f04d6 0x19442ea86050072 0x20d4567842906e6 0x4c43ee82a901c2) (w 0x20b43ea87610f42 0x121c02b835108d2 0xf14097849d0082 0x524037814b0dd6)) (q (w 0x1f5c02a8083116a 0xe61d385af105e 0x4bc01c83410261 0x197c52284b08073) (w 0x15428f84888083 0x2b8455388e080af 0x13e40de850b1616 0x19e4020869109fe))))))) (q (q (q (q (q (q (w 0x182402b87ff06e2 0x15458c80190296 0x1061f28039004a 0x15e2b686a7097d) (w 0x15f40d78285132d 0x13b451882cf059a 0x1be29588b50b2e 0x223445a4083897e)) (q (w 0x1f0c02b80830b32 0x15458c80190ff6 0x10407f8039004a 0x1dc2bd404187ca) (w 0x10601c80410107 0x272c17581850cc5 0x181435a8305053e 0x13ec349868d0c3e))) (q (q (w 0x25431882cb037a 0x118413a82850006 0x214c0d78bd9069e 0x13041a082a901c2) (w 0x142c29585970462 0x1fd439287950afa 0x20343a787031012 0xc944468a31101e)) (q (w 0x22d4243835109da 0x52c02b8149097e 0x945c48537003e 0xe4020807700aa) (w 0x234c243880a8163 0x2c602080550162 0x2c418e8bef0f89 0x2c602083db00aa)))) (q (q (q (w 0x3d602a896f05fd 0x496294851f1331 0x118c351811301ea 0x236207ac055003e) (w 0x18e4097c0f5111a 0x2c402a88ad0c76 0x4c601c83db0082 0x73600580651605)) (q (w 0x78e09f80e70159 0xe34032805f0fbe 0x154247801f08b6 0x2b64230822e80bf) (w 0x7a42c48207015a 0x48408f88a70356 0xa8c02f84670236 0x147c2cb85910afa))) (q (q (w 0x236427681310a56 0x18e431d88ad01ea 0x1541ed80410162 0x10601c8537004a) (w 0x81c2308ad90c61 0x15f43ef81ab015a 0x14ac2cb859103d2 0x94276863b0a6e)) (q (w 0x3d446c888d00aa 0x15401c863b0c72 0x2c6090811f0236 0x2c428f86090a05) (w 0x2c602a803908ce 0x18e407a89a711b1 0x4c602a80390c76 0x18ec31c812f0071))))) (q (q (q (q (w 0x17c2be412f80aa 0x4c409785970b22 0x3d446c84ed0162 0xe429b802500aa) (w 0xfd202fc63b0c72 0x14a41c6800b065a 0x2c600f80550a3e 0xa2c10381cd0355)) (q (w 0xcdc2b389cd0afa 0x7c22e838d0162 0x14ac31d86390a6e 0x154012851f0a52) (w 0x16745f4857c8163 0xcdc46c856714ca 0x2abc31d8639004a 0x83c42c40f580aa))) (q (q (w 0x6ac3ef8207015a 0x2c05f8adb03d2 0x28d41fa80c30b2e 0x147c29b801f0afa) (w 0x3d41968aaf004a 0x67c02a852b0a52 0x7c05880f5065a 0x15428f85290a56)) (q (w 0xd0413485b88163 0x13044558b19114e 0x81c3aa857b1482 0x138c27684ef11b2) (w 0x14ac28f85c90162 0x18ec31c80410072 0x1aca02fc05f00aa 0x18e42768a1111b2)))) (q (q (q (w 0x17c2a280550c76 0x151401c405f8072 0x1542b685988163 0xd544e540c38162) (w 0x1ab450583410c4e 0x115c22880871632 0x1a3434886b50cbe 0x14dc2bf84c109f2)) (q (w 0x15ec1b880a70072 0x2a9c241408780aa 0x15428181390742 0xa643cb40a7803e) (w 0xdb4270855b0972 0xfac432864b123e 0x2c6432e865b0682 0x1304061846908a2))) (q (q (w 0x10405385c906e2 0x20c3048755115a 0x1722041c03900be 0x20c285851f010e) (w 0x15402f88ad0eaa 0x114202fc0410072 0x2ec41b884c11556 0x121c00487d30f8a)) (q (w 0x13b425f8469116a 0x20e28f850b09ae 0x2a42043c0470841 0x13e434880a78cbe) (w 0x29a061c3710982 0x2b7448240a786e2 0x8c40d783050566 0x15f4151854b0292)))))) (q (q (q (q (q (w 0x13f40de84bf0b22 0x30c053861d0d22 0x20c2858b8906e2 0xe4020805f00ee) (w 0x8ba053c055004a 0x10a404a864d1756 0x3841a08461069e 0x1e543fa81af04aa)) (q (w 0xcdc2c8857d0a96 0x14ac285801f097e 0x52c02080830a52 0x1c0c03b880d0982) (w 0xe426b87c50292 0x29c02f8055004a 0x154012805f17da 0x23c439a806e814f))) (q (q (w 0xc04a86490c62 0xd04230834f0852 0x1ffc0d7825501c2 0x16442be854b0f3e) (w 0x2fb425f833708d2 0x20dc0a581490e1a 0x7c05387d3101e 0x147c294852b09ae)) (q (w 0x10402f80770106 0x5a402a80250072 0x1be02f8055004a 0x2c2041c86d0fa5) (w 0x2b2c3e140a780de 0x22d43e281390fa2 0x166423484870932 0x13b426a84e3003e)))) (q (q (q (w 0x1bc053856d0c12 0xe4020805f00ee 0x121c338403980aa 0xe425f80708083) (w 0x1a3c229405f804a 0x24e40de80ff09f6 0xc04a8631045e 0x11845cc83e5069e)) (q (w 0x142c2c8857d0fc2 0x934124888d16e6 0x121c3f18469049e 0x130445a84ed0a96) (w 0x17c02087ed0fd6 0x1543f480250f7e 0x72400f807100ee 0x1843d4406f8072))) (q (q (w 0xa8c0d7897f16e6 0x22342be850b0a56 0x2b43f684ed00ae 0x13b42a5879100de) (w 0x1dc02f8041116a 0x1fa401280710f7e 0xe43f580550392 0x8ec4ad401f803e)) (q (w 0x1ecc46a878a804b 0xf942294039972e 0x15646c859c8083 0x2af401989d911b9) (w 0x2c2c5b08221077e 0x2d7c1c7894d132e 0x166c4f683a1093e 0x15b42a1834d0b32))))) (q (q (q (q (w 0x18245bc84ed09de 0x181c1c74057909a 0x16741d483bd00c6 0x15a42be828b055e) (w 0x14ac447884d02e6 0x17e02b85450a52 0x164c06088bb0071 0x9542be803b0d96)) (q (w 0x25c04580ad10a6 0x7c03a809b0122 0x302c1de40398462 0x10a201dc67b0072) (w 0x14ac01d406187ca 0x223c2a28529109a 0x24ac392403b80ae 0x241c1f288070f5a))) (q (q (w 0x16b432584290d86 0x4fc00c80d90282 0x2c438827305a6 0xe40a483bd071e) (w 0x1d9c19c805f0076 0x151429585290cf6 0x21341188057111e 0x16440da403b803e)) (q (w 0x15e5bc80110bce 0x1a0439e818910cd 0x6d202fc6650c56 0x34c00383370ace) (w 0x17c056406f96f2 0xe1402b806f150a 0x7c1df83bd0672 0x235202bc51f0522)))) (q (q (q (w 0x18ac39e8015046e 0xe42a5405f803e 0x1cdc02f801109de 0x24404b808b015a) (w 0x2de402b80750136 0x270a01cc51f0076 0x9202bc33711b2 0x152c2be82310546)) (q (w 0x5bc02b805f89da 0xec1488b79003e 0x1052037c0390ad2 0xefc14680330e9a) (w 0x25c19b88d900aa 0x15a40378b551236 0x16d41488b790072 0x223450840398076))) (q (q (w 0x1bc295803880df 0x24a45bc803b0522 0x1ebc36787268073 0x2bcc2be403b803e) (w 0x7fc2cf406f89de 0x1c6295894d068e 0x279a03bc1250b31 0x13b4390857d05b6)) (q (w 0x1f8c03b88d90926 0x15741ed87e107ca 0x1efc13485570ab6 0x185c2d6891f0fd2) (w 0x7c01c87910476 0xa8c20c88a08123 0x13b43f2857d0d82 0x1dc23488d9090e))))))))) (q (q (q (q (q (q (q (q (w 0xf6c2a883e50fc6 0x7c3c887e90f7e 0x157401c87e10fe2 0x7c02f88d880ef) (w 0x17e01c87e90f7e 0x247c02f812104b1 0x7c457897d0b5a 0xe43f880910f52)) (q (w 0x13bc4f3857c814f 0x290416a82f716e6 0x1bc5b940b18b3a 0xb345b7859705ee) (w 0x2c42348a9301fe 0x156c12e80a70fc6 0x16b448f855d00ee 0x1ea400f823b0c2e))) (q (q (w 0xe43f087f10122 0x1a9c092854480df 0xf943f180a70ada 0x1f8403788cf07b6) (w 0x130401c87f1003e 0x1be01c87eb0fe2 0x1944ae805f0715 0x1fb44a6851f0a06)) (q (w 0xcda02fc03900de 0x1fa43df83a1111a 0x7fc5538b7280ef 0x15a42b380770b3e) (w 0x147c4a6850300be 0x182401c806f0fda 0x1be0ee86c880bf 0x10a203bc33f09b5)))) (q (q (q (w 0xbdc2974091936a 0x2c611c8024814f 0x1b0a061ca9b115d 0x27842d240f5803e) (w 0x4be1b48454824b 0x12ea098c8c30d95 0x19ac43e416f88de 0x6ae4b486ca833f)) (q (w 0xb6115802d044d 0x16ea0d7c23911b5 0x52c38086e10552 0x1ddc3c9801f0292) (w 0x1ddc0d785ea836b 0x6be0da87f70f26 0x217401289330e45 0x9ca0e4c793036b))) (q (q (w 0x236c38041cd818a 0x2c62d780b083cb 0x7ce00c81dd1475 0x14d2103c01f0475) (w 0x814016420f8c12 0x83c0bb81711486 0x6bc29b820f83ba 0x19e454c42298032)) (q (w 0x1fda125c57d0ffa 0x5ac1ab847b029e 0xbbc17685410e46 0x157449d858b0606) (w 0x14342d686b50496 0x1d2c3fc82290ffe 0xa9c151801f0f82 0x1e4c1548701054a))))) (q (q (q (q (w 0x201410386bb0d3e 0x11a41be80cc8453 0x251c25d87f50e46 0x2b043fb87e102de) (w 0x8a421584450882 0x1fec3e18019100a 0x1e4c1548701003e 0x7ca114c2070cce)) (q (w 0xcb444b89e30132 0x1fec3e18a2b14b2 0x296c5ff81af0a6e 0x247c2f841f38032) (w 0x19e42d683510aba 0xe0c3ff89e31192 0x1f0c3fc8a5b03e6 0x7c29b87fb0f82))) (q (q (w 0x11c423e8acd0fea 0x200c114846908f2 0x1ff419c886683e7 0x92e4a183bf0ffe) (w 0x2b22127c679119d 0x77428389750946 0x91c125824f0ffe 0x2341fc840107f6)) (q (w 0xf541e886e105c2 0xf2c1ec84bb0fc2 0x1f043fc87f703e6 0x1e4c154801f035e) (w 0x8a440182070cce 0x1c040a487230032 0x1c040a087930552 0x17120f9c7930552)))) (q (q (q (w 0x90c17885ad04f2 0x185c184830d03ea 0x1d2c3fc81290476 0x1152114c57f056a) (w 0x1fd41bb824788e2 0x52c09085bd0fee 0x1d2c00c870101ba 0x37607f87930f82)) (q (w 0x114c1ea83e10c51 0x22bc478847108da 0x2d742a984568497 0x54c3fb424f86e2) (w 0x37409087f50496 0x97413582cd01fe 0x2274478829b053e 0x5ac37085ad115e))) (q (q (w 0xb9c12182450ffe 0xc3403782d503ea 0x1d2c3fc86170612 0x8a439187c10f86) (w 0x6bc00f880303e6 0x7c11d80190f26 0x266c122891481bb 0x201411d8617004a)) (q (w 0x37600f81f301ba 0x1c8c402847f0a2d 0x1ff426083b283e7 0x1fdc0f9857f1006) (w 0x1b84358814102a6 0xa5412284c90e02 0xc2418582a9054a 0x1e4c3a587f905aa)))))) (q (q (q (q (q (w 0x185c27a80dd0a6e 0x7c2d6891f0d76 0x1ff42ae806a8453 0x92e27a817114fe) (w 0x1ab453f81ed0bc1 0x15fc2ab83b30aba 0xa5429e802484a3 0x74c27d88e10496)) (q (w 0x14dc3c98a43037a 0x1b2c4b480dd035e 0x7c00c85ad123e 0x15a453f424b9006) (w 0x19e4125425382ee 0x92e29b84f504a6 0x92a12ccbe111a1 0xf54106424b8452))) (q (q (w 0x2974121823f04b2 0x50438082a911b6 0x92c40281f30a1a 0x1e4c3e0874b0ff2) (w 0x13d400f80dd0a6e 0x97a0f9c6bb0c2e 0x1e4c38082a91336 0x7cc3fb861702a6)) (q (w 0xbbc32a420d900a 0x914186830b0552 0x1e4c402820d0dc2 0x7cc3fb8617003e) (w 0x200c33c8250841b 0x229418682a5052a 0x1e4c3a587f9048a 0x185c27a80dd0a6e)))) (q (q (q (w 0x8a400f85ad123e 0x7cc3fb8bb9041a 0x3d20f9c01f0476 0x2904521820d85aa) (w 0x640ee82270462 0x7cc3ff80dd02fe 0x18245b34229835e 0x5fc0ee82270a6e)) (q (w 0x6bc06e81f30ffe 0x264584424b8032 0x2934060845b112e 0x1414284894f0b2e) (w 0x8a4304887503ba 0x5fc00c81af0496 0x3760f987ff01ba 0x6be17a899f0b35))) (q (q (w 0x151a0f9c1dd1299 0x13ec2858b0b039e 0x15f20e7c1bd03a6 0x92e38082298882) (w 0x151c15485290b26 0xb40d686c915be 0x1e4c3e181cf15aa 0x8ec30b80190ff6)) (q (w 0x200400f86cb12d2 0x150c12541cf81ba 0x2c2c15182a90a52 0x8c45d7830d0ad2) (w 0x130411d8617039e 0x1e4c3e180190ffa 0x200400f87ff0ff6 0x6440181f301ba))))) (q (q (q (q (w 0x7920e7c0dd1002 0x26c42be87f70882 0x141456e899f0a86 0x8c43fd87c3116e) (w 0xa5447641e5975e 0x235c2ab868703e7 0x1b0c432891f054e 0x130436585ad004a)) (q (w 0x1ff43a587f90ffe 0x92c0ee81e48497 0xb2125c8010462 0x94606e88010ba2) (w 0x5ac2de83751129 0x61428a826b045a 0x13ec2ab802302fe 0x247c26d827509ba))) (q (q (w 0x138c470886512d2 0x130431986cb0b5a 0x74c3ff854b0ba2 0x92c12881bd03ba) (w 0x1f043a587f9003e 0x200400c88030f26 0x1ff40e7880501ba 0x13045d686ca8047)) (q (w 0x9440de81dd0ffe 0x1ff406e88010032 0x161427d424b803e 0x130436586c312d2) (w 0x1ff40de81dd0ffe 0x13e402884fa84a3 0x1b0c4b482a70b0a 0x1ffc26086cb004a)))) (q (q (q (w 0x92c118825103ca 0x1ff40118561003e 0x1e4c3fc81cf100a 0x3744008019056a) (w 0x8e30482111006 0x147c2cd856911c1 0x238417a80dd1002 0x8c40e440518032)) (q (w 0x6cc02841cf8a96 0x25344db888f03b2 0x182406e88010032 0x1c0401e803680a3) (w 0xa6c15082a901b2 0x2a84054826b112e 0x1ec11a82330dc2 0x137403a807d00fe))) (q (q (w 0xd2c0ca8275042e 0x13b447081890bee 0x1e4c27184ef0ffa 0x17e440180dd1002) (w 0x1b2c43285a50c0a 0x73c01187770fc2 0x640de81e103b2 0x14440280dd1002)) (q (w 0x153c181829a806f 0x18a41cc89030b1e 0x181411d86bb130a 0xfe419e81c90b4a) (w 0xcdc13a84df09ba 0x1ff427688e10312 0x1d2c3fc84e309de 0x1fec3c987c10f86))))))) (q (q (q (q (q (q (w 0x219440180dd1002 0x201401187770d96 0x152c11881b4807b 0x1444028793007a) (w 0x3744008ac70fc2 0xdc282850b116e 0x150c11440378c12 0x29042b48b0b074a)) (q (w 0x1ec46a87fc807b 0x1c0401e84c70dc2 0x8c401282a30552 0x14640087fb0f86) (w 0x6562718bd50ff9 0x1e4c00c80510a96 0x1ffc40180dd1002 0x1f8401b86cb10ca))) (q (q (w 0x1e4a028c0230eee 0x21943bb8803032a 0x20140e780230d96 0x200401b87ff00a2) (w 0x73c400403781ba 0x1c02028c80501ba 0x9415480390882 0x1e4c3e180510a52)) (q (w 0x8c42a280370ff6 0xe606e88010a96 0x1ddc3c9851b11a9 0x14411b861a80a3) (w 0x1b2c43284df0672 0x62401c84e3006e 0x8c3bb87fd0f26 0xdc40984023803e)))) (q (q (q (w 0xe653782cc806f 0x1e7c1f2837108ad 0x1e8c028c7950f22 0x4c647b878a81bb) (w 0x27ba013c32b004d 0x18b20cac34d0742 0x1db20d9c42d0862 0x8c40de81c700b6)) (q (w 0x172c16d88f70582 0x1e7c3c7878b0b4a 0x18cc3ce41b581fe 0x6f41b487a3003e) (w 0xc453d41c98f3e 0xef20e7c8750ef2 0x73c53d82d30392 0x29a446e809b1506))) (q (q (w 0x2d5c46e41c98f1e 0x167c280861083cb 0x1be43c181a70f4a 0x4d409981410f2e) (w 0xc3ca8127028a 0x8c44d981e5000a 0x26c43a878b045a 0x4ce533809b1286)) (q (w 0x26c0018a670c61 0x13043d141358266 0x19744b481a789fe 0xe8c1b48ad308aa) (w 0x6f4163867b077a 0xd43ce89b3045a 0x4443ca8a610e36 0x4cc3cf81350242))))) (q (q (q (q (w 0x4ce04d81e501fe 0xef460380650965 0x4cc0e4809b077e 0x7960998c06826b) (w 0x223a114c109048d 0x5bc3d087a5157a 0x50c36c801f07b2 0x23c433382290e36)) (q (w 0x8c21386490c8e 0x1cf43c580d91096 0x25520b7c7950672 0x18644d687a505aa) (w 0x1e5c3ca871b08e2 0x43c0b788dc8453 0x7243c587970452 0x4cc0ef873d037a))) (q (q (w 0xdfc1b48943077e 0x79404d83bd0a02 0xb6c32c416f826a 0x51438d82298212) (w 0x250c3ca816f003e 0x1e2c09a81e5037a 0x4ce04d81330392 0x4d60848a2d14a5)) (q (w 0x1e5400f878b05b6 0x10a45048b5c82df 0x7263d183e50982 0x1e7c0de879d0682) (w 0x29ec0e782d30046 0x5bc534813f01b2 0x4cc3c8878f0f2a 0x8c4568416f8016)))) (q (q (q (w 0x1e2c07385010bfa 0x52c3d281cf0db2 0x119c09f848715ea 0x5bc08d85e7155a) (w 0x4cc3c8878f0016 0x4fc0a48ab081cf 0x4d43ca416f823e 0x7c073873d02de)) (q (w 0x2a0a09ac78b05b6 0x39c39e813514d2 0x14001840881cf 0x4d40e48794826b) (w 0x73c3cf879d0682 0x36400187910f1e 0x8c40de81310046 0xc4573801f045e))) (q (q (w 0xc60738133027e 0xb6c00f82450d85 0x284c59741318f16 0x25c409887a10a3e) (w 0x1962098c71b090e 0x4c43d285fd177a 0x1e2c09382db036a 0x3fc07380050006)) (q (w 0x52c36c871b0062 0x142c5694127803e 0x228c48984b109fa 0x11a4520413186e2) (w 0xdc40d581a6826b 0x255c115879f037a 0x12f4230416f8f3a 0x6bc2ce8543116a)))))) (q (q (q (q (q (w 0x292c12d899f05ea 0x290a0d7c78f0f36 0x87c0d7817712e6 0xc3c15680ca835f) (w 0x198430f85db0197 0x1e9423a82ef0962 0x1e343cc879f035e 0x8c400f86d90e76)) (q (w 0x6d63048b08835f 0x1e440c9816f035e 0x7c07f80170006 0x19a0b7c7950df2) (w 0xdc40d38691026a 0x11d417780ca80cf 0x2f44126827e8197 0x32c3d2879d00ce))) (q (q (w 0x1e7c09886170bae 0x21d40de82c70462 0x1e540b7822f045a 0x7c37c81270242) (w 0x3fc0a581490db2 0x1e6c07380170062 0x1e4439d878d0f32 0x3d2018c71b0266)) (q (w 0x4ec018406785b6 0xd0429c887c8197 0x15cc1fc89c481cf 0xf24518854b0c5a) (w 0x1e842e08ad1078a 0x91411e82411212 0x8ec03386170462 0x1e343c787990f36)))) (q (q (q (w 0x7c0a486f90e76 0x24d456841278f22 0x88425f8487090a 0x2bd406282d303a6) (w 0x254047873d0f22 0x1b6406581270f16 0x4cc38d80310112 0x12fc23486d48263)) (q (w 0x1e7c098879507ca 0x4cc011801f0f22 0x4d622581b48263 0x121c180860913b5) (w 0x31409a879508c6 0x774526877904e2 0x1b64093878b0262 0x1cf4065871b0112))) (q (q (w 0x4cc018808f012a 0xcec1e284728263 0xdb406e86d50686 0x1e6422583e506e2) (w 0x1e8c3c8873b0f1a 0x21f432f89b50c7e 0x88456840dd8f3e 0x31451a82d30746)) (q (w 0x1e5457a8a5f14ca 0x1b64099879101ba 0x23c39e80a90112 0x3762158023012a) (w 0x31409a86a30f29 0x4c425e80dd0ef2 0x7c093878b0f46 0x22439e86d90196))))) (q (q (q (q (w 0x1c6c018808f012a 0x9142fe40318266 0xc60a280308197 0x1e0206ec01f033d) (w 0x7c06e84bb079a 0x1be40a3840281bb 0x1e4406e81278f06 0x37601887970266)) (q (w 0x1e5c09981270f21 0x4cc3b741278062 0x1022098c0310f2e 0x226454181cf14e2) (w 0x47c0f441358242 0x4fc4b8812d136e 0x1e9423487a10462 0x1b041e5892b01b2))) (q (q (w 0x1e2c3ce80e712c6 0x2240a1871b026a 0x1e5409381310db2 0x4cc3c8878f01ba) (w 0x8c0188797003e 0x37616e8a068063 0x492093c2310049 0x4ce16a8131803e)) (q (w 0x4d642184750e5d 0x3720b7c1ab09fd 0x784512419f88d2 0x23943ab41a78efe) (w 0x1b2c35a896917aa 0x1e5c016877b0b5a 0x7c411881b0982 0x20841b4817105ee)))) (q (q (q (w 0x7fc1058205103a 0x71c4b684c48357 0x1e5c01682690ef6 0x6ac3d7881b0982) (w 0x5c416a820503fe 0x6ae4108369103a 0x5bc27185470b4d 0x1a3435a877b17aa)) (q (w 0x155a0d7c4c109fe 0x9a40b782bd0b02 0x208c0d789bb0f5e 0x1a3448f86930b96) (w 0x155a0d7c4c109fe 0x167c2ae8063122e 0x247c3cb81af1116 0x80c10084ff0d1a))) (q (q (w 0x13040d58369037a 0x18e40e88211036 0x71c0d7c01f02dd 0xb4521877b0f5e) (w 0x206c260817102ee 0xda441081ab00c6 0x9240564063903a 0x5bc27c81c70c6e)) (q (w 0x6d6457897d103a 0x22bc38c80f912a1 0xda4124801f036a 0x9a440e881b0982) (w 0x7f40bb8a430f5e 0x208403187970356 0x13fc2e38876836b 0x13040da877b038e)))))))) (q (q (q (q (q (w 0x1e5c521881b0f5e 0x6ac031823103fa 0x20740bb83691042 0x6ae0bb8a4280c7) (w 0x3e444e86b516ed 0x21dc0c485f30bea 0x1e5c40d87f704d2 0x20740d587af038e)) (q (w 0x20840fe82050462 0x726260881a836b 0x20743bd81b51042 0x8140fe81aa836b) (w 0x208c31b819e8357 0x15741ed859b08be 0x2f142ab855b100e 0x3e43cb87f704d2))) (q (q (w 0x6ac3d788af0392 0x6d4124801f1042 0x18c40e82050412 0x71c13488cc833f) (w 0x6d600f88ae8357 0x7262ae855701f2 0xb40e7c1bd1199 0x166c41181ab015a)) (q (w 0x6d20d5c79704d2 0xb43bd8b1b12fa 0x7240d5850b0406 0x1e5c40d82690982) (w 0x6ae40e819f02e2 0x1dec0e4c01f04cd 0x7fc3cb802d04d2 0x20740b881ab05aa)))) (q (q (q (w 0x21fc3f241ab833e 0x6242e185f710ce 0x7960de81d30ef6 0x170c433886f0fc9) (w 0x794016877b0312 0x1e5c40d87f7003e 0x20740d587af02e2 0x18e410819f00c6)) (q (w 0x85a0cfc2691189 0x215c02f41ab8472 0x7a6290871683cb 0x25345a981fd136d) (w 0x48c3a28af483fb 0x16cc4db41238016 0x8ac0d488748403 0x10ac2be41a983ba))) (q (q (w 0x82e12486b88413 0x1f8210bc91f0aad 0x1fc43f687eb09ce 0x243440d421f8fc6) (w 0x1b0459b8424845f 0x182123c5ad0c96 0x126405340618682 0x204c035880e814f)) (q (w 0x1ae035872e8497 0x207a128c01f10f9 0xf94125425993f2 0x25143f1424b8ab2) (w 0x97e17786d284b7 0x1efa133c1dd0a09 0xd5c25442799252 0x10cc070842684ff))))) (q (w 0xa2e59d854a850b 0x2c3a069c0d3138d 0x5dc570428d89de 0xace17b85ee8563) (w 0x156196856700a9 0x15dc097027d 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,68915929865478614002499726),(8,1026919682631073939),(10,657604719695413264),(12,1523798),(15,129),(17,86),(18,8590393392),(19,1053970420540760265),(22,96768768688296),(23,72846193360509345906360514),(24,1433654),(27,4722852930459380867114),(28,8633923006042299809964),(29,11806925115755695177784),(30,5132046385738738067559915753709721),(32,12765664863547799822362),(34,1053962174136443084),(39,32040223946947669726396443),(40,856725237389638826925274611738),(41,8855274888140710928435),(42,9335079442422892609724),(43,76472970792323388859236499),(44,15839617194),(45,7158129430352400441490),(47,139104395919438),(48,103367400792108542871592982),(49,128657894252640),(51,3959816221),(52,16616688715103144019930474951534026758),(53,916146356987535491015058538524),(54,139102986641596),(55,96722736412686121257926712),(56,9335137998015013953709),(57,93469629595694),(59,13208337187768711700553),(60,72846414689906435489808560),(65,15839289450),(67,117570471080877648846643206),(72,1932092074401251350),(82,1135039612953764043),(83,1139534414541709485),(86,1425454),(88,7583760431),(89,916177787583101432530488442964),(90,134700644655253),(93,103366643605651),(94,2596428233943016878787258321485853),(96,103366643761299),(97,576524531696025650),(100,842269347116310662),(101,68727060520977),(102,990912328102273181),(103,1080983767000760399),(104,65288783476244755810246792),(105,71032804572534009045827719),(106,4949452702198146668784348896100498),(107,9298140877039728304144),(110,576529479028670523),(115,4722830402015615115286),(119,120409074057386),(122,491568),(123,15369699480),(124,3416435),(138,8412701696994047139979),(145,8634062628076712738963),(146,8590426168),(147,11879317560),(150,132502896590993),(151,1558357077675171866),(152,491576),(153,1548344),(154,9298212941231439978587),(156,76473450479738995181469900),(171,80273610948643),(176,1026919682631073959),(177,873792345753075846),(178,873796743799586950),(179,124804368777350),(180,139103322202328),(181,14905419600110310195234),(182,139104060408025),(183,576519582752784426),(190,107214464712872),(199,10846928735012546469894),(200,10847144907794660253719),(202,8634071641874379636930),(203,11275657350),(204,11678310534),(207,4722884429266077171738),(211,1058448727105224843),(212,1058448728514699406),(213,1360149213027319846),(214,128104917229738),(215,58830449360938),(216,9298244509316899504322),(217,123314123386405015691821122),(218,416),(219,13893189832),(223,11142099159290017587238),(228,481918149437308975),(230,14161445043),(231,94016633266226),(232,747805852612901954708832616486),(234,1139539913509036205),(237,7158178969948368552070),(241,93468824289326),(242,76473450479740093753475150),(243,1053937981860438154),(244,72846451628433328431538370),(245,1053944579064422538),(249,7302553856236453104770742550421544),(251,3166841946426044125748030028604974470801891354),(253,8670987648569691291822),(254,9335137998015013798062),(256,139104396075177),(259,413),(260,134155989352537),(261,72846193157825370428661928),(262,1548336),(263,1135039063264813231),(267,1896079222515712050),(271,13651644576718465384498),(276,576510784042254365),(279,1053965465825337440),(285,3383424),(291,66194370797589734380724246),(293,916146359274931756155043242034),(295,7343088965789655503642497999257626),(296,428),(297,1139542662825083061),(299,131953275027600),(300,1080987066072694873),(301,846816880928945627130434871318),(303,702640715096104976),(307,1062978719843836079),(311,16912490610),(313,12081062034),(315,203417369329699),(316,1597518),(317,112443752373284640605765714),(319,3874275653980569042978),(322,12618009843414642122777),(323,1135011021960085660),(324,139102986346675),(325,132504507252903),(326,16174669993),(327,4722884429816101527578),(328,14698537165),(329,932341339932147846),(344,139100771688618),(345,9334903784443024310386),(349,113809789468807),(354,851278747542053002),(368,247614909629780805311978291224),(369,960671695881713977011655163933),(376,2515266397298923014271456770277404),(377,1058466323519676623),(394,9298001285247925452954),(401,14794739153262386675778),(403,175929444204591),(418,12618090910408166268950),(422,113813011103938),(431,1630433364417462346),(433,4722848400468722704410),(434,1049431081818857606),(437,2028466290842674116885172300431366),(438,12618090910408166268998),(439,11142315338119445266446),(444,12175256455500821782538),(445,38689869442725882091987023),(448,1135036313882026189),(451,1008892084880908347),(453,995415378242396298),(454,1053955576194228362),(455,1053962173263995018),(456,8670987648569691218088),(462,856730678146176996341057290266),(473,112443752373284640605503538),(474,1504245711217672206),(480,113813011087535),(499,1026944424662892738),(502,1085496717980950733),(504,14631469267),(505,119860996235410),(507,14631461010),(511,14698438810),(516,8634062628074497917066),(521,96723363809133164656787503),(525,13355960682153647882282),(526,3187019),(528,14351864145614343323654),(529,1540279456911474758),(530,1540279456911474710),(532,1540278906820018198),(539,123314123386405014953541657),(540,123154966921329),(541,1085484071449370769),(544,1026940025743884441),(552,1558296054712647754),(554,1558296054712582170),(555,1558295504352788506),(556,9298244509317503254700),(566,576514084724908058),(573,122408351372412926619615298),(576,2515266406971510306941989988876316),(587,8412728729037172129949),(589,8412728726288393060509),(591,9335079443521531822237),(594,1135028616763613340),(597,12618009843415447429145),(600,12765628834750780792858),(605,1585337444088905816),(609,503638508409663170661393010583121042931746),(610,11585037196439035723823),(612,15089945614031377539106),(615,307042983687456028022492430370),(627,111829881547431942942285874),(628,277331515939597768003812868140),(629,1621357445551554600),(635,63145347830456800377835441619514777626),(647,13208765035231608365154),(649,517250467903342506548398626695164291776578),(654,13429788193594314162220),(662,60487216347533177735584826015986638892),(664,1080994218401956012),(666,9298240006267967209642),(678,132506990485680),(690,8633913992795529773222),(693,11437445244293988343833),(710,1711543788650594357),(714,1044958823440687288),(721,1135030265225281660),(722,3539072),(726,3440768),(730,14698537099),(731,139102919286941),(733,70372502659089),(734,14942159955973048975366),(735,14315123789751604543522),(736,15089887040847405711394),(737,316947410622438421332469669935),(741,3547451),(742,1135039062526771324),(744,16174678185),(745,4722636725238720970766),(748,3514653),(750,14499591230488700059682),(751,2150183021712667094620374800023562),(752,14794739135668052885538),(753,14499591248083033849922),(754,123324084749816303177859122),(755,120960977100942),(756,3186983),(759,98967590600818),(763,4722830383870988599310),(764,3547439),(765,932341891634348167),(766,8389091376),(768,1058466323049865370),(769,68727060521007),(770,3547447),(771,84672597049483),(772,227),(774,8633918497494601515146),(775,3416379),(776,13893189807),(777,6789090952341407989849),(778,80273610948709),(783,3547457),(784,8043483056850581823504),(785,19109680895795185690677187267669344262),(786,14647165200672710262850),(788,14942313105852063088706),(789,80273610948710),(790,15052993570294320398402),(791,1080987069697179706),(792,8633913992245169733770),(793,4722884455657577725994),(794,59485224696296469153607600217912557602),(795,9298240005718076661856),(799,3514703),(800,1085491219953033423),(801,131953073455153),(803,3383639),(805,3449175),(812,576493741612023834),(815,3514715),(817,13318999609771288756258),(818,80273610948722),(820,15772278923),(821,3514721),(822,1080944184179867760),(823,702641815480746012),(825,76170591763467142023053466),(827,576511335945879578),(830,113810661818503),(832,1053922586415644778),(833,1441220604195176496),(836,44131105699797614385815567),(837,131951059410991),(844,76473192009122789901680778),(846,68725987041368),(848,1026922431410167961),(849,120960977617083),(850,13892968618),(858,3449191),(859,7708172398800220013494626989596701),(860,1026919683100868776),(862,9335137988668561154249),(863,113809789468811),(864,70375254491224),(865,8590426160),(867,1135020366264647741),(868,96721223748140282277789752),(869,3473536),(870,72846340947973834312057026),(871,1441222253462618141),(874,4722848418613416312911),(875,1139543211641610445),(890,684627416971264024),(891,810742502202212376),(923,1053956123936522411),(924,79167991635984),(926,80273610948662),(928,837749804301860922),(930,1053958323832209555),(932,927821796849270862),(936,981864992377716826),(941,886441239347285044121161228386),(949,1135006073687965820),(952,2150183023526277184971203076702218),(953,131956428898358),(954,131955220553782),(956,1058448728716075162),(958,114852675792881974466011165),(962,1085463728806281351),(964,14020088508102268911645),(981,22951780374),(990,846779546229489707),(995,103366643884202),(998,9298244509316563935374),(1061,680124364347875382),(1062,1139543211507310768),(1064,13892935819),(1066,113813010899089),(1067,76473450479740094625972418),(1069,131948911910951),(1070,8389001245),(1071,16617317561422626187907447355697545233),(1072,103367400792108542938767439),(1073,594245071879327059109264850984),(1074,3481959),(1075,4722884455657577693222),(1076,4722636725238720970790),(1077,86318172987446),(1080,13892804747),(1082,1058448728514674830),(1083,11142297321521979711530),(1084,1067478468093370536),(1085,8855419025868775497821),(1086,3506304),(1088,1080949679992578107),(1089,113811266068646),(1090,9298244509318241878237),(1091,11142315338119512449038),(1092,14315123789751940145186),(1094,16175169737),(1096,7490080713748104462364),(1097,1139543212648317130),(1099,80273610948694),(1100,120409073827982),(1101,1099005867528224921),(1102,3449143),(1104,576491542320398358),(1106,1441222253194059793),(1111,3408000),(1112,1134987379708313724),(1113,1008886590141939808),(1114,9335079445721964413122),(1115,129207784546474),(1116,1080987065535823951),(1117,3481903),(1118,8412710712440109154446),(1119,8412728729038447247554),(1120,10335928343),(1124,9335151511563212128460),(1125,581900130890490747562029564038),(1126,68723436568618),(1127,576524531696156754),(1128,6510313560),(1129,16980418780),(1130,4722830383871055749134),(1131,15089999657227509891106),(1132,9335079443522806939842),(1133,53330005327897),(1134,113811198787734),(1136,98967590600790),(1137,14315123807345938333762),(1138,13356005721448725102666),(1139,102814740168794),(1140,102816082477195),(1141,139104060383445),(1142,108816532138533191453835302),(1143,4722636725238720937998),(1144,3416411),(1149,13423403142),(1150,981847947531182163),(1151,119853613244499),(1152,138548934582331),(1153,576529479565672540),(1154,102265051201597),(1155,102265051299901),(1156,1441222253462593561),(1157,1135039612953886923),(1160,1135030266030686301),(1164,1441222253261217809),(1165,13893189767),(1166,563012083009732650),(1167,3449203),(1169,576487143736950822),(1170,16174678125),(1171,132502963200105),(1173,53330273763357),(1174,119852807610407),(1175,7583793199),(1176,129207784136843),(1179,113809588076679),(1180,102816753819802),(1182,131956429406352),(1183,13208332681418425950255),(1184,129207314800775),(1185,129207314800782),(1188,123151745146919),(1189,2170465435547780508135207559380998),(1190,1139543212648317098),(1196,139102985822269),(1199,1360181105307025455),(1200,76472970792326687528386754),(1201,576529478290440221),(1202,1008868444239945767),(1203,990912328639144083),(1204,3481963),(1210,96218677321870),(1212,1080992567254663265),(1213,11585073225236054728730),(1214,3416427),(1218,14905419600110645796898),(1220,1139539913039519898),(1222,108202661326189092844003375),(1223,120410617782426),(1226,563003285842837578),(1227,1026919682631098536),(1229,175930249510941),(1230,120409141239986),(1231,134702725243050),(1232,104579721136910600143331354),(1233,1139539913509396685),(1234,1139539913509298381),(1236,123314123386402266375880770),(1239,13892722759),(1242,3514711),(1243,139104396075184),(1244,10537025560),(1246,123159127916658),(1248,1053939631262097546),(1251,8670996651920655450306),(1252,129207717552333),(1255,138548935016509),(1257,9298086840444423774301),(1258,1441214006856900633),(1259,13355924648406880313355),(1260,981886983818403975),(1261,76170997623352613229904026),(1262,12175256455500821782571),(1263,130306826453197),(1265,626470204061682465020520759490),(1268,84122774093938),(1269,113812876411014),(1273,129207784521837),(1274,2089335797133173826439968242941962),(1275,1139544860908806301),(1276,1080947480969617497),(1277,76171182131347190535807180),(1278,111063962894414),(1279,927843787484176442),(1280,13893157009),(1281,1053944571010342955),(1286,13893173387),(1287,120410617757883),(1288,76473265980769211464089794),(1289,1139543212648267957),(1290,1062978719844114637),(1292,1139543212715376813),(1293,113259362271329),(1294,1139544862318100653),(1295,132506990485703),(1296,130305953980587),(1297,120960977182803),(1299,102815746965650),(1300,1139543212648243401),(1301,120960977633482),(1303,102816485294234),(1304,16174882992),(1305,11806492736653476880413),(1306,8634067138824843673804),(1307,1139544862318362829),(1308,83572547854352),(1310,1441222257891827768),(1311,175930249535536),(1312,139102986395829),(1313,103366643843242),(1315,14564319434),(1316,1058466323519627465),(1317,98967590600758),(1318,1058449279075868826),(1320,120406792102030),(1321,96218677100678),(1322,8670987639222433071242),(1323,1085497266461556937),(1324,120960977551507),(1325,120960977592525),(1328,13893157039),(1332,102814740168758),(1333,8670987648019868237962),(1336,70730241049204429214081162),(1337,76472970792326687394119834),(1338,16443138194),(1339,1950085030084952078),(1340,896344759033901351275193958474),(1341,873796744135131270),(1343,9335151511563211866284),(1344,3367548648892260790728930442054176270729756678),(1345,102816082509963),(1346,7158124910807975280774),(1347,13892968519),(1351,13893132430),(1353,4722884447410435317786),(1354,111829918476942290041921591),(1355,11031603344631304355874),(1358,12765664862997775466522),(1359,11437499272096421175334),(1361,4722722300228710776849),(1363,16175169705),(1366,120410684416142),(1367,139102919409821),(1368,10201784459),(1369,14832787602),(1370,1008892086827352125),(1371,10335993871),(1372,1058469622188712090),(1373,8634058074443668545626),(1377,131955220594785),(1378,132503030800430),(1379,1085496717980573866),(1383,34760011924705551143452694),(1387,102814606057614),(1389,986399381686542483),(1393,96217603424391),(1394,842269349196808334),(1396,1008891537675518010),(1397,1080966175418753082),(1398,927827292729384988),(1399,1080983771161567322),(1402,8634062630277010899082),(1404,7158142929604531273862),(1405,510089935692546072168654520454),(1406,981897978128900186),(1407,927825093706129432),(1410,63229100056630),(1411,7302553856236453113800483941245000),(1412,71032730812578761746538634),(1413,139104060137653),(1414,59822521190289023908253565546727628872),(1415,132506721837225),(1416,1139544862318485692),(1418,76171182140359338062487722),(1419,990912328639144093),(1424,927825092632322126),(1425,8634085116382599127127),(1426,1008889887065841751),(1427,1139543211641249949),(1428,8634058125027780444298),(1429,6457112607209724887118),(1430,58639839069350577686372486),(1432,79168461479983),(1434,10334953487),(1435,120406858768467),(1436,13208386729564038815782),(1439,927827294809759772),(1440,123315045737123898500702274),(1441,990912328102002771),(1442,108202698242195238399959087),(1443,981870487519322139),(1444,1135020364117237831),(1445,8892384588107202551974),(1446,8634058125023820988550),(1447,70730204160213283748528262),(1450,13893181575),(1451,113811198763143),(1453,12618581872587074895894),(1457,13651113095330339184727),(1458,702640714290946076),(1460,120410617364555),(1462,11437499272096421175318),(1463,1139513522210095258),(1464,129207314800815),(1466,113254932537383),(1468,1974501),(1469,277330306792417224490123542568),(1470,981847947866824794),(1471,8265123242997524987979),(1472,67707889381477186628796509),(1474,70729023428980979902242951),(1475,98967590600806),(1476,139103322177693),(1478,1441222257086529583),(1479,11437247068317056942099),(1480,1080977172749623354),(1482,4612203985716957077578),(1485,13208332681419566997542),(1487,1711436585126035516),(1488,1666447868389384290),(1489,1630397080600928330),(1491,1914089222441812010),(1492,1058466873409659027),(1498,1139540462795194525),(1501,8892123369431062618246),(1503,1139543211708489904),(1505,8707921662516351344815),(1507,10884029392041627942946),(1508,1099010814726447257),(1511,122407096840672632358789126),(1512,1026919682966642856),(1513,1049464069583937707),(1514,108203104088588605979025455),(1515,8855491099955487432747),(1517,1080925489059192903),(1518,9298239962829606887517),(1519,684603224963620951),(1522,71032730817082911062605962),(1525,1053965468308422745),(1528,689131016598634524),(1529,1080966725309087856),(1530,131951127035928),(1531,1139531116342124698),(1532,5132029044302060292531397067882630),(1533,109412029908202684592807978),(1534,113812742463633),(1536,130306893635789),(1543,932343540901691539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e2164c0bb027d 0x8e45eb42ed89ae 0xbee0ec8ac685f3 0x2e3217fc5ab1479) (w 0xcd402a43058b5e 0xc1e1d28c0080ab 0x29c2187c5af1465 0x2de444243258016)) (q (w 0xcee4d18380866b 0x177a006c17d0019 0x26c5a7417d82b6 0xcfe2d48962867b) (w 0x69a1a1c3170c45 0x2406941a78016 0xd1e00f830a81a7 0x37202ac32900a9))) (q (q (w 0x7744ed40dd8b56 0xf6157803c8653 0x2b8a05ec5b10179 0x64c11242af81d6) (w 0x133426e4193812a 0xd2603d86ea844b 0x23fa1a5c9d30d81 0x92e06180f90496)) (q (w 0x14842a48bd30a89 0x14ac50c434f916e 0xd3e1a7813886b7 0x240438e82ef0f75) (w 0x82e126820a86c3 0x119a126c3410845 0x14221b3c4651566 0x4521c0c50305da)))) (q (q (q (w 0xd45954115870a 0x1fba1cfc8750232 0x103436643a597b6 0x1e74070870a874f) (w 0x1b0a1d4c24d084a 0x2d0425d43b78c86 0x16340fc85be878b 0xc2c18481a10b1e)) (q (w 0x1340f7817c8617 0x7da0bec2bf057a 0x36445041ef86aa 0xf2600f802483ef) (w 0x1cba1eec01f0da9 0xb6c39043e985b6 0xfd611b806687d7 0x183c4bd89591529))) (q (q (w 0xaa438143f981f2 0x20fc27388388803 0x100e40088451022 0x1b0459f847115f9) (w 0xc8418e8508881b 0x16fa207c1dd0643 0xa941538889037e 0x71403e85f6837f)) (q (w 0x108e0718b8e882b 0x109e21f8443138d 0xe4e1c9839b09f1 0xcda0f4c33103d1) (w 0x16a4481439b9462 0x1ed426087b2887f 0x1136582879e8887 0xcda229c1c710ed))))) (q (q (q (q (w 0x1692179c2f31492 0x18fc1da445d803e 0x147c50a813888bf 0x6e60dc836488c3) (w 0x207c40e822f14f1 0x20c45b187f886cb 0x119626884cb1012 0x11ce00f868b0049)) (q (w 0x1ba2125c24b115d 0x24da241c6e709ce 0x120c371402b8056 0x122e0a189108913) (w 0x24e00180930191 0x3262fe853d01b9 0x1412247c1490de1 0x2f7c40d44a3962a))) (q (q (w 0x6e60dc857c8953 0x7c3608b251005 0x6f453544ad9042 0x12ce0a48710895f) (w 0x200c3d1856b1075 0x7c3c385a50c0a 0x11ac4d444b98e22 0x10de1e184370d82)) (q (w 0x11ae11a82ad0049 0x12e225ec14b0dd9 0x51c25c44c78292 0x1bb411b86c289bb) (w 0x13ce00f878709ba 0xcfc09285d903dd 0x2dea0f7c47f10fa 0xb3a1acc1a506b2)))) (q (q (q (w 0x241c44c812112be 0x286c2da814113d2 0x1bb411b85a50bf2 0x208400f878709ba) (w 0x13cc16a84b9098e 0x8644f48ab68a0f 0x12e416781bd10a2 0x16942fc84f305aa)) (q (w 0x4ba28bc787003e 0x1994399891b08e2 0x3fc43881190222 0x204c26388210a2e) (w 0x7c283887d0cbe 0x4bc0a08906825f 0x26f2097c4f30972 0x4ba25cc4dd098e))) (q (q (w 0x1e1c26e86ed046e 0x524410412f8972 0x211437683d90973 0xaa401244c7828e) (w 0x50c21c44dd8f46 0x137221cc907028a 0x1c44097822b0462 0x4ec42285af098e)) (q (w 0x4bc21c81dd149a 0xefa115c84505aa 0x286a145c22d0516 0xbd415944398112) (w 0x131e0e982b08567 0x9425ec2450979 0x19459444dd8b5e 0x1ee2279c8fb077a)))))) (q (q (q (q (q (w 0x4bc3ed806f05fe 0x5341e986ec80df 0x1e8c15388d70366 0x1f643b284ad1006) (w 0x1ccc01284b51062 0x7c42486c305de 0x2e8c420414d896e 0x45c1b48a4d059e)) (q (w 0x204c2348587019a 0x1ee40a6869d0d82 0x21241778a3f0e66 0x25a411d8617025e) (w 0x7c36182d50d96 0x1fc442a86ec819b 0x14c41e583d90746 0x17bc14688450456))) (q (q (w 0xb540978a410b3e 0x167c1018a42822f 0x1b0c16a8a41022e 0x7c3608469019a) (w 0x1e8c46d89b8822f 0x1b0c08b8907029b 0x17c4224117803e 0x200a256c3c307a2)) (q (w 0xbac2e084ad0366 0x1e8c153814d0e66 0x9f441887d90eca 0x10ac00f80250d86) (w 0x2112066c0cd022e 0xeb44fe41178a96 0x1bb20a6c3690672 0xf2c1ec87f117fa)))) (q (q (q (w 0x213421c43ad825e 0x2d2c11682b300aa 0x13f40a684df02fe 0x20ec0168337037a) (w 0x13b428585291082 0xa342a489b70a96 0x1ad409787db1066 0x7c36589690b5a)) (q (w 0x137c41d40558462 0xce4046822d02fe 0x5361d687f10dda 0x15442283cb07b2) (w 0x7c2d686b5025e 0x14fc08b40558462 0x334118805509c6 0x11ec28986c080ab))) (q (q (w 0x8f41eb83d302d6 0xbb404682750dda 0x5fc0ce8227045a 0x1aec41887d90eca) (w 0x154424801f0476 0x4bc2a4850b051a 0x137a02ac0cd0462 0x16b435a8055150e)) (q (w 0x152c271883b003e 0x1560668231025e 0x1fc441d83411005 0x224116408d80aa) (w 0x286c04684df02fe 0x152c41d84e300aa 0x8c400f85ad0d6a 0x53202ac12f019a))))) (q (q (q (q (w 0x21141e583d90a7e 0x4bc066823100aa 0x15600f85ad0d6a 0x2084046c2a90965) (w 0x125c4e740cd80aa 0x20843ed8833116a 0x15cc25f411780aa 0x49411881170a96)) (q (w 0x52438882a9004a 0x45e00f80551042 0x9415484450e21 0x4be00f80551042) (w 0x9bc11d86bb0f11 0x11a445a87331092 0x1f6c41984bf0936 0x211442080551042))) (q (q (w 0x12f4097414d822e 0x211402a8821029a 0xaa426e4117822e 0x15441081530e22) (w 0x9140468024825f 0x154410812f0dda 0x15602a84b8811b 0xaa401282311461)) (q (w 0x23442280550e22 0x8aa02ac01f022e 0x1bc1188849136e 0x185c0668125004a) (w 0x1e8c02a801f0476 0x9941f1855a804b 0x1a5434b84210c4a 0x68c29d851d099e)))) (q (q (q (w 0xd4c025801d03f2 0x17e459c821d1246 0x3e436588650b4a 0x13040b78397115e) (w 0x1be357827a80ab 0xaf2046c2450da1 0x3361348a9f0426 0x1e8208bc60115f5)) (q (w 0x12ea092c70f01c2 0x2d6a097c3d90c42 0xa820a6c70501c2 0x107c011416f966a) (w 0x8ae2438462844f 0x295211dc5530049 0x11a41fc42658422 0x9d6044813e84df))) (q (q (w 0x5f213dc3af08a9 0x5f60d08269054a 0x7da0d0c6890e91 0x1ec5ba41f7803e) (w 0xd243f742b38e72 0xc3600f830c85db 0x15021a4c01f0975 0x7c1844397803e)) (q (w 0xeb600f88a08613 0x1b2a1d7c01f0b59 0x7c35b43d3803e 0xdee00f837a87af) (w 0x174a1f1c01f1211 0x7c43343f9803e 0x115600f88ce8873 0x18ca24bc01f09ed))))))) (q (q (q (q (q (q (w 0x7c491449b803e 0x12ce00f8918895b 0x11b225ac01f11a9 0x7c32c446d803e) (w 0x12e600f88a4896f 0x170a25dc01f1545 0x7c47744bd803e 0xa3e00f828e899f)) (q (w 0x16ea26ec01f0ef9 0x7c43444df803e 0x13f600f85f689ef 0x19da283c01f0d91) (w 0x7c5494513803e 0x67e00f819e8a2f 0x39a28cc01f0d9d 0x7c01b40e7803e))) (q (q (w 0x91e00f8246806f 0x30a1a5c01f0695 0x7c20940c3803e 0x103600f840c8827) (w 0x8a21dbc01f076d 0x7c1b14229803e 0xf1600f83c486c7 0x1052185c01f0615)) (q (w 0x7c0934415803e 0x11ae00f846a824f 0x10da125c01f0495 0x7c0f74437803e) (w 0x15600f805483df 0x1eda00fc01f025d 0x22741d7412f9102 0x14765bf83648a37)))) (q (q (q (w 0xa82293c2a90261 0x125c160451b8a36 0xb06084847505ca 0xc04781df14a5) (w 0x77e0a3893c811f 0x2e9a172c2690759 0x1fb424bc3d30982 0x2df427d45298fd6)) (q (w 0xde1e98969006e 0x185a297c5f908b9 0x10e43d94531840e 0xa0c06145338f6a) (w 0x11742e58263098a 0x9fe13f83968187 0x1e2a141c4c90bc9 0xe5e3da87b317aa))) (q (q (w 0xb92262c6ad0765 0xb9638787a10552 0xd7a264c26906c5 0xcdc1b4888d089a) (w 0x296c3c7879b1456 0x113427c435f8f3e 0x23ac4b0850b06d2 0x25a41af832d080e)) (q (w 0x296c179879f07a6 0x2c1a1afc78f0f36 0xebc35a879d089a 0x14e63c880230f32) (w 0x14e229fc6d710ad 0x1e441e386290d0a 0x11f43c6879906be 0x1e543d0853f08f2))))) (q (q (q (q (w 0x1e3c234871b08e2 0x8342cf435f8f36 0xda427c850b0a7a 0x278c1968a2b089a) (w 0x296c29b878f0f36 0xbcc1e989690f3e 0xd7c1e5879114b6 0x1e54234878f0f36)) (q (w 0x23421afc71b08e2 0x1e5a1afc35f0856 0x115223cc35f088a 0x80451b844d0aba) (w 0x126c3cf447d8932 0x14940de804b04fe 0x167c52185bd0a16 0xbac034816b013e))) (q (q (w 0x3d415580f305aa 0x11f43d082450792 0x29c5208a4b0336 0x1cec3cc83e70932) (w 0xf943c7879b0f1a 0x84103869f0b9e 0x1c6c1af879706da 0xd1423c86f901b6)) (q (w 0x10ac3ca8251136a 0x1a4095404b8046 0x14641f182ad01e2 0x12c3c582db0212) (w 0x185c3c6873b0f32 0xdb401082070bae 0x11e437c80db0e36 0x1e5412889b5068a)))) (q (q (q (w 0x1b62010c0230856 0xd7c3cb80210296 0xf9c183816c8043 0x84243878f0f36) (w 0x1e72010c35f0f2e 0x121452d879101ce 0x1e543cd878f07ce 0x10ac12889b5068a)) (q (w 0xcfc3cb404b8046 0x1c6c215804b00d3 0x1a2025c0210f4a 0x1a63d2871b0856) (w 0x1e74226818f11d9 0x16fc2ee85e90cfe 0x90411b823d0556 0x1b6442e899b048a))) (q (q (w 0x1cec3cc89c90296 0x1ad410386170e36 0xbbc185409f875e 0x11d428b81070842) (w 0x36c06f809f0f2a 0x1a41f384450df2 0x1e3439d87990096 0x185c38d878f0f36)) (q (w 0x843d282070d76 0x192c1d740218046 0x514010404b868a 0x27e43283d280d3) (w 0x14ac0bc854d11b1 0x119a06dca1d040a 0xc743d3828f01fe 0xb5417b80db063e)))))) (q (q (q (q (q (w 0x2ca06dc025143a 0x178c322867f161a 0x11541c983fb0646 0xd5435a891f12d2) (w 0xebc1e984c111a2 0x1f2c04187c90fa2 0x2232059c5370622 0x1ec25a40df8a56)) (q (w 0x3c61188249015a 0x157405980df11b1 0x112c234848701b6 0xd6c012852b02f2) (w 0xebc13482168167 0x20c3e887a70982 0x12742cf40db8a56 0x6ba079c2fd0a56))) (q (q (w 0x12c426080ff0f7a 0x1f4406d827306e2 0x127c00987c50106 0x23c42cd855d01be) (w 0x940bc8177036a 0x11a405982fd0a56 0x1f2206dc05f164e 0x192c0a640df91a2)) (q (w 0x110401183af11a2 0x128406d842b01be 0x5e40798b2708d2 0xb6c14740db8166) (w 0x1a1c0f983b281bf 0xa9c2f085c10d5a 0x49c2a440f3854a 0x14dc3d8873f01e6)))) (q (q (q (w 0x1ad429581ed0afe 0x18d2083c3af123e 0x5b60c4812b846a 0x5c60b881d30059) (w 0x2b40c4822502d9 0x14dc1e4812702e2 0x49e1d786b503da 0x49c07982950449)) (q (w 0x15742ab815d04c2 0x14dc08382f70b36 0x1ad429581ed0afe 0x792083c3af123e) (w 0x1c409c80830756 0x1c6295817909ea 0x17c2bc888d074d 0x1f4c29581790107))) (q (q (w 0x10ec07886e8824f 0x49c3e9852b0a92 0xbdc2cf859b0ace 0x14ac08384c10886) (w 0x3c6059860900e2 0x20341ee88fd0ff9 0x167c2cd84690106 0x1ecc41b87d105ee)) (q (w 0x14ac0bc807101e2 0x1cb2041c6090166 0x3ca06fcb4701be 0x6f4404894d1576) (w 0x25ec15e810902b6 0x15fc29b82db0a32 0x187c134860903da 0x247c35a845d0b96))))) (q (q (q (q (w 0x36c04180df075e 0x130439740f18166 0x1574038806a820f 0x3ca035c52b0b36) (w 0x7fc098894d020e 0x1c54394806b05aa 0x1ad448f80df01e2 0x18240418269075e)) (q (w 0x36c0f6857f0a6e 0xa6a035c0250166 0x252a038c29d0322 0x165c4b34083830e) (w 0x45452c873c8167 0x1244195891b0f36 0x2c5a06dc37d0042 0x13e450185831742))) (q (q (w 0x25f452383690936 0xebc0da8469123e 0x10ac3ce844d11a2 0x1e7c03487970042) (w 0x1e6c3c780db05e6 0x13e40e5837881b7 0x1e2c3ce844d092e 0x8419b8407162e)) (q (w 0xbcc3cf850d0896 0x25f4234879b0f1e 0xf54471841d036a 0x10ac468839908ee) (w 0x1e6403487970756 0x277427c40df8f1a 0x1e7c3ce844d092e 0x238c3d0841d0a1a)))) (q (q (q (w 0x1e6419683510362 0x1e7c2bf878f0f1a 0x113404d875a81e3 0x1e8406d876d0f3a) (w 0x1e4417980f101be 0x25f41d786b50732 0x15fc3c7879b036a 0x1a743ca88d108ee)) (q (w 0x36e21580690f2e 0x1e5406d8a230751 0x234423480210d3a 0x192c03487970856) (w 0x1e6c2208023075e 0xf7c24040db8f1e 0x1e643ce83a910c2 0x4a421583c70f1a))) (q (q (w 0xe6403487970042 0x1e6c3c780230882 0x1e544d7836c81bf 0x1e3c3cd802305e6) (w 0x192c06d80df0f22 0x1a43cb88d1075e 0x112c02240f18856 0xf7c2028454808b)) (q (w 0x18a41f2806e820f 0x3c422681070902 0x1e641ea83d90db2 0xe6401081290f1a) (w 0x1a43cb842b11a2 0x36c01183af123e 0x12041ab807680df 0x215c022844d020e)))))))) (q (q (q (q (q (q (q (w 0x1e443ce806f0f42 0x8c06d87a501be 0x1e6c3c7878d0f32 0x23441cc80210252) (w 0x192c03487970856 0x1e42022c3af0d6a 0x504224406f90d6 0xcc419580690042)) (q (w 0x4340cf4021808a 0x1a61e686d0808b 0x1e5c3d780e116d9 0x36e08e8a8280ef) (w 0x137a06fcb210fc9 0x24412840f18552 0x4560a481de8123 0x3dc0a7899b0e55))) (q (q (w 0x136426a857d0546 0x5ec22e861f0ed6 0x166a07bc17902ea 0x15f415180f70266) (w 0x3de26b84d509b2 0x234a093c04b1015 0xda40db4133890e 0x20ac28684c109f2)) (q (w 0x1fa45bc89fb105e 0x1dac0da80e712fa 0x1c2407081270266 0x1e6c07b842b088a) (w 0x5ec0128b870046 0x5e40ba832f09a6 0xa8c10440e78666 0xb5426a813111a2)))) (q (q (q (w 0x13642cd88d308d2 0x3de073881909ae 0x202a093c50d092d 0xf2c3f489fb172a) (w 0xccc269838106d2 0x3dc3b580e71032 0x20bc0bc817502f6 0xf2c0db87e88267)) (q (w 0x20ac26088e506d2 0x2064197882f0266 0x23845c3876b01ce 0x5ec07b81b512fa) (w 0x945bc817902ea 0x3de1c6867281cf 0xd1a099c0b10f6d 0xf644a441398c86))) (q (q (w 0xfcc1968a0c82db 0xf6c06c809082eb 0x2fc01580ec82f3 0xcc41be83f282f7) (w 0x2fc1c183f6831f 0x63c0ba838e8323 0x520bac191017e 0x3bc3a0814707ea)) (q (w 0x29ec14980ad02c6 0x3ac0ba8385063e 0xe145f8817b017e 0x2fc0bd80eb02ea) (w 0x8c19c817882eb 0x1ce20bac1750772 0xacc53b416d82da 0xcda0bcc4ad08ba))))) (q (q (q (q (w 0x39c45a417b81ce 0x64607388d8831f 0x420e5c0e707cd 0x39c003401181ce) (w 0x7ce0738a10800f 0x11020ffc0e713c5 0x39c45e420581ce 0x85e07386b88413)) (q (w 0x265a112c0e714e5 0x39c45f424181ce 0xa7607386a0852b 0x15a006c0e70019) (w 0x39c5e8405781ce 0xf6073803c8557 0x5820f2c0e703c9 0x39c069416181ce))) (q (q (w 0xbe073802e81a7 0xe9a156c0e70735 0x39c21342b381ce 0x82e073820a85e7) (w 0xd3a0f4c0e703d1 0xb7c17140e781ce 0x41408081c90842 0x6040c384c904d2)) (q (w 0x60614b83c8820b 0xb7417f817d147d 0xb8e0f8877085bf 0x13842ad82990f55) (w 0xebc32586b5123e 0x9418b83190626 0x12fa17bc78d0f9e 0x4fa17ec4871452)))) (q (q (q (w 0xa241394085810a 0x2b94517800c8513 0x2bba006c1dd0352 0x10820d4c8d108e2) (w 0xc1e17b807f00fa 0xbdc21b846b0b81 0xc462308a128617 0x194a0f0c1e11299)) (q (w 0x10f41da8457010e 0x1d62043c2f706d6 0xc4e0ac815f1736 0x39a18bc4a90ff9) (w 0x190c10c40e78622 0xd22188c0ad05da 0xb9218cc81f04b2 0x200401287b7024a))) (q (q (w 0x237405642e5822a 0x4be5fb812e8647 0x72409782dd108d 0x974191883f0f6e) (w 0x14005801314f6 0x31408d82e50c02 0xb9608d88dc825f 0x20a197c11b181d)) (q (w 0x12e410c821b054a 0x22c375868b09be 0x185c416889900ea 0xbdc1e988bb040e) (w 0x180441f832f015a 0x2c0098a7b0152 0x31409787a1000a 0xaa45fa40838236)))))) (q (q (q (q (q (w 0x290c16a81390262 0x83c10386170f42 0x4bc0418af504e2 0x83e08d800b018a) (w 0x51c197c14b0631 0xf4c33588bb0622 0x83c0de81dd04a2 0x20c57a896708d2)) (q (w 0x4bc08d80c50016 0x45c0a38258841f 0x11a4002801311a2 0x3140058af512ce) (w 0x16208bc81f0236 0x45c52681dd0b2e 0x2bd44b3820f0456 0x46c062800b0106))) (q (q (w 0x11a41974083825e 0x250c1768ad70bce 0x199c3d084fd00ea 0x1de40568839040e) (w 0x46c04182d3037a 0x10e414c8428822f 0xce41e083a4825f 0x20041ed855b025e)) (q (w 0x26d407c836908ce 0x130412881b5035e 0x20fc30687a11072 0x6f4012800b022e) (w 0x20e08d808305a6 0xedc08bc0bf05c9 0x83e062899d05aa 0x83c05f808b1131)))) (q (q (q (w 0x83e03a8aac817f 0x2b441f852f110d 0xa643048be48533 0x45c056800b0d16) (w 0x2fe10780bf0f6e 0x2fe05f808b1559 0x2fc5fb88cd108d 0x5bc1b741178236)) (q (w 0x9a408b8731020a 0xebc45d889d0f42 0x1d840568bd707a6 0x180441f8025105a) (w 0xbdc3db811b017e 0x18c40bf851a820b 0x2c46e809b01b2 0x41408d80bf0c02))) (q (q (w 0x1e8401287b704d2 0x51445c40bf8106 0x2fc08a41058286 0x50c0a2893c822f) (w 0x1a2c15483c882df 0x14640b78730841f 0x45c38787a10552 0x1edc05f82070c2e)) (q (w 0x237408a40838106 0xa94175885e817f 0x12cc09c84b90692 0x20b43b086170cce) (w 0x81c17b86eb015a 0x524398881f10f6 0x1e8404181470282 0x2fe07480bf1002))))) (q (q (q (q (w 0x20c43d8149103d 0x9208ac0bf021e 0x3fc40888010a2e 0x20e08a80bf0106) (w 0x12ca05fc87b0691 0xaa428c41158552 0x81c30b8731022f 0x4e6041870f0f42)) (q (w 0x23740568143041d 0x1c3c3d08139021e 0x8c4441410f8106 0x1bac08a830d015a) (w 0xa7c398817f0286 0x4e638782a9022e 0x2fe40f8259017d 0x185c06c80830271))) (q (q (w 0x1e8422e8605040e 0x4143f7410f821e 0x185c08b4105821e 0x1cc4041870f040e) (w 0x1e82082c7a1020a 0x1c3c16682d50a4e 0x4143db81190106 0xeb40928800820b)) (q (w 0x41412e87a10552 0x252a041c0830e1e 0xbdc2de410585ee 0x617b8000821f) (w 0x238a092c2f70c51 0xbdc316413985ee 0x83e17b842082df 0x13a212cc2f713e9)))) (q (q (q (w 0xbdc23d429985ee 0xbb617b8a8085cb 0x2f2188c2f7179d 0xbdc17040bd85ee) (w 0x6ce17b81b285c3 0x10da197c2f70789 0xbdc1ac433185ee 0x7be17b81ee8667)) (q (w 0xcca02ac2f700a9 0x2e142b242f7899a 0x7560ea83288667 0x1fda194c39f0019) (w 0x9b41b1414d829a 0xd1c15c821884db 0x16d45d488ca866f 0xd1652c85b502ce))) (q (q (w 0x2b209cc20f0271 0x1ec10c434f8c62 0x27c59c407b846e 0xd461ba89d6813f) (w 0x13615e804d057d 0xb64432891f01e5 0xf4c1d783c90982 0x20b441f85fd01ea)) (q (w 0x2cdc1a442bf8ec2 0x1874323866b084a 0x83c2df43498c2e 0x25041c1834486af) (w 0x22404d86de868b 0x7ae52a81ea86b3 0x1f5a02ac055092d 0x12b4271853b0a8e))))))) (q (q (q (q (q (q (w 0x270424b809f0406 0x58c0de868103ce 0x2b4315873d0312 0x15840fa830a8407) (w 0x55c237843f173e 0x1bd410386bb0c2a 0x1d440a588b3028e 0x2a3c3a481a1141e)) (q (w 0x22c427e84ad00ea 0x2b40c4831f1126 0xc740b385030a16 0x2b411c84ac8617) (w 0xc2c33680ad0312 0x18ac0de873d0406 0x59c0b1831d03d6 0x7ae0a581a082cf))) (q (q (w 0x58a0b3c1670049 0x10b41b5420384f2 0xf340a386dc8617 0xd040b182850dfa) (w 0x18ac1018251136a 0xd6e0b188970f1e 0x50400083310de9 0x22cc46082a1031a)) (q (w 0x42c084866f028a 0x67c13480ff008e 0x1f4c0ee87410e7a 0xebc4b4889d17f6) (w 0x55c0de802507a6 0x1d431582030c2a 0x4260b181670ea2 0x55e17781ef01e9)))) (q (q (q (w 0x44c33782db096d 0x1d040de83ff01fe 0x7be18e831f141e 0x58a084c1630212) (w 0x117c12841ef83de 0xdc444b835f8682 0x1a0408482030c56 0x1d440b38163081e)) (q (w 0x514337410983de 0x1f2408487410452 0x58c0f7875106b6 0x14c3d04109837a) (w 0x59e4a4851a80a7 0x5aa0f7c17f0541 0xd84147422985ca 0x8c42a4868a85cb))) (q (q (w 0x4b609680ac86b7 0x5ba1b1c0830cd9 0x11c12c416f8b82 0x81c30b84ad066e) (w 0x2652023c45d0bf2 0x7421c404f809e 0x74c056401b8036 0x74e1a08316803b)) (q (w 0x149a19bcae50159 0x8ec150436b85ba 0x1e7211dc189131a 0xdb63c8879506f6) (w 0x4921b7c4930e4d 0x141c05643758786 0x3600680ac86f3 0x192c12dc04b04b5))))) (q (q (q (q (w 0xdb61b683af01c2 0x5f2146c28d0159 0x9240b8417d8606 0x3e4029840282e3) (w 0x185c16f40f9836a 0x9260da860f040e 0x86a038cbc700e1 0x1bea16fc21d05f2)) (q (w 0xd1217cc6db02a6 0x70c15e41918322 0x5640d58760868b 0x201c5bf8a9c86fb) (w 0xde01b85288703 0x13ea1c0c3811039 0xeca1c2c1c30a2a 0x170434d86b10a5a))) (q (q (w 0xebc48f82d705b2 0x70c0fc84fa871b 0x68c0ce809e8387 0x130409883c9071a) (w 0x1cb40a7870a83f3 0xdbe243836e8733 0x9ea1cdc4bb0ddd 0x9ee128865f08e2)) (q (w 0xe0c28f8a570321 0xa9c121830c8323 0x7e40e180f28487 0x924421430d8982) (w 0x233441e439f9052 0xc3618682be874f 0xf6c46489df0b31 0xeb62ab855b0aba)))) (q (q (q (w 0x57c3ae891d0ed1 0x24743d2415f82b6 0x11343cf87a11406 0xf161b4849a876b) (w 0x1ea21efc3cb16e9 0xf9e3d987ad00c2 0xfce3d689a10f75 0x98c061844f0585)) (q (w 0x9b2061c45d0b96 0x30c0b582590622 0x125c27f851106ee 0x25f439d8799089a) (w 0x1e740c58183036a 0x60e1e687388187 0x265407280e30615 0x1eec1f383c70d3a))) (q (q (w 0x9dc12889b50f52 0x62e1d7891f07ca 0x2c08f838906cd 0x9661188178823f) (w 0x2bbc42382c10e61 0x94432f83cb1722 0x81c35d845d0b96 0x3c084832084c7)) (q (w 0x1372136c0130012 0x184405642c188fe 0x1bc41eb87028587 0xf6c5b481ae8643) (w 0xdde1d7891f0ab6 0x145a034c0690dfd 0x9a41d6426f84de 0x12fc27683348713)))))) (q (q (q (q (q (w 0x6621ebc641005e 0x77405641998422 0x26604c80ac83bb 0x27204ac0950159) (w 0x8b4056409d8422 0x79e10881e6845b 0x2b212ac21104a9 0x88c05640898112)) (q (w 0x26e04d80ac8447 0x95a110c2210159 0xf0405642578422 0xf9e4ba80ac8783) (w 0x1d12162c2110589 0x294c05643f58422 0xffe53080ac87f7 0x2b2201ca850159))) (q (q (w 0x84434c44059506 0x16e02d80ac880f 0x2b2207cb090159 0x2d5c056441d965a) (w 0xcf619e80ac8843 0x2b2199c3330159 0x8440fd44259786 0x109e1088bf883f7)) (q (w 0x2b20fec21103f9 0x844306443791d2 0x6b60d680ac8877 0x2b221ec2110e6d) (w 0x1de4056443f949a 0x7560ea80ac8883 0x2b201cc2110071 0x99c05640318062)))) (q (q (q (w 0xb601680ac84cf 0x2b2091c2110245 0x64c05644458f0a 0xabe15780ac8327) (w 0x2b2108c211076d 0xca4056420b8416 0xede35280ac8653 0x2b2049c0930159)) (q (w 0x131c05644498bf6 0x9d613a80ac889f 0x2b2145c28b0159 0x5c405641db83b6) (w 0x23e04780ac82e3 0x2b2149c2930159 0x159405640db81b6 0x117e58780ac88af))) (q (q (w 0x2b21acc3590159 0xfcc056446196e2 0xfce04d822c815b 0xf240bf82310459) (w 0x119e22e8605153e 0x1b6a235c0e5021d 0x52c36d44758286 0xf3c17c4477848a)) (q (w 0x3840a386fa88f3 0x8b436d817f053e 0x18141e48231048a 0x2bac37d422d88ba) (w 0x8c116847b8552 0xb640b7447d8136 0x24ac07a83d10e2a 0x1194216843102fa))))) (q (q (q (q (w 0x5040a38461003e 0x247c22e85cb0cce 0x81c30b8243075e 0x26c23e8467054a) (w 0x5be27a80250046 0x9bc18880e50095 0x17040b584010366 0x3d41e882d908c2)) (q (w 0x5bc38386f302fa 0x11f423382a9054a 0x81c30b81b50486 0x94011845d0b96) (w 0x1cc2025c09b09ea 0x5f4387892b0282 0x20b43db84670552 0x9422e85cb0096))) (q (q (w 0xe1a025c09b09ea 0x5f438280f50282 0x205c233816f8552 0x172c04d804b0f5e) (w 0x12e27a802508ba 0x119c12283cb06b1 0x5f407a43598792 0x11742e587e707d6)) (q (w 0x13d40a083cb070f 0xaa457f802506b2 0x1c3a1acc02506b2 0xd641d2828503be) (w 0x9444da80230c5e 0xec0a0870483bf 0x1ebc40b816f00ee 0x18142e5804b03be)))) (q (q (q (w 0x13d4103845d0c2e 0xbb2025c023004a 0xa84211815b01ca 0xadc03bc18910ee) (w 0x21dc02482e282df 0x12639f87b3096a 0xb6403b87590985 0x2c413e804904d2)) (q (w 0x185c11c892f0486 0x117430285f9040e 0x83a03bc3af123e 0x6fc1378017021a) (w 0x20443368a9f0846 0x1d8404187b710b6 0x8c334846500ee 0x15fc27a860903f6))) (q (q (w 0x117430285f9036a 0x12c01283af123e 0x13442658556821b 0x20945a287e683bf) (w 0x15fc0118077099a 0x83a137c3af0d6a 0x8c15bc42301ca 0x2a7c15081bf082a)) (q (w 0x1edc42d87ef00a6 0x9bc3b0882d1072 0x9422e86050bf2 0x12e02584f5021a) (w 0x1bea029c09b0459 0x14c086c2a90292 0xfca029c04b0046 0xf2454f823102fe))))))))) (q (q (q (q (q (q (q (q (w 0x123a137c45d0c0a 0x3d416d84bf093a 0x77c13782a902fa 0x247c22e85cb04d2) (w 0x1eda137c1cb075e 0x13d44d2826f00a6 0x14e304826d0096 0x8b412280890db5)) (q (w 0xaa423c422d8792 0x12c3db87a9045a 0x1b4a137c02300a6 0x38404486d10282) (w 0x2db428c8467048a 0x181410386170792 0x2d941c342e388ba 0x3d416d81530282))) (q (q (w 0x9a40ef82e302fa 0x11742e583af123e 0x1274036415389ea 0xb6c0a986f11712) (w 0xaa40be80f505aa 0x11742e584f505c6 0xebc48f826903be 0x54e0a4870e80db)) (q (w 0x25423382e38552 0x9bc036808f06c6 0x9402580530046 0x90c152804880a7) (w 0x1edc0998239125e 0x17e410386170f62 0x1dc011404988ba 0xebc48f81df00db)))) (q (q (q (w 0x216c1718a9e80ef 0x13d4024826900ee 0x1174302804b0afe 0x11d2025c02500a6) (w 0x266c1e4871d048a 0x1edc23d82070c2e 0x14e02587af0f76 0x1c4c07a814106c1)) (q (w 0x119c124817d0552 0x12c27a80778136 0x247c0ef845d0b96 0x9be0298269075e) (w 0x119c12280890ddd 0x9242e642e38792 0xebc48f81df04de 0x14c134804b09ea))) (q (q (w 0x77c301806c80a7 0x9be13483af123e 0xb741b58bf50421 0x124025826f108e) (w 0x14e029804989ea 0x1edc011810d0459 0x524389422d80a6 0x92442382e30552)) (q (w 0x9a41d7891f03be 0x14c02584f5045a 0x792024c0250092 0x12e13683ab134a) (w 0xda406c8acf0045 0xffc16183230672 0x1eb4056846f01fe 0x1eec128865f08c2))))) (q (q (q (q (w 0x13a029c6090096 0x8c1f28517085a 0x1eb4237869d06aa 0x1ebc3dd805303f6) (w 0x12c1d584f50f62 0x1da027c0490c12 0x9a40ef845d0b96 0x112029c3af123e)) (q (w 0x108c072820f038a 0x2a7c15081bf0046 0x1da441e88150312 0x77c22e86050bf2) (w 0x1161d7891f04d2 0x83c03bc0e50045 0x84c2df82a10156 0xa94147804d02b6))) (q (q (w 0xb744668233046a 0x7ec02285fd05fe 0x13c13481df00a6 0x12427a86090096) (w 0x172c30282070c2e 0x941d7891f08ba 0x9f4153816e809f 0x17e407a83c910ee)) (q (w 0x1522029c45d0c0a 0x2b6290837f084a 0xa3401783911461 0xaea017c3ab04f2) (w 0x129447d802b13b2 0x1824017814507fe 0x2b40e584bf03ca 0x12402783ab04f2)))) (q (q (q (w 0x149c11b82f8805f 0xd843dd871d10ba 0x197c1b58320815b 0x117412886bb0b96) (w 0x2b40228149040e 0x182402581fb028a 0x94024804f005e 0xb542b48b10805f)) (q (w 0x26dc15e8ac50556 0x7ca025c94d037a 0x9b41f6851f111a 0x1bec0a389fe809f) (w 0xd0412889b5050a 0xbc3d787b30f52 0x9243f940ad8046 0x9a41d7891f03be))) (q (q (w 0xa140a3871282df 0x208c1e68b490dde 0x12c0ef816f0492 0xebc2e589b5123e) (w 0x182427a845d04a2 0x12405682690046 0x62c01140ad805e 0x6142e0416f8f5a)) (q (w 0x149c1f18a9f05b2 0x81c30b83310552 0x247c0ef845d0c0a 0x920c2c269075e) (w 0xadc15040ad815a 0x10b417b418b837e 0xd0c118824d0792 0x1f427183c70a96)))))) (q (q (q (q (q (w 0xd7c5a283c300fe 0x1cfc3d887b30f52 0x1ad412889b50a6e 0xc1c0df422d875e) (w 0x6241af8a9f0846 0x9363f98769107a 0x2614211846b0541 0xa940ad81c50426)) (q (w 0x93417f88cd0bfa 0x81c30b826903be 0x247c22e86050bf2 0x8b43d7424d875e) (w 0x47c1328369049a 0x18240fe802f0046 0x5ba116c0ad0092 0x1dc087416f8f62))) (q (q (w 0xa3c4c282a10156 0xa940ad81c50426 0xbfc46682dd0bfa 0x5bc134804503be) (w 0x117430282070c2e 0xc42055c3af123e 0xa94147898500ee 0xbfc16e85fd0542)) (q (w 0x208c403894904d2 0x2ac3d78753102e 0x18141038617045a 0x18240fe802f08ba) (w 0x1de01280ad0092 0x149a027c04f01cd 0x51437d80ab86c2 0x12402780ad8292)))) (q (q (q (w 0x13e3048077005e 0x5240a280ab0e25 0x77c02582490157 0x172c48f804f04d2) (w 0x1dc27a845d075e 0x992025c0490c12 0x8c1268369023e 0x13c304804903fa)) (q (w 0x62a017c02f0096 0xbfc026815b0426 0x11416e85fd119a 0x9a40ef8023005e) (w 0x18142e5891f009e 0x11741d786170bf2 0x182402581fd040e 0xf22017c0250092))) (q (q (w 0x50c49e4045848a 0x6740ac80708093 0xf2454f82d905ae 0x77c22e86050262) (w 0x12e13483af123e 0x18142e580cd0d05 0xc8a027c2dd0c3e 0x11dc1e440718236)) (q (w 0xf541144077821a 0x3360648561070a 0x6f41df850f092d 0x1ad4317809b076e) (w 0x1ed422187b3075e 0xeb2086c02f0f6e 0xb6c22d88910982 0xd414783c1120a))))) (q (q (q (q (w 0xc8c14980ff0226 0x5fc15080d900e2 0x181422585b5069e 0xbc1d7891f08ba) (w 0x1c604d83ab04d2 0x3fc191803309e5 0xedc0de83bf033e 0xbc04d8071021f)) (q (w 0x46e4bc881c80e3 0x5be1d7891f0711 0xecc20c828116d9 0xd5409286af0046) (w 0xff423488d10726 0x18142ad855702de 0x77c0da897d08ba 0x15fc1d7891f04d2))) (q (q (w 0x4942608ac2824b 0x19c1528282824b 0x5bc249836f0076 0x4943a9881f045e) (w 0x77c10386170236 0xbc1d7891f04d2 0xee08680710afe 0x2bc11f82d706ad)) (q (w 0xf240988159031a 0x11743028a9f16da 0xebc48f826903be 0x2be10386170486) (w 0x1c3408dc1410e5d 0x20dc4078185017a 0x20743ae883f0fda 0xebc48f826903be)))) (q (q (q (w 0x2f40248720824b 0x247c0ef87470fc6 0x2f613483cb075e 0x1ad43b0830d1071) (w 0x9a40ef81b512fa 0x8a0b7c3af123e 0x2f440d880709ce 0x1c401d812502de)) (q (w 0xbc1d7891f0afe 0xb9201dc10d04d2 0x7ba05ec0ff0226 0x16d4191834f01b2) (w 0x2d0a089c02f0136 0x4962ad836908d2 0x155c1e580cd0fe5 0x77c0da897d0982))) (q (q (w 0x90c1d7891f04d2 0x57c56182070c2e 0xd5419740cd873e 0xa9c2e083fd10c6) (w 0xf0c2ad8557054a 0x1fbc26082ff0386 0x1d8441c8847057e 0x81c3338617019a)) (q (w 0x247c0ef81b512fa 0x1814089839f075e 0xec13480bd08ba 0x372066c10d005e) (w 0x208c1178365024a 0x247c05e80cd0c6e 0xbc0da897d075e 0x33601d810d04d2))))))) (q (q (q (q (q (q (w 0x434017809b021d 0x50438940dd819a 0x1fcc40a8263030a 0x43e017839f107a) (w 0xf64064848b01ad 0x33406e815f021e 0x326086802f0076 0x3243f7804904c5)) (q (w 0xec06680dd073e 0xe7c28e810d005e 0x43401d80cd01ba 0xee01781b512fa) (w 0x1cba024c7b700ee 0x1c2a03bc70d022e 0x1dc260804b0552 0x121c1d68149028a))) (q (q (w 0xebc48f82070c2e 0x124134803b005e 0x181405e811280ef 0x1dc024826908ba) (w 0x20f406586e6817b 0xd4415480ae8193 0x6d44be87f30e26 0xebc48f84c10ab6)) (q (w 0x2342fe40cb84d2 0x3240a480cb06d6 0x2f401d814b073e 0x2f6024802f00ee) (w 0x2f4423836b02a5 0x1de01d804900ee 0x2aa038c0710091 0xec03883b7039e)))) (q (q (q (w 0x1c32038c04904d2 0x8c03080e10292 0x26d43f68837101e 0x226a055c02f04a2) (w 0x136c151840109c6 0x139c1a88341015e 0x155c2ae8023043e 0x247c35a84c10ab6)) (q (w 0x9a40da897d075e 0xaa40a4870a815f 0x1c405580af0096 0xbc01d80770092) (w 0xee017807701f2 0x12606783cf0905 0x4142f0826b0989 0x6ac0f8801b00e3))) (q (q (w 0x139418282a505be 0x1ed43db81330312 0x1ec43d98443072e 0x17e410386170e7e) (w 0xebc48f86b508ba 0x20fa03bc03b005e 0x247c13481df00da 0xbc1d7803b00ee)) (q (w 0x114c1818a9e80db 0x2ae13481c90312 0x142c1888bb51259 0x6ac13f816b030e) (w 0x241411c80b10486 0xb5c16c80ab1072 0x13240e4837d05aa 0x9a40ef806d038e))))) (q (q (q (q (w 0x81c34f861700ee 0x247c22e86050bf2 0x1b62bf803b075e 0xec403a83bb0f51) (w 0x239416f833906d2 0x1edc3dd8189127e 0x17e43d984430f6a 0x25f41d786b508ba)) (q (w 0x1b401d802f036a 0xbc137883e80ef 0xe9a057c0770076 0x2f613481c70156) (w 0xec0368077015e 0xee22e85f90c0a 0x92036c15b06f9 0x8c422b403b8076))) (q (q (w 0x8c4145407782fe 0x32613082f0815f 0x5fc0cb829b0336 0x8c40fa84570666) (w 0x15fc01781310792 0xec3d8873f00d6 0x94065c45d0c0a 0x4a40a086fb0552)) (q (w 0x33e33184ea819b 0x14cc59c819b06a6 0x115c199817f032e 0xf2417582e70462) (w 0x1cfc03585370262 0x1ad43d987b50f62 0xec0178025075e 0x3d411e86da81af)))) (q (q (q (w 0x3cc37d82eb028e 0x9422180d70552 0x1ecc1d786b5123e 0x1cfc2bf8537005e) (w 0x33438e803b0f62 0x7d411a80c8819b 0x181409883c90536 0x8cc43b40c988ba)) (q (w 0xb9c09540dd8382 0x3cc09883c90192 0x15fc01d85370886 0x1ad40c487b10e7e) (w 0x17e406e83af123e 0xbc3da87b308ba 0x33606680250193 0xf2207cc34501e5))) (q (q (w 0x1ac0178a9f00ee 0x1de01d845d0c0a 0x5f4386892b0235 0x11742e5802f103a) (w 0xebc48f826903be 0xe3407c41058552 0x1ad422e85cb0982 0x9a40ef81b512fa)) (q (w 0x3e615383af123e 0x83c3fe80e50541 0x40422b85bf02fe 0x25ec0268231047a) (w 0x504396890500ce 0x3e438581470dce 0x1ac2bf8537005e 0x77c22e85cb0c0a)))))) (q (q (q (q (q (w 0xec1d7891f04d2 0x1dc15382a9054a 0x10e411382a08203 0x4040ac82770eb2) (w 0x18141348077020a 0x3341d7891f08ba 0x50c3964105804a 0x137c28c81890dce)) (q (w 0x18141038617153e 0x436066810508ba 0x14c10783030099 0x6fc01180e50846) (w 0x62405582a10eba 0x11742e586050bf2 0xebc48f826903be 0x7240a08904809b))) (q (q (w 0xaa402688370e16 0x3340178269021a 0x32a029c025020a 0x1c72055c0c901ae) (w 0x8f40a780f505d6 0xaa407982f90df6 0x1ec422187b30156 0xec29b802f0e7e)) (q (w 0x247c35a80530afe 0x1de03b80ab875e 0x4c437381511209 0x2a7c03b84b30312) (w 0x1814103861700a6 0xfa203bc0ab08ba 0x5f438680f5029e 0x9a40ef845d0b96)))) (q (q (q (w 0x32615483af123e 0x1d6421c841f0541 0x324080815904ee 0x117430280530046) (w 0x9a403b83af123e 0x722064c02f0156 0x13441b839905b6 0x9a403b82a90192)) (q (w 0x94029802f0156 0xcac1598a3680a7 0x6f4492849680ef 0xf2411885d1005a) (w 0x3d404d80ae8157 0x51c0a0836113fe 0x1ecc05582a90df6 0xbc02987b50f5e))) (q (q (w 0x3e441e40ab8076 0x174401640af8ed2 0x233411881bd005b 0x7e2057c0af0bfa) (w 0x185c17f804b0ed2 0x77c0da897d040e 0x2bc1d7891f04d2 0x2ac025c269073e)) (q (w 0xbc029803b0a6e 0xf24174812a8157 0x1ad410386170612 0xa9c31a40af875e) (w 0x62406e80af054a 0x1ed422187b30f76 0xec29b873f0f62 0xebc35a845d0bf2))))) (q (q (q (q (w 0x13a057c02f00a6 0x2f44218837009a 0x1814055804d815e 0xbc029845d0bf2) (w 0x14dc0258053015a 0xee01d802f00a6 0x117430285f90099 0x9401d802f00a6)) (q (w 0xee14881b0805f 0x24ba025c02f0061 0x1360a2871b05b6 0x792027c2d507f1) (w 0x1e2a029c3ab03d2 0x42c02340ab805e 0x9941b48a9d0572 0xb5c16c80190cd2))) (q (q (w 0x8e412880f50cbe 0x1e643d0879d0f2a 0x12c0fd80ab005e 0x2abc3ca40198c12) (w 0x6bc38d80c306d2 0x1e7c11c8067095a 0x1e8422683b51406 0x2ac00c804b005e)) (q (w 0xb0438d4019804a 0x1b642a4850b0286 0x17f435d8231046e 0x92023c7a5040e) (w 0xbc1d5805f0042 0xbc3c58797008e 0x1e8200cc0190096 0x11e017878b009a)))) (q (q (q (w 0xb6c07a814b1661 0x12c017878b0e36 0x1dd200cc019028a 0x1e5a026c019005e) (w 0x12a026c04d005e 0x1ba023c04d008e 0xbc3cb802f0032 0x1c0c030870a809b)) (q (w 0x26d412d40678dfe 0x514026406f84a2 0x10c42168298809b 0x1e9419f83c30582) (w 0x11c29b84f503fa 0x81c35d80190f22 0x1e2c16d80f50466 0x249c26d40ab805e))) (q (q (w 0x11343cf8a0309f6 0x11c3c983410156 0x21943ce87910c12 0x3d411883d312d2) (w 0xbc00c878b05b6 0xbc025804d0e36 0x640a587968033 0xb6c07a82370db2)) (q (w 0x134017878b0e36 0xad400cc0250096 0x289c22d8288805f 0x31405940478032) (w 0x11e00c80470182 0xb4c20281cd15e9 0x62025c019145e 0xbd400c404d84e2)))))))) (q (q (q (q (q (q (w 0x2b60ec80188157 0x62057c1dd0031 0x47400c40b38242 0x30e0888018817b) (w 0x62064c1190031 0xb3c00c40cb8596 0x35e1688018819b 0x6206ec2cd0031)) (q (w 0x7400c40f385a6 0x3d60eb8018803b 0x6207cc2c70031 0x267c00c410191ce) (w 0x42e1fa8018820b 0x62086ca410031 0x226400c410f94d2 0x30606080188223))) (q (q (w 0x62089c4050031 0xbc5744117880e 0x46e56b80188233 0x6208ec40f0031) (w 0x2c2c00c4121866e 0x4a649c8018824b 0x62095c41d0031 0xbc0e8413395b6)) (q (w 0x53e5b78018805f 0x620a8c5b70031 0x10dc00c4153884e 0x56e1bc801882b3) (w 0x620afc3150031 0x10ec00c416b97e6 0x5f63e3801882df 0x620bfca430031)))) (q (q (q (w 0x110400c4185887e 0x62e3518018830f 0x620c6c1d50031 0xe400c4197864a) (w 0x66e13380188073 0x62091c1230031 0x69c00c40bb8176 0xf601e8018833b)) (q (w 0x62053c0a70031 0xb2400c419f941e 0x6be5138018834f 0x620d8c2fb0031) (w 0xca400c41bf8562 0x7164fb80188387 0x62049c0930031 0x28bc00c41c7889e))) (q (q (w 0x3be07780188393 0x620e7c1db0031 0x36c00c417182e2 0x36006801881b7) (w 0x1cc200cc1e10031 0x20b440f884702ae 0x6b422f41d18ec2 0x724079820b0022)) (q (w 0x208a0d6c171035e 0xe8c51a41d5956a 0x13bc5df854714b2 0x3740a78011158a) (w 0x26433e844883af 0x76653a8a7e8133 0x1e743ca8bfb0f21 0x776498811c83b7))))) (q (q (q (q (w 0x30606081d90195 0x32e0ee81130239 0x32a08ec1a915d9 0x4140bf40cb8c12) (w 0x97406e41058afa 0x26c0e183fe8353 0x11c428b41c38756 0xe3c1d1859e83b3)) (q (w 0x26c59482c3032a 0x78623884b083bf 0x1c820f2c0e9039d 0xc5a0ecc7e303b2) (w 0x91c4b48beb0836 0x2944012802307a6 0x16d41fd8293037a 0xef41b480d908c2))) (q (q (w 0x108405983230136 0x14d20f7c0b30646 0x118c10b8597051a 0x18240e6818d0336) (w 0x2bc0c381850392 0x75c49e419b8166 0x2cc0cb827507de 0xcac07b41f5818a)) (q (w 0x5cc21580fd0086 0xa740fa815f0696 0xc425580690282 0xf6c06280b904ea) (w 0x740e78af5032e 0x2cc011804b01b6 0x7bc0cd8251136a 0x91c0e98b208087)))) (q (q (q (w 0x36407bc0230122 0xabc57a811107b6 0x66c0218003012a 0x1c12021c0b303de) (w 0x3a416a81118a4e 0xc8c21088b30256 0x4ba0cbc0b30b6a 0x6f41bb8af507b6)) (q (w 0x2cc025822f01b6 0x1f941a0881d0f2e 0x9444da881b0046 0x1e5c0cb819b004a) (w 0xcc5a640438086 0x24c191800d07fe 0xce065800d8136 0x102c025c1b901f9))) (q (q (w 0x24f205cc0b907e2 0x31c07d81bb09de 0x31e14e814f0482 0x3ee2ae8bc91279) (w 0x974026824b0482 0x88414e80b9018e 0x22400e81cf0446 0x3ec12540b9827e)) (q (w 0x7240df825d042e 0x103421580b901e6 0x3401980230282 0x2e609f80890086) (w 0x1a2063c43306d9 0x31c09f80b90112 0x2e60118043001a 0x29ec03381e501e5)))))) (q (q (q (q (q (w 0x26d406d80b901b2 0x10c00680c704a2 0x2eec06840b98046 0x73c110829d0482) (w 0xb4118885c81a3 0x2cfc0b8828d01a2 0x5041a5842b127a 0x4fc04485a300d2)) (q (w 0x8c021800d018e 0x73c0d7402d8172 0xb406c806701d2 0x9444da8023018e) (w 0xb60128043001a 0x94034c0c700cd 0x254157813f01b2 0x34128802d136a))) (q (q (w 0x77a016c0430046 0xf141614089817a 0x8c28b880d101e 0x244401283b7037a) (w 0x70c1db80f90112 0x2f406180ff0086 0x10c06540b9805a 0x2e0402040d18172)) (q (w 0x2f406180ff0202 0x184c20640418192 0xfe0a3829d007e 0xfc06dc3cb017d) (w 0x94c53f8007016a 0x3e410386670186 0x145c01b880e807f 0x43409284690a16)))) (q (q (q (w 0x3640758068806f 0xfc2228006816b 0x7640de801d006e 0x2d404a80c301fe) (w 0x9444da865f0082 0x51c06d401d8046 0xfe1038667127a 0xf9c0aa803d02c1)) (q (w 0xfc096805b00e6 0x764064801d037e 0x10404a80c301fe 0x2e406882510cbe) (w 0x760118043005a 0xf3438181470dc5 0x31c00e89110a2e 0x3fc021802303b2))) (q (q (w 0x9405c802d0186 0xedc07c8088803b 0xb600680930386 0x8c01689110a2d) (w 0x30c07f801d100e 0xb60128043001a 0x38c1aa8107010d 0x18fc32f80e501c2)) (q (w 0x944117809107ba 0x32c1f2837b103a 0x201c3a988170f2e 0x9440d87e50682) (w 0x8c021801d005a 0xb60208896803b 0x203a01ec459097d 0x20444068815024e))))) (q (q (q (q (w 0x460e48010807f 0x1c6c3d282ef068d 0x76c3cf4041828a 0x16e29880408087) (w 0x1ce1eb864102d1 0x1da043c2d50351 0x2260e585730ade 0x9e0ca80270669)) (q (w 0x9c25f80a5148d 0x24e0a4801c804f 0x6140a28047050d 0x164019818d030e) (w 0x2bc00e86090a12 0x2cc0e181dc8067 0xce04786090066 0x4ac18081290b29))) (q (q (w 0xa541ff842106ba 0x5d4090818b0456 0x51404d800d0646 0x149c046400d803a) (w 0x37416a8047868e 0x102401880c50106 0x187c0a5811315ea 0x2ac40ac405988ba)) (q (w 0x24c02c801c811b 0xf202cc033001a 0x75c110854b0ae6 0x10240628aad07de) (w 0x2bd400e8171035a 0x340198093011a 0x21c0fb403d80b2 0x36403382a90a4e)))) (q (q (w 0x73c0218095027e 0x26d401181af037a 0xf41e9896904a2 0x10a02cc033001a) (w 0x3740de82d5008e 0x25a422e861f01e6 0x12410f404787a6 0x164041804704ba)) (w 0x5241d7891f0296 0x8c0068033007a 0x23c025003a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1841990940500246534),(3,98967590600839),(6,113812473856046),(8,774712605671637139),(10,657604719695413264),(12,1139543212648317067),(13,517972787932028935),(14,15033974830),(15,106393515609144219029741656),(16,14563565622),(17,86),(18,114),(19,76171219020331188504617154),(21,13892771975),(22,856722215074860123817195389043),(23,91284894117780385517895718),(24,442414),(25,15772172334),(27,5132029051556316217997726033723418),(28,1053945678844493871),(29,76171219020327889567080642),(30,120409543622702),(31,76171182126839185881645098),(32,1441290434323595312),(33,109416420733248412563456042),(34,7583760401),(35,131954415714350),(37,604180027954615716467614810246),(38,12148170899),(39,851206721006551054),(40,856725237389638826925274611738),(41,1139543212648161474),(42,20605366676720917908702815054700265506),(43,9335038901779036651667),(44,7158030338514603630638),(45,138553565036592),(47,139104395919438),(48,103367400792108542871592982),(49,128657894252640),(51,846816880929112274060475301910),(52,846816880929112274061146906646),(53,139104395567159),(54,166042362306595),(55,8043708220888427716630),(56,276878198096094069708012885209620697684364234598924294),(57,8892384609550565236930),(59,76473561187228333670768834),(60,72846414689906435489808560),(61,1360130521329647633),(65,16107331696),(66,84672462856327),(68,1139543211977154754),(72,47834259308566),(76,113811265740846),(78,7600707155339020124207),(79,517972787999858726),(83,139103322087597),(85,16980091061),(86,15772000427),(88,7583760431),(89,1794203),(90,846816880929107781457843855447),(93,12617703571),(94,1269899),(95,106394327572168921727565936),(96,9335133493863080362154),(97,1286299),(99,8043708220889031696409),(100,1269907),(102,12617859226),(103,277330306792363168098576302114),(105,1058462474557309063),(106,4949452702198146668784348896100498),(107,103366039781530),(110,12617924762),(111,1008919576429928526),(115,9335137998015014060238),(119,14698299562),(120,30239724085265),(121,11946770586),(122,11611234443),(123,554663333889226460382467080214),(124,12684976283),(128,10402971738),(130,1044953873423728810),(132,94018043199622),(133,128657021624367),(134,16980345013),(135,10402971702),(136,1008889885857644599),(138,1441182120482643985),(139,9335106441476708581423),(140,123155705282656),(141,10268860558),(142,72543592885121180576260184),(143,15772377227),(145,1053962723153567791),(146,16980476085),(152,491576),(153,120410080772243),(154,9298212941231439978587),(156,247613398103517339262421909510),(166,103371422700264104410153015),(168,16980336797),(169,626468389196880210121209200687),(171,4612136431718720839706),(173,1441258544795418670),(175,1135006074090520730),(177,873792345753075846),(178,873796743799586950),(179,8264573720826032283670),(181,131951798304880),(182,1008885488951877671),(183,1053940179675463727),(184,16174653486),(188,927820691297132586),(189,116561924391106),(190,12617982122),(191,12617941162),(192,30239791308823),(193,648571677957283879),(197,14765744338),(199,1139534415615557826),(200,9335137998014544208066),(201,792727004248072238),(204,11208278063),(206,15771844747),(207,14698561738),(208,62265066808017147323080719),(211,103364428980366),(213,1360149213027319846),(215,11409768594),(216,132506923581613),(217,15052993577442018517068),(218,416),(219,13893189832),(226,139104597278877),(227,16979959854),(228,12148097178),(230,14161445043),(231,873792345753042990),(232,9298240000215955144730),(234,1135030261869445181),(236,539804122564038071545196298266),(239,626468390082562642831152857134),(240,104576031436796394391969818),(241,93468824289326),(243,1053936882281431087),(244,1085496716705767618),(245,68009678069482680303869967),(249,9335115471219307643074),(255,76473413581743948660539586),(256,139104396075177),(257,770195809891303502),(258,119310703411353),(259,413),(260,995414828553617550),(261,1085466478256726062),(262,1548336),(264,131951059501103),(267,98968060395688),(271,13651644576718465384498),(272,97318255845422),(274,9335038905077571535002),(277,1139534415481421978),(285,7261870192064704909931283600498710),(288,98967590625448),(289,175929444196393),(291,8080367511959618904086),(293,8634058074994229567538),(295,7343088965789655503642497999257626),(296,428),(297,1139542662825083061),(298,797231703320035375),(299,131953274781743),(300,927838839681441834),(303,702640715096104976),(310,1925315),(313,12081062034),(317,3579078221298399395855),(323,1135011021960085660),(324,139102986330258),(341,98967926169768),(342,1085484072120631472),(345,8892375600152152965314),(349,113809789468807),(354,851278747340455983),(368,30226429398166602210934808),(377,1058469622054510786),(382,9335137998014946959561),(386,175929444237359),(388,21475328056),(389,136129065503743931046655107892832507150342),(391,1441220607818981405),(393,196818420490275),(395,123155503693913),(396,12987588814957597032540),(403,175929444204591),(408,15052993577442152669209),(413,129207784661197),(414,8634058125023552520238),(419,21475328048),(420,97024377391585950889074710),(422,113813011103938),(429,129752036155439),(431,463918595677175822),(435,120410080493714),(442,14942313112999425597512),(445,4243215057748501389391),(448,7018293146509753131294524483231770),(453,995415378242396298),(461,76167639856504654887510058),(462,856730678146176996341057290266),(468,12618257541945044385871),(471,420),(475,13892927534),(484,458800),(489,424),(495,927803652155236391),(507,14631461010),(511,13893156910),(512,981868287690743863),(513,7157994304219489812526),(518,8043708243432174264408),(521,11807051246232075173935),(532,1540278906820018198),(540,517972787932479526),(542,1053956123802296367),(546,1085460428459401262),(552,1558296054712647754),(554,63779392733266),(558,432),(562,24832065637),(566,53332421484570),(569,131951059468335),(580,916146359275057856943535570960),(593,9298240006267967348906),(599,8670987648019867975723),(602,463901001410535438),(606,34760565381070958293868591),(615,270242369075724302),(623,3758481425),(635,270242369075757094),(638,463901001343385614),(649,50583642456090),(651,517964540790104090),(659,4026982425),(736,15089887040847405711394),(744,16174678185),(764,3547439),(768,1058466323049865370),(770,3547447),(771,84672597049483),(772,227),(778,80273610948709),(783,3547457),(815,3514715),(821,3514721),(825,76170591763467142023053466),(837,131951059410991),(858,3449191),(862,9335137988668561154249),(863,113809789468811),(867,1135020366264647741),(890,684627416971264024),(891,810742502202212376),(924,79167991635984),(926,80273610948662),(953,131956428898358),(998,9298244509316563935374),(1061,680124364347875382),(1064,13892935819),(1085,8855419025868775497821),(1097,1139543212648317130),(1117,3481903),(1128,6510313560),(1133,53330005327897),(1149,13423403142),(1157,1135039612953886923),(1160,1135030266030686301),(1165,13893189767),(1167,3449203),(1174,119852807610407),(1175,7583793199),(1182,131956429406352),(1188,123151745146919),(1190,1139543212648317098),(1202,1008868444239945767),(1204,3481963),(1214,3416427),(1218,14905419600110645796898),(1220,1139539913039519898),(1223,120410617782426),(1226,563003285842837578),(1229,175930249510941),(1242,3514711),(1243,139104396075184),(1258,1441214006856900633),(1269,113812876411014),(1273,129207784521837),(1276,1080947480969617497),(1280,13893157009),(1295,132506990485703),(1296,130305953980587),(1304,16174882992),(1308,83572547854352),(1333,8670987648019868237962),(1341,873796744135131270),(1343,9335151511563211866284),(1355,11031603344631304355874),(1358,12765664862997775466522),(1363,16175169705),(1366,120410684416142),(1372,1058469622188712090),(1404,7158142929604531273862),(1425,8634085116382599127127),(1428,8634058125027780444298),(1442,108202698242195238399959087),(1450,13893181575),(1466,113254932537383),(1472,67707889381477186628796509),(1487,1711436585126035516),(1492,1058466873409659027),(1514,108203104088588605979025455),(1518,9298239962829606887517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x36416a852700cd 0x9444da813f034e 0x1c3414b809e8093 0xc2427180670e16) (w 0x88416a854b0a4e 0x9444da80f301ba 0x1742033c45d0c3e 0x19c02682170416)) (q (w 0x8c02c80310092 0x524012803d001a 0x7402381710066 0x1b1c29386fe801b) (w 0x60421c870a807b 0x145c048813501c2 0x77c013803f07ca 0x2640de80f90462))) (q (q (w 0x940a480310672 0x8c1ff833d076e 0x2f406180ff003a 0x9e00680330166) (w 0x1fb426083e508a9 0x112018c7eb0fc6 0xfe40886e30802 0x1c3421a842f0271)) (q (w 0x93c1d4839506e6 0xfc1f28517153a 0x574135814b0062 0x29fc00b855d0496) (w 0x3240de80f9039e 0x1441e98969136a 0x119407f82510cbe 0x52405983af123e)))) (q (q (q (w 0x8c0068033004e 0x64a00bc01d038e 0xd1c37b86f50462 0x30416a80ab0a4e) (w 0x71c00b845d0c3e 0x197c02880c9017a 0x52405980ff04a2 0x8c0068033004e)) (q (w 0xdc409a4017803a 0x266a018c517153a 0xfe40a87250802 0x94432f803d0062) (w 0x56a01ec45d0c3e 0x11a40de85170802 0x1114003810d006e 0x71c00b813b0806))) (q (q (w 0x8c0288149007a 0x2f406180ff003a 0x187c128865f0192 0x34059802708ba) (w 0x12a006c0250066 0x2a5c0174017840a 0xa9414d401d83e2 0x704067402784c2)) (q (w 0xbe25a84fd0346 0x253428f8aa70481 0x740d540338362 0x8e44978327054e) (w 0xf4c45d8218803b 0x116251817e806f 0xda023c23b0851 0x287c1df804980ea))))) (q (q (q (q (w 0xe2c208823102f6 0x166c4db845b0742 0x224c0de80f90b3e 0x344a6851f0032) (w 0x15421c40198c12 0xf240d280708097 0x2f5448f801b042a 0x12c0e083af0d6a)) (q (w 0x11743028189004e 0x86c11c802e8037 0x18142fc80270036 0x1ad45ea835308ba) (w 0x6e0c48439075e 0x6ba013c0ab04a5 0x2754382402f82c6 0x275437a404b823a))) (q (q (w 0x32405e810f02d6 0x117430f804a80ab 0x1413981168097 0x20430340598006) (w 0x340a98067828e 0xb540de817e80e3 0x1d411c892f006e 0x20c08b8a7b027e)) (q (w 0x16400680710016 0x7843824059801a 0x100406f8b230de2 0x2fc058804b13aa) (w 0x3fc0598051028e 0x197c006814300b2 0x117430f82510cd6 0x3404e8af88097)))) (q (q (q (w 0x1c61ef894880b3 0xb540de808189ee 0x8e453d80bb01de 0x6f40274087801a) (w 0x133a027c0ef01ba 0x8e40bf82d500e2 0x13c42b881ba80e3 0xb1451082410b36)) (q (w 0x7340cf8071015a 0x13411c804f033a 0x1d405080a3009e 0x15c11c8087027e) (w 0x340cc802f0106 0x202026c989033a 0xd24184404f8472 0x1c3c3d089f90552))) (q (q (w 0x37416a804f103e 0x6f4510812504e6 0x51c0d7836701b2 0x340268005010a) (w 0x25240d5404d8046 0x2140a380b5017e 0x340d7802f037a 0x17e4128866b136a)) (q (w 0x6f4024404f88ba 0xb54024c0cd034e 0x20c11c830500af 0x13422e861f009e) (w 0x50c011800d033a 0x8c013804a809b 0x31c13d86f08097 0xdc4a48b75125a)))))) (q (q (q (q (q (w 0x8e422e85f90356 0x19ac0a380bf095e 0x3fc05e80b304a2 0x340a1804b009a) (w 0xde49e86090046 0x6bc139817703cd 0x1640b7404b82de 0x15c497404d801a)) (q (w 0x1b1a027c0830472 0x17e449781ab12ca 0x2f7418c405788ba 0x9443358057103e) (w 0x6bc0a381bd0286 0x15e01b800d009e 0x162038c4bd1039 0x6f40d780f30016))) (q (q (w 0x3402b868b02f2 0x6bc0de81788103 0x15c04080050d16 0xf2c0ea4057801a) (w 0x30c0e8892f0d8e 0xdc006805701fe 0x15e2008794806f 0x1c4c387830f0de1)) (q (w 0x35a040c4130552 0x10f2041c20302ca 0xbc0d7819d01ea 0x340278037001a) (w 0xae01582ba809f 0xb82027c037009e 0x145c46883e111b6 0x144c236823907aa)))) (q (q (q (w 0x4040b586151702 0x2f407f8119021e 0x21e05980c90186 0x246c1b48a9d00ad) (w 0x340a380bf0162 0x8c128866b0cbe 0x187c0b6801c80af 0x7a00ec45d0bf2)) (q (w 0x18c2e083d10366 0x9c139803903da 0x8c121801d09ea 0x247c232845d0c3e) (w 0x84413e82d5075e 0x944335877308e6 0x21ec28b8810803b 0x15c00e401f903e))) (q (q (w 0x1b404380c9006e 0x8c00f845d0bf2 0x13c07f80b30186 0xc3c392401d801a) (w 0x744888517102a 0x1174011861f003e 0x13c07f80b30186 0x6f40d7401d801a)) (q (w 0x51c04e811a803f 0x1941b340378016 0x1ba2027c1af005e 0x8dc36f86e7097a) (w 0x7c021c04302f2 0x25f4017819d00ce 0x340278023036a 0x49410082aa803f))))) (q (q (q (q (w 0x13e4db851f129a 0x37c18b80471095 0x36407b8247082e 0x181412889b50046) (w 0x15e1d786b508ba 0x15242778a210021 0x50c05186730a96 0x48c30481b1009e)) (q (w 0x4fc04e813f001a 0x1e5a008c00b001a 0x2ec02b82d50222 0x48c304833b0022) (w 0x3400e801f006e 0x11bc18584508023 0x3941e3837b07ca 0x1bfc38587030e26))) (q (q (w 0x31c03486f30df2 0x13e128865f136a 0x1c1440d80e100c1 0x13c3f28797100e) (w 0x9444da860901ce 0x1c2c25e870c80af 0x3840b340638df2 0x87c03180c70f2e)) (q (w 0x19601183af123e 0x1f943cb80711035 0x19412e8117009e 0xebc48f846500ae) (w 0x2a401b80230022 0x74006801f0016 0x7e0ce802e8023 0xc5c219823b0df1)))) (q (q (q (w 0x8c07b824701be 0xebc35a845d0c0a 0x21412c8548805f 0x6f4006802f01b2) (w 0x6bc00e83670a02 0x57a017c011000a 0x9540b9803304e6 0xbc0a381410a92)) (q (w 0x2b400683670a02 0x18240088005035e 0x60c5ba402f803a 0x4fc0428075043a) (w 0x11744da85f9016a 0x34011802f04a2 0x4400281af037a 0x14001800d0096))) (q (q (w 0x364023402f8022 0x26d430286b5027e 0x94422e83af00ea 0x3440d834106be) (w 0x1f94011836706d2 0x44002802f0f2e 0x53403083168067 0x1b94042814701b2)) (q (w 0x8c4da85f900f6 0xcc403825108ba 0x1400681af037a 0xbc3cb87e50022) (w 0x6440f484a68023 0x2ea409983ef026e 0x42017c6010706 0x28e2019c01d00a6))))))) (q (q (q (q (q (q (w 0xab419688fb1402 0x4c41a38231046e 0x3407480bb05aa 0x117430f801d0022) (w 0x11e1068048806f 0x6dc1b489950dc9 0x1bbc371832d07ca 0x11c1188237055a)) (q (w 0x7a401b813f0116 0xbc0118033001a 0xac00e8011003e 0x29ec08b402f8022) (w 0x22c033813f0067 0xcc0064037801a 0x2c42881ae8067 0xce01780110066))) (q (q (w 0x8940aa844700bd 0x12600e83ab02a2 0x1dc0e2820502a9 0x15cc2b786bd0566) (w 0x42c02483ab00be 0xdc01986bf02a6 0xbc00e8011001a 0xde01f87948067)) (q (w 0xcc09e87cd13d5 0x126008802f003a 0x12342ba801702a9 0x263c01d890b0822) (w 0x42c05b819f0316 0x74006804b02de 0x22c35f8033005e 0x5e0088049027e)))) (q (q (q (w 0x5404182370419 0x8dc2444033801a 0x247c0b7804704ba 0x5c006803b875e) (w 0x1afc09f808b0066 0xeac01780230092 0x1402540118022 0x3401780110006)) (q (w 0x5e0ab87248023 0x145c403874f102a 0x119400c802f9222 0x7401183af123e) (w 0x4405980c301fe 0x1bcc260801a8067 0x6e383870d0e16 0x1c6c3ca81e10f3d))) (q (q (w 0x2612024c7970f22 0x4c41a382a506ea 0x2032027c45d0c3e 0x138c2348b450a2e) (w 0xe40be81050512 0x10c4216804f05aa 0x18c0a3840d0856 0x1ad40ec80c70626)) (q (w 0x1194024806b075e 0x10c0de83af123e 0x7640638063028e 0x6d44be80230702) (w 0x5a01cc2510cbe 0xe4488839d0062 0x11941c081d90626 0x197c35a891f0046))))) (q (q (q (q (w 0x340198251075e 0x32406180ff003a 0xb200bc0110166 0xb605980c9017a) (w 0x81416a85270035 0x15bc10480770b3a 0x6402f85730042 0x25c1d5800d0afe)) (q (w 0x247c0168465005e 0x8c12883af0cbe 0x2cc06180ff003a 0x6ba008c0170022) (w 0x27200bc04b00ba 0x4200ccaad0296 0xe6c3f9401d8296 0x14041ad80468043))) (q (q (w 0x67c00e805901e6 0x44006801f0032 0x39c3454019823e 0x34016c60902f2) (w 0xe2c4f98b9e805f 0x1bc21584bf08d2 0x4410386bb0c12 0xbc006802101b2)) (q (w 0x69c07982d5037a 0x7404e8059027e 0x3400f819d0046 0x1a2c02340198032) (w 0x11429182868043 0x724079817f0a0a 0x340298020805f 0xd32010c0110296)))) (q (q (q (w 0x8c41ad8a310a02 0xbc023800d0d16 0x52c00680210c12 0x51400c801f0022) (w 0x1ce414f40198022 0x4c412f86ee803f 0x204020402189be 0x5c09f402f8d16)) (q (w 0x5e006801901da 0x5c005801d0099 0x52c01d40318032 0x42c115800b0046) (w 0x5c00c8011001a 0xbc039803a8067 0xc40a5800d028a 0xcc00b800b0022))) (q (q (w 0x8c00c845d0c3e 0x5e34581788017 0xbf428f8ab903e5 0x8dc51c401981ce) (w 0x64018c1790042 0x52c0068145002e 0x6bc0de80110c12 0x2c015800b000a)) (q (w 0x14001800d0096 0x52400840038016 0x12bc01640038006 0x6f401840058c12) (w 0x34002860914d6 0xc06180b3017a 0x38400f4005803a 0x14400d81150552)))))) (q (q (q (q (q (w 0x187c00e857f0046 0x94432f845d0c0a 0xc07f80b3000a 0xf4011400b801a) (w 0x8451c823700b6 0x2cc07f80110016 0x30c00e800d000a 0x1600881490006)) (q (w 0x12542b3810d01a9 0x117430f805501a6 0x14c179813b07ee 0x2cc06480c3001a) (w 0x2e00280110006 0x1bd439e80f10029 0x6ea00ac0c9017a 0xa401a85770ae6))) (q (q (w 0x29c1df84bf000e 0x95c594818f03fe 0x5409d80bd004e 0x2c00880050296) (w 0x1e00680030166 0xeac008808900bd 0xba003c007000a 0x3422e814b0c3e)) (q (w 0x4400380030186 0x185c28b80368017 0x8c25f820708d2 0x2cc00380ff05e6) (w 0x1400180c30022 0x16c54e803e802f 0x1174118865f0c3e 0x1e41b4802304a2)))) (q (q (q (w 0x3400a8b551236 0x2cc003814b01fe 0x4400580030186 0x440a48017000a) (w 0x160048003804a 0xa003c31f0005 0x3c00140098636 0x3600980028017)) (q (w 0xa007c31d0005 0x1f2c00140118e86 0x1400681088027 0x9b400140158016) (w 0x8c1af87d0802f 0x1efc0cf87c506e2 0xc00380170fa6 0x40c0004019801e))) (q (q (w 0x1bf438f833104f6 0x1f143df81470286 0x4c00887c9033e 0x1fc00780070006) (w 0x1efc00c81a100fa 0xc00680050016 0x40f580188003 0x600680050016)) (q (w 0x78c07f8a9d0049 0x94432f801900ea 0x1f141b880010f86 0x1efc00b87d3033e) (w 0x1c0078003002a 0x4800f0772 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h31 h32 h40 h55 h59 h61 h79 h80 h95 h96 h111 h123 h124 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4120 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1108 82),(R u34 Z2131 34),Z3575⟩,⟨(R u79 Z328 79),(R u18 Z1303 18),Z2354,Z3795⟩,⟨Z624,(R Z1552 u96 96),Z2736,(R Z3929 u107 107)⟩,⟨Z922,Z1886,Z3190,(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4138 u121 121),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1158,Z2188,Z3620⟩,⟨(R u80 Z384 80),(R (R Z1367 u31 31) u59 59),Z2375,Z3830⟩,⟨(R u79 Z660 79),(R u98 (R u65 Z1695 65) 98),Z2782,Z3949⟩,⟨(R u18 Z981 18),(R u98 Z1936 98),(R Z3229 u128 128),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4159 u121 121),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u32 Z1199 32),(R u124 Z2265 124),Z3688⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u61 61),Z2499,Z3879⟩,⟨(R u80 (R u79 Z804 79) 80),Z1763,(R Z2881 u55 55),Z3986⟩,⟨Z1027,(R (R Z2010 u111 111) u119 119),Z3328,(R Z4081 u107 107)⟩⟩,⟨⟨(R u65 Z237 65),Z1239,(R Z2324 u111 111),Z3741⟩,⟨Z522,Z1507,(R (R Z2620 u55 55) u59 59),(R Z3907 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),Z2972,Z4009⟩,⟨Z1069,Z2070,Z3491,(R Z4103 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4125,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1115 82),(R u98 Z2148 98),Z3591⟩,⟨(R u79 Z334 79),(R u82 Z1323 82),Z2359,Z3801⟩,⟨Z628,(R u32 (R (R Z1629 u16 16) u31 31) 32),(R (R Z2752 u119 119) u125 125),Z3933⟩,⟨Z935,Z1898,(R Z3198 u61 61),Z4033⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1178 u119 119),(R Z2196 u59 59),Z3637⟩,⟨Z406,(R u32 Z1400 32),(R u63 Z2385 63),Z3839⟩,⟨Z671,(R u98 Z1732 98),Z2793,Z3953⟩,⟨(R u82 Z997 82),(R Z1955 u104 104),(R u63 Z3267 63),Z4053⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4166 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1212,(R Z2271 u107 107),Z3718⟩,⟨Z459,(R Z1494 u95 95),(R (R Z2538 u115 115) u121 121),Z3883⟩,⟨(R u80 (R u79 Z810 79) 80),Z1779,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3994⟩,⟨Z1039,(R u40 Z2018 40),Z3337,Z4086⟩⟩,⟨⟨Z249,Z1248,Z2329,Z3759⟩,⟨(R u79 Z539 79),(R u32 Z1513 32),(R Z2671 u60 60),Z3913⟩,⟨(R u18 Z890 18),Z1852,(R u124 Z3004 124),Z4015⟩,⟨Z1074,Z2080,Z3498,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1129,(R u98 Z2160 98),Z3596⟩,⟨(R u79 Z341 79),(R u82 Z1334 82),Z2364,Z3808⟩,⟨(R u79 Z647 79),Z1659,Z2757,(R Z3937 u121 121)⟩,⟨Z940,Z1905,Z3220,(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4147 u121 121),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,Z2228,Z3644⟩,⟨(R u1 Z423 1),(R u124 Z1440 124),(R u63 Z2396 63),Z3849⟩,⟨(R u80 Z699 80),(R u98 Z1739 98),Z2802,Z3957⟩,⟨(R u82 Z1008 82),Z1971,(R u63 (R u32 Z3274 32) 63),Z4057⟩⟩,⟨⟨(R u1 Z213 1),Z1224,(R Z2297 u61 61),Z3724⟩,⟨Z488,(R Z1498 u125 125),(R u34 (R u18 Z2561 18) 34),Z3895⟩,⟨(R u80 Z818 80),Z1799,Z2922,Z3998⟩,⟨Z1048,(R u40 Z2025 40),Z3427,(R Z4092 u115 115)⟩⟩,⟨⟨(R Z298 u66 66),Z1267,Z2333,Z3773⟩,⟨Z568,Z1525,(R u124 Z2693 124),Z3918⟩,⟨(R u82 Z906 82),Z1866,(R u124 (R u123 Z3101 123) 124),Z4020⟩,⟨(R u18 Z1081 18),(R (R Z2111 u107 107) u121 121),Z3536,(R Z4111 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4134,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1153 u31 31) u55 55),Z2174,Z3615⟩,⟨Z345,Z1355,Z2369,Z3816⟩,⟨(R u79 Z656 79),(R u34 (R u1 Z1669 1) 34),Z2768,Z3943⟩,⟨(R (R Z969 u91 91) u115 115),(R u40 (R u34 Z1916 34) 40),(R (R Z3224 u125 125) u128 128),(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z146,(R Z4154 u115 115),Z146,Z146⟩,(R u32 Z1191 32),Z2241,Z3682⟩,⟨(R u65 Z441 65),Z1455,(R u40 Z2452 40),Z3868⟩,⟨(R u80 (R u79 Z751 79) 80),Z1746,(R u40 Z2871 40),Z3982⟩,⟨(R u82 Z1012 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3320,(R Z4062 u121 121)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1233 u96 96),Z2309,Z3735⟩,⟨Z512,(R u32 Z1502 32),(R u98 (R u82 Z2587 82) 98),(R Z3901 u91 91)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),(R (R Z2935 u59 59) u61 61),(R Z4005 u115 115)⟩,⟨Z1058,(R u40 Z2031 40),Z3456,(R Z4097 u121 121)⟩⟩,⟨⟨Z307,(R u18 Z1293 18),Z2342,Z3789⟩,⟨(R Z591 u16 16),Z1536,(R (R Z2721 u55 55) u61 61),(R Z3923 u91 91)⟩,⟨(R u82 Z912 82),Z1874,(R u124 Z3111 124),Z4024⟩,⟨(R u18 Z1089 18),Z2117,Z3543,(R Z4116 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4121 u107 107) u121 121),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1109 82),(R u34 Z2132 34),Z3577⟩,⟨Z330,(R u18 Z1306 18),Z2356,Z3797⟩,⟨Z625,(R u32 Z1617 32),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨Z924,Z1892,Z3194,Z4029⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1167,(R Z2191 u59 59),Z3632⟩,⟨(R u80 Z387 80),Z1394,Z2377,Z3833⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),Z2783,(R Z3950 u107 107)⟩,⟨(R u18 Z983 18),(R u98 Z1937 98),(R u63 Z3235 63),(R (R Z4047 u91 91) u121 121)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4161,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u32 Z1200 32),(R u124 Z2266 124),Z3697⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u61 61),Z2511,Z3880⟩,⟨(R u80 (R u79 Z805 79) 80),Z1764,Z2898,Z3990⟩,⟨Z1032,(R u40 Z2013 40),Z3331,(R Z4082 u107 107)⟩⟩,⟨⟨(R u65 Z238 65),Z1242,(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨Z528,Z1508,Z2647,Z3908⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),(R Z2989 u60 60),Z4010⟩,⟨Z1070,Z2074,Z3493,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4126,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3593⟩,⟨(R u79 Z335 79),(R u82 Z1325 82),Z2361,Z3803⟩,⟨Z637,(R u32 (R (R Z1630 u16 16) u31 31) 32),Z2753,(R Z3934 u115 115)⟩,⟨Z936,Z1900,(R Z3199 u61 61),(R Z4034 u91 91)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),Z2223,Z3639⟩,⟨(R u1 Z417 1),(R u32 Z1406 32),(R u63 Z2388 63),Z3840⟩,⟨(R Z692 u16 16),(R u98 Z1735 98),Z2794,Z3954⟩,⟨(R u82 Z998 82),Z1958,(R u63 (R u32 Z3268 32) 63),(R Z4054 u107 107)⟩⟩,⟨⟨(R u1 Z207 1),Z1214,Z2276,Z3719⟩,⟨Z460,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3884⟩,⟨(R u80 (R u79 Z812 79) 80),(R (R Z1793 u107 107) u115 115),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3995 u107 107)⟩,⟨Z1043,(R u40 Z2019 40),Z3339,Z4089⟩⟩,⟨⟨Z261,Z1251,Z2330,Z3762⟩,⟨(R u79 Z543 79),(R u32 Z1514 32),(R Z2673 u60 60),Z3914⟩,⟨(R u18 (R Z900 u2 2) 18),Z1854,(R Z3016 u121 121),Z4016⟩,⟨Z1075,Z2083,Z3517,(R Z4108 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4130 u121 121),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1130,(R u98 Z2163 98),Z3602⟩,⟨Z342,Z1337,Z2365,Z3809⟩,⟨(R u79 Z648 79),(R u34 (R u1 Z1663 1) 34),Z2761,Z3939⟩,⟨Z949,(R u40 (R u34 Z1906 34) 40),Z3221,(R (R Z4039 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4148 u121 121),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1184 32),Z2230,Z3647⟩,⟨(R u1 Z426 1),(R (R Z1441 u91 91) u96 96),(R u63 Z2399 63),Z3854⟩,⟨(R u80 Z700 80),(R u98 Z1740 98),Z2804,(R Z3958 u121 121)⟩,⟨(R u82 Z1009 82),Z1976,Z3317,(R Z4059 u115 115)⟩⟩,⟨⟨(R u65 Z221 65),Z1227,(R Z2299 u61 61),Z3725⟩,⟨Z498,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3896⟩,⟨(R u80 Z821 80),(R u34 Z1802 34),Z2932,Z3999⟩,⟨Z1051,(R u40 Z2026 40),Z3432,Z4094⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1285 u91 91) u121 121),Z2336,Z3784⟩,⟨Z573,Z1532,(R Z2696 u115 115),Z3920⟩,⟨(R u82 Z907 82),Z1867,(R u124 (R u123 Z3105 123) 124),Z4021⟩,⟨(R u18 Z1083 18),(R Z2112 u107 107),Z3538,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4135 u115 115),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1154 u31 31) u55 55),Z2181,Z3617⟩,⟨(R u79 Z346 79),(R (R Z1363 u31 31) u59 59),Z2370,Z3817⟩,⟨(R u79 Z657 79),(R u98 (R u65 Z1689 65) 98),Z2776,(R Z3944 u91 91)⟩,⟨Z970,(R u40 (R u34 Z1917 34) 40),(R (R Z3225 u125 125) u128 128),(R Z4043 u91 91)⟩⟩,⟨⟨⟨Z159,(R (R Z4155 u115 115) u121 121),Z159,Z159⟩,Z1192,(R Z2247 u60 60),Z3683⟩,⟨(R u65 Z443 65),Z1464,(R Z2458 u16 16),Z3873⟩,⟨(R u80 (R u79 Z752 79) 80),Z1751,Z2872,(R Z3983 u91 91)⟩,⟨Z1021,(R (R Z2006 u104 104) u111 111),Z3324,Z4064⟩⟩,⟨⟨(R u65 Z231 65),(R Z1234 u96 96),Z2311,Z3737⟩,⟨Z516,(R u32 Z1503 32),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),(R Z4006 u115 115)⟩,⟨Z1063,Z2064,Z3458,(R Z4098 u121 121)⟩⟩,⟨⟨Z310,(R u18 Z1297 18),Z2343,Z3791⟩,⟨(R u80 Z602 80),Z1545,(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R u82 Z914 82),Z1875,(R u124 Z3112 124),Z4025⟩,⟨(R u18 Z1094 18),(R u34 Z2119 34),Z3560,(R Z4117 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4123 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1113 82),(R u34 Z2134 34),Z3579⟩,⟨(R u79 Z331 79),(R u82 Z1316 82),Z2357,Z3799⟩,⟨Z626,(R u32 (R (R Z1627 u16 16) u31 31) 32),(R (R Z2748 u119 119) u125 125),Z3931⟩,⟨Z926,Z1893,Z3195,Z4030⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4141 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1176 u95 95),(R Z2193 u59 59),Z3633⟩,⟨(R u80 Z393 80),(R u32 Z1395 32),Z2380,Z3835⟩,⟨Z664,(R u98 Z1730 98),Z2787,Z3951⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4049 u91 91)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4162 u121 121),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1202 32),(R u124 Z2268 124),Z3703⟩,⟨(R u65 Z452 65),Z1478,Z2512,Z3881⟩,⟨(R u80 (R u79 Z807 79) 80),Z1766,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3992⟩,⟨Z1037,(R u40 Z2015 40),Z3333,Z4084⟩⟩,⟨⟨(R u65 Z239 65),Z1245,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z532,Z1510,Z2654,Z3909⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R Z2991 u60 60),(R Z4011 u121 121)⟩,⟨Z1071,Z2076,Z3495,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4127 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1121 82),(R u98 Z2154 98),Z3594⟩,⟨Z336,(R u82 Z1331 82),Z2362,Z3805⟩,⟨Z638,(R u32 (R (R Z1631 u16 16) u31 31) 32),Z2755,Z3935⟩,⟨Z937,Z1901,(R Z3200 u61 61),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4145,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),Z2224,Z3641⟩,⟨(R u1 Z420 1),(R u32 Z1411 32),(R u63 Z2390 63),Z3847⟩,⟨(R Z694 u16 16),(R u98 Z1736 98),Z2795,(R Z3955 u115 115)⟩,⟨(R u82 Z1000 82),(R u40 Z1959 40),(R u63 Z3272 63),Z4055⟩⟩,⟨⟨(R u1 Z211 1),Z1215,Z2283,Z3721⟩,⟨Z471,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3885⟩,⟨(R u80 Z814 80),(R (R Z1796 u107 107) u115 115),(R (R Z2911 u104 104) u128 128),(R Z3996 u107 107)⟩,⟨Z1044,(R u40 Z2020 40),Z3341,Z4090⟩⟩,⟨⟨(R Z294 u66 66),Z1254,Z2331,Z3763⟩,⟨(R (R Z562 u91 91) u107 107),(R u32 Z1515 32),(R u124 Z2690 124),(R Z3915 u121 121)⟩,⟨(R u82 Z901 82),Z1860,(R u124 (R u123 Z3099 123) 124),(R Z4017 u91 91)⟩,⟨Z1076,Z2086,Z3521,Z4109⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4132,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1132,Z2166,Z3613⟩,⟨(R u79 Z343 79),Z1343,Z2367,Z3810⟩,⟨Z653,(R u34 (R u1 Z1666 1) 34),Z2762,Z3941⟩,⟨(R (R Z965 u91 91) u115 115),(R u34 Z1910 34),Z3222,(R Z4040 u91 91)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4152,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1187 32),Z2232,Z3651⟩,⟨(R u65 Z437 65),Z1447,Z2435,Z3861⟩,⟨(R u80 Z701 80),(R u98 Z1742 98),Z2805,Z3960⟩,⟨(R u82 Z1010 82),(R Z1984 u55 55),Z3318,Z4060⟩⟩,⟨⟨(R u65 Z225 65),(R Z1229 u96 96),(R Z2300 u61 61),Z3726⟩,⟨(R Z506 u66 66),Z1500,(R u98 (R u82 Z2583 82) 98),Z3899⟩,⟨(R (R u80 Z829 80) u96 96),(R u40 (R u34 Z1810 34) 40),(R (R Z2933 u59 59) u61 61),Z4000⟩,⟨Z1053,(R u40 Z2028 40),Z3439,Z4095⟩⟩,⟨⟨Z300,Z1288,Z2339,Z3786⟩,⟨(R Z588 u16 16),Z1533,Z2700,Z3921⟩,⟨(R u82 Z909 82),Z1868,(R u124 (R u123 Z3106 123) 124),Z4022⟩,⟨(R u18 Z1087 18),(R (R Z2114 u107 107) u121 121),Z3539,(R Z4114 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4136,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1155 u31 31) u55 55),Z2183,Z3618⟩,⟨Z349,(R (R Z1364 u31 31) u59 59),Z2371,Z3823⟩,⟨(R u79 Z658 79),(R u98 (R u65 Z1692 65) 98),Z2779,Z3945⟩,⟨(R u18 Z971 18),(R u40 (R u34 Z1918 34) 40),(R (R Z3226 u125 125) u128 128),(R (R Z4044 u91 91) u115 115)⟩⟩,⟨⟨⟨Z172,(R Z4157 u115 115),Z172,Z172⟩,(R u32 Z1196 32),(R Z2249 u60 60),Z3684⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u61 61),(R u80 Z2474 80),Z3874⟩,⟨(R u80 (R u79 Z755 79) 80),Z1752,(R u40 Z2875 40),(R Z3984 u91 91)⟩,⟨Z1023,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3325,Z4079⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2320,Z3738⟩,⟨Z520,(R u32 Z1504 32),(R (R Z2616 u55 55) u59 59),Z3905⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),Z2965,Z4007⟩,⟨Z1064,Z2065,Z3488,Z4101⟩⟩,⟨⟨Z316,(R u18 Z1299 18),Z2344,Z3793⟩,⟨Z615,Z1546,(R (R Z2724 u55 55) u61 61),Z3927⟩,⟨(R u82 (R Z916 u66 66) 82),Z1880,(R (R u124 Z3123 124) u128 128),Z4026⟩,⟨(R u82 Z1103 82),(R u34 Z2125 34),Z3572,(R (R Z4118 u107 107) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4124,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1114 82),(R u98 Z2145 98),Z3589⟩,⟨Z333,(R u82 Z1319 82),Z2358,Z3800⟩,⟨Z627,(R u32 (R Z1628 u31 31) 32),(R (R Z2750 u119 119) u125 125),Z3932⟩,⟨Z934,Z1894,Z3197,(R Z4031 u121 121)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4142 u115 115),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2195 u59 59),Z3635⟩,⟨(R Z402 u104 104),(R u32 Z1399 32),Z2381,Z3837⟩,⟨Z669,(R u98 Z1731 98),Z2788,Z3952⟩,⟨(R u18 Z986 18),(R u98 Z1950 98),(R u63 Z3266 63),Z4052⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4164,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1211,(R u124 Z2269 124),Z3716⟩,⟨Z455,Z1481,Z2513,Z3882⟩,⟨(R u80 (R u79 Z808 79) 80),Z1768,(R (R Z2907 u119 119) u128 128),Z3993⟩,⟨Z1038,(R u40 Z2016 40),Z3335,Z4085⟩⟩,⟨⟨Z244,Z1247,(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨(R Z534 u15 15),(R u32 Z1512 32),Z2657,(R Z3912 u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1850 u104 104),(R u124 Z3003 124),(R Z4012 u121 121)⟩,⟨Z1072,Z2077,Z3496,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4128,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1126,(R u98 Z2157 98),Z3595⟩,⟨(R u79 Z340 79),(R u82 Z1332 82),Z2363,Z3806⟩,⟨(R u79 Z645 79),(R u32 (R Z1632 u16 16) 32),Z2756,Z3936⟩,⟨Z938,Z1903,(R Z3201 u61 61),(R Z4037 u91 91)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),Z2227,Z3642⟩,⟨(R u1 Z421 1),(R u124 Z1436 124),(R u63 Z2394 63),Z3848⟩,⟨(R Z695 u16 16),(R u98 Z1737 98),Z2799,Z3956⟩,⟨(R u82 Z1007 82),(R u40 Z1962 40),(R u63 (R u32 Z3273 32) 63),Z4056⟩⟩,⟨⟨(R u1 Z212 1),Z1218,Z2294,Z3722⟩,⟨Z472,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3886⟩,⟨(R u80 Z816 80),(R (R Z1798 u107 107) u115 115),Z2921,Z3997⟩,⟨Z1046,(R u40 Z2021 40),Z3392,(R Z4091 u115 115)⟩⟩,⟨⟨(R Z295 u66 66),Z1260,Z2332,Z3765⟩,⟨Z565,(R u32 Z1516 32),(R u124 Z2691 124),Z3917⟩,⟨(R u82 Z903 82),Z1862,(R u124 (R u123 Z3100 123) 124),Z4018⟩,⟨(R u18 Z1077 18),Z2097,Z3524,Z4110⟩⟩⟩,⟨⟨⟨⟨Z88,Z4133,Z88,Z88⟩,(R (R Z1151 u31 31) u55 55),Z2172,Z3614⟩,⟨(R u79 Z344 79),Z1349,Z2368,Z3813⟩,⟨Z654,(R u34 (R u1 Z1668 1) 34),Z2767,Z3942⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z1911 34),Z3223,(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z139,(R Z4153 u115 115),Z139,Z139⟩,(R u32 Z1190 32),Z2236,Z3661⟩,⟨(R u65 Z440 65),Z1452,(R u40 Z2446 40),Z3866⟩,⟨(R u80 Z713 80),(R u98 (R Z1745 u66 66) 98),Z2859,Z3981⟩,⟨(R u82 Z1011 82),Z1997,Z3319,Z4061⟩⟩,⟨⟨(R u65 Z226 65),(R Z1232 u96 96),(R Z2302 u61 61),Z3733⟩,⟨(R Z510 u66 66),(R u32 Z1501 32),(R u98 (R u82 Z2586 82) 98),Z3900⟩,⟨Z830,(R u40 (R u34 Z1811 34) 40),(R (R Z2934 u59 59) u61 61),Z4003⟩,⟨Z1057,(R u40 Z2029 40),Z3451,Z4096⟩⟩,⟨⟨Z304,(R u18 Z1290 18),Z2341,Z3787⟩,⟨(R Z590 u16 16),Z1535,Z2710,Z3922⟩,⟨(R u82 Z910 82),Z1872,(R u124 (R u123 Z3107 123) 124),(R Z4023 u107 107)⟩,⟨(R u18 Z1088 18),(R (R Z2116 u107 107) u121 121),Z3540,(R Z4115 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4137,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,Z2185,Z3619⟩,⟨(R Z374 u16 16),(R (R Z1366 u31 31) u59 59),Z2374,Z3826⟩,⟨(R u79 Z659 79),(R u98 (R u65 Z1694 65) 98),Z2781,Z3948⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R (R Z3227 u125 125) u128 128),(R Z4045 u91 91)⟩⟩,⟨⟨⟨Z175,Z4158,Z175,Z175⟩,(R u32 Z1197 32),(R u124 Z2261 124),Z3686⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u61 61),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3875⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1754,(R u40 Z2878 40),Z3985⟩,⟨Z1025,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3327,Z4080⟩⟩,⟨⟨(R u65 Z233 65),Z1236,(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z521,Z1506,(R (R Z2619 u55 55) u59 59),Z3906⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1829 98),Z2971,Z4008⟩,⟨Z1065,Z2067,Z3489,Z4102⟩⟩,⟨⟨Z319,(R u18 Z1302 18),Z2345,Z3794⟩,⟨Z618,(R Z1547 u96 96),(R (R Z2726 u55 55) u61 61),Z3928⟩,⟨Z917,Z1881,Z3177,Z4027⟩,⟨(R u82 Z1107 82),(R u34 Z2126 34),Z3574,(R Z4119 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
