import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033811040) (lf 90119) (lf 90119)) (lf 132503030833297) (lf 1744981) (lf 3326211)) (node (node (lf 3422724115) (lf 15033213024) (lf 3422724115) (lf 3422724115)) (lf 33539064487979) (lf 990912328639266970) (lf 3195205)) (node (lf 120407194820755) (lf 118210990497927) (lf 127558852821190) (lf 3359091)) (node (lf 8486285992611741450374) (lf 12322848423588720623630) (lf 1657386792259289136) (lf 86871887822876))) (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 133602810945683) (lf 52232641470487) (lf 3293467)) (node (node (lf 86321931657363) (lf 136355146301546) (lf 86321931657363) (lf 86321931657363)) (lf 499771) (lf 123709890977997) (lf 3162451)) (node (lf 10671579279) (lf 14027399367) (lf 136905372803303) (lf 3219847)) (node (lf 58827831877675) (lf 62127843434513) (lf 1666395090623021106) (lf 10603487262))) (node (node (node (lf 13624254603) (lf 14630469699) (lf 13624254603) (lf 13624254603)) (lf 16443220149) (lf 15101255833) (lf 3326247)) (node (lf 118207768879251) (lf 1433759) (lf 1843297) (lf 3318163)) (node (lf 123155906789528) (lf 129206509478091) (lf 1630361895557480490) (lf 9663963152)) (node (lf 7315267629) (lf 132506252353741) (lf 8121131061) (lf 1425443))) (node (node (node (lf 113809185431687) (lf 136353267253326) (lf 113809185431687) (lf 113809185431687)) (lf 3825655849) (lf 1117015867118911640) (lf 3211577)) (node (lf 50029859676187) (lf 1745097) (lf 133056343859362) (lf 3211625)) (node (lf 1417385) (lf 7315628109) (lf 7584194605) (lf 86871619387416)) (node (lf 11879702671) (lf 102157552558725185994768402) (lf 7852630109) (lf 15435874339)))) (node (node (node (node (lf 1204359) (lf 16107552880) (lf 1204359) (lf 1204359)) (lf 32439284441139) (lf 6241820693) (lf 3514795)) (node (node (lf 3422773267) (lf 133055940280416) (lf 3422773267) (lf 3422773267)) (lf 1414163272303001642) (lf 53332555817037) (lf 3342661)) (node (lf 120409073868939) (lf 127007486173319) (lf 127008761233574) (lf 3539315)) (node (lf 3825541159) (lf 113813078204559) (lf 1085497268139327664) (lf 102265050841116))) (node (node (node (lf 11208351879) (lf 113262180548666) (lf 11208351879) (lf 11208351879)) (lf 6863008549520194945170) (lf 1540282755446358038) (lf 3473695)) (node (lf 47830433718291) (lf 4094124061) (lf 123709890863261) (lf 3408215)) (node (lf 1302671) (lf 15638077641) (lf 136904835915945) (lf 3441021)) (node (lf 129204361732267) (lf 53331750363153) (lf 133605898215603) (lf 102265185058846))) (node (node (node (lf 11476885643) (lf 15704342595) (lf 11476885643) (lf 11476885643)) (lf 31339772796951) (lf 16711950549) (lf 3326251)) (node (lf 118209782145171) (lf 21475328056) (lf 193520556818512) (lf 3473761)) (node (lf 319523) (lf 129206375243915) (lf 129207851638955) (lf 9664225296)) (node (lf 11611234445) (lf 132505178546321) (lf 134706483601589) (lf 12482723875))) (node (node (node (lf 113811198697611) (lf 126458199326806) (lf 113811198697611) (lf 113811198697611)) (lf 66524279136281) (lf 50033349713947) (lf 3473723)) (node (lf 50029859659795) (lf 47834058006599) (lf 893029) (lf 3391851)) (node (lf 1368103) (lf 13758980237) (lf 130307900154029) (lf 102264782405656)) (node (lf 11745419407) (lf 133605092925651) (lf 208914994790460) (lf 16107044899)))) (node (node (node (node (lf 1335443) (lf 12214362166) (lf 1335443) (lf 1335443)) (lf 63225878470707) (lf 16443416787) (lf 3178773)) (node (node (lf 14161191059) (lf 16107044965) (lf 14161191059) (lf 14161191059)) (lf 12550824107) (lf 6241869901) (lf 3162443)) (node (lf 1302559) (lf 1035945575462789254) (lf 62129454243881) (lf 3252619)) (node (lf 3288670217) (lf 114363102445710) (lf 1990771) (lf 119857237147676))) (node (node (node (lf 13356032135) (lf 12483076154) (lf 13356032135) (lf 13356032135)) (lf 7852171315) (lf 14430134423) (lf 3195173)) (node (lf 47830433718279) (lf 103916332548268) (lf 6510338127) (lf 3539287)) (node (lf 10671562897) (lf 58829174317131) (lf 1117020816129196200) (lf 3408255)) (node (lf 129204361715851) (lf 132505178595533) (lf 133605831098546) (lf 119857371365406))) (node (node (node (lf 17043571204107) (lf 117661569302606) (lf 17043571204107) (lf 17043571204107)) (lf 1396146674501730326) (lf 15101141145) (lf 3277107)) (node (lf 6715326495144419672198) (lf 581699) (lf 1843409) (lf 3162467)) (node (lf 1368227) (lf 129207314768011) (lf 129758144315562) (lf 123154966773776)) (node (lf 15906250925) (lf 1728595) (lf 206716307144808) (lf 13825064995))) (node (node (node (lf 6420178585566483398790) (lf 136353804124246) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8120639529) (lf 12765570287405265141786) (lf 3375425)) (node (lf 85232590831888008332066826) (lf 47834057990151) (lf 56631493189671) (lf 3244397)) (node (lf 10847144904496058220550) (lf 15906480269) (lf 1974385) (lf 119856968712216)) (node (lf 7583703085) (lf 133604958691475) (lf 3129438) (lf 16643981347)))) (node (node (node (node (lf 2617319431) (lf 123157516910646) (lf 2617319431) (lf 2617319431)) (lf 92487031301390908245950482) (lf 16443482325) (lf 3424537)) (node (node (lf 14161240211) (lf 133056342933606) (lf 14161240211) (lf 14161240211)) (lf 1548349) (lf 6510321693) (lf 3490127)) (node (lf 1288081172555055118) (lf 7047094345) (lf 66528037642281) (lf 3449251)) (node (lf 15637749927) (lf 53331750412361) (lf 63228563054643) (lf 128653330300956))) (node (node (node (lf 5033287691) (lf 133053390143546) (lf 5033287691) (lf 5033287691)) (lf 7852236853) (lf 16711868629) (lf 3326245)) (node (lf 30238650327047) (lf 1532079) (lf 6376087583) (lf 3473755)) (node (lf 15100780697) (lf 58829979607051) (lf 58830516477995) (lf 3539327)) (node (lf 3288703019) (lf 114912858284177) (lf 66528306159669) (lf 128653464518686))) (node (node (node (lf 43432789794827) (lf 126457662455886) (lf 43432789794827) (lf 43432789794827)) (lf 828762948696850582) (lf 1008923978503880856) (lf 3408183)) (node (lf 1253527) (lf 598083) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 368681) (lf 1679437) (lf 62129722712109) (lf 131951059927056)) (node (lf 11879702699) (lf 63228026216531) (lf 1693419988130267192) (lf 14630469667))) (node (node (node (lf 14027202705) (lf 128657491050586) (lf 14027202705) (lf 14027202705)) (lf 136901614297269) (lf 120960977617098) (lf 3506497)) (node (lf 120407060603027) (lf 118211393167559) (lf 1612345298024710182) (lf 3457393)) (node (lf 127005875364007) (lf 44535523139599) (lf 62129454063665) (lf 128653061865496)) (node (lf 11216124826914660876304) (lf 133605361344659) (lf 3227907) (lf 1425475))))) (node (node (node (node (node (lf 155655) (lf 1425509) (lf 155655) (lf 155655)) (lf 132503030800529) (lf 6241820755) (lf 3350935)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 33539064487963) (lf 120410617757850) (lf 3227973)) (node (lf 120407194820747) (lf 127007083520135) (lf 127558852821158) (lf 3391859)) (node (lf 8486322021408760414342) (lf 12322848423588720590862) (lf 132507057660081) (lf 10469269532))) (node (node (node (lf 4764917767) (lf 133053121708086) (lf 4764917767) (lf 4764917767)) (lf 133603213631667) (lf 47834326425623) (lf 3359007)) (node (node (lf 117108525703317) (lf 133057014022256) (lf 117108525703317) (lf 117108525703317)) (lf 33539064504349) (lf 123709890977949) (lf 3277139)) (node (lf 1302683) (lf 1646791) (lf 132506789404873) (lf 3375485)) (node (lf 58827831861259) (lf 62128917192781) (lf 134706483716307) (lf 10940039198))) (node (node (node (lf 10403045515) (lf 15033172035) (lf 10403045515) (lf 10403045515)) (lf 9002857885867424759956) (lf 16711868617) (lf 3162411)) (node (lf 118208171548823) (lf 102266796621982) (lf 1585320401457348688) (lf 3375457)) (node (lf 123155906789520) (lf 113813212455051) (lf 130307900334283) (lf 11678122000)) (node (lf 7315365933) (lf 123709085556881) (lf 112434528969722038816768052) (lf 1425571))) (node (node (node (lf 113810124972175) (lf 119861129461846) (lf 113810124972175) (lf 113810124972175)) (lf 3825655833) (lf 1794139) (lf 3359035)) (node (lf 50029725442059) (lf 1745101) (lf 133056612294818) (lf 3309929)) (node (lf 1482921) (lf 14027432139) (lf 110016382146554406048989228) (lf 10200834072)) (node (lf 11745452199) (lf 102158438002440724053245970) (lf 7852630077) (lf 15436374118)))) (node (node (node (node (lf 1335431) (lf 16241770610) (lf 1335431) (lf 1335431)) (lf 63225610018867) (lf 7852433429) (lf 3547567)) (node (node (lf 5570256915) (lf 136354475212896) (lf 5570256915) (lf 5570256915)) (lf 1414163272303001626) (lf 6510321755) (lf 3162439)) (node (lf 6862900449933387776138) (lf 127008023044231) (lf 1908841) (lf 3277173)) (node (lf 2751782921) (lf 114363102478534) (lf 132506990543024) (lf 10469531676))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 1540282755446259734) (lf 3490079)) (node (lf 17044108140551) (lf 499765) (lf 1008927826794610844) (lf 3424599)) (node (lf 10671595673) (lf 1908937) (lf 136905372803273) (lf 3539325)) (node (lf 129205167038635) (lf 62128917192721) (lf 134156727894226) (lf 10603749406))) (node (node (node (lf 13624369291) (lf 16107044931) (lf 13624369291) (lf 13624369291)) (lf 31339772698647) (lf 15101239449) (lf 3211569)) (node (lf 118208171532423) (lf 21475328048) (lf 193520556802128) (lf 3490145)) (node (lf 352291) (lf 129207314800843) (lf 129758144512202) (lf 113259361976336)) (node (lf 15906218155) (lf 132506252353681) (lf 134706416484532) (lf 12483584058))) (node (node (node (lf 113810124955783) (lf 128657222615126) (lf 113810124955783) (lf 113810124955783)) (lf 3825639449) (lf 12765570287955625001034) (lf 3506491)) (node (lf 32437673615371) (lf 56630151028807) (lf 958565) (lf 3441003)) (node (lf 56628540153895) (lf 14832771277) (lf 132507057627309) (lf 10201096216)) (node (lf 792729753094504590) (lf 118211795902611) (lf 208914994659388) (lf 16107462768)))) (node (node (node (node (lf 89070240874630) (lf 113261912113206) (lf 89070240874630) (lf 89070240874630)) (lf 63225610002451) (lf 14295916693) (lf 3277077)) (node (node (lf 10403111059) (lf 16241279077) (lf 10403111059) (lf 10403111059)) (lf 12550824091) (lf 6241869853) (lf 3342667)) (node (lf 17044242358287) (lf 1646665) (lf 66527500755017) (lf 3375481)) (node (lf 7046832169) (lf 113813011087502) (lf 64329148555347) (lf 123155772080156))) (node (node (node (lf 1138699) (lf 126456320278586) (lf 1138699) (lf 1138699)) (lf 4094107701) (lf 14430036119) (lf 3227941)) (node (lf 47832447000599) (lf 103916332548252) (lf 6510338079) (lf 3359067)) (node (lf 15100797081) (lf 58829979639883) (lf 1117024664621220008) (lf 3441023)) (node (lf 129205167022219) (lf 114912858316945) (lf 2007157) (lf 123155906297886))) (node (node (node (lf 17043571204103) (lf 119860592590926) (lf 17043571204103) (lf 17043571204103)) (lf 1396146124410372118) (lf 16711950489) (lf 3309875)) (node (lf 1253401) (lf 614467) (lf 1859683) (lf 3309923)) (node (lf 1400995) (lf 981897982156300426) (lf 129207784521898) (lf 9664503824)) (node (lf 15906349229) (lf 50033618231379) (lf 1693419988130267192) (lf 13825761358))) (node (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (lf 8120639513) (lf 121510733439179) (lf 3408193)) (node (lf 85232590957988797898440714) (lf 56630151012359) (lf 1612345848116297798) (lf 3285391)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 62129722695761) (lf 123155503644696)) (node (lf 3288670225) (lf 133605361377491) (lf 3162371) (lf 16644333688)))) (node (node (node (node (lf 1543626759) (lf 12214640694) (lf 1543626759) (lf 1543626759)) (lf 92487031319405306755432466) (lf 16443416725) (lf 3490073)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 4094124085) (lf 6241755165) (lf 3539279)) (node (lf 1288081172555022350) (lf 5436416009) (lf 108807456308923179341512744) (lf 3506553)) (node (lf 12416589993) (lf 62127843434569) (lf 1666395641519816786) (lf 131951865233436))) (node (node (node (lf 2885902347) (lf 136351925076026) (lf 2885902347) (lf 2885902347)) (lf 12416622771) (lf 14430150809) (lf 3162407)) (node (lf 47830836371463) (lf 1532063) (lf 6376054863) (lf 3490139)) (node (lf 15100780689) (lf 99739700883462732043010058) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 4094009387) (lf 132506252353743) (lf 7852679253) (lf 131951999451166))) (node (node (node (lf 43432789794823) (lf 128656685744206) (lf 43432789794823) (lf 43432789794823)) (lf 1515577) (lf 1117015867253227672) (lf 3424567)) (node (lf 1515673) (lf 630857) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 10773348927599370633250) (lf 5436448843) (lf 7315742797) (lf 133050571571216)) (node (lf 97318524510351) (lf 50033618214931) (lf 16712114409) (lf 14631067738))) (node (node (node (lf 7674638247921714299016) (lf 131956025983066) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 136901614280857) (lf 990912328639266970) (lf 3522881)) (node (lf 102814874558603) (lf 127007486189767) (lf 128108608643271) (lf 3482023)) (node (lf 127005338427527) (lf 44535523106831) (lf 1657386792527921232) (lf 131951596797976)) (node (lf 132503030849709) (lf 981902380739747986) (lf 3260675) (lf 13825851470))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436464230) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 797232803100295312) (lf 7852433491) (lf 3449251)) (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 33539064422427) (lf 1810525) (lf 3260741)) (node (lf 120409073901723) (lf 127008023109831) (lf 1044962122311188646) (lf 3424627)) (node (lf 1384489) (lf 12322848423038629232654) (lf 132506990739664) (lf 11678220316))) (node (node (node (lf 13355786375) (lf 136351656640566) (lf 13355786375) (lf 13355786375)) (lf 133602945163411) (lf 1540282755446358086) (lf 3408159)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 4094124085) (lf 121510733455517) (lf 3342675)) (node (lf 10671546511) (lf 15638012103) (lf 132506789404841) (lf 3391869)) (node (lf 10994520700901422022666) (lf 53331750395921) (lf 134706483716275) (lf 11678236702))) (node (node (node (lf 11476787339) (lf 827459) (lf 11476787339) (lf 11476787339)) (lf 1499191) (lf 14430052505) (lf 3244331)) (node (lf 118207768879239) (lf 4094107697) (lf 193520556818524) (lf 3408225)) (node (lf 123155906756752) (lf 129207314784459) (lf 130307900334251) (lf 100065222246416)) (node (lf 11879686315) (lf 132505178579089) (lf 136905641320661) (lf 12214255651))) (node (node (node (lf 113811198713999) (lf 123159664394326) (lf 113811198713999) (lf 113811198713999)) (lf 8120639543) (lf 51133398278219) (lf 3391803)) (node (lf 50031738724379) (lf 14228750536) (lf 827491) (lf 3342697)) (node (lf 1482925) (lf 14832738507) (lf 132507057873101) (lf 11678187544)) (node (lf 96218744414351) (lf 102158438020455122562727954) (lf 7852499005) (lf 15704342563)))) (node (node (node (node (lf 1204363) (lf 16644423800) (lf 1204363) (lf 1204363)) (lf 63225878454323) (lf 1745107) (lf 3383707)) (node (node (lf 5570453523) (lf 15435874405) (lf 5570453523) (lf 5570453523)) (lf 1414163272302936090) (lf 53332555816989) (lf 3293511)) (node (lf 1286173) (lf 963883583378350214) (lf 66528037642343) (lf 3309941)) (node (lf 7046766631) (lf 936862535504150670) (lf 132506722107568) (lf 113260167282716))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 3825639475) (lf 12617996332616565440534) (lf 3522847)) (node (lf 30238650343447) (lf 499757) (lf 6510338139) (lf 3473751)) (node (lf 10671595665) (lf 1663051) (lf 136905372803241) (lf 3359103)) (node (lf 129204227498123) (lf 101553901283135817486237712) (lf 134156727894194) (lf 113260301500446))) (node (node (node (lf 13624500363) (lf 16241279043) (lf 13624500363) (lf 13624500363)) (lf 1396146674501828646) (lf 16711852185) (lf 3244337)) (node (lf 118209782210711) (lf 21475295280) (lf 1843421) (lf 3514795)) (node (lf 417827) (lf 120410416439435) (lf 129758144512170) (lf 117657408552976)) (node (lf 12685025453) (lf 8265082710607389065360) (lf 136355885252788) (lf 548899))) (node (node (node (lf 113811198697607) (lf 131955757547606) (lf 113811198697607) (lf 113811198697607)) (lf 8120639541) (lf 12765570287955625000986) (lf 3522875)) (node (lf 50029859659787) (lf 56630687899719) (lf 1892455) (lf 3457387)) (node (lf 56628540137479) (lf 15906513101) (lf 130307833036972) (lf 113259898847256)) (node (lf 1450033) (lf 133605361361107) (lf 208914457788476) (lf 16241279011)))) (node (node (node (node (lf 1105927) (lf 117659958689846) (lf 1105927) (lf 1105927)) (lf 63225878437907) (lf 1810645) (lf 3211543)) (node (node (lf 12013723795) (lf 16643981413) (lf 12013723795) (lf 12013723795)) (lf 12550758555) (lf 6510321749) (lf 3359055)) (node (lf 52228882915351) (lf 5436416071) (lf 66527500754985) (lf 3408249)) (node (lf 7046897705) (lf 1712209) (lf 64329148555315) (lf 10469810204))) (node (node (node (lf 1812062219) (lf 128655343566906) (lf 1812062219) (lf 1812062219)) (lf 7852204085) (lf 118211594469526) (lf 3260709)) (node (lf 30238650327059) (lf 103916332482716) (lf 6376087639) (lf 3391835)) (node (lf 15100797073) (lf 50033081278475) (lf 1925227) (lf 3473791)) (node (lf 6862972516324592599178) (lf 123709085573321) (lf 8121131123) (lf 10604027934))) (node (node (node (lf 43431850270727) (lf 123159127523406) (lf 43431850270727) (lf 43431850270727)) (lf 12282388647) (lf 16711753881) (lf 3326259)) (node (lf 1261038683667218452) (lf 680003) (lf 63229100089443) (lf 3342691)) (node (lf 1466531) (lf 1053955576194228362) (lf 1941613) (lf 126453501706256)) (node (lf 15906218125) (lf 63227757764691) (lf 206716307144760) (lf 14362001443))) (node (node (node (lf 44533509398537) (lf 14630559834) (lf 44533509398537) (lf 44533509398537)) (lf 66524279021593) (lf 121510733373595) (lf 3440961)) (node (lf 120407194837147) (lf 56630687883271) (lf 1612345848116297766) (lf 3375473)) (node (lf 127005875314855) (lf 1695823) (lf 62129722695729) (lf 10201374744)) (node (lf 7583703081) (lf 120410953375891) (lf 3187075) (lf 12215238710)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 133602945179827) (lf 1761367) (lf 3522841)) (node (node (lf 7748434236364146507923) (lf 131957099724906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094124077) (lf 105180088500219139439820828) (lf 3244369)) (node (lf 10551960965571011592206) (lf 7047028745) (lf 108807751456828358694338600) (lf 3539321)) (node (lf 15637815465) (lf 62128917192783) (lf 1666395641519816754) (lf 133051376877596))) (node (node (node (lf 5033385995) (lf 13825065027) (lf 5033385995) (lf 5033385995)) (lf 16443154611) (lf 15101255881) (lf 3260711)) (node (lf 47832447049751) (lf 1499311) (lf 6376054815) (lf 3539291)) (node (lf 15100747921) (lf 99740291179273090748661770) (lf 1630362445917470762) (lf 85771570872336)) (node (lf 7315234859) (lf 123709085573265) (lf 7852679221) (lf 133051511095326))) (node (node (node (lf 9961593089371192508422) (lf 131955220676686) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3825655861) (lf 1117010369560772760) (lf 3506487)) (node (lf 1269787) (lf 11953940565911115726914) (lf 133606435250403) (lf 3506535)) (node (lf 1417379) (lf 6241755211) (lf 7315742765) (lf 136349106503696)) (node (lf 11879702695) (lf 63227757748243) (lf 16712114361) (lf 15033172003))) (node (node (node (lf 1204243) (lf 133055537627226) (lf 1204243) (lf 1204243)) (lf 136901614182553) (lf 120960977617050) (lf 3547567)) (node (lf 120407060603019) (lf 113812943986823) (lf 128108608413863) (lf 3506545)) (node (lf 127005875298439) (lf 12322848423588720623686) (lf 1657386792527921200) (lf 133051108442136)) (node (lf 132503030849705) (lf 1089988771796639890) (lf 3285391) (lf 14362722390))))) (node (node (node (node (node (lf 1138823) (lf 15704899690) (lf 1138823) (lf 1138823)) (lf 1466419) (lf 7852499029) (lf 3482023)) (node (node (lf 5570224147) (lf 131956428636256) (lf 5570224147) (lf 5570224147)) (lf 32439015923739) (lf 53332555817045) (lf 3293509)) (node (lf 120409073868947) (lf 118211393151111) (lf 127558852591782) (lf 3506547)) (node (lf 3288670247) (lf 114912858300615) (lf 132506990739632) (lf 100066027552796))) (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (lf 133603213598867) (lf 12617996332616565440534) (lf 3440927)) (node (node (lf 17044108140563) (lf 136355683172466) (lf 17044108140563) (lf 17044108140563)) (lf 4094124077) (lf 121510733389981) (lf 3359063)) (node (lf 1302679) (lf 1712329) (lf 136904835915977) (lf 3416479)) (node (lf 10994736873683535806474) (lf 62128917192777) (lf 134706483585203) (lf 100066161770526))) (node (node (node (lf 13624270987) (lf 15435874371) (lf 13624270987) (lf 13624270987)) (lf 31339772796967) (lf 16711868569) (lf 3309867)) (node (lf 118208171532435) (lf 175925887434800) (lf 1585320401457348688) (lf 3440993)) (node (lf 1335331) (lf 120410282221707) (lf 130307900137643) (lf 102264245534736)) (node (lf 12684992683) (lf 132506252353737) (lf 136905641320629) (lf 12215148598))) (node (node (node (lf 113810124955787) (lf 14362124374) (lf 113810124955787) (lf 113810124955787)) (lf 66524279136297) (lf 51133398278171) (lf 3440955)) (node (lf 32437673615379) (lf 1630279) (lf 860261) (lf 3359083)) (node (lf 98967590600866) (lf 15906480331) (lf 132507057873069) (lf 100065759117336)) (node (lf 11745452175) (lf 120410953392339) (lf 208914994790492) (lf 15704809578)))) (node (node (node (node (lf 1335435) (lf 102266795671606) (lf 1335435) (lf 1335435)) (lf 32439284424723) (lf 14832804051) (lf 3244303)) (node (node (lf 12013707411) (lf 15704342629) (lf 12013707411) (lf 12013707411)) (lf 1414162721943142426) (lf 6241869909) (lf 3424585)) (node (lf 8117414155484147122316) (lf 1035941177416278150) (lf 62129454243913) (lf 3342709)) (node (lf 3825606697) (lf 114363102478478) (lf 1085497268139327664) (lf 117658213859356))) (node (node (node (lf 13355901063) (lf 123157785346106) (lf 13355901063) (lf 13355901063)) (lf 4094074931) (lf 14430134471) (lf 3178789)) (node (lf 47830836387863) (lf 499741) (lf 6510338135) (lf 3490135)) (node (lf 15100797085) (lf 50033081294923) (lf 1080992019110232232) (lf 3383707)) (node (lf 129205167055019) (lf 123709085573325) (lf 134156727763122) (lf 117658348077086))) (node (node (node (lf 1171471) (lf 16643981379) (lf 1171471) (lf 1171471)) (lf 1396146674501828630) (lf 16711950537) (lf 3162419)) (node (lf 118209782145159) (lf 175925887434800) (lf 15101305041) (lf 3539297)) (node (lf 811043) (lf 129206509461643) (lf 1062978719843958954) (lf 119856431841296)) (node (lf 11879686285) (lf 8855446076609772716176) (lf 2039929) (lf 1335363))) (node (node (node (lf 113811198828687) (lf 133055269191766) (lf 113811198828687) (lf 113811198828687)) (lf 3825541145) (lf 12765570287955624935450) (lf 3350935)) (node (lf 50031738740763) (lf 56630687948871) (lf 57731273482279) (lf 3539307)) (node (lf 10846928731713944436742) (lf 15906611405) (lf 131957301805228) (lf 117657945423896)) (node (lf 3288702993) (lf 120410819158163) (lf 1711431637323710524) (lf 16241680498)))) (node (node (node (node (lf 1006706695) (lf 119858981978166) (lf 1006706695) (lf 1006706695)) (lf 92484965266054652776169490) (lf 2007253) (lf 3375385)) (node (node (lf 12013756563) (lf 131956831289446) (lf 12013756563) (lf 12013756563)) (lf 102816351084699) (lf 6510321741) (lf 3457359)) (node (lf 1288081172555055126) (lf 7047028807) (lf 66528037642313) (lf 3424633)) (node (lf 11879653543) (lf 53331750412365) (lf 64329148424243) (lf 126454307012636))) (node (node (node (lf 2885804043) (lf 131953878499386) (lf 2885804043) (lf 2885804043)) (lf 4094074901) (lf 15101255893) (lf 3309861)) (node (lf 47830836371475) (lf 1532087) (lf 6376087631) (lf 3440987)) (node (lf 10537345169) (lf 58829174300683) (lf 59930564976683) (lf 3506559)) (node (lf 8633913990596238000266) (lf 132505178595529) (lf 66528306159701) (lf 126454441230366))) (node (node (node (lf 43432789811215) (lf 13825253454) (lf 43432789811215) (lf 43432789811215)) (lf 12282388631) (lf 1117015867253227720) (lf 3359031)) (node (lf 1261038683667218440) (lf 811075) (lf 106993846205060452603936802) (lf 3359079)) (node (lf 1859747) (lf 1053962173263995018) (lf 7584194667) (lf 128652524994576)) (node (lf 97318524510375) (lf 63228026200147) (lf 206716307046456) (lf 14362632278))) (node (node (node (lf 11879456911) (lf 126458467762266) (lf 11879456911) (lf 11879456911)) (lf 94300641405253634983526424) (lf 120410684874907) (lf 3473729)) (node (lf 102814874558611) (lf 98531217785703672605851654) (lf 1612345848116068390) (lf 3441009)) (node (lf 127004935774343) (lf 44535523139655) (lf 62129722499121) (lf 126454038577176)) (node (lf 7583703057) (lf 133605092909203) (lf 3195139) (lf 12483674170)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 133603213615283) (lf 52232641470535) (lf 3244315)) (node (node (lf 10182981059645553156114) (lf 133056611369066) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 4094124061) (lf 123709890978005) (lf 3260753)) (node (lf 10671579287) (lf 12101532530700077023240) (lf 108807751488355205353373736) (lf 3187075)) (node (lf 1400875) (lf 53331750412305) (lf 1666395641519685682) (lf 136349911810076))) (node (node (node (lf 5033517067) (lf 14362001475) (lf 5033517067) (lf 5033517067)) (lf 12685090997) (lf 16711950551) (lf 3309863)) (node (lf 84023517546404981246148614) (lf 1499295) (lf 6375989279) (lf 3342685)) (node (lf 86871888822416) (lf 120410416455883) (lf 1630362445917274154) (lf 86871082516496)) (node (lf 4094042157) (lf 132505178595473) (lf 8121131093) (lf 136350046027806))) (node (node (node (lf 113809185431691) (lf 133054732320846) (lf 113809185431691) (lf 113809185431691)) (lf 31339772813337) (lf 1117015867253129368) (lf 3522871)) (node (lf 32437673631771) (lf 1679561) (lf 128658297348258) (lf 3178857)) (node (lf 1482915) (lf 6241787981) (lf 7584194637) (lf 85772107743256)) (node (lf 97318524477583) (lf 63228026183699) (lf 136905574121656) (lf 15033720928))) (node (node (node (lf 1812111379) (lf 136354072559706) (lf 1812111379) (lf 1812111379)) (lf 833265998702641304) (lf 120960977551514) (lf 3178821)) (node (lf 120409073885339) (lf 127008023060679) (lf 127008828350631) (lf 3539313)) (node (lf 6715398561535624495238) (lf 100948774286038799349235726) (lf 1657386792527724592) (lf 136349643374616)) (node (lf 132503030849681) (lf 1089990970819895442) (lf 3293443) (lf 14631157850))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf2454c1f70e85 0x13d2455c39d0962 0xb92456c149029e 0xc841c748af864e) (w 0x1cbc36b48b18726 0x22d639786229167 0x22e608b88b78ce2 0x45a45dc8b70595)) (q (w 0x11403848bd81de 0x23061d9838e917f 0x182c33d48c380ca 0xb3430486788cf7) (w 0x1c6438b48c58c56 0x174c464c675118f 0x1c6437b48cb859a 0x7dc16648cd8e2e))) (q (q (w 0x2346077882e919f 0xb92469c4dd0a01 0x1c643634445888a 0x132438bc71711ab) (w 0x236625984c891af 0x20ca46dc50d0ba1 0x1b0a46ec87701de 0x1cdc2f848df916a)) (q (w 0x18ac471c60911c3 0x17c2473c11b11cb 0x1c4c474c60d0e5a 0x23b6397871291d7) (w 0x2362477c72f0d85 0x1cbc39648f191be 0x23d62f886c311e7 0x22cc38948f78992)))) (q (q (q (w 0x143446d84f311f3 0x23f6397866291f7 0x56c34386c10c6d 0x23ac2ea48ff85ba) (w 0x240e30386da9203 0x23c408b490589f2 0x23ce479871291e3 0x195a483c8eb11b5)) (q (w 0xd2c23c48ed91da 0x242e0cc85329213 0x22ba486c3f308f1 0x243e1c888af86c6) (w 0xb92488c72f0de9 0x18b2489c3b30772 0x245e08c89158c16 0x1e6a48cc2e70725))) (q (q (w 0xb9c212491b853e 0xb2414f8790923b 0x1e940d787a8923f 0x24861d584c8835f) (w 0xe4a491c0ef0231 0x12cc3d8490f921e 0x12e43d94925895a 0x4a492c92510e6)) (q (w 0x193a493c155044e 0x864317864f8e3e 0x994126492982b6 0xb1e15082c69257) (w 0xc8418783b105c9 0x24be056811a925b 0x19c211dc23b0451 0xb24144893191fa))))) (q (q (q (q (w 0x103445749338542 0xb2c45b811a926b 0x1c9439386c4926f 0x1eca49dc4c71273) (w 0x1f5c009493d8272 0x25063068722927f 0x19e44a1c6cd0d95 0x251e37d8696928b)) (q (w 0x196a34cc6cd0d31 0x250431146058c0a 0x196e46f84c68c47 0x252639287270ce5) (w 0x12d43d8494b8596 0x3e407e8012929b 0x254639786b2929f 0x182433549538d86))) (q (q (w 0x255e393866492ab 0x255435d49598c4a 0x1f2c4a7882c92ab 0x1f6e3ed801292b7) (w 0x256c07f80f701f6 0x3ee4a8872281ef 0x4a4adc7df0025 0x180c34447cb8f96)) (q (w 0x257e1da82e492bb 0x257a4b0c3050715 0x1ccc2f8495f8942 0x259619f847e92c7) (w 0x218a222c43b0889 0x20024b3c4b70976 0xb924b4c7fd095e 0x12f4428496b875e)))) (q (q (q (w 0x12ec3d7496d8f5a 0x4a4b6c96d097e 0x195a4b7c1010206 0x23b412849718e5e) (w 0x25d646485d492e7 0xa2a4bbc9710ce1 0x182432e4979840e 0x25f6315825112f7)) (q (w 0x189c4bfc7190d55 0x1a9a4c1c42b1303 0x261e38989858e5e 0x19c24c4c6050c4d) (w 0x2636165898b91d2 0x21c23e3c7c70025 0x1eda4c7c81504ca 0x2614361499189f2))) (q (q (w 0x2656263842b1327 0x18aa4cbc7270e49 0x198c14546098c12 0x222a4ccc6710c1a) (w 0x18c24cdc81904ca 0x19860ad86610e42 0x18d410d85fd0ca1 0x1f5e3eb81668bfb)) (q (w 0x18e24cec67f05b9 0x1eca301c15b0c06 0x131a31cc4bd095e 0x24e4265499f91ea) (w 0x268602480129273 0x131a4d1c4dd0a99 0x1cbc34a49a5895e 0x1ad24d4c6c3134f)))))) (q (q (q (q (q (w 0xbe41c849ab8e4e 0x26be4a38628935b 0x148443449b18706 0x12f43fe49b390da) (w 0x11c03849b58f4a 0x46a4dbc3910716 0x26e63d287fd1306 0x26ee3fd84bf0f49)) (q (w 0x218a4a6c94d0f5d 0x25364a684bd0972 0x141a4dec34d08f1 0xabc4c649bf82f2) (w 0x270e15787849383 0x27163df84b910fd 0x271e3df84bf10c1 0x27263df84bd10e1))) (q (q (w 0x9da4e5c8c50235 0x4a13bc8950cc2 0x1f4c00946618f86 0x219425987ae8fa7) (w 0x12cc3db49cd8c72 0x13543dc49cf9106 0x22124e9c7bd13a3 0x12cc44489d589aa)) (q (w 0x12cc3d149d793a6 0x15a42a747df8fbe 0x6022a7c3410352 0x6642c6418182a2) (w 0xca429849d9832e 0x1cda4edc58b0b0e 0x18ae31587378d9a 0x2776193832b0b19)))) (q (q (q (w 0xe4c1938363079d 0x181c37c49df8722 0x12c2a884e293c3 0x1e4c249887293c7) (w 0x279e1b6856e93cb 0x27a617082e3079d 0x1c4c4f5c72f0dcd 0x15ec46685d693db)) (q (w 0x27be1848390919b 0x1b9a382c7190e09 0x1cbc38046e79222 0x27c64a482c89223) (w 0x27ac39149f38bd6 0x27de48886f493eb 0x196638187270cb1 0x132a4a0c9410e01))) (q (q (w 0x1c4c2eb44cb8e2e 0xe541c849f98c1a 0x155c28688cc93f7 0x27f64cb8714919b) (w 0xb224ffc6710591 0x1c7c2f949999332 0x56c002862f1403 0x16de2db85d49407)) (q (w 0x1c0a502c5b50f7d 0x244438947038e4e 0x167432c824e940f 0x183438985d48cb3) (w 0x23b42ea47018e02 0x1c042cf8421049e 0x17d42f980048843 0x17d619083108be7))))) (q (q (q (q (w 0x81c3068657049d 0x23b42eb4a098e26 0x17d41c74a0b84a2 0x9943bf45f58726) (w 0x24c41464a0d84c6 0x9943fa4a0f8592 0x284e082847c9423 0x19b250ac3b705c9)) (q (w 0x16d42f5460b8c16 0x126415485ea942f 0x286e13485d49433 0x55c27044cb8996) (w 0x287647e872289c3 0x12c2a94a1f8516 0x15542f44a218092 0x28961a583929447))) (q (q (w 0x289e02280470aa5 0x108610885b50841 0x19da514c50d0bad 0x12cc3d646078c0e) (w 0x12fc3d94a2b8962 0xd2c515ca2b10aa 0xa7c4cc4a2d924a 0x181e30386f89333)) (q (w 0x2662517c57f059a 0x12cc3b94a318422 0x12cc3d34a338ec2 0x8442d04a359032) (w 0x1f7e3ef8012946f 0x25de1648977049d 0x56c350871f0c5d 0x200425987a49473)))) (q (q (q (w 0x28f6083847c9477 0x28fe44284b30f71 0xa2a376c6fb0dd9 0x1c9c3744a418422) (w 0x290e26a85408dd3 0x1a82522c60b0511 0x291e33f86a18e3e 0x1a42524c50b09e5)) (q (w 0xcec33f86918e3e 0x127c4af4a4b85ba 0x1ac037866092bf 0x29361a5848280d7) (w 0x2022527c50b0bad 0x155c2f64a519152 0x29564c286f494a7 0x1bd452bc5570afd))) (q (q (w 0xbe421b82e494b3 0x10341724a5b886a 0x297e1f9848294bb 0xe4a530c7190db1) (w 0x10c1c74a63860a 0x299e25082e494cb 0x10d2534c4a108f1 0xb92535c02d0062)) (q (w 0xdac1938a6d882a 0x29c6037838e94df 0x1752539c2f90715 0x195c30687130b6a) (w 0x29de1b2847c94eb 0x16142c5819d0a61 0x10dc21e82e494f3 0x29f6183843494f7))))))) (q (q (q (q (q (q (w 0xb9453fc41508f9 0x2a0e22782e49503 0x299a542c0631151 0x4a41c74a67893e) (w 0x25ae1da896a950f 0x17b2544c3bb0715 0x15fa545c60d0e46 0x19fa306c60d0dea)) (q (w 0x280616e80051402 0x2a36104820f1405 0x2a3e43084b710fd 0x204a548c3c705c9) (w 0x2142549c817096e 0x259e4b38853096a 0x1ff254ac40d08f1 0xa2a54bc7fb0976))) (q (q (w 0x12d43ff4a998c16 0x98c3b24a9b8ffa 0x12c44004a9d8fea 0xc8c1864a9f8ff6) (w 0x2a8e36686fc9543 0x11f4552c4190b55 0xd2c1c54aa787da 0xbbc3fd896b1553)) (q (w 0x2aae17384dd100a 0x56a556c3230869 0x237c26245fd8bfa 0x11e406e8485022e) (w 0x120a557c3f314be 0x2bc08b4a7794ee 0xaa41464ab1897a 0x13fe27f84e09567)))) (q (q (q (w 0x46255ac7270c49 0x2ade150828b12b2 0x131255cc5b51201 0x26ac39848f591ea) (w 0x2af62f8846b1577 0x280255fc4ad0916 0x16aa197c32f066a 0x12c1aa433589ba)) (q (w 0x46a1aac47d08f2 0xb22560c24f1312 0x25d41644ac3855e 0x2b161b7856c92eb) (w 0x2b1e2358a8b0d65 0x1632564c5570a75 0x264c2644acb8a42 0x1ad2567c42b159b))) (q (q (w 0x11bc45e8ab5956a 0xf4c5004ad181de 0x1cd42f84ad387b6 0x1b6c56bc6fb15ab) (w 0x114422582e495b3 0x2b76285858c95b7 0xb342eb8adf83da 0x11245414ae184e6)) (q (w 0x2a461e08a909507 0x2b8e19980e108dd 0x16342c281d11589 0x238e47186ba958b) (w 0xe7c08c88df0991 0x37c08b4ae580ae 0x2ba6182843495cf 0x26da575c48b08dd))))) (q (q (q (q (w 0x29924dbc3910052 0x254c2624a658096 0x18ac08c495388da 0x19bc349462b8be2) (w 0x2bb6002833d0c02 0x2bbe3b282730bad 0x15ea551caa30d95 0x16ba578c50f074e)) (q (w 0x26a41be4af3840e 0x25ec3574af58992 0x239408b497b849e 0xe044d7811a95ef) (w 0x1d0c02b88e695f3 0x26264c4824e95f7 0x235635588d50989 0x2bf621489810235))) (q (q (w 0x45a57fc39d0af5 0x2c0605e89839306 0x1322581c5250a05 0x122c47a4b058732) (w 0x2c260778af6960f 0x124c14c810f0f09 0x1aba585c5e70bd2 0x10ac39bc5f10e6e)) (q (w 0x1312587c2ef161b 0x179c39287270d8a 0x1cc42f84b118916 0x2c5624c88f49627) (w 0x2c5e3d28b090fed 0x15ea58cc5b31621 0x1cc2551c4c51546 0x17c4398c7250e4e)))) (q (q (q (w 0xb7258ec5e71637 0x19bc1cb86898d12 0x5bc197864106fa 0x13e41ed85150a26) (w 0x1b6434b842509e6 0x134c38c86fb0d56 0x17c42d587330e6a 0x200c3e087f91632)) (q (w 0x17a258fc2ef0802 0x2c0a590c72f0e46 0x2c0e0b3856f02ee 0x2c5a591c0310a05) (w 0x11c258bc7a50972 0x254c2448aed11c6 0x180433786a507c6 0x2c5c05580a7000a))) (q (q (w 0x1f043fc843b0eca 0x12b420e84010a6a 0xafc3fb87a501de 0x13ca019c03306ea) (w 0x20242868ad995b2 0x2c5e12b8a5a95db 0x4c58b80331001 0x105c2d782250446)) (q (w 0xce17185910f86 0x143427988f90bad 0x195a47cc8051012 0x2b412784c511de) (w 0x23be4a485ec8caf 0xaec3fb82a10592 0x155424586570f4a 0x1d9413484ad040e)))))) (q (q (q (q (q (w 0x105c2d787f50876 0x2bb657688048caf 0xcc21c86571019 0x29ec40040338ffe) (w 0x2002019c2e30066 0x2c5e2248657960e 0xaec592c2a10fed 0x2f408d4b278f4a)) (q (w 0x15ec56b86f89653 0x2a24404850d1657 0x2c5c4068b071002 0x2a6c188838b072a) (w 0x1ffc40285550066 0x2c5e25b8b068067 0x2cb61718a7b1002 0x2c5e58b84491001))) (q (q (w 0x2c32597c6cd0d5d 0xa845454b31817a 0xaec2f887f70e5a 0x1fd45988a8b8f4a) (w 0x1554177848b096e 0x2ec02d811c9667 0x1e940778b1f11ca 0x4763fb8555096e)) (q (w 0x2c7e2f887310bd9 0x91411182bf0239 0x12dc58c85af1666 0x6cc493411d8aaa) (w 0x203408e87fc9633 0x4bc2498784823b 0x155459887a51516 0x1fd43fd82ef096e)))) (q (q (q (w 0xa845904b33900a 0xadc3fb85f10e5a 0x1fec25b85550b66 0xa8454c4b218ffe) (w 0x17c43d2873901de 0x88c54cc7f7057e 0x2cde2d78207166b 0x200425b8b331642)) (q (w 0x2cb43fe8b17023a 0x20143ff80330ff6 0x4762698ad88067 0x2c5e114800d0369) (w 0x17c4147860b0e71 0x2cb609987a49643 0xaa41458a1d0bd9 0x25c00981090fee))) (q (q (w 0x253c3c280dd040e 0x121420c85af0f86 0x1554019848308f2 0x253e48388088067) (w 0x16aa59cc7271625 0x2cf62a18b3b882e 0x19ec56140338066 0x19f432f4b3f8d9e)) (q (w 0x17c412787390cbf 0x2d0e05982691683 0x12b41718a7b0cad 0x195e1718a7b1002) (w 0x195c54d8417166d 0xac1c54b378ffe 0xe544cf4b45871e 0x2944306872c968f))))) (q (q (q (q (w 0xeec1de88090be2 0x2ccc2aa8b45072a 0x2a6c59b8b071002 0xcc3ff86570ffa) (w 0xc1c01383928067 0x1cc42f4460d94fa 0x2cf401946578be2 0x1cc6154828a8067)) (q (w 0xcc599c41508f1 0xeec5a24033967a 0x2cf614b81b4966f 0xcc5a4c4dd1675) (w 0x2d2e03187a48067 0x1fec5a6c39d133d 0xe2c5a28310969f 0x122c25688f496a3))) (q (q (w 0x11458c81b496a7 0x12e454287a496ab 0x1bd439a857d0be2 0x1b5c36d872f0df6) (w 0x10fc406850d09e6 0x1f0c5aa855309a6 0x203236bc8051012 0x16cc269843f11f6)) (q (w 0xb9c36b85af0b62 0xe2c1c78b4516a2 0x2c3236bc8051012 0x2cd436dc7f50166) (w 0x114c3fe876505de 0x81c25b8805087e 0x1c4c50885d6950b 0x14342f8872d0e5e)))) (q (q (q (w 0x81c542880d166a 0x1fec25b88051012 0x15a45a988010dae 0xb941b3856506da) (w 0x22f2542c5550066 0x1fdc3d2862d015e 0x1ce415b82bf0cfa 0xbbc3b285f10db6)) (q (w 0x12dc21f87fd08a6 0x18b4483880c8c5b 0x12dc54285af0b66 0xd9c2aa86d70ff6) (w 0x2014404856906da 0x200401982e50aca 0x2bc58646d796a6 0x2cf236dc4530eca))) (q (q (w 0x11e43ff4a858092 0xb941b783670dae 0x2c6458b46d78066 0x1404281803102ea) (w 0x8f40b385cd0a52 0x13742d585b10aa6 0xb941b385690dae 0x131a019c7c30066)) (q (w 0x1cbc3a186c30756 0x17c4009872d00be 0xe3c5a28b5107ee 0xcc5a788090f86) (w 0x24ec2f646d79012 0xdb424586d69277 0x20040198a5d095a 0x15ec52a84248daf)))))))) (q (q (q (q (q (q (q (w 0x1bec36484c894ab 0x1b261ca857b0df2 0x1b5c37cc56514b9 0xd9c52e46d78066) (w 0x109236bc0330dae 0x2b361ce84af159a 0x2b32586c0bd022d 0xd9c5a887fb05de)) (q (w 0x1ff4402836d1012 0x15941e8880107e6 0x1b5c3ff83ed05ca 0x1cdc21246d78066) (w 0x2a5c58bc2ef159b 0xd9c1b68b510ff6 0x10fc3fe83d11506 0x2cf640280330dae))) (q (q (w 0x27e25a7c42f0715 0x1d942f8872d04e6 0x2d3c3fd84b70882 0x202428683f30ffe) (w 0x1c7c33f49f9900a 0x136c33fc2dd0da2 0x236c279839b0b7e 0x1bd438986dd0af6)) (q (w 0x1a9c357872f0d9a 0x2a5c177850d084a 0x27e43fe8b510ff6 0x1fe41ac836706da) (w 0x14d42c888030f82 0x1b5c01983d10aaa 0x201459e880d1012 0xcc37c803314ba)))) (q (q (q (w 0x1abe360870c8737 0x59a368c50d09e5 0x10442e382e50ad2 0x340da85528daf) (w 0xb941fd83670ad2 0x14a40ba850293f3 0x171c10e85ac967b 0x2c462568b1096af)) (q (w 0x1ffc1fc89a108fd 0x140c2a981771622 0xb94294836706de 0x1f0c2d984110dae) (w 0xe6c26e80330aaa 0x142c217850082ef 0x25843fd839d1546 0xb941fd836706da))) (q (q (w 0x5dc2d6809b0aaa 0x2686019839b09ba 0xbdc2e186af0d19 0xe741d382390046) (w 0x130c2f384250852 0x1c9c36187230d52 0x2b1c35986b50e5e 0x72c2a9832d08d6)) (q (w 0x10041f4856f0ffa 0x12b424589a105c6 0x164440187f908c6 0x13b401983d10aaa) (w 0x173c404839b09ba 0x154c542847e8d1b 0xb941b3836f0ad2 0x1ffc357c4dd07da))))) (q (q (q (q (w 0x13740bb868d0b5a 0x5de3e180330736 0xe3c05e804f1371 0x1fd418687a505ce) (w 0xdb400482bb0a02 0x27e42948b3d06ce 0x104436b82e507f6 0x118c1cd84dd0f86)) (q (w 0xcc21f87fd096a 0x1ad620683fa8d1b 0x118c34685ad0136 0x200421f839b09ba) (w 0x6d20bbc03302ee 0x154c23f8049052a 0xb941b3836f0ad2 0x1f0c0bb87ff07da))) (q (q (w 0x5de1cd84dd0066 0xc32341c68305b9 0x140c0188013069e 0x72c29985530a02) (w 0xc4186468d82c2 0x268628086d78a06 0x14224fcc3090a11 0x2c2a485c5011216)) (q (w 0x26c04885ad0b66 0xfec1b783710132 0x1374019855505ca 0x1992542c4630736) (w 0x2b1e14686659672 0x1092585c42f0065 0x1c9639287270d52 0xb9c01983d1150a)))) (q (q (q (w 0x2c2c2318a9b0ffa 0x5dc1cd84dd1216 0xfc4346856e8e4f 0xcc3e1872705c6) (w 0xe6c26e890b1616 0x14cc591468d82ee 0x173402481630026 0xdbc2d6855308fe)) (q (w 0xfe417286af06ce 0x242c34687ff07da 0x137401987c302ee 0xa41c841778736) (w 0x1a3618485090737 0xce01986f902ed 0x2c9a0bbc9c30591 0xa2414786af81de))) (q (q (w 0x1c9e245899e8df3 0x9640da81610301 0x3242d785dd056e 0x12b43934181844a) (w 0x1d92393c39d0bbb 0x111c3fa8aaf015a 0x4c3d28a3b0302 0x1834532855112de)) (q (w 0x1fda0c0c4c10f86 0x15440cf82951566 0x130c36586cd0cd6 0x6043fd8a9f073a) (w 0x1214253836b0f0a 0x29dc1a280dd08f2 0xcc2608b530ffe 0x20020c0c80905ca)))))) (q (q (q (q (q (w 0x26920c0c181087e 0x25be396872f0d86 0xd045a885f1072a 0x25ba4d2c7fd095e) (w 0x25be3fd85f1073a 0x12bc40482e5134a 0x25ba4d2c48b0ffa 0x11e4242836b16a2)) (q (w 0x12bc4d287ff068a 0xd045a8496f85ca 0x2a16172896b134b 0x1e12557c9c30bd5) (w 0x18b44024ab3825e 0x29a61a28a688c5b 0x25bc3fe4b0b8ffe 0x1d0a4b7c8090302))) (q (q (w 0x1fea588c3a10276 0x25bc4008a850c5a 0x25bc4008b0b0302 0xecc45f418185ca) (w 0x13cc173890f0716 0x17c439987190db2 0x30c230462d8c1a 0x1b6427982e7086a)) (q (w 0x18b42f887330e32 0xd042a584d30aa2 0x1434256803305ca 0x1732061c801101a) (w 0x25c0da85af02ca 0x29dc0248013020e 0x18342a880c30ffe 0xb9401987c30682)))) (q (q (q (w 0x18b634382dc8187 0x18dc27986c105d6 0x63c2d5815b09a6 0x16042d985bf0b82) (w 0x1b7437e88db0bae 0x158436586cd0e36 0xe742868aa30986 0x1ffc1a284788b03)) (q (w 0x2a7c2c084850916 0x1fe440080c30ff6 0xd6440288030f82 0x604406880905ca) (w 0x1a1e13987648187 0x17c237ec44111f2 0xb9c37e48bf8972 0xebc2a5838b09a6))) (q (q (w 0x23cc2eb46fd8682 0x16aa479c269117e 0x236c27985b309a6 0x1cbc38c87130db2) (w 0x23e6286872d0e66 0x16ac2d8823d0b99 0x203447c85f092df 0x190247cc8051012)) (q (w 0x9d40b782dd12ba 0x236c2eb84f50b7e 0x1cbc38c87130db2 0x23cc45f872d0e66) (w 0x200c3e087f90f4a 0x25bc269880d0a1a 0x16fe47585d684eb 0x9d406687f504d2))))) (q (q (q (q (w 0xb9c17582f3086a 0x203428684b711f2 0x1d9458588051012 0x30c37e87fb0882) (w 0x203417283590066 0x2d1c5a840c38302 0x122c2c087fb0682 0xd6440187c10ff2)) (q (w 0x1ff425a8805101a 0x9d6099845c819b 0x2a143fd82ef15b1 0xb9425a80cd1002) (w 0x2014404880d0a1a 0x1ff40c0896f09a6 0x2a5c2c040cd8186 0x12845a888010ff6))) (q (q (w 0xd1423c848506d6 0x1fe406180cd0ffe 0xd6440288030f82 0x604406880905ca) (w 0x33638b85d08187 0x59c5aa85c70b5d 0x16142c5852d038a 0xec42a8838f168a)) (q (w 0x12dc47a41818682 0x147a175c48b0ff6 0x63627984f9031a 0xb94061818105d5) (w 0x6d2175c7c30066 0x15341488349038a 0xbbc08e85b10a96 0x162c285843f0ffa)))) (q (q (q (w 0xbac40083c10b0a 0x1f0c0c087fb096e 0x30c17288050066 0x122c5a38a78823b) (w 0x30c0198801095a 0xf0453c4181823a 0xcc08e818105d7 0x131a08ec0c305ca)) (q (w 0xe7c02b83811352 0xf6c1e9832e8303 0xdf421285130042 0x1a5435384f309f2) (w 0x1b0c366872f0dba 0xbbc26189950d96 0x6d40e2858a85e7 0x11e414a804906d6))) (q (q (w 0xd142a887c314ee 0x160652382dc87b7 0x30c08e83db0ffd 0x2c1a061c03305ca) (w 0x1fda08ec4631536 0x81c0cf82910df2 0x190636686ba87b7 0x10e4541811d1001)) (q (w 0x120a08ec0c305c6 0x2bc59346958212 0x19b4355828b0856 0x1ce4399867d0e32) (w 0x37414987f70be2 0x1054226847d0eca 0xaec3d246a7840e 0x2a5c35346ab8fee))))))) (q (q (q (q (q (q (w 0x2ccc1a587fb05de 0x1a9e40284390ffa 0x1ffa365cad70d2d 0x17142d7811d0d4e) (w 0x2f4127411d8186 0x1b664a788048d4f 0x1ffa36eca791011 0x105c06146f99212)) (q (w 0x1be658386f88dfb 0x13241ca839d0db9 0x17c4396872f0d86 0x10dc40086f90ff6) (w 0xcc0618415023a 0x1fd415b8a988dbb 0x112c3b286f99686 0x24243ff8b071002))) (q (q (w 0x1b743fe85af040e 0x47440686fd082a 0x122c179472d8186 0x29e422583951002) (w 0x1fe437c8aed0eca 0xbbc40688030f82 0x1a5c1be42f3900a 0x1cd453c86fb072a)) (q (w 0x11e419685f115da 0x1fec17782f30ffe 0x105436e87fd0e5a 0x47440680c30066) (w 0x81c2d584d3100a 0x1aaa08ec6fd0b5e 0xa2a179c0e101ca 0x59411446658cca)))) (q (q (q (w 0x25c08581b5057e 0x154424182910092 0x1a5e484834b094a 0x1aae54f8437152d) (w 0x2a6c25684371001 0x47435586970ffe 0xcc3e186fd0b5e 0x2cfc26240c38186)) (q (w 0x1a5e47a8800823b 0x15342a5804d06a5 0x1b76242899e8d57 0x11b237dc1390f09) (w 0x242237ec5f11576 0x15c55b472d893e 0x10fc2ed89a08e67 0xb941a0896f0e6b))) (q (q (w 0x13742a585ab1676 0x2baa3e1c0330186 0x1c8c35d85eb0d5e 0x198c335872f0d9a) (w 0x12b414883db0fee 0x30a331c7ff0916 0xd1433146af9692 0x1f0c40086af05ca)) (q (w 0x152c19685ab0b66 0x30c4d184dd0b62 0x14842c240c38066 0x1cbc3918aae8cc7) (w 0x12dc070846d0d66 0x15c08c46af8f0a 0x15c4d881188d67 0x19f433683da8d77))))) (q (q (q (q (w 0x16a42a685f10e72 0x297406143db8066 0x137e0ab84de8b53 0x138a0bfc15102fd) (w 0x54c0da44e382ae 0x6de0a981b6836b 0x8a20c1c1510305 0x55411d422982aa)) (q (w 0x19e033806a8477 0x146a035c14b034d 0xb4c19e41a789ce 0xcee169833a867b) (w 0x147a28dc4e70a39 0x13ac2e1451d89ce 0x86e0a6821a8a3f 0x85a10cc14d0431))) (q (q (w 0x5240b74217829a 0x158e274856282df 0xf821f2c2d507c9 0xb541f143e185aa) (w 0x6960a581a487c7 0xbda0b8c14902e1 0x53c26c42f785a2 0x135e0a784d689b3)) (q (w 0x24ba26dc14f09b5 0x12e445e45c38966 0x1cbe2568aea8cdb 0x24a23e1c4b31245) (w 0x1fc413b48bd829a 0x22fe0ab89e284ef 0xcba479c4af159d 0x12c457a432f85a6)))) (q (q (q (w 0x24a625f8ae491f3 0x23c2497c2d515a5 0x12b44a948f18966 0x1aee25f86ba929f) (w 0x2c0a4a9c9b51371 0x17fc002495d8016 0x180630080048bff 0x122fbc5f70009)) (q (w 0x17ec00245f98bf2 0x17ee317815a800b 0x56a317c63102b5 0x18d40ad46318c66) (w 0x56e31b815a8c67 0xb7231ac68105b9 0x1a3c18f42dd8d0a 0x17c639c85f0863f))) (q (q (w 0xc7a30cc7190c31 0x1b3430d431f8e32 0x187633e861c8c37 0x18ea31bc71f0d15) (w 0x1c7c321463b8e3e 0x17de39085f68c87 0x18d2317c7210c5d 0x1c442fc46358e42)) (q (w 0x18c638886308bf3 0x18f233ec7110d05 0x1bcc34f463d8de6 0x1637980048d03) (w 0xb72319c6f30c65 0x1b0431042dd8de6 0x17fe36085fe8c43 0x1922316c6c10c59)))))) (q (q (q (q (q (w 0x19bc32a46498cde 0x180633786008cab 0x4a0a8c1510025 0x55c009415f82be) (w 0x51e0a3801282af 0x4a0a9c1530025 0x574009415582aa 0x19be3e7801282bb)) (q (w 0x4a341c7a30025 0x1fbc00946858fc6 0x1a3e3f580128d17 0x4a34fc7f30025) (w 0x2c0b340138fce 0x3e00781668017 0x1362008c01102cd 0xb5c26b416785ae))) (q (q (w 0x136616b84da89af 0x135a0b3c4e502cd 0x139426c44d789ca 0x136e25e8b0c89b3) (w 0x22fa360c4b915a1 0x12f459846cd8092 0x30c1e88acc8de7 0x1ff454287fb05de)) (q (w 0x16a417188051536 0xf6e1ed80c28e23 0x96c13482590fe9 0x1c6627a85d702d2) (w 0x1c6428682eb1011 0x1d944b18a61118e 0x10fc2208431101a 0xcc2d684d3100a)))) (q (q (q (w 0xbae1ed80c30b52 0x10fc53c86d91019 0x16cc2d1854b06c6 0xbac06185a90066) (w 0xd04033838e85d7 0x12e43fd87a5075e 0x110457743db896e 0x1c66173838a8b47)) (q (w 0x30c1fb83db05d5 0xbae3ff87110b52 0x11c421681130709 0x2b544d5897f128e) (w 0x2c9a1edcb1312c6 0xa341c1874300ae 0x255c4a383950786 0x7245898ad506e6))) (q (q (w 0x37414a87f7036a 0x128423f819f0092 0x2a5c3fd83450aa2 0x1ff4542854b1556) (w 0xcc17583f3068a 0xa562d482e30186 0x594175c17d0451 0xfec18581b50a12)) (q (w 0xdce04d81550522 0x1c7402b82f3122d 0x17443a187a50f0a 0x142c09e81330272) (w 0x1fec25b89a108ba 0x7b446545a9901a 0x142c0be858b1422 0x54c28085091216))))) (q (q (q (q (w 0x20342d483f7085e 0xdcc2d685b30e6a 0xd041b182e3009a 0x268c52e83450ffe) (w 0xcc26e854b0186 0xc2c1fd4295852a 0x15ea1b9c09b02aa 0x14c42c645a98aae)) (q (w 0x14c62b681d102c2 0x16aa388c0e50e61 0x105c38fc29509be 0x1c86172840d05ca) (w 0x1cc6007800b02a9 0x1d943d280ef1561 0x1e1439ac139025e 0x18244ab87110e73))) (q (q (w 0x5da3d1c8e11626 0x2d0405687a5025e 0x17c433d87f51422 0xccc1c687fa8f9f) (w 0x464238804f065a 0xa7c16447e381de 0x4bc3c282730fcf 0x88c3fb87e30f4a)) (q (w 0x1824320867b0f9e 0x1f3e10388e10be2 0x1fae3d280670721 0x1f3c25b84b90ff6) (w 0x10bc22084d10eca 0x137c2d6809b07f6 0x1c841718295100e 0x1f3e38f83d10ffe)))) (q (q (q (w 0x4cc17387e30f49 0x1fbe3fe845d084a 0x20323f9c2731585 0xccc55e47cf8f9e) (w 0xfec04d85ac917f 0x1f3c38f843f1197 0xa5439082e309be 0x137c171896e8e3f)) (q (w 0x1fea3e7c2950e42 0xf041d786d9096e 0x265613982cc922f 0x26c6289851511fd) (w 0x56c19c855d0a75 0x13c4176862d125e 0xf4c0c4825f02da 0x10a45a082530856))) (q (q (w 0x197c11187f50166 0x17c43fb86e9165e 0x1d943d18b1311c2 0x10fc22987fd1536) (w 0x1fe440185b1040e 0xd6440284df0f82 0xa5440387ff0e42 0x181c2bf425f8f9e)) (q (w 0x175425c88ea87a7 0xadc15d8a110f4a 0x1ffc38f85b3101a 0x1f8c15f87a489e3) (w 0x17543f78a11085e 0x1c4c4d58609165e 0xf444748b1311c2 0x10bc3f547a3901a))))))))) (q (q (q (q (q (q (q (q (w 0x2a6c25c87fb07ee 0x13c43fb87a3096e 0x1c84171880d122e 0x16cc14a88070ffe) (w 0x1fd2278c71f04be 0x2bc05987a5057e 0x238459784290e3f 0x1ff454d87a38eca)) (q (w 0xf44278843f08a6 0x14dc2f7425f84be 0x26ac4cb828d08de 0x17fc32944f192ae) (w 0x1f3e150828a8bdf 0x2ac43d281050fee 0x2c4c47089570c12 0x114c3fe8a970eca))) (q (q (w 0x81c19f896f087e 0x29dc2d8847901ba 0x1f8e25082e309be 0x1e9405e897b0851) (w 0x1fd4508845d0266 0x1c8417182070446 0x97c1f987fd07a2 0x261c21447eb901a)) (q (w 0x284405e87ef8baa 0x4cc3d282b70fea 0x1fac2d685b308ba 0x1ff41e882e309be) (w 0xa5439087e307e6 0x25923f5c80d04be 0x1fac4da8a97020a 0x1c843f183f30942)))) (q (q (q (w 0xa2a3f5c25f052a 0x1e14475c29f01be 0x117409981390f4a 0xb8c26f85ad040e) (w 0x1fac3fb8b1312ae 0xa5439087e307e6 0xcfc5a847eb84be 0xbbc1e087fb122f)) (q (w 0x1fac2d984250db2 0x1ff41e888e1165e 0x97c3f1880507e6 0x1fae14a880d0e42) (w 0xb8c3f582751369 0xa5439087e307e6 0x2c5c3fd47eb84be 0x19c1c6492f875e))) (q (q (w 0x2bc3fd87a5067e 0x109421482e705de 0x245a497c92f0e6e 0x1d944978a97075e) (w 0xfe43fe87eb08a6 0x20143f183d107e6 0x97e390825f052a 0x2a92390c65f049d)) (q (w 0x10442d847e3881e 0x26bc08c47eb8b5a 0x4643d2492f870a 0x261e023835692f7) (w 0x1fd24dcc3910716 0x1d944068b43166a 0x10dc2258a830ffa 0x1ffc20b85af040e))))) (q (q (q (q (w 0xb9420a837506aa 0x7dc2bf49e3852a 0x1d0c47486f50aae 0x16340e8856c948f) (w 0x1be44064a5d8b0a 0x112c54187fd0eca 0x16bc10382e5086e 0x2b243768ad48df3)) (q (w 0x1e9254cc8071012 0xe44091804f156e 0x1fdc06e8a990776 0xa4c04b81550612) (w 0x11e423e89bd065a 0x16bc10386f90ffe 0x134c14a82e5082a 0x105c12f89e30ff6))) (q (q (w 0x10341728b3b05ca 0x48c23e46f985ca 0xfb41f48a9a93c7 0x1fdc50889989547) (w 0xafc10380dd0f0a 0x16bc23e80f50576 0x105c54d89b5101a 0x1be455184371506)) (q (w 0x180237cc2e5082a 0x46c551c0bb016e 0x2aae1568602954b 0x22a455dc9c30595) (w 0x17b407d846e959b 0x2b3e154849301ca 0x17b2568c49315c5 0x2b4e4a88723055e)))) (q (q (q (w 0x22a413983a1145d 0x4e409d87650e86 0x270c2498b1e945f 0x262c1664ad78f0a) (w 0x1d94454827315b3 0x203456b81390276 0x23be47782ca95af 0x238e24988e315c5)) (q (w 0x17fa572c4d30b61 0xfec02d805900fa 0x2c444b786d30702 0x1e1434c84d302ce) (w 0x1fe447188e11532 0x118c17185910f82 0x238e40383331012 0x29c0b386010da9))) (q (q (w 0x45c564805b00b2 0x1ae448a86ed0232 0x124c0708ae30d7a 0x1b2c1c046b98666) (w 0x2c4409d874300ae 0x11043b286b90f0a 0x16443e087f911c6 0x1af640383331012)) (q (w 0x4ec3a1805715f1 0x2bc35c87851622 0x114c21f87650ffa 0x16443e087f90d7a) (w 0x1ae640383331012 0xabc1d083d30595 0x155c09a87431152 0x1ae43d288071012)))))) (q (q (q (q (q (w 0xa5412f84ed0df2 0x13b435c87a51566 0xf4e14a86f904be 0xaa42f686230231) (w 0x1bcc3fa82b70fee 0x188e24982f31516 0x1fd449b82b71649 0x1e943b286f3015e)) (q (w 0x1d0c097813903ee 0xb9c31187850276 0xe3c1c587fd009e 0x11ba311c3af12c2) (w 0xbce24982f315a6 0x22ea35cca9d15b1 0xadc3fb87350542 0x2b5c21f87fd0d72))) (q (q (w 0x1e1409d81391152 0x1fec311832d05e6 0x155c37c825f07a6 0xf4e14a88071012) (w 0x1fea311c3d11239 0x1af6196833312c2 0x194c27882310431 0x1fdc2ff82a10516)) (q (w 0x2dc05d846908ca 0x1fd42158425056e 0x23843798957165e 0x16443e087f91626) (w 0x1fec1c582e70672 0x1e943fe832d0666 0xb3446485d688d3 0x162c2c281ed0a16)))) (q (q (q (w 0x155417986fa89e3 0x2dc0d088bc8d97 0x23f408b828d0516 0xa841658671116a) (w 0x9b415b87f701de 0x7b41388a1104ca 0x11a4365858b09e2 0xf042c888030f4a)) (q (w 0x203422e81330ffa 0x1be41718295100e 0xa8445d866c88d3 0x2bc35c82b70fee) (w 0xafc35c46cb8eca 0x16340f686cb0f4a 0x1ff4234852108a6 0x11a637c83c104be))) (q (q (w 0x1e143fd813b15f5 0x15541b382f312c2 0xf0435e80ad09e2 0x180435242f384e6) (w 0x29c0d1848f07c6 0xa3423784710036 0x23f44a881170232 0xa841648671116a)) (q (w 0x1fd415b87f701de 0x16443e087f905e6 0x9cc1e086bd083a 0xb1c56f85a285e7) (w 0x203413986710e26 0x23a42208765087e 0xbcc3d282bb0fee 0x10fc220880d0eca))))) (q (q (q (q (w 0x97c14a880708d2 0xbce37c83d30782 0x3c008800b0cc1 0x11a61e885ae87a7) (w 0xa322d1c1a111fd 0x7b447746bd943a 0x14842c2858d0aaa 0x1bee4748a588d97)) (q (w 0x202414a8a47100d 0x1be41ca83c30782 0x22ee528898c8e6b 0x261423c83d10851) (w 0x2b0c278867106ce 0x23263fa8a11017a 0x7cc13680b71179 0xb2c5618ae70342))) (q (q (w 0x19c448a828d0516 0x2c4c47485f112ae 0x91415b87f701be 0x200c4e188bb1192) (w 0x1e143d288070b22 0x4cc09c813d0e86 0xb8c14a87fd08ba 0x1ffc39a84a1101a)) (q (w 0x2a62464c6f905e6 0x20344b784d309e2 0x10d4185866091c7 0x238a08fc11f0202) (w 0x11e4139832d06ce 0x232422083f30eca 0x1ffc25082e3052a 0x1cd440686f905e6)))) (q (q (q (w 0x232601f833a8e6b 0x1e1415080ff0fed 0x1e92471cac30592 0x9cc47148ef81ea) (w 0x24de19f838e923b 0xb2c55888ef1385 0x4e455d48ef81ba 0x19ec48a88ef0eca)) (q (w 0x29442ab857f0dfe 0xd8c1e0847f1012 0x128440383950786 0x4bc4e188ba8787) (w 0xf4423e46ff826a 0x2ac421480dd1177 0x2cbc37f87a5015e 0x23fa477c8e10c12))) (q (q (w 0x17b42f481a1080e 0x1fdc17482a1051a 0x9bc15b838b0ff6 0x109c47182e704d6) (w 0x255c4cb897f0ce2 0x2ac43128627116a 0x1f043fc8803015e 0x11e423f83d101ba)) (q (w 0x109e25088ee84df 0x48c3d2826f0d71 0x7b42aa836708fe 0x109c290858d0b0a) (w 0xd641e184530eca 0x11e2137c8070942 0x9bc3fe43c386c6 0xbcc3ff8735087e))))))) (q (q (q (q (q (q (w 0x9be37c825f052a 0x31c14ac3f70869 0xebc182839100ce 0x12dc25c87fb0f4a) (w 0x2a5a179c7ff1536 0xd8c1d7847907e6 0xfe403344278942 0x2a5c19f838f08f2)) (q (w 0xc2c21a46b9936a 0xcfc08f89ba8e6b 0xfcc53b8479068e 0xbcc25084270d72) (w 0x47e12f86f904de 0x2bda12fc3df065d 0x2c6c2f5426f814a 0x3ee07d846c85e7))) (q (q (w 0xb22197c0b30fdd 0x15542c543df9316 0x265c0f685ed084f 0x17aa35ccb131382) (w 0x3ee15480e501f6 0xb3e395867b059d 0x1fda37cc5970bd5 0x19c40bb47ef856e)) (q (w 0x5de3b288e904e6 0x124c157894b0bd5 0x72c2b748ef8b6a 0x152c508c5531297) (w 0x19ec3f98764943b 0x17ac454872b027a 0x16d424982af11de 0x2cc21447f38f0a)))) (q (q (q (w 0xcbe134832e91df 0x2bf2523c62d0dc5 0x9cc55c4a59815e 0x15c3154a8b8eca) (w 0x18bc37081a68c57 0xb942258a8a953b 0x2ace08f880b101a 0x135446d89ed1591)) (q (w 0x262c48e49ed8b6a 0x29945a28660923b 0x155c32b4abb88ee 0x296602b8a588caf) (w 0x25d248ec91d08f9 0x9cc14f8ad38b6a 0x1e1408f880b101a 0x1d9408280f50fee))) (q (q (w 0x112c54d89b508fa 0xb945598437081a 0x37c359444b94da 0x4cc0fc849d0f4a) (w 0x180c3b2864b0d7e 0x9b42ab855b0c5e 0x17a40c781c104e6 0xa8416582c90bd6)) (q (w 0x17c43388723122a 0x13043e0880311d2 0x124c07d4ab38b6a 0x15842af88fe81f7) (w 0x40c08086608abf 0x2b7e305871095af 0x11f2571c0af11cd 0x11241724aeb81ba))))) (q (q (q (q (w 0xcb423c4aed8896 0xd2c50e4aef87a2 0x2bd6150898c943b 0x2be6070849308d9) (w 0x4e445489950ec9 0x1d0c52c8764932b 0x1aba52cc13b0272 0x1abe3c285b50926)) (q (w 0x2af24cac13b1329 0x6540d34abd865a 0x240457dc5d1034f 0x1fdc10887f49607) (w 0x1bc42b14b0b857e 0x1bc629185008ac7 0xbfc2804b0d85fe 0x2c5e26e8b0c9623))) (q (q (w 0x2c7e19283210b09 0x179a591c2ad02b5 0x25ba592c555080a 0x6c1c24b3189ba) (w 0x152a59ac2f10856 0x4dc3b24b3989ba 0x5c125816e9677 0xe0c27b85d70316)) (q (w 0xb741cc8513063e 0x29843fc88030c7a 0x18b4591418b918e 0x17a40ca85130466) (w 0xf942da8ab90ba2 0x155424b818b0d46 0x231c3e087f91006 0x238434c8b13132e)))) (q (q (q (w 0x109421580870806 0xc7e177896312fe 0x18f61af835d06f9 0x1d0c01c80550c01) (w 0xe541e4838306fa 0x1563e087f90b0a 0x2c8e276839514f1 0xdf401c801b0c01)) (q (w 0x1545914b3f8706 0x10ac2128087167e 0x1fe43e087fd05de 0x174428585130d12) (w 0x62c35183e50b6a 0x100c043831f0c7a 0x231c34c84250856 0xbbc4b188e112fe))) (q (q (w 0x2c1c40687f91006 0x188c46940558ffa 0xb842918a5d1662 0x21c1f2418b85be) (w 0xddc18fc4250856 0x62c01988070a76 0x1554402880b02ce 0x2bec55c418b872a)) (q (w 0x1b4c350818b0b6a 0x18d4316899d0dc2 0x200c1cc8397092a 0x1ff4583880d0ff2) (w 0x231c4bf80550ae2 0x15658986e912c6 0x21c1f28b3f0d49 0x234a0c5c4250856)))))) (q (q (q (q (q (w 0x13221f2c0330a46 0x156470894300aa 0xddc1f2853b100d 0x1a840b3831f05ce) (w 0xe64316899d0da6 0x155440287f91006 0xba40c546239016 0x17941654afb8732)) (q (w 0x162c28581ed0ba2 0x17c433d83950b0a 0x2c0a591c963118e 0x1322581c963118e) (w 0x2c8e47089431646 0x2c0e31a86e11605 0x15602a8b231019 0x30a591c581063d))) (q (q (w 0x11f259fc2e507da 0x69c2ea4b4381ea 0x18d437081a78ba2 0x2d1e07c86608c6b) (w 0x2d262cd84d30a01 0x20245aac39d11ed 0xf8202ac05516b3 0x2d6e2ce859b011a)) (q (w 0x2d762b283450a95 0x11fc1fa80fd0cc1 0x7041654b5f88f2 0x9b40ad82ad0bd2) (w 0x144c31687c11006 0x2ae42da85d10a2a 0x17c433d87f91006 0x2c4c4cb8963118e)))) (q (q (q (w 0x2cea5b0c495092e 0x45c02c8601014e 0x200c1cc86890232 0x125424b87c10ff2) (w 0x132400a84990f0a 0x1e9433089290e86 0x37407a804b01f2 0x12141f9847908fa)) (q (w 0x2c0a59dc4990f0a 0x200c1cc839d16c2 0x16d424a84970ff2 0x203459d880b0992) (w 0x245402a8b070ffe 0x15647089430be2 0x14ea581c39d0991 0x1b92583c36106ba))) (q (q (w 0x15447a4b618c06 0x2d8e07e84aa80ab 0x11fa5b2c0fd14bd 0x140a5b3c10906a2) (w 0x13125b4c509064a 0x3fc3c28b6b8932 0x2dbe1ca858496db 0x45a5b8c0591401)) (q (w 0x19c4166465b8cb6 0x11fc04c83fc96e7 0x12841a28a6916eb 0x11445454b7785c6) (w 0x2de602a8801101a 0x1544008b770896 0x29643d2444b9016 0x3ec3c28a59825e))))) (q (q (q (q (w 0x200422587ff07b2 0x202c2da87fd00aa 0x2d24402444b901a 0x174417382ef0a16) (w 0x1ff455983d5084a 0x1c144bf880d0b6a 0x20042318963118e 0x2ace403880b00aa)) (q (w 0x1ce25bdc2a10bd1 0x2acc3ff83d901f6 0x200422585f1122a 0x202c2da87fd00aa) (w 0xcac52e40fb901a 0x3ee07d87f68897 0x11f42d780dd12f1 0xa8434382c88e73))) (q (q (w 0x154400880d08a2 0x200408f85f10cf6 0x3ee3fb80fb00aa 0x1a1e1a9800d07f5) (w 0x7b42f485550b1d 0x142c3c289c1058a 0x11742e889010272 0xf04171880d0b6a)) (q (w 0x265c4b188c715da 0x202c02a88011626 0x2acc5bc880a9567 0x203452c86ae9567) (w 0x1ff41ec80551002 0x2de61e884248d5f 0x2cc1f28b0f1009 0xc8c19587650b0a)))) (q (q (q (w 0x1fd408f83c708a2 0x2acc07d87fd056e 0x112a07dc0551002 0x200408f83c705be) (w 0x3ee55980fb00aa 0x17a422e81391385 0x16d45bb88070aae 0x2bb4171880d1016)) (q (w 0x1abc596845c878f 0x2bb417183c70ffe 0x2c4c4cb80551002 0xf1e40580fb1012) (w 0x1d945a483d11239 0x1144191832b0db2 0xf962da89630e0a 0xf9424284a3155d))) (q (q (w 0x1abe2da8b13132e 0x29643f9491d9016 0xf6402a8801101a 0xf1c48e87ff0ffa) (w 0x3ec40480551002 0x27021e3c80d1016 0x4e409e87851152 0x1e142f18a2e8fe7)) (q (w 0x9cc4808ac30592 0x19ec02a8801101a 0x200422887650be2 0x47c07d880900aa) (w 0x3ee02a8801078e 0x3ec1e3c4411515 0x203440580551002 0x178c21e811e8bc7)))))))) (q (q (q (q (q (q (q (w 0x15602a880101f6 0x3ee16f852314b9 0x10943c283d11685 0x258c47a897f0932) (w 0x129417245e385de 0xdbc4a5491d894e 0xb924a5c54b0aa6 0x16cc2ef4a2f8886)) (q (w 0x265c16485eb04b6 0x131c36786c50cf6 0x1aa362c6cb072a 0x6e4365c6310c8a) (w 0xb2c01d818f04ba 0x19ec144828b0592 0x84458985f112ae 0xaec15f87f70fea))) (q (q (w 0x202c3e08803164e 0x1b1252cc5350f4a 0x15b42c346c58a42 0x5840cb89d906c6) (w 0xc456b817f08fe 0x14842808503057e 0x291e523851a9517 0x2abe02a8a8b16b1)) (q (w 0xcb4559c5e10a75 0x3d4350847f16b6 0x12543c2899d0bc6 0x1ffc3fc88030932) (w 0x1ba44b1870509aa 0x178e1cb83991626 0x4b43c289c30d71 0xe7c3a185e30d73)))) (q (q (q (w 0x2acc2cd45e3872a 0x11f423f83d1065a 0x2c3e24c878501ea 0x131c1ce85e31011) (w 0x1c143748943161e 0x13544b18b1311c2 0x1e943ff8aaf100a 0x10bc23d45e3900e)) (q (w 0x1264154893a955f 0x126409687849277 0xe5435c839f0e86 0xe7c3a1839d1012) (w 0x20042f1880a8d73 0x5fa2f1ca5909c6 0xaec5854a598062 0x140c52c85009617))) (q (q (w 0x250c35c84c694b3 0x178c24287a511c2 0xfd455045e39002 0x140428180310cc2) (w 0x150c49a85848d73 0x11f423f83510d72 0xd1417246b98a42 0xc8c217843908f2)) (q (w 0x140428180311542 0xb3412d85de964f 0x7b44578417165b 0x2df62a185870b0a) (w 0x2dfe2b283c50b09 0x2df6264894516f9 0x2642068a2f07f9 0x2dbc5be4a2f88f2))))) (q (q (q (q (w 0x1d0c5bf8a2f0a86 0x1ae459380dd1252 0x200402a83750a42 0x24a658188088d73) (w 0x23844a188010d72 0xf7405b842c8d73 0x2c9e2b2854a945f 0x2dc25b7c52b05c9)) (q (w 0xe141ea8399072e 0x2cd4517842506fa 0x10e41724a2f85de 0x2bbc2124b358886) (w 0x2cd43fe82ef145e 0x1f043fc880316ba 0x24a427088051016 0x25fc4a389430d72))) (q (q (w 0x1544b18ad511c2 0x178e3ff85e31002 0x2c4235cc5270a01 0x125426149298a4e) (w 0x140419189a08987 0x115422682e4945f 0x2dc64a184c49623 0x16125bec48511e9)) (q (w 0x2df44004b7f8aca 0x2dd423c45e38bc6 0x2e0615082c896eb 0x11f2523c193148d) (w 0x19841fa8b8381f2 0x12643c28b5f068e 0x1484280830b11ea 0xb2a5c2c05509c6)))) (q (q (q (w 0x2e1459a4b878542 0x1541ba8521145e 0x16725accb5909c6 0x180c0d285bd041a) (w 0x2e163e088030c92 0x1a2424a85bb0bcd 0x15fc0dc8511170a 0xcc4578853d0af6)) (q (w 0x2a641ce8557066e 0x13543fc88031012 0x1c1447487230dea 0x201c58986e912c6) (w 0xddc5598b5a8a23 0x1b8c350818d05de 0xe5c24a862d133a 0x135426488f50732))) (q (q (w 0x1c1453088e90d86 0x15c458986e912c6 0x200c5ac88050a22 0x202c02a85cf0ff2) (w 0x178c40388010ffe 0x17b20c6c80116fa 0x190c0d245118aee 0x1c142cd41a58bf6)) (q (w 0x15c4e545e392c6 0xbbc26a8a488c87 0x2a2c0f688050b1e 0x4bc3c286ff1382) (w 0x154403896314c2 0x3741e88a768dff 0x1e9405781170852 0x2dd445783670dfe)))))) (q (q (q (q (q (w 0x114c3b284a10892 0x2384597860909c6 0x1ff43ff8a8316ee 0x202c0c68055087e) (w 0x1bfe0968742831b 0x292617082e315d9 0x63212fc3d704bd 0x20021ebc80116a6)) (q (w 0x114c3d14ab396a6 0xf5c21f87fd07b2 0x6360c6880b00aa 0x30a1ebca9116fd) (w 0x13741918a2f085e 0xe542c547a391a6 0x2df61fc85b096b3 0x3ea5bfc2a10d89))) (q (q (w 0x2b408b4b85864e 0xdbc1b384789713 0x2e361b582e49717 0x1b0c3048b3b11e9) (w 0x1ffc40088e911c2 0x152a59dc18d1566 0x1ab448184f309a6 0x2ce440282ef084a)) (q (w 0xcc59f83d1068a 0x16a2019c7ff0186 0x2de42d545a9873a 0x148440284df05de) (w 0x1bd459785a91012 0xcc40388e911c2 0x154285832b0bb6 0x1ff40c68ab31002)))) (q (q (q (w 0x12540c540339676 0x23845a68699165e 0x1fe459fc39d05de 0x2acc40085910f82) (w 0x63401987a3100a 0x2de659d87fd06ea 0x30c22a871f0ec9 0x30e212842b07a2)) (q (w 0x80c1e985c71659 0x16343a1856703da 0x13241ca839f0b0a 0x1ac44bf867b0d8e) (w 0xbbc5bc88090186 0x1541ba87a3100a 0x2cec3fe818d1002 0x2bec52340c38066))) (q (q (w 0x2d34261857f092e 0xe742ab85a9167e 0x1a6447486f50d86 0x10921e9c8e1165e) (w 0x14ec24a8377164a 0xe5c2c285550c46 0x28bc26984c9072a 0x1ff42c88375100a)) (q (w 0x130c0c54377900e 0x1a5c24a8b228317 0xbbc0c58399072e 0x1ba41e9880906ee) (w 0x1b0c3918699165e 0x201c47488e11626 0x2cec3fe80330186 0x1f043fc88031566))))) (q (q (q (q (w 0x1540c685910b9e 0xaac16440339002 0x62e46585aa8187 0xcc0c6844f023d) (w 0xcb438c403380aa 0x2544212846b00ab 0xb8c5ba418d930a 0x2dd21bbca1d1296)) (q (w 0xb921e9c909081a 0xc1428044558aca 0x16a601f8a4a8987 0x188e1c5832316a1) (w 0x25ea38cc40d1211 0x2dd238fc04f00ce 0xd0417247a3867e 0x37456b897a9197))) (q (q (w 0x13c21283d10906 0xe2c1c78b4505ce 0x25ee0e581b492a3 0x192e0fc862f0c95) (w 0x291e030805f0cc1 0x104620c84111211 0x1e8a525c1f50c05 0xd2c1bb4ab385c6)) (q (w 0x2b5e06e871e86ef 0xbda57dc91d08fd 0x2c8e21484250046 0x154c022c045071d) (w 0x105438c4b25869e 0x2cb617d838a8e33 0x2b5a593c341164d 0xd2c484847f07ea)))) (q (q (q (w 0x2aee04c8aba95af 0x2cee1a5890908fe 0x264212871f1231 0x242423f83d101ba) (w 0x32457449198696 0xb94330817f07ce 0xcac19f834d0052 0x66418289610722)) (q (w 0x2d361c38478967f 0x292a38bc7170989 0x5ac27a4a4b83e2 0x91c2e94b798a2a) (w 0x10941738b48971f 0x2e4611688bc9693 0xb925c9c32d071d 0xa40bf4b9587e2))) (q (q (w 0x18b4386851e972f 0x2e6600f82f68e1b 0xfa45cdc5c50b55 0x23061a088c0973b) (w 0x25845cfc3670b09 0xe2a5d0c3b10a42 0xec450a4ba38682 0xedc2958a5c942b)) (q (w 0xedc5394ba585ca 0x269616f89a4974f 0xc144b089870721 0xb7c1718456930f) (w 0x2eae05e866c9753 0x2972298c3670a61 0x14c453c4b9f973e 0x2eb62d985ae8a63))))))) (q (q (q (q (q (w 0x142428586c9167d 0x16a2364c3050986 0x1ba44f0853d15e2 0x13545898ad51532) (w 0x155c01987f91006 0x239a2d4c8071012 0x258c4bf842b1732 0x14fc01c81189733)) (q (w 0x2e625d7c1a301d6 0x1a244ce86371546 0x2a8e24b8495074e 0x29725ccc5210985) (w 0xb9c19f84f30a16 0x11ea5d8c391071e 0x235a1c4c4350712 0x297246bc5d1072a))) (q (q (w 0x254c1ca804f126e 0x2b5a49bc41d11e6 0xc1c3678393122a 0xd2c1ca8b5f0992) (w 0x12643c284851676 0x200434b848b0ffe 0x201256bc0330ff6 0x138c2d485570d92)) (q (w 0xcc3fd8ad7100e 0x122c3ff8497092a 0x202440588010d2e 0x2b5e18483928d93) (w 0x3f44f48661148e 0x11fc5ba84e10132 0x2cec484834b06ee 0x10945b688ba93d3)))) (q (q (q (w 0x2ebc31b82f70fee 0xe9c551899d0002 0x1f043fc88030992 0x1ffc24b8495090a) (w 0xcc40086970916 0x182447486c30aae 0x2c4c37488e1165e 0x1ff44f488070b52)) (q (w 0xcc3fd88090d92 0x1ffc24b8495090a 0x1a5c24c87850916 0x2462000c80b1002) (w 0x1b3c3618915130a 0x2cec1ca88010992 0xcc3fd8697090a 0xedc38c82e485ef))) (q (q (w 0x121459d85a98762 0x200434b848b0ffe 0x235a364c0330ff6 0x142c4068b3f0b6a) (w 0xc142618b990a12 0xcfc1f38ba49177 0x46406e847f08fa 0x160246bcbb1009e)) (q (w 0x16d42e88b5b0632 0x13241ca88d7101a 0x1c4c304870314c2 0x238458989630d86) (w 0x22ec40284d511d2 0x125424287f91006 0x1a5c24587ff092e 0x1fec3fe88071002))))) (q (q (q (w 0x11343d145818066 0x24dc05787651622 0x444290850105ce 0x18d245dc41d09c6) (w 0x1c4c26485d10632 0x2d1c23e46358d86 0x2d2418483d1137a 0x235e2e8850b0a02)) (q (w 0x198406e83ef08f9 0x13c01482e50232 0x14041c885090a46 0x19841e88b829233) (w 0x24641738309084a 0xe544a8834d067e 0x235c38d89430992 0x1ffc24c8785090a))) (q (w 0x22d401987fb0916 0x16d431a8911130a 0x125424b857109da 0x200c3fc88010d2e) (w 0x1ffc24288bb101a 0x1fec40086970916 0x1b2427185810066 0x45dc80b0002)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8929305118742971924511),(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(25,11677712463),(34,936862535503929483),(42,114363101438023),(51,113810124980367),(53,1342130966025822218),(97,21475295285),(102,194071923425384),(123,707150362641645626),(125,1085496168560591049),(142,436900847075917853),(143,133605763907758),(163,80273610948643),(168,91819019944070),(169,94018043199622),(170,98416089710726),(171,124804368777350),(173,14905419600110310195234),(174,95117554827398),(175,99515601338502),(179,194621209362531),(183,1324087979945549830),(184,1324114368224616454),(187,783712107270971486),(191,819750800968704134),(192,29319919527915216276021265),(193,1035927981128999046),(197,9003105606939157643476),(198,1022601344229719503248131022930),(210,247605539200120032794440384522),(211,113652309244507547402813512),(215,1058439931279917086),(218,837765199746654346),(219,1053944578930204810),(267,11289668611578937106450),(268,11289920813158069854226),(269,11289920815357093109778),(276,837769598330101906),(285,837771247731761298),(303,2332724719933924086383570313297926),(311,83019436384282),(314,9150598488138068852895),(315,614054529363309102598229131288),(330,1094492920239800467),(355,175925820325936),(359,209460992081968),(366,14794739153262386675778),(373,69822329082286605218234503),(377,63777983397948),(379,8670978641368221204567),(399,846853145309238580850876645446),(407,36574286111353832382849049),(410,1099011915513651410),(413,12175256455500821782538),(414,12175328513094859710474),(426,8634067138824709456076),(441,69823509818040105039192202),(443,73148867582310617599099087),(452,544759813907237043329574289551),(461,936862535235461255),(481,990912328639324365),(483,8302003202754815615070),(489,73148683047312037466726602),(491,8892389116998885998797),(493,232760233658150531925342208031),(495,6308724792),(496,12470404365078758055954),(497,12470512451469814947858),(498,4868335444393079980899125041193054),(520,1103511116020621519),(528,36574249222369283047620663),(531,132505111232621),(546,14430077081),(549,1085496167017054409),(554,1085497818096500936),(564,134156727500883),(609,1044962122311327951),(613,36574286124867379909812249),(619,194620672491619),(620,194621209395299),(621,1288077325875011610),(623,15705358563),(624,16242229475),(625,16242262243),(632,1085497266528002104),(639,133056142303399),(648,14020034453360123281457),(653,13282196222757367775272),(654,13282196226605859799080),(655,13724918087124272185396),(664,74962293200719307437859016),(679,8670987641972487217325),(687,2292182186367447838471540521107490),(689,14610325769466728251436),(704,4888640138731011863401073990090783),(721,145657470096019569166547312004427082432546),(724,1085496717511106767),(731,1693419988063002680),(735,66527433572408),(737,10551974489564368805902),(750,6510305360),(753,522480785271013458),(759,11326598117525976858630),(760,3539038),(761,14351864145614343323654),(762,8486466158039661658246),(763,14499438098204019736582),(764,14647012050793696149510),(765,14315123789751604543522),(766,2312442300355490579888528234397714),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3449143),(771,3023169),(772,3514655),(773,3547451),(774,968389382498762887),(780,3449113),(781,3514649),(782,3547417),(784,3318043),(785,1035945575999725770),(789,423381797762711569),(790,14942313105852063088706),(791,14499591230488700059682),(792,14647165183078376472610),(793,14794739135668052885538),(794,560805447612179678063910903377431710236738),(795,3187015),(796,123155906289751),(797,3186983),(798,12322848430735546228806),(800,3514715),(801,28412671598735401207119889),(804,3350827),(805,277328793864097631546246447120),(807,3186995),(810,3350835),(811,522479686363365436),(812,35063091961344752762634262),(813,29319919527915763146113046),(815,3547447),(816,95667310641286),(817,1121528814205984976),(818,423371354281492506),(822,1288079525166702614),(823,80273610948675),(829,3547457),(830,14647165200672710262850),(831,13097638698481107927106),(832,3285329),(833,711649014735487006),(834,1035908187906162790),(835,65894353330339971014951115),(836,15052993570294320398402),(837,1089951383434608754),(838,1040455772696862855),(839,1080944184179867760),(840,3187019),(842,986403780672577675),(843,123156980023388),(844,3514703),(847,1116972981198831736),(848,3187027),(851,11437373169657520209951),(853,8707921672962785788108),(855,594279229014915078318174658654),(857,10551960991959626235921),(858,119861130453138),(860,1121523315976511686),(861,2951834874649078087697),(862,1715904447336759322),(864,3394610777814538117142),(866,75264524642039040674857020),(868,1085496717846364254),(869,262473513392650549699564290058),(870,1090000867430719627),(872,13208413754460270772294),(875,70126220951341723301773511),(876,8855473078960512729182),(877,75263934089521853471703071),(878,121502545199184),(883,3023211),(884,3416427),(886,3481963),(888,1085494518957547718),(889,47833453879327),(892,14020043460559512240179),(893,508965588073840688),(894,423388948615282714),(895,95668183212048),(896,203967528075320),(897,3416435),(898,3449203),(902,2434178864865468816033824912195636),(904,1414180314733232157),(907,207264452165724),(908,129207314849999),(911,86445833838199110854492186),(912,1950089428668399638),(914,1715923140913807430),(915,62128917274703),(918,8670983144970466771151),(919,1558298803491651610),(920,810746350761476242),(921,28412671612247299600891921),(922,1040449725516660871),(923,2809950),(924,777500098112323837167787278395),(977,73148129640483477639520461),(993,10551974509357457203214),(995,819735405792378934),(997,837749804301860922),(999,172627285393434),(1001,927821796849270862),(1003,963869287847886934),(1005,981864992377716826),(1007,8264852994036614611039),(1009,133605831188693),(1011,175925820325917),(1013,133605831123122),(1015,12282347578),(1017,1013405583938560094),(1108,95667176218673),(1109,12322934001327489499206),(1110,196819561537571),(1111,14228791499),(1112,113813011112078),(1113,3383655),(1114,3383583),(1115,2629919),(1116,1445707159513022486),(1117,8929264586346325590047),(1118,282280554095039643588122443794),(1119,3948026620722459328591),(1120,1058459725644046478),(1121,932357836364963985),(1122,19260702768),(1123,3449209),(1124,12175256455500821782571),(1125,1058462474557808840),(1126,4464621031426389311544),(1127,175929444204561),(1128,8264979067335235330075),(1129,1094503917638443206),(1130,188572754493532),(1132,193520556703775),(1133,1693419988130340967),(1134,8486484160886587252763),(1135,2892063),(1136,3506270),(1137,1441272288960012344),(1138,2351198),(1139,51679127060494),(1140,3383390),(1141,1414162721943052317),(1142,3088695),(1143,12617996332616565317657),(1144,436893146400636950),(1145,436896997980028950),(1146,6510329948),(1147,6510329936),(1148,436893149622255686),(1149,4464634545523806453830),(1150,3383611),(1151,2028448957264014187371642338213922),(1152,66528238878776),(1153,3481959),(1154,1914086473058533414),(1155,544999334170386526),(1156,1058466873409683663),(1157,9150666051479267770566),(1158,1094495670428688586),(1159,116562125701262),(1160,3383667),(1161,116562259992721),(1162,3547423),(1163,69521315265630145689002184),(1165,1080949679992578107),(1166,121510733349021),(1167,11806898077660827050040),(1168,1585329197751713809),(1169,10551960998558575091726),(1170,123159933337695),(1171,1094477525801844870),(1172,1121523315976626377),(1173,1396182408629731366),(1174,8892366588004559020166),(1175,28412671679812289127727118),(1176,2629947),(1177,32439351525418),(1178,14161682635),(1180,209463475404880),(1181,3984933620767533785117),(1182,711655063055761438),(1183,963850593868234838),(1184,3121523),(1185,3514721),(1186,2892097),(1187,3481935),(1188,3121473),(1189,1080993118353596618),(1190,119861130018911),(1191,436899747497394202),(1192,6937292252347705924298997945319511),(1193,7895990176748966952974),(1194,2842939),(1195,3416379),(1196,2580767),(1197,1008886590141939808),(1198,71637378225854510466957447),(1199,1013431426891784399),(1200,1040449725382910154),(1201,3440734),(1202,990912328437964954),(1203,119861130412127),(1204,123159665033311),(1205,123709286916303),(1206,117661569892447),(1207,1117026313418997970),(1208,3383607),(1209,1697887849535553558),(1210,66528238600248),(1211,270246767659204630),(1212,1414228693312036890),(1213,1067455377946534026),(1214,1292563883072208918),(1215,3449175),(1216,2810143),(1217,3468379737509964496918),(1218,3383639),(1219,70730683825120790760251596),(1220,1292563883072307222),(1221,2629726),(1222,6308724784),(1223,1117010367546572857),(1224,108207347069405839422177310),(1225,2892119),(1226,11806929612758320095345),(1227,3416445),(1228,265743167696117786),(1229,1117015865104793657),(1230,14315123807345938333762),(1231,53332622934096),(1232,8560329705974331457736),(1233,1094504467595583658),(1234,8671005660219488985293),(1235,3383631),(1236,2892111),(1237,3416411),(1238,968388282987126926),(1239,2744607),(1240,20106703344301110340738612848971055138),(1241,9187528005075795230806),(1242,117659422408799),(1243,62871780463815627778539664),(1244,8634058125577939419334),(1245,113261375897695),(1246,990912328639307915),(1247,1044962120432017583),(1248,6308626461),(1249,11678220349),(1250,1117012564959494239),(1251,1117005967889727583),(1252,1117010365936238687),(1253,3468240113826888073230),(1254,123159664902239),(1255,1035951070201561183),(1256,8633787858466026315806),(1257,8929278060856559296542),(1258,8634085096041432768608),(1259,73148646171804746002489439),(1260,132505111175335),(1261,9150670557827942449320),(1262,16174882992),(1263,8855446075509857976462),(1264,3481969),(1265,120960977617055),(1266,1008926173768187997),(1267,131957301846188),(1269,3383659),(1270,4464630041924447559754),(1271,1040445877024571527),(1272,25568968760),(1273,63777848918072),(1274,3121515),(1275,3039601),(1276,1040455772629418119),(1277,113812742193233),(1278,3121529),(1279,27649343544),(1280,2028448957264014187361744988487686),(1281,2028404384168011861222355525255174),(1282,1116979576859156510),(1283,3088755),(1284,1697955469567909910),(1285,4464580470988974899222),(1286,136349642858551),(1287,270248416993689626),(1288,8855504637700056121546),(1289,990912328639144095),(1290,132505379938511),(1291,1711434386572542012),(1292,1711431636585242653),(1293,1693419988129865753),(1294,8855495625552529318092),(1295,1715904447336824858),(1296,129207784136843),(1297,208923115028540),(1298,1058466322848465038),(1299,129207784038539),(1300,1693419987928932408),(1301,123159128031327),(1302,1058469071358771295),(1303,1044962122311319758),(1304,4243016880121228533786),(1305,1008893188150911000),(1306,1008906382693097526),(1307,13651108582383788974135),(1308,12507342870528068485154),(1309,123156980547679),(1310,990912328639144083),(1311,1053965468711075935),(1312,11585073225236054728730),(1313,13355960682153647882282),(1314,1950091627960090666),(1316,15101239470),(1317,15089945614031377539106),(1318,1058466323049865370),(1319,206723823378488),(1320,131953073455153),(1321,1711429987989159996),(1322,279807093712971690645738094662),(1323,1657386792460615728),(1324,8560329705972183711912),(1325,8302003222551797006486),(1326,1085496168627699916),(1327,1094495120404332698),(1328,3449191),(1329,1040449725315760270),(1330,114363102093451),(1331,123709890977992),(1332,1058469622188753101),(1333,118211594215559),(1334,14832730312),(1335,1810641),(1336,936862535503962271),(1337,968388282987135177),(1338,170982179233848),(1339,120410617782426),(1340,9150670557827942711496),(1341,15101255884),(1342,968389382498336903),(1343,120410819149978),(1344,986403780806901914),(1345,16711950540),(1346,71032878418060948539039944),(1347,114363102478495),(1348,1085491219147604166),(1349,5050916749138885350007704244306079),(1350,16616688732438838669006218255830958086),(1351,1117012568180719711),(1352,132506252378321),(1353,981897980679020598),(1354,120960977641674),(1355,117661570023519),(1356,8855491093357478527050),(1357,119861130149983),(1358,2271889873848535090615370251567138),(1359,123159128162399),(1360,117661570228358),(1362,8296213658008971232580548327227402),(1363,1094498968963555482),(1364,1058466322915647686),(1365,15089887045795744907298),(1366,118211594494102),(1367,8117553798961654456474),(1368,1288077324264357913),(1369,8929215044004330725581),(1370,2842911),(1371,3468253625725281845262),(1372,66528171769912),(1373,8080624278169261031579),(1374,914282407577477202),(1375,53332421525578),(1376,28411823044005510452002830),(1377,21475295261),(1378,1085496168627806416),(1379,423371354281426970),(1380,1630365194696540234),(1381,1121528813870252208),(1382,1441247548740337777),(1383,3984920108318981578781),(1384,104576031423285595509874717),(1385,66528171491384),(1386,3473502),(1387,1040445326933213319),(1388,6308692016),(1389,15101165721),(1390,132505111232617),(1391,1950108670390321181),(1392,13873392827815452155929),(1393,423386195809214478),(1394,133604757094499),(1395,10551960980964509982742),(1396,1040449725517127830),(1397,120960977616923),(1398,123708749971630),(1399,120960976576587),(1400,13577312604388663763017),(1401,134156727762995),(1402,6308716592),(1403,51679127093270),(1404,12765570287405264789533),(1405,986399382491603098),(1406,3468379744107034230798),(1407,13577312604388730871887),(1408,3468379737511575150618),(1409,1585329197751713871),(1410,1585320401457242185),(1411,1630361895557636173),(1412,423388396711567382),(1413,95668182868019),(1414,1085494518957662409),(1415,503678055072470576503757541921892072169565),(1416,16711778457),(1417,3407966),(1418,6510329885),(1419,8966203116541158547657),(1420,8966176068551625236614),(1421,3121246),(1422,63778922938460),(1423,132506990485703),(1424,423370803921633306),(1425,846849518089057877544720253000),(1426,1058470171206344843),(1427,1085496717980852429),(1428,10551960996359283400718),(1429,508966138500857936),(1430,1040445877025063113),(1431,3514711),(1432,9150679564477508780242),(1433,120410819150026),(1434,16711868620),(1435,1085491219147604103),(1436,1094504467595583690),(1438,1121523315976364201),(1440,423369154989801494),(1441,990912328638914717),(1442,114363102478471),(1445,932340790109265950),(1446,8117553796213345214663),(1447,968389932321726666),(1448,8486466158589753508040),(1449,794715),(1450,62128917299279),(1451,1121529913046130869),(1452,132506990280785),(1453,916177787583101432530488442964),(1454,1085496717980950733),(1456,13318999609771288756258),(1457,67708000345704693723521163),(1458,8966104026352293486731),(1459,1058466873409495179),(1460,127008761258150),(1461,193520556818461),(1463,1121528814004502732),(1464,235851754487900),(1465,27649310768),(1466,8929215044004330766538),(1467,8929282601297611768013),(1468,13208413748962376736809),(1469,208914994790459),(1470,1094498968963268755),(1471,75264524642039040674857019),(1472,21475319864),(1473,990912328638898323),(1474,132506856513737),(1475,21475319856),(1476,10551960978765486702617),(1477,130306826453197),(1478,121510263660744),(1479,113643491678315715204898855),(1480,282280554205729115229634494482),(1481,114363101986891),(1482,1094490721619607699),(1483,819750800968704143),(1485,1121529913046376658),(1486,1121529913046393045),(1487,1085496168627699915),(1488,9187564043225576104141),(1489,1058460275534569670),(1490,9187564044874642219212),(1491,1085485721589465289),(1492,136354475983053),(1493,10551947485560669921311),(1494,133604757094517),(1496,7261699395936474623288240319029346)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13cc2f983191339 0x46405d8423006e 0xf4423e80dd15ee 0x17842ce859b011a) (w 0x254419685410a76 0x1c0c53084c9072a 0x1b0c3048b2f0dd2 0x23a44708b1312c6)) (q (w 0x200c45d880509aa 0x125424287c10ff2 0x1a5c24587ff092e 0x201c01987fb1002) (w 0x436484e30b02 0x8444bb40019016 0x23a436189208847 0x68c2a045819012))) (q (q (w 0x16062c086fe8bc3 0x18d44888b0b0b3d 0x13b4545880d0b6a 0x15c427187f91006) (w 0xd2c23e83d10b02 0x1ffc24280f508fe 0x43d280330ff6 0x125c24c87851016)) (q (w 0x200434b848b092a 0x1ba43818b0e8b03 0xd2c40384d51626 0x12643c280f508fe) (w 0x1a5c24587ff090a 0x167e01987fb1002 0x1e942cf85811009 0x29f2000c80b0002)))) (q (q (q (w 0x3e43d2866104de 0x26f423e80dd01ea 0x12643c2848507e6 0x1ffc00080330ff6) (w 0x9be40086970916 0x59c4a8832d1531 0x182401987fb09da 0x2e0a0b3c8e1165e)) (q (w 0xc24283458187f2 0xe9c33f81668b3f 0x23a436184c9072a 0x59e3fc88031012) (w 0xedc291839b0a0d 0xfb433082e50612 0x11fc23e834d067e 0x16cc2f287388737))) (q (q (w 0x255c290880d0c6a 0xa431288b50a0e 0x200c1c88abb0e3e 0x3742b884ed0ff2) (w 0x198418480ff0fee 0xbdc0b3839b01fa 0x125c2c8826f0ffa 0x1e140008581092a)) (q (w 0x200424587ff0932 0xcc3fd8697090a 0xa2c11682188bcb 0x1415088e30ca2) (w 0x2454305811900a2 0x1b3c05e80b70cf6 0xefc26488f10e86 0x1e9400a85e5072a))))) (q (q (q (q (w 0x3f407a87f70cc2 0x59c1cd80dd01fe 0x12543e087f905ee 0x9bc3fe8591092e) (w 0xcc3fd80010b02 0x122c3ff84990f0a 0x59e34b84851002 0x2a943fa80eb0fdd)) (q (w 0x19c38f87a5017a 0xbb41c88689009e 0x200c214842505ce 0x2c82033c7c10ff2) (w 0x1fac0028207006e 0x21c18f82e50d46 0x45c08c82e705fa 0x1c7c3fb87a50722))) (q (q (w 0x11f406e80ff01ea 0x198400a806707a2 0xe544a8834d067e 0x1b0c3048b2f0992) (w 0xbdc26f88e911c2 0x1f043fc8167100a 0x1ff42c88497092a 0x1fec000858104de)) (q (w 0x1ffc24c87850066 0x1a5c24288010916 0x19e0cb85068003 0x59e04c809315d1) (w 0x866280832b1215 0x1322137c7130ba1 0xbec35c40cd819a 0x46408087a485ef)))) (q (q (q (w 0xbf602780dd0e3e 0x5fa1cdc39511ed 0xdb417245e5832e 0x175c2bc82cc8c6b) (w 0x250c46386710992 0x1986470896311d2 0x10a217ec8e505f9 0xf64212467f87b2)) (q (w 0x1ae62da86d88d2f 0x16d418284f10db1 0x1d94406845d04e6 0x2bb41b3811f1016) (w 0x25ac1c783910646 0xcc3fd80011492 0x10fc36d87fc8d93 0x25ac1c882e70d92))) (q (q (w 0xcc3fd80011492 0x2bc1ec8afc8d93 0x10fc1e3880c8db7 0xf1e00086db0ffa) (w 0x47c21e8ae30ff9 0x13c1e386ff9016 0x1d9400087ff0d92 0x2bc1738952878f)) (q (w 0x10fc19f87fd0716 0x2bb238fc7a51506 0x20240f6833f13ba 0x3fc4ca82cd08fe) (w 0xa8438e87f70cf6 0x9cc2da8ad30baa 0x1d94097871f101a 0x1bfc524896b0272)))))) (q (q (q (q (q (w 0x1d941e386c9009e 0x409781390f4a 0x426680330ff6 0xb9c39b86968d93) (w 0xd0427146ff8722 0x1cde16f890b0716 0xc144068a790d71 0x4524896b087e)) (q (w 0x1cda35cc0330ff6 0x29244b586d9060a 0x203401987fb0002 0x26dc0928ae88db3) (w 0x162c28483d100ee 0xd9c29884e3157a 0x4961c8838b0682 0x49435c85551639))) (q (q (w 0x29ec40685b50db2 0x29244b5843f087a 0x164401987fb0002 0x1b243c287ff0926) (w 0x1bfc1e38b4a824b 0x20342c5845314a2 0x17b42da81ed0aaa 0x1c8c4e185eb0596)) (q (w 0x1ff41ec818d0ce2 0x4524896b024a 0x1ffc24980330ff6 0xa32092c6c90f0a) (w 0xbf423d418d92aa 0xcfc1c5838f085e 0x29244b58a7b0942 0xbf601987fb0002)))) (q (q (q (w 0x2bb454186af1019 0xf1e09280010942 0x1c7c33d81351599 0x1d941c7804f0be2) (w 0x25ac5418453067e 0xcc3fd80011492 0x1172357c8090d92 0x452482df0fe6)) (q (w 0xf9457646b99012 0xf1c357880d0d72 0xf1e09282fd0002 0xcac1918aa914b9) (w 0xf96524896b15da 0xf94357c4a10f45 0x452482fd078e 0x4942c880330ff6))) (q (q (w 0x11440bb880c8067 0x202c08f86c9089e 0x2b02000c0010066 0x197c1284033815a) (w 0xb941b78584824b 0xbf6206835482ef 0x172a1e3c3af1505 0x39423643e5882e)) (q (w 0x1ae626e890a88a3 0x1b262e681650add 0x263236cc1b10aa1 0x126408e46ff853e) (w 0x1c7e1398824823b 0x154a39bc29f0595 0x262c163473989ba 0xe4c1d983568e87))))) (q (q (q (q (w 0xc1c206890e8f0b 0x14642af47a394fa 0x181c52b45198a2e 0x39c07586008abf) (w 0x30e13680c28c0f 0xaac16482350bd5 0x3a407685fe8f83 0xa6c13582c88fdf)) (q (w 0x1fde1a088c28fe7 0x77e01481df0bc9 0x179620b840d0b55 0x1a41c9480389ba) (w 0x13fe2c884fe900b 0x201e23f809908f1 0x202622483d71505 0x2b4a45dc1730a05))) (q (q (w 0x238e13988d78542 0xe42472c55516b1 0xd8c1ab491980de 0x116c170845e86af) (w 0x117e0cc818288b7 0x24de59c84dd1421 0x28bc4a8c32b05c9 0x16b24a9c4dd1006)) (q (w 0xb924c5c21f0b8e 0xdbc2a8499585f6 0x242451682e5033e 0x23f426f8417051a) (w 0x222433885b10b5e 0x25c06e8a310592 0x24c21a82f902ce 0xa7c4e68a2b07ea)))) (q (q (q (w 0x41c41780f90f26 0x111c3b949e9924a 0x27a4508c2631336 0x1af24f4ca35139a) (w 0x16cc2a885eb033e 0x37451846bd89be 0x2945028658948f 0x1e0407c87df14fa)) (q (w 0x11dc1a68211148e 0x28cc59a87bf04d2 0x2494515833f088a 0x28fc26a84b3139a) (w 0x27ec2654659945a 0x9c3df8a050932 0x1e043ef830714fa 0x19643d480ff147a))) (q (q (w 0x2cd423b8475069a 0x28ac19f84451466 0x11d625989cd124a 0x29f438e80a50e41) (w 0x25c2d987df1436 0x1ef42d885ab040e 0x28b427684df08ea 0x1efc1348477069a)) (q (w 0xcfc2228a33166a 0x12cc4e689251456 0x175c50485ae88eb 0x243c271850b082e) (w 0x29ac01385090a0e 0x59c18280a50fbe 0x9a423a87b715d2 0x2cd422287bf1466))))))) (q (q (q (q (q (q (w 0x28b419f834d08ee 0x12cc4928a2b139a 0x11de0368a3a88eb 0xc141c980430fbe) (w 0x132e51589cd02ce 0x273418384770725 0x29bc5a644779456 0x81c50f4659886a)) (q (w 0x2cca390c5af0bda 0x273449282e507ce 0x1f7c0678a349413 0x29bc23e809308ea) (w 0x28ac32c8a09069a 0x273417283e70f66 0x28ac1d983b9124a 0x11ec04987de8773))) (q (q (w 0x135450288fa9413 0xaa43c04a1f8f7e 0x292623c8924948f 0x2862528c4831249) (w 0xa342d988fd0e46 0x1544270819f0b5e 0x2a2e0328a3a9433 0x2a661dc8a2b071e)) (q (w 0x2a8e18380610721 0xb9421d80f90281 0x1f7c19f839105f2 0xd344e683b91546) (w 0x2aee51589251532 0xbe455d833f1501 0x2a8c3ef83f50722 0x28ac54c834d0772)))) (q (q (q (w 0x286a1dcc925139a 0x2a2c1dc4a998e26 0x33c3ef43b99456 0x28d4545c9cd0192) (w 0xd344e6843508ea 0x28ea23aca2b124a 0x287c3de4abb857a 0xfd404b85b1166a)) (q (w 0x23361d588cc943f 0x2cd4225c44b0a61 0x2af6515838b139a 0x28ac4e6860d1411) (w 0x11d423e4a09924a 0x1eec55e8a6f1412 0x2a2c51a8269119a 0xee439f87b3124a))) (q (q (w 0x1efc21a84ed147e 0x27342228a33166a 0x29bc021847a919b 0x10e1a6838b0726) (w 0x11e4241841516c5 0x249451588cd069a 0x28265378a08919b 0x233419f838b0086)) (q (w 0x249451589cd086a 0xeac49c8a52919b 0x2af60f0858a9273 0x1ea415489390f76) (w 0x29bc2428a3f020e 0x233417c891d0f02 0x1ecc49289cd1456 0xdbc24183b90e7e))))) (q (q (q (q (w 0x10541c782e500e2 0xee44928a4914de 0x233418387df05f2 0x2992038ca2b139a) (w 0x1c45158a5114de 0x24945158071137a 0xbe419f8a6c80e3 0x2734466892500e2)) (q (w 0x2cd42984a499456 0x292423e8a1f0f76 0xb9c27684df147e 0x1f7c17c833f070e) (w 0xc1c4928071069a 0x1c651589cd119a 0x15ea466c2110b39 0x14342cd89f793ee))) (q (q (w 0x1f7a50fc7bf140a 0x28ea524c06900da 0xd0c1c78a5180d2 0xbe43ef892d05ca) (w 0xf9c1fa84ed060e 0x28ac4e6892500e2 0xcfc5d2844a925b 0x285451589250716)) (q (w 0xf9c2768a2b125a 0x24b64e6892500e2 0x1e0415484991271 0x1f7c08480fd0f52) (w 0xcfc1b5847f08ee 0x1cfc3d98a2b166a 0x273449283f50772 0xcfc1c549398f76)))) (q (q (q (w 0x24e459a89251456 0xee439f83ab143e 0x1eec51f85570f66 0xfcc3de89d7125a) (w 0x1c41e889cd124a 0x1c64e68071085e 0x1f7c172836d1649 0x152c4e6830705f2)) (q (w 0xb921dcca2d1456 0x2aa41b689e7174e 0x152c2a981cb0772 0xfd41f983e709c2) (w 0x28b44928a2b139a 0x24245378aa88773 0x15541548720925b 0x154c2a887a909c2))) (q (q (w 0x1f7c20880490212 0x19641b5809305ca 0x120c06e84850c1a 0xbe448e8781145a) (w 0x28ac48489cd125a 0x28642a54659924a 0x105415482e51716 0x1f7c08380970f52)) (q (w 0x24743c0865914ca 0x120c06e892d05f2 0x28b41dc89090c1a 0x249451589cd00e2) (w 0x862038c4ed0f66 0x138c59a82e5161a 0x1edc1828a2d067e 0xf9c1f98a2b00e2)))))) (q (q (q (q (q (w 0x4921dcc925139a 0x174451a871d04d2 0x281451980a51516 0x2cd42228ae90f7e) (w 0x142428581690772 0xc143de84e30a02 0x28b44e680710f6e 0x28ac492834d067e)) (q (w 0x25c42d98a98824b 0x5a404a82510b5e 0xcac01385070fbe 0x28d4172890f04d2) (w 0x2a2c3df8a33082a 0x2cd4222847d014a 0x4941f98ae908ea 0x1ecc492833f069a))) (q (q (w 0x28ac03887b7060a 0xfd423d4125939a 0x24940148a6f0fbe 0x2734182839312c2) (w 0x1edc09284cb1456 0xfd43ef43b980e2 0x1424271892d08ee 0x297c51583050772)) (q (w 0x49403887b70996 0xe4c52889cd124a 0x1edc4e68305024a 0x282a038ca2b00e2) (w 0x1404284850b02d2 0x141c3898a4e824b 0x5541278a6b12e2 0x138c2d78207012a)))) (q (q (q (w 0x28cc4458269024a 0x24b421d84170872 0x10c5458a35014a 0x249403884b3060a) (w 0xee651589cd15d2 0x9a42ea816912e5 0x2cd4195888b0a0e 0x16bc19f85b305ca)) (q (w 0x2a2c51a80a514be 0x304519809502ce 0xee448780270fbe 0x1c425983050086) (w 0x28ac4e68ae9124a 0xcfc504896082cf 0x138c280832b05ca 0x24b402183b902ce))) (q (q (w 0x28ac4e6830515d2 0x28241c54167924a 0x24944e68043086a 0xae441743b99456) (w 0x29412782111476 0x28d459a888b04d2 0x28cc21a80431516 0x28ac1dc833f088a)) (q (w 0x273403884b3124a 0x2cd4445826914ea 0x10d40218a8b146a 0xee419f84451466) (w 0x249403884b31112 0x5521dcc9cd1456 0x16c44878095004e 0x137c02183b90bca))))) (q (q (q (q (w 0x28ac4e6892d086a 0x1af2013c167124a 0x20bc2d885af0552 0x1e4c3ef8107012e) (w 0x12141b5891d14ca 0x29dc5c5847901ba 0x59c03884b3067e 0x28ac01382f9060e)) (q (w 0x2492021c925139a 0xbe402182e50e32 0xee64e68a2b004e 0xb941dc84df0bc9) (w 0x9c17c81670086 0x27a2021c9cd1456 0x105423e83b99576 0x1f7c03884b3124a))) (q (q (w 0x28ac4e68027060e 0x17ac154879288eb 0x1e4a23bc485094a 0x37406f847b094a) (w 0x183621c89cc8997 0x68410685151471 0xa3414584f316b6 0xaa430588b31222)) (q (w 0x11dc3c9872b0e46 0x24942318639094a 0x1c425987dd1102 0x222c4de85b50802) (w 0x1a5441784cb0c1a 0x28fc4eb8475069a 0xb9c0b389cf124a 0x10c4448a2b004e)))) (q (q (q (w 0x249438c80710966 0xee43ef40439456 0xc1c23c836b14ca 0x10c172833f0906) (w 0x1c4259802705f2 0x9e4e689251456 0x10e46d8a070b35 0xfd45158a49121d)) (q (w 0x2734217892507ce 0xf32013ca3b004e 0x29dc540407186c6 0xee6131897682cf) (w 0x2540aa4475853e 0x11fc2078b8c88ef 0x8a2252c3210906 0x132e2d885ab047a))) (q (q (w 0xe421abc3570721 0x15742f4460d926a 0x10d4191830e8c73 0x1af61f985b08cb3) (w 0xfcc2d5823d0b61 0x1c8411485b08e43 0xb04013472187e6 0x7dc2af8b868fbf)) (q (w 0x14240cc817e8abf 0x284440c45018a02 0x24b62068a7c924b 0x24d62a9897b0a95) (w 0x59a49cc32b0a0d 0xc142844973955a 0x273617384f892f7 0x12961c984a5071d)))))))) (q (q (q (q (q (q (q (w 0x166a4e7c3050a01 0x48c01349d789aa 0x281e093802693d3 0xf3a504c50b09e9) (w 0x12b43ff43cf86d6 0x84412648019002 0x20063ef88009417 0xc14531860d15d1)) (q (w 0x1034217890e8c1b 0xb5c2728a029423 0x287e15087ca9433 0x20045038a1112e5) (w 0x1f7c54f480193d2 0x9e01381291002 0xae014802b0a11 0x200621a82ff02cd))) (q (q (w 0x9e01387df12d1 0x1a541fe840f08fd 0x1a561ca8b9287fb 0xe423efc9fd0bd1) (w 0x25a61db8a5d064a 0x2b724f4c5210a05 0xa9414449fd872a 0xbec49c42a58412)) (q (w 0x281e2da887c9273 0x11d222ac9dd08a9 0xb0454d44758422 0x13542ce49dd929a) (w 0x28b629585849457 0x254611d89510bbd 0x5840cd858d0add 0x22bc19585df04fe)))) (q (q (q (w 0x15342a98b1105ca 0x26c4a882911316 0x66e2f285ad0b56 0x25462a683670aa5) (w 0x1d6441b87330f75 0xe8435d473390ba 0x2c8441487470f52 0x10bc18646bb8e66)) (q (w 0x1c0d88b250a02 0x67c10386ba8e67 0x2d14185896d05ce 0xac0ec802500f6) (w 0x14241b9847f01ba 0x6d4160815302f6 0x26c148822902ca 0xdc42b2852f0e66))) (q (q (w 0xb7c1b7836d06ce 0x2544148822902c6 0x142429746bb8136 0x10bc0ec81e30b16) (w 0xd241b1818b036a 0x177c35d854b068a 0x8a411d816302ca 0x66c16f89510522)) (q (w 0x17942d685ab0136 0x8ee05e84288337 0x20dc3dd80df0f35 0xd262b3854c8523) (w 0x11fc2b782e30315 0x134024894b0a96 0xa8452285f08d77 0x28ce2ff86468e67))))) (q (q (q (q (w 0x44007800b0f95 0x2c0078682946b 0xb3c5294a398022 0x174a167c2af0926) (w 0xdb42b647df8fbe 0x28ee2c3858d0adb 0x142238bc7170ba9 0x13742814a3f89ba)) (q (w 0xe7c1d5885c948b 0x293e548858c9493 0x1e421f5c3eb05c9 0x217a528c48b0932) (w 0x235433f4a6b8b6a 0x29b626a881c91ab 0x2792234c5b308d1 0x155c3dc49e594a2))) (q (q (w 0x29d60e58a3894a3 0x1e92540c1a90691 0xb8c1e64a8b857a 0x17c03086829533) (w 0xb8454880fa9537 0x2ab62908586953f 0x2aee260802711e9 0x2b0658986e90a79)) (q (w 0xb92566c33308dd 0x3fc23e4add8792 0x2bf62ab8b2a95c7 0x16b404d8b350d69) (w 0x1ec2585c54306ce 0xc8c4694b0d8916 0x200c4b74b0f8656 0x3449a4b2b89ba)))) (q (q (q (w 0x5d60ba81730452 0x16c42e38b191472 0x1a0a599c4dd0b56 0x1aee04d85a70d76) (w 0x171c51c81730f49 0x254459986bb0b5a 0xd0459c856909ba 0x16b259dc80305ca)) (q (w 0x140a35dc5ab0d76 0x2c9c35d85db1676 0xc1426e880305ca 0x2e5235dc2fb0612) (w 0x6b459c86830682 0xbec18486bb0396 0xb941f886828d77 0x1aec2a98951069e))) (q (q (w 0x1aee17d830909ba 0x28e459dc5290a05 0xd0459c85691666 0x17142e382e512a2) (w 0xc2426e86bb0b56 0x1c942f346bb85f6 0x253408787810926 0x1ebc1fc80990f62)) (q (w 0x2c94341472587a2 0x17341208724964b 0xfe4048818b0b66 0xdc41b6896f164a) (w 0xd0459c855506de 0x43a392c4dd05c6 0x140a14cc7810532 0x2c6451c852502ea)))))) (q (q (q (q (q (w 0x2ce42a989370396 0x43c3c0417589ba 0x15bc56781d503a6 0x200c17241d58aaa) (w 0xc2417d86bb0e4a 0x2caa35dc2e7060a 0xaf40da47258136 0xdcc4b74acf82c2)) (q (w 0x1341b9c35305c6 0x291a592c4dd0d76 0x255c06e8289021e 0x7240e38b131642) (w 0x106c1148acf1472 0x1f8c1f685ab0b92 0x25b4592834505ca 0x1c94341830b0606))) (q (q (w 0x67c35d84dd0f52 0xb92392c207009a 0xdcc26e8345154e 0x1c9449382970606) (w 0xa5e02686bb09ba 0xdce186800907f5 0x1c9618583f70d05 0x249e172834506e5)) (q (w 0xc0c35583f90d05 0x1fac392892705be 0x151c02682970b62 0x1a0a14bc6bb09ba) (w 0x1a1c523c3f906a2 0xbfc181896f0d0f 0xa5c4a886bb05c2 0x20041864acf89ba)))) (q (q (q (w 0x20060048097012a 0x26840b083490a65 0x2004341830b12ba 0xd441f685ab0b92) (w 0xb943f5854d0d76 0x137414b8951159e 0x17a424982989003 0x106c47487230bce)) (q (w 0xc341f485ab0b66 0x12dc00380410096 0x1f8c40087b106a6 0x25442aa8acf05ca) (w 0x1eb426e82970a9a 0x17240ba40418d76 0xb8c3f583e90b56 0x6c43d2417589ba))) (q (q (w 0x13740208553052f 0x1c940ba896e8533 0x5d602084dd0616 0x200c26e837312dd) (w 0xa6635d829902ea 0xfb42d585c912b9 0xe8452a435385c6 0x6741e8807b0e7e)) (q (w 0xdb43dd853312de 0xd4c1728b5d06e2 0xc34285802b004a 0xb9c3d7896d1342) (w 0x72c2aa86bb0f5a 0x137402085531672 0x1240ba40258532 0x154c14c802514be))))) (q (q (q (q (w 0x9619184dd0082 0x254459c852914e9 0xc8c17289271342 0x171435d84dd0e4a) (w 0x2cca015c0250b8e 0x28e429485030062 0x9426e8b390396 0x5cc58c81b48083)) (q (w 0x28e429485030062 0x1a6a03dc02509ba 0x43c455878115be 0x10fc04b808f0f66) (w 0x1eb4173830d0d06 0x2a2c1144175840e 0x6ac3d481750012 0x198c3dd807b038e))) (q (q (w 0xd941b383690f62 0x104196834506c6 0x171435d82e512a2 0x13742d880250b8e) (w 0x66a015c02b0646 0x1374020c5ad043a 0x24d4401892680f7 0x16b404d8229057a)) (q (w 0x66a0bac4dd0b56 0xc0c03d81750446 0x16b4392809b0d06 0x1aec26e802b0b56) (w 0x2c2c2d5402b804a 0x6b42a6855306a2 0x1ee26e80250056 0x17140bac32305c9)))) (q (q (q (w 0x28e40d6895100f6 0x94015821d167a 0x25440ba407b89ba 0x17142e382291632) (w 0xac006800709ba 0x1ec0cd807b004a 0x1a1a012c02509ba 0x154c4a882e505fe)) (q (w 0x16c401580070d76 0xa5c26e80250fd6 0x148c17240258056 0xb7c49b402b8aca) (w 0x171c03dc02b0a66 0x28e410e85ad0fd6 0x6c40d68b390a02 0x14240cc8007009a))) (q (q (w 0xa5e01288d309ba 0x6d404d817b0d05 0x171c4c585ab0b5a 0x1a0c0bd81b48533) (w 0x16ac2d6809b043e 0x87c2e4807a843f 0x72c2a38a390532 0x234c26e85090332)) (q (w 0x6d203dc297004a 0x1e02181c179056e 0x11ac072848b127a 0x9942e9430d88e2) (w 0x1d8418686b7118e 0x1ec43d7894d065e 0x6bc3418a4707ee 0xc0c3d387a502f6))))))) (q (q (q (q (q (q (w 0x16cc2e4896f07a2 0x59414c821f0f7e 0x234c28584dd0a12 0x2ce41968297004a) (w 0xbac341407b80f6 0x173210fc09b035f 0x87c2d687eb0bb6 0x1ec51c81ab052e)) (q (w 0x234c26e85090332 0x894280421f804a 0x6be28481af0012 0x6ac0d7821f0b61) (w 0xa5c03d8a390352 0x234c26e85090332 0xae4114407b804a 0x1e940d5c16502f2))) (q (q (w 0x14cc17085cd0b5a 0x9446985090332 0x15344a8856f02ca 0x66a10fc4dd00f6) (w 0x234c29382e50b8a 0x137403d8951004a 0x6bc02581d4852f 0x1ec414b82230f52)) (q (w 0x6ac1f6841313ba 0x1f8c3f58b9d0b56 0x87c29382e50b8a 0x1424469856f02ca) (w 0xcb44a8854d004a 0x6ae26e807b0aa6 0x234c0d588030055 0x137403d854d004a)))) (q (q (q (w 0x28e411087ea8357 0x14240cc83490056 0x1ec2a6802511a6 0x1ae20d7c1ab09ba) (w 0xb920eac2e10b8a 0x16ac0ea896f0a4e 0x254401288d30136 0x6bc0d584dd00f6)) (q (w 0xb9429386c88357 0x6bc0d585ad0fd6 0x234c03d854d12a2 0xe3a012c4dd004a) (w 0x1941c7407b8696 0x59415a41ab877a 0x241456a41af8566 0x25042f441d589aa))) (q (q (w 0x88e4b5838e843f 0x115214bc0250f79 0xa6651d85df082e 0x1a4a159c2df12d1) (w 0xe7440942b58c92 0x10f453342eb9042 0xc3620e89dc8607 0x1cc2031c0631535)) (q (w 0xedc51643498022 0x8ee25e823a86a7 0x2be21b2c4b50cfd 0x12fc35943698972) (w 0xede25b8ad086e3 0x2ca2209c4b91245 0x12cc470441b897a 0x11ae0a78a1888ab))))) (q (q (q (q (w 0x245a2f3c4eb0e19 0x139c28c464985be 0x19fe25c86da8a33 0x2a92343c4e71361) (w 0x12fc1ed46b3897a 0x1ade2588b0287b7 0x1a5a257c4af11dd 0x12dc45f44b5896a)) (q (w 0xb3e0fb82ce8d2f 0x1762fc860f00b9 0x183e3f585cd0b59 0x1aee00380090215) (w 0x6aa364c1ff149d 0x121423e46db8696 0x234c26e86d68e1b 0x1c9626a84f48daf))) (q (q (w 0x117a398c34b0949 0x14ca018c03109fa 0x6d227ec50316d2 0x20062a6854b009a) (w 0x215228dcb610a35 0x15ba45fc7510742 0x2192477c54d12a2 0x2416444887306ca)) (q (w 0x150248bc5b510dd 0xf642cd49238666 0x3c00881568b37 0x440a849278016) (w 0x25062da88a2927b 0x25763cf849310fd 0x2a0a4b4c1bb0349 0x16d4412498b867e)))) (q (q (q (w 0x277626886229363 0x16aa50cc06d15ad 0x292c3444a2d87e6 0x291e381859c9473) (w 0x285a386c3d10e19 0x11a42f54a559636 0x1904391846988da 0x17a253ac8e111d2)) (q (w 0xbbc3d64427884e 0x2a6e1a58b509517 0x963de80250f71 0x1672552c211049d) (w 0x87e1508211043e 0x285a267c4cf004d 0x54a4a4c2cb1292 0x1e42567c0110016))) (q (q (w 0x4642098ad181be 0x2b7e2908a5895af 0x2be642a833310e5 0x1dba568c0ef15a1) (w 0x1e02581c0bd015a 0x1eb2585c0e501de 0x1e2258cc4b70972 0x2bc40a4b2581c2)) (q (w 0x1632594cb030ece 0xfcc4b94b2b877e 0x24be25f892e9667 0x94259fc96b14c9) (w 0x98c1644b47817a 0xa2c01d806a9693 0x8d40ad4b4b8512 0xda25a6c4eb0312)))))) (q (q (q (q (q (w 0x8443994b59956a 0x2d7e006822896b7 0x11ba5b0c26515b1 0x7b45c34b63831a) (w 0x5d60ba8a8896db 0x2aaa5c1c4950c59 0x292c3874aab8556 0x1446288899e971b)) (q (w 0x179a5c9c8e90e46 0xb2424b8495046a 0x2e562ab8a530bd2 0x2e6624b84950d11) (w 0x2e541558a4b11ea 0x19c437a872315e2 0x147a47ac55711d2 0x2e0a5c6c235171a))) (q (q (w 0x5ec4fc4b83892e 0x2e564c782c893f3 0x5c25cec3190ba1 0x282c0108b4b02b2) (w 0x23f44b88aa50422 0x2ebe010817082b3 0x21443a6806500f5 0x2ece1ca839d0756)) (q (w 0x27ba5dac3f91479 0x27c42f4406180c2 0x2ede28685be93e3 0x126443185810f1d) (w 0x14f25dcc4850916 0x122c2634bbb8dda 0x2efe1a58806977b 0x183a5e0cb45127d)))) (q (q (q (w 0x1a449f4bc382ca 0xd2c5a24bc580da 0x17c1a6838e978f 0xa345b8866a80bf) (w 0x12cc150848b01de 0x2f2609c886496e3 0xb242c382471411 0x1ccc338890303da)) (q (w 0x21a44748ad515ea 0x16b4269854509ba 0x2054436819f0542 0x17ca504c4b310d6) (w 0xa342fd8bcb81d6 0x182c0f881f5041e 0x20fc2f88af50e66 0x12cc15087d510ce))) (q (q (w 0x67c5048815179b 0x14842ef4a09802a 0x2f464c783de979f 0x2edc4364bd38966) (w 0x58c438898f13b6 0xe6c2c549db90d2 0x276c2ef832b0a5e 0x162a1cdc1630966)) (q (w 0x2a0c227852f0782 0xfb4542452f8bbe 0x2f564b6894d1162 0xe6c432852f13b6) (w 0x21ac2a2854909ba 0x1ad21cdc1630f5e 0x14be2ef852715f6 0x151643180ef141d))))) (q (q (q (q (w 0x151435ac4a308fd 0x14bc4c78bd310ca 0x137c006804d0092 0x16bc1cd8535036e) (w 0xa840ec81e70b5a 0x6bc0cf87af1056 0x71c158823f0482 0x2f242598732847f)) (q (w 0x23f43388b490ede 0xa8443782110512 0x20ac0d7823f102a 0xf7a0d7c19f0f5e) (w 0x906259823f8542 0x90c0488a09127d 0x6c4115824104b6 0x23da048c86b0b5e))) (q (q (w 0x2dc443688631766 0x96c4c785df0a5a 0x67c04887d70482 0x246259886b0352) (w 0xa84438898f12e9 0x13740b98b3a8487 0x122c0778a7482e7 0x280a158c4b30542)) (q (w 0x46c0e080eb00b6 0x83c12485e9051a 0x2bd430487230c16 0x115447485f10e66) (w 0x1f54433883f10a2 0xe6e12e84b30542 0x285400a8bcd10d9 0xd2c0f3807b0bea)))) (q (q (q (w 0x97415888630736 0x5cc435819f0482 0x171c2e287d7030a 0x205404885b30486) (w 0x158a048c86b0352 0x2d6c43742b18c62 0x67c40a84b30122 0x218c35a878e8123)) (q (w 0xa3406e80ef01be 0x79c5ea85f10c16 0x16b42d7854909ba 0x21ac0cf87af0542) (w 0x15161508bd08a5f 0x1dbc06f81390f1d 0x19c43058b49051a 0xa8440a88e90be2))) (q (q (w 0x79c1114563833e 0x25b44a684110696 0x244432852f0ac6 0x2e52111c86b0f5e) (w 0x19c45a4876f08a6 0x21bc108828911fa 0x219411188150542 0x2460cf87af0122)) (q (w 0x28ea111c4b30a89 0x21b44d98aad0396 0x155c560441189da 0x116413d87d68a5f) (w 0x7f40fd8b85081a 0x14bc4368411179e 0x67c26084b30446 0x13ec1c842238a6a))))))))) (q (q (q (q (q (q (q (q (w 0x158e1dd858d0a8b 0x24fa35ac3cb0b15 0x25ac1c789ef009a 0x25341fc83ed03ce) (w 0x2f3c4c749db92da 0x14bc11f886d04b6 0x1ebc111886513b6 0x14d426f84d3033e)) (q (w 0x28260ec84108447 0x2442d682230b5d 0x162a111c82b035e 0x9841cd8555142a) (w 0x23d416485e910da 0x2bd4338872303da 0x219c41f886911d2 0xe6e25982a10faa))) (q (q (w 0x10440fe81fb0fad 0x17141cd865710da 0x12cc12185cf0b8e 0x14d40cf82a1102a) (w 0x27ca121c5b30b22 0x1241fd847f090a 0x5940db800d009a 0xa843f585b10c1e)) (q (w 0x27d42f446579056 0x158c43685570a7a 0x8fc4b681d903ce 0x263c32b84d309be) (w 0x16cc29a819f0542 0x244111824310ca 0x158e41587af035e 0x23a439181d9084d)))) (q (q (q (w 0x19245d246578542 0x195c4b6894d0faf 0x79c2fa46579522 0x25b4196896b168a) (w 0x1c8c4f588e90a7e 0x195c43685570bd2 0x195e29a819f0542 0x23a429e89db15c9)) (q (w 0x155c2f4872313d6 0x158c2e286571412 0x1ebc150824310ca 0x6bc0488535033e) (w 0x88e11185b31056 0x2e52121c4b307bd 0x257c2c545638542 0xf4423c886d03b2))) (q (q (w 0x253419685550aae 0x14f42d0802712da 0x1bb426a87330a82 0xa2433387050cd2) (w 0x140a32bc19f0542 0x21a44d9841103ae 0x4e4024810a8823 0x2534196847f100e)) (q (w 0x1ccc29f8485004e 0x19a4376855714a6 0xa8414488fd0e46 0x1042333c82b033e) (w 0x158c33385350cae 0x23f43388b490ede 0x21bc27182110512 0x6bc04885350446))))) (q (q (q (q (w 0x20ac1508815033e 0x6be077872e8123 0x2ee423f80fd1781 0x88e2458863090a) (w 0x2af453c8b1f0721 0x2d4417081748823 0x7b416341758776 0x1cac190867b0b1a)) (q (w 0xb9401585e911a6 0x15942d687eb0b66 0xa844d184dd0aaa 0x10442a181748643) (w 0xf7a0bac3bb134a 0x21940ba856392da 0x16b415087af0486 0x253458d46578642))) (q (q (w 0x154c2aa834b0bd2 0xa841dd81750822 0x1ebc12188650ac6 0xc8432b85b30542) (w 0xc865e188ee82eb 0x2f52208c06d127d 0x25341a583f9178a 0x1f7c5d6865792da)) (q (w 0x25341a585510aaa 0x90c4328bb712da 0xc8426e88690a1a 0x21c44c7817510da) (w 0x15420bac7af0542 0xf7a190c5650682 0x90c43285af0cae 0x2a0a32bc2a10f5e)))) (q (q (q (w 0x7b421346678642 0x25b447487430e46 0x16cc2e28a910cce 0xa8412188650cae) (w 0xd1443144278f5e 0x21942b28b530aa2 0x98c3b784531622 0x113c5424427884e)) (q (w 0x219432b85c50ac6 0x113e3d782a10486 0x23dc5a98bb310c5 0x1dbc229802710ca) (w 0x109c436844f04c6 0x25b4474442790d6 0xb942f482f70e46 0x66c4a887eb0b66))) (q (q (w 0x109c4d184dd0aaa 0x21ac150881502ea 0x109e32f8a0a82eb 0x17fc31f864702b1) (w 0xa2c01080b50076 0x23f41268aa50512 0x20fc4ff821112e2 0x1542010c2a10faa)) (q (w 0x1caa0acc565068a 0x17a410f84ef084e 0x21c44c789170fbe 0x87e40a886f0542) (w 0x45655281150515 0xa844b888fd11d2 0xa844ff886f0422 0x25b41a5894c884f)))))) (q (q (q (q (q (w 0x98c588876e889f 0x15342aa821f084e 0x205443484e112a2 0x843d7421f8f5e) (w 0x2d2a010c81510de 0x2bd40dc86310c8a 0x9c2f887330c16 0x114c15087d510ce)) (q (w 0x98412e82630ede 0x87c2768021131e 0x2054437821110d6 0x2af42a2402182ea) (w 0x10420bac3bb0b0a 0xc8c311890f069a 0xfe44b5864905ca 0x25b44a685b10fd6))) (q (q (w 0x21941ef853509be 0x87e3d782a10486 0x2e640fc83a911ed 0x23d431886030c9a) (w 0x1c8c57a81a10bd6 0x9c43288e90736 0xa843ea8867107e 0x1fac2d9845310d2)) (q (w 0x974131876f0b5a 0x87c4c7826504c2 0x164429a881509be 0xd9c52e41f98f5e) (w 0x1e3c29082230cc6 0xe5446c421f8932 0x87e362821f0447 0x7fc3a6839f11b1)))) (q (q (q (w 0x88e11185210b1a 0x88c436839d11b1 0xe6e12188648447 0x11fc208cb3f127d) (w 0xb94250833f166e 0x5d2213c3ed07f2 0x16bc2d885b31446 0xb243398997084e)) (q (w 0x16cc4f84175953e 0x11fc5a28410884f 0x2b24529832d090a 0x19c433989eb132e) (w 0xfb41fc82c912d6 0x109c2d685af09a6 0x25340ba886d0aae 0x14d4150823f12da))) (q (q (w 0x5d63d782a10736 0x17a424a870f0a3d 0x21b42ab8b931496 0x1c8c1118851043e) (w 0x11544748af51286 0x14d415087d510ce 0x99443280270b22 0x98c3b7845304ba)) (q (w 0x20540fc8175131e 0xf820bac0210f5e 0x168431985bb0d46 0x68407380ef0b3a) (w 0x2c4c39986650e06 0x23f408a41f98542 0xf7c4ff821112e2 0x205443787af0542))))) (q (q (q (q (w 0x94c00e88e6822b 0x684073846b0172 0x19940fc865f0346 0x219c01385f10e66) (w 0x114c10882a10faa 0x98412e82630ede 0x5d44378115131e 0x20ac40a80910042)) (q (w 0x1fac1fd40218f5e 0xb0401040918b62 0x17b429b846e8043 0x5d62248a90822b) (w 0x7e64cb89ab08d1 0x2ef210fc2e30d5d 0x2ca41dc42238756 0x280a11fc8150ede))) (q (q (w 0x2d4130825d03de 0x19c408b82c90596 0x23f402980510c12 0xa841458ab70cd6) (w 0xee605c85f28737 0x17cc05c805311cd 0x7cc0f7825d0bf6 0x3ac1508af50486)) (q (w 0x21943a6839b01ce 0x20fc09c8137004e 0x81c40a87d510ce 0x7aa1cdc82b0042) (w 0xa8411f43fb833e 0x10462598b6a847f 0x263c208845310c9 0x23f44a186710592)))) (q (q (q (w 0x1e3c06f828b0cd6 0x84103823f0736 0xb0441587af0542 0x3bc245865a8043) (w 0xe8c51c423f8966 0xe8e31d85fa8737 0x2902208c2110cc9 0xe3a213c67111fa)) (q (w 0x14721e7c8b1079e 0x115627a84f9062e 0x2f2a010c0210ff9 0x11ae2fd846981ce) (w 0x16721dcc0b50771 0x1b4c0ad84d70b72 0x13be59487ae89af 0x7e624580ef03f1))) (q (q (w 0x154c51380490949 0x3bc4bc81f88a3b 0x7140e8855083f3 0x16342b58b6e8a6f) (w 0xf1456e45458b16 0x1ff22a2c5450a9b 0x16822b1c021057a 0xf242c6456b89aa)) (q (w 0xc8c28343c98a46 0x191637284548c63 0x2df2326c2bf1299 0xafc4b64657844a) (w 0xa6614c85868ccf 0x86a334c2650f0d 0x122c43f45ef8bde 0x17e430f80f28d5f))))))) (q (q (q (q (q (q (w 0xb4416a842c81e7 0x53404485ee8bf3 0x187e0f982cc8bdf 0x262426d46c584c2) (w 0x15a42a846d3817a 0x1cae12e85fa8ad3 0x1cbe02c805b01e5 0x7360e981cd1559)) (q (w 0x74e40e85211041 0x29243a5839d0eb1 0xda61ec83688e87 0xbca3a6c1370ea1) (w 0x1c7c3b347af8916 0x2cc3b0471f941a 0x2b3a3eac41d1652 0x9943a247df801e))) (q (q (w 0x9941ef48518eba 0x21c6157879a90cb 0x23d63cd80e110f5 0x21963d388650f7d) (w 0x174247ec2070cc9 0x205a4bcc4eb09ce 0x2802431c863017a 0xd6c237498f81d2)) (q (w 0x1224589899f1356 0x26ce5558b9886b7 0x203a11ec23d0691 0x185405f49db81de) (w 0xb44169892e817f 0x179e18c85e68c2b 0x97e237825f08d9 0x17fa497c2650bad)))) (q (q (q (w 0x19a43cf49f1806e 0x204c13288608cd3 0x8441ec85a093e7 0x224442588fe93eb) (w 0x1c433148ff8fd2 0x12061e8848080e3 0x11c24ffc3d51401 0x1f7a19cc0ed0672)) (q (w 0x2420e2c19d038a 0x242504c3490022 0x4600889270692 0x1182507c34b1269) (w 0x33c0ab446185c6 0x3f423d4a238192 0x28e61828218944f 0x2e007800b1279))) (q (q (w 0x26e249ec305121d 0xc144b0858b06ce 0x26de4db897a9493 0xbe01784331541) (w 0x2a163c480e11059 0x1e4252bc3ab14ad 0x154a550cae70cda 0x252c5ba4abd82a6)) (q (w 0x2d32560c2e3068a 0x9143ea4acf8292 0xce625c83388fab 0x88a258c4b11609) (w 0x139c28d4223895a 0x6960a581a48a37 0xac24b4c14b12d1 0x12f458042b189d2))))) (q (q (q (q (w 0x12ce259865a95bb 0x235232dc14d1519 0x12fc31548d5895a 0x2a3603d8bb08c57) (w 0x2b320fcc4ad03f1 0x8042a24acd896e 0x12b625687ae8a8b 0x97a3d7cb5d1581)) (q (w 0xb8454c425f896e 0x1f7e0e587de9533 0x1eda560c5571109 0x124c3c44a8b9516) (w 0x17e441f4ae5905a 0x10e26a80429603 0x76e2a881db071d 0x29ea572cae5142d))) (q (q (w 0x2c6e1f98b0594d2 0x26de18283bb136d 0x2cde5858ad10f61 0x16ba477c15311dd) (w 0xaf400044198832 0x2d2e15088389677 0x27c60ad801b13e1 0x2bd4150848b0a21)) (q (w 0x180a288c8e90e46 0x1340224b4d853a 0x2d6e09b877c808b 0x187a2b5c3d90ad5) (w 0x554307461f84e2 0x29e20afc15702be 0x26e41c582df06ce 0x1c06139870096df)))) (q (q (q (w 0x22f25b8ca150715 0xb0400048bd8372 0x25c04c85b096fb 0x2e4e19f847a8133) (w 0x17a4ffc3dd13fd 0xafc4da405f877e 0x26644144b95857a 0x25aa4ccc4bb0f1a)) (q (w 0x12f44354bad87da 0x262c23f486b8f72 0xaf44da4bb1804e 0x1ec425f88529767) (w 0x26642b14b199632 0x2ede19f8b449333 0x2eda576caed004d 0x9c21e8aed075e))) (q (q (w 0x21625dcc2bd172a 0x26ea5dec7b7097e 0x2ee65dc8bc1857a 0x2f0e3dd84bf10b9) (w 0x1db25dcc2bf1771 0x2b4a5e2c761097e 0x270c5694bc9855e 0x2ee432649c39016)) (q (w 0x21dc25c87b68c9b 0x10f415e811e9797 0x2453e83ff004e 0x33c5dc8b19125a) (w 0x281a1ffc2bf0c9a 0x16c2326ca6b096e 0x26f2496c3f304ae 0x24b452d81550942)))))) (q (q (q (q (q (w 0x16c432b83ff004e 0x12fc3e9415587e6 0x95c32c47d38d06 0xfcc1ff85b102aa) (w 0x55458284de82ab 0x95e0138b9507e6 0x1f6e34184b90fb5 0x24b643d84b90f75)) (q (w 0x1e963ff84b90f49 0x1d82503c43f12dd 0x1e92535c7710972 0x95e12b8b05857a) (w 0xebc4b583e914b5 0x8941fb85b09773 0x95e15f8256979b 0x1edc3de89ed0f75))) (q (q (w 0x2f4e4f6886e97a3 0x1a0e49f84bd0d05 0x21a643484bd0f6d 0x24fe43684bd0f75) (w 0x1c4c20f891113ad 0x274c50288db11f6 0x107e4e484bd0f7a 0xff6006810907f9)) (q (w 0x296a20fc41f10d5 0x17421f5c43d07d6 0x1ca62868729118e 0x1ca42f482b7143d) (w 0x4c34785570b6a 0x10fc34f472987fe 0x9c34586850e52 0x1ca65d9825707fe)))) (q (q (q (w 0x2bb246dc33f07d5 0x236c40384a1057a 0x3241fa8659087a 0x2ecc1ff80270e52) (w 0x2f4425c887c8e53 0x236e4968bcb13da 0x287e43c84b90f71 0x2af2394c7291609)) (q (w 0x196252dc7d30696 0x3241fa8a69143a 0x13841ff802714b6 0x296e3948bb304ae) (w 0xd0415b82bd1269 0x2c643ed80c907d6 0xffc013872914b6 0xfae5d9825709c2))) (q (q (w 0x11fc1f38b3f004d 0xfac1a68bb3137a 0x25ac53982e48e53 0xfac1a68bb3004e) (w 0x9c394849f0942 0xd1e1a384788e53 0x24d6013843114f6 0x216a52dc4bf10bd)) (q (w 0x1ef2534c7b9097e 0x24d45d94a5b94b6 0x16d4021493587d6 0xf44013843f138e) (w 0x2ecc1ff89350cb2 0x29a412b8a5b1786 0x9a021c729177a 0x10e5d980430606))))) (q (q (q (q (w 0xd442708a2108fd 0x252c1f5804304ae 0x95c270804306a2 0x1ef2021cb0507d6) (w 0x23ea12bc87d0972 0x1b9c2bd405580aa 0x27dc4eb43eb8a76 0x133401346598aae)) (q (w 0xb8c1b38b748dcf 0x10e15f80428e53 0x2a0c4ee844f0895 0x253401383bb0c92) (w 0x11e249ac0430897 0x27760138a89085e 0x10fc21e84cd0a62 0x27724fbc0270776))) (q (q (w 0x27dc1a58027099a 0x24d658289350086 0xd2c298832b173d 0xafc49a432b8c46) (w 0x27761578974926b 0x275a333c9350ccd 0x16d45c583d10e02 0x137c534815514b6)) (q (w 0x29ec5e28a790aca 0x10fc4e38441087a 0x2c645de80270086 0x55615f89350cce) (w 0x5541e08a7b0ccd 0x11fa021c0270086 0xa520aac34d14ca 0xa5627181571446)))) (q (q (q (w 0x292403b82bf136d 0xa54485897b02f2 0x10f453d833f1746 0xc141c88047087e) (w 0x10c1ff802712c2 0x1ea2023cbc1172a 0xd5203bc829097e 0xafc0234295868e)) (q (w 0x1fec25b87fe808f 0x1e3425b8790868f 0xf0453d896c896f 0x199e02380270776) (w 0x2e1c380c4bd0f51 0x1c0441547fb8ac6 0x1ffe1d78a7a8e03 0x20ae01380471782))) (q (q (w 0x11fc0ab85550d99 0x113c50e857f100e 0x157c33b886b13c2 0x158c25e873f0ff6) (w 0xaf415b88a90e02 0xffc415894d127e 0xebc1de8667072a 0x19de01380471782)) (q (w 0x133e33b84cf008d 0xfac28589bf1369 0xe1c2ab865709a6 0x11e44358683065a) (w 0x257c1f6872d137a 0x20ac4a6893f12d6 0x9c3338bc1099e 0x11c1ca804307fe)))))))) (q (q (q (q (q (q (w 0x12fc4094043857e 0x2f12023c0430f4e 0x10fc4e3844111c6 0x26ea1ffc02712da) (w 0x296c1ff80770572 0xf0e1e1835480ef 0x10821ffc33f14f5 0x10c25e87a704ca)) (q (w 0x12fe1ff80268843 0x1dc25f8b4f08f1 0x1e9c25e8814897f 0x12f43de44cf8086) (w 0x138c346844a8caf 0x138c346444b8d06 0x21a420f8bd28ccf 0x1a0c225893f0cce))) (q (q (w 0x21ac10f8a831392 0x1dc4de8027097e 0x1ef2225c479065a 0x8438084bd0842) (w 0x28f422544218086 0x87c54189c90842 0x112e25f802700ee 0x199e19180fb0431)) (q (w 0x2f4449f84bd17a5 0xcb433388690656 0x112c2068b7508ba 0x87c54189c915b6) (w 0x21ac271802700ee 0x113c1e9421f897e 0x87e25f821f00ee 0xfaa1e9ca7b004d)))) (q (q (q (w 0xf4a1f5c55709aa 0x1dc013821f075e 0x245c2da86568897 0x11e41c3890a897b) (w 0x87c1dd84e3076a 0x1a0a25fc077004e 0xe1e184838707fa 0xed425f83ef1216)) (q (w 0x87c1dd84e312d6 0xed603b844b004e 0x21bc1f58aef0cb1 0x24fc1ca841f0a1a) (w 0x1dc013821f0776 0x112c43589c9097a 0x21a41da842087d7 0xed622589c907d6))) (q (q (w 0x55c512806d1369 0x87c2108b67070e 0x1dc225844f100e 0x27241da837709c2) (w 0x1dc013821f0776 0x9c10f83c70896 0x77c2c5407780ee 0x25ec49e898706ce)) (q (w 0x12e440b41df92c2 0x25a210fc0430f4e 0x17a429d803f09ce 0x14f4108820b09e6) (w 0x28ac173855516f2 0x2f2c5b78a7909aa 0x27ac488899703be 0x175438987151166))))) (q (q (q (q (w 0x10dc21e8a6b04d2 0x253402180270882 0x27142da821f1632 0x138c03b8a1f04ae) (w 0x2c6402a88da8417 0x2f2c26a892d0b6a 0x25341058a3904ae 0x1dc50f89c51632)) (q (w 0x2e3c515405589c6 0x22cc48888c709ea 0x13542bd86f50dee 0x28e42ab8bcb0a1a) (w 0x1541ca83bb125a 0x25340138a1f09c6 0x27142da821f1632 0x29ea02ac07704ae))) (q (q (w 0x159453d420b8682 0x10f4105896114f2 0x9c105896084af 0xe1e0f3855286ef) (w 0x9c10587a5071e 0xddc2708b19129a 0x1dc02a8b19129a 0xdde1e9894c80ab)) (q (w 0x9c02a83af00ee 0x9c21f80771632 0x28e202ac077129a 0x1cd203bc4e303be) (w 0x25c12787d3014a 0x17542d985af040e 0x1bbc375865f118e 0x9c2208bc504d2)))) (q (q (q (w 0x13c45e141df808e 0x2f1413481df1592 0x12c19680270882 0x1541f9847d08f2) (w 0x25bc26984df008e 0x271c1aa82e31716 0xffc02a83f314d2 0x1541f98479004e)) (q (w 0x11c1ff83c2808f 0x15401383f308f2 0x77e13284ce808f 0x134c38989eb0a75) (w 0xb9428585e50bae 0x11e45c5832d173e 0x2edc34143b58aaa 0xed41f683f905ca))) (q (q (w 0x77c4358a9f09e2 0x1544b68155004e 0x1a0c5da82c2876b 0x24e448781e90052) (w 0x554021845d0646 0x93a1e1c05512da 0x1bbc010865f0faa 0x16bc29d82070526)) (q (w 0xf0c2f2841709a6 0x11e4196833f15b6 0x154021802708fa 0x27240ef84cf12da) (w 0x1a0c5db8ada87a7 0xf4c1f683f90786 0x5541da893f0aae 0x2724435896d00aa)))))) (q (q (q (q (q (w 0x1c021dac027008e 0x19ec4da82b91702 0xcac49f8a290e3a 0x25b40ef83b510d2) (w 0x1a0a023c0471392 0x25b40aa8807168a 0x9c268804682ab 0x77e3ea84ee808f)) (q (w 0x552195c43f004d 0x11c195896d1316 0xcac4b683c7004e 0x9a023c027008e) (w 0xcae02380551636 0x113c4848bad02a9 0x9c023832b12da 0xd9c278404780aa))) (q (q (w 0x281a195c96102ab 0xcac26f8b6f085e 0x9c53d8437087e 0xfdc0528ae88657) (w 0x5a4014815104a2 0x231c2eb850b0a0e 0xc1437786eb0cbe 0xcb41a184d31592)) (q (w 0x2584182893d0432 0x29ec21b80551632 0x27142208a6b04d2 0x9c10f894d087e) (w 0x1cfa014c047125a 0x93c0d580ad119e 0x10bc2d88207023e 0x10f402a8b190716)))) (q (q (q (w 0x28a438e865f0cf6 0x27142208a6b04d2 0x87c4a68027087e 0x1b43d24219808e) (w 0x25bc1fb8a110fb6 0x137c10c8343086e 0x24b450f80291796 0x110453582690656)) (q (w 0x15421f89c5043e 0x2c64013894d14f6 0x2c6401387ff008e 0xe1a014c047129a) (w 0x22cc36887a509a6 0x2f2c1738a290e26 0x25841c7838b04d2 0x87c220820b14d6))) (q (q (w 0xa412b892d138a 0x9c4a68b19087e 0xebc1bb4029808e 0x9c0238b190052) (w 0x11e09180298dce 0x1e5a02ac0430fe9 0x270a10cc8991792 0x20340138029025e)) (q (w 0x9c2208055141a 0x2504438897480ab 0x87e0138029025e 0x15601482c100a9) (w 0x1541f9804702cd 0x15632689dc808f 0xd1a0b3ca311051 0x15425b42578582))))) (q (q (q (w 0x2a4c5068a8f025e 0xa42208043008e 0xb0408f4047804e 0x11e0238029004e) (w 0x15617183ed06a9 0x9c02382750051 0x414579899884eb 0x105c23e871f01ba)) (q (w 0x9d4097813307da 0x9c53380290086 0xbf2195c04712ce 0x259c533827505c6) (w 0x1e3213ac027008e 0x12ec42f881302ce 0x374082871f0042 0x2b6c206812f08fa))) (w 0x259c0148043004e 0xcac13a8b7705ca 0x9c023896714ce 0x8f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1425502),(2,14794586003383372562438),(5,98967590600871),(7,98967590600843),(8,8966099522201434030248),(9,1053922586415644778),(16,117660227911766),(18,1040418382992457758),(19,1835103),(20,1294431),(21,8892398125847945208020),(23,13826056343),(24,128106460790951),(25,28411823044005510452027406),(32,9187577560622870315189),(33,1499231),(34,114363102224523),(35,136353267908703),(42,8966171583096624423118),(46,193138594659002634868287946758),(47,1085487920612253835),(48,1040445877024596103),(49,932325396946477086),(51,1044962120431968425),(53,1342130966025822218),(56,5050916749743348250800121921994896),(59,41210976791882237659650134210573361334),(61,1058466322915647630),(72,8966135553199758000274),(76,133605830647955),(95,118477903405421912725274630),(97,21475827765),(102,4464634540575601442896),(121,1825580289944514897476308764278790),(123,707150362641645626),(125,1085496168560591049),(138,7708172336237054321208571025776666),(142,53332622639133),(143,133605763907758),(146,69823804902845401987997718),(163,80273610948643),(168,91819019944070),(169,94018043199622),(170,8892267504964062879800),(171,124804368777350),(172,1085496717511073962),(173,14905419600110310195234),(174,95117554827398),(175,1117026308049682566),(183,1324087979945549830),(184,1324114368224616454),(185,9187573052624927580329),(186,136905372737745),(187,8892375600151817486536),(191,819750800968704134),(192,29319919527915216276021265),(193,1035927981128999046),(197,9003105606939157643476),(198,1562782060006162458),(205,9187577560622870315190),(210,30225285546889652440727562),(211,113652309244507547402813512),(213,1013423729169260689),(215,12765583798203610259487),(218,837765199746654346),(219,1053944578930204810),(226,128105185681579),(230,1121528813870096557),(233,9187527987483609186358),(234,4243233078744483151910),(237,71335294263840300300902575),(239,7896026205551489114135),(252,1032536902406401416674587140127),(261,1058469621920293067),(267,11289668611578937106450),(268,8929260045359746170936),(269,11289920815357093109778),(271,8929305062113962352696),(273,1585329197751689233),(276,837769598330101906),(285,1540278906819895327),(286,134702188298408),(287,3579078221850168516630),(288,53330273828895),(289,53330340937759),(299,119860593156191),(303,57491443542417847953778846112267059206),(311,226507516444776),(315,614054529363309102598229131288),(328,8855274911783164182555),(330,8634067138824709456011),(331,1058472916629209118),(332,9187564043773251289260),(338,1414162722278776874),(344,277331515939561726010775109666),(345,1085496166949920910),(346,2711851),(355,175925820325936),(359,4169446095850024706065),(366,14794739153262386675778),(373,8855364996965891448886),(377,63777983397948),(379,1121523315976560841),(385,123709890978007),(390,14630510679),(399,846853145309238580850876645446),(400,1085496716705767594),(407,36574286111353832382849049),(410,1099011915513651410),(412,12765628834200420605963),(413,12175256455500821782538),(414,12175328513094859710474),(420,98968060395688),(425,1121528814205788361),(427,70730204160228680669446282),(429,436900847008981018),(434,1540294300586926102),(436,12765664862997775114269),(440,1288072926217846801),(441,65894353330339971014918343),(452,544759813907237043329574289551),(461,18777373921608059924081185396179214370),(465,10884029392041627942946),(475,12765628834200219279389),(476,117570471175457090184601610),(484,1085494517279621265),(487,72543814313632103021019278),(491,8892389116998885998797),(493,27506272499040244306853919),(495,6308724792),(496,12470404365078758055954),(497,12470512451469814947858),(498,16443654324),(509,792729752825872427),(511,1013430327111704779),(520,4243174508307478405146),(521,1288079525166702606),(524,1094496219781808306),(525,1288077325875011598),(529,4243021385370190667798),(531,11843327642267988451354),(546,14430077081),(552,104575551798932480008347677),(554,891425031574052344718489354278),(557,136354475983000),(559,1049465169229701254),(560,1117015866649149592),(564,117570471193471488694116358),(565,16616688732437931716369072554770653190),(570,4243016879569727856662),(571,98416425255046),(576,990912328102002771),(594,986402131404865678),(598,63778184716348),(599,12618009843415447429145),(600,193520556695625),(601,3579082725447916797974),(602,1540294300586926150),(609,1044962122311327951),(613,8966135548799832473746),(619,549957784193497929607120731413282958934050),(620,194621209395299),(621,1288077325875011610),(623,15705358563),(624,16242229475),(625,16242262243),(638,9150666051479267508390),(639,124807925784691),(640,8523413684433464967302),(648,508960090515791931),(652,299615645683329272013247643682),(653,297137347494716228791800496162),(654,8670987648569691422859),(655,13724918087124272185396),(663,508965588342390826),(664,74962293200719307437859016),(667,129206173704365),(674,1121528812594897041),(678,132505379938449),(679,8670987641972487217325),(687,508965587134144529),(689,14362820694),(692,1058458625931321514),(693,111829881547431942942285874),(694,130307833077932),(704,1094495670428213395),(717,13651113095330339184727),(719,1044962121035858055),(721,145657470096019569166547312004427082432546),(724,1085496717511106767),(731,1693419988063002680),(735,66527433572408),(737,10551974489564368805902),(750,6510305360),(752,13355924648406880313355),(753,522480785271013458),(754,16309305557),(755,2434178864865653283477311055216692),(759,282270278373146871828672757766),(760,3539038),(761,14351864145614343323654),(762,8486466158039661658246),(763,14499438098204019736582),(764,1540282755446235158),(765,14315123789751604543522),(766,2312442300355490579888528234397714),(767,14942159955973048975366),(768,15089733908562725388294),(769,15089887040847405711394),(770,3449143),(771,123615100291544634567647238),(772,3514655),(773,3547451),(774,1040449725315334286),(775,1117026313418735794),(778,355821206282387470),(780,3449113),(781,3514649),(782,3547417),(783,175929980952593),(784,3318043),(785,1035945575999725770),(789,43432789884945),(790,14942313105852063088706),(791,14499591230488700059682),(792,127558852616358),(793,14794739135668052885538),(794,130306356682952),(795,3187015),(796,1711431637256339501),(797,3186983),(798,12322848430735546228806),(800,3514715),(801,28412671598735401207119889),(802,1010267275345448851108805279782),(804,8486488679886492393677),(805,277328793864097631546246447120),(807,3186995),(810,3350835),(813,2028404386284037923462673126735878),(815,3547447),(816,544997683829129272),(817,1121528814205984976),(818,423371354281492506),(820,1116992773615460380),(822,1288079525166702614),(823,80273610948675),(829,3547457),(830,14647165200672710262850),(831,4243161012350123974670),(832,3285329),(834,1035908187906162790),(835,2454431560583041301546289728946210),(836,15052993570294320398402),(837,1089951383434608754),(839,1080944184179867760),(840,3187019),(842,113808983597131),(843,481935743771099215),(844,3514703),(847,1116972981198831736),(848,3187027),(851,11437373169657520209951),(853,8707921672962785788108),(855,1117012562409168989),(857,1012721393541574235948121702410),(858,1085497267669303441),(859,193521630584911),(860,74962367014719950362837190),(861,837756402579759239),(862,1094498968963571890),(864,3394610777814538117142),(866,175925551767569),(868,8892375602350840471697),(869,262473513392650549699564290058),(872,13208413754460270772294),(873,3209985700644520189978),(875,73450914556265487358607560),(876,1062978718233125003),(877,8670983144970063831185),(878,121502545199184),(883,1810527),(884,3416427),(886,3481963),(888,1085494518957547718),(889,47833453879327),(892,14020043460559512240179),(893,508965588073840688),(894,423388948615282714),(895,51681006321693),(897,3416435),(898,3449203),(902,120406858768467),(904,1414180314733232157),(907,4464634536727109402680),(908,129207314849999),(911,136351656902713),(912,73450582456316567458594962),(914,13208386729564038815782),(915,62128917274703),(916,8929291605748087439565),(917,117269494108169190139822114),(919,14955417426364607916704153666395979791),(920,1058466322848104590),(921,51681006338090),(923,175925820260381),(924,1094503917571096746),(929,1080977169931051089),(934,1008892638462214160),(962,579421832554398342737652990090),(977,968387729405624455),(983,8929282601847367581901),(992,208928684867637),(993,10551974509357457203214),(995,819735405792378934),(997,837749804301860922),(999,172627285393434),(1003,5050916749138848424991060429242575),(1007,130304208887976),(1009,133605831188693),(1011,175925820325917),(1013,133605831123122),(1015,122407096840658888262115334),(1017,175925820301337),(1019,1058459725644292241),(1024,8707921672960638042284),(1025,133606435250389),(1026,932356186829086859),(1027,120960977551507),(1028,1121528814138884321),(1064,1116992772810154000),(1073,8043744286519219970071),(1074,9150404802559846350878),(1109,12322934001327489499206),(1110,196819561537571),(1111,14228791499),(1112,113813011112078),(1114,3383583),(1115,2629919),(1116,1445707159513022486),(1117,1044962122311000233),(1118,2312442299146564760276648040136722),(1119,8265069165717538734161),(1120,1058459725644046478),(1121,932357836364963985),(1122,19260702768),(1123,3449209),(1124,12175256455500821782571),(1125,1058462474557808840),(1126,13651113095330338922551),(1127,175929444204561),(1128,8264979067335235330075),(1129,1094503917638443206),(1130,4243188036700694306838),(1131,66528171483192),(1132,193520556703775),(1134,8486484160886587252763),(1135,2892063),(1136,3506270),(1138,132502963200081),(1139,51679127060494),(1140,3383390),(1141,1414162721943052317),(1142,3088695),(1143,72544220164500477556375686),(1144,436893146400636950),(1145,436896997980028950),(1146,8855419025868774957083),(1147,6510329936),(1148,436893149622255686),(1149,4464634545523806453830),(1150,806196014372839450),(1151,594245071879327059109264850984),(1152,66528238878776),(1153,3481959),(1154,103372086810108647520862230),(1155,544999334170386526),(1156,1058466873409683663),(1158,1094495670428688586),(1159,116562125701262),(1160,3383667),(1161,116562259992721),(1162,3547423),(1164,936862535235526815),(1165,1080949679992578107),(1166,121510733349021),(1167,11806898077660827050040),(1168,1585329197751713809),(1169,13355924648408021327914),(1170,1008924526245576761),(1171,124806650757288),(1172,1121523315976626377),(1173,1396182408629731366),(1175,206716307046455),(1176,2629947),(1177,32439351525418),(1179,8966198612941531087050),(1181,3984933620767533785117),(1182,1040449725651345550),(1185,3514721),(1186,2892097),(1187,3481935),(1188,544998783004934192),(1189,1080993118353596618),(1191,436899747497394202),(1192,129207784546474),(1193,8966176092743230144716),(1194,2842939),(1195,3416379),(1196,2580767),(1197,1008886590141939808),(1198,1117012564825276509),(1199,1013431426891784399),(1200,1040449725382910154),(1201,3440734),(1202,990912328437964954),(1204,30225396254380090508771338),(1207,1117026313418997970),(1208,3383607),(1209,986406529988247702),(1211,270246767659204630),(1212,25233924197),(1213,1040455773166624934),(1214,1292563883072208918),(1215,3449175),(1216,2810143),(1217,3468379737509964496918),(1218,3383639),(1219,70730683825120790760251596),(1220,1292563883072307222),(1221,1121520016971915467),(1222,6308724784),(1223,136128068440738034159215693611858126782470),(1224,108207347069405839422177310),(1225,2892119),(1226,1040448076048335047),(1227,3416445),(1229,1117015865104793657),(1230,14315123807345938333762),(1231,53332622934096),(1232,8560329705974331457736),(1233,1094504467595583658),(1234,8671005660219488985293),(1235,3383631),(1236,2892111),(1237,3416411),(1238,968388282987126926),(1239,2744607),(1240,1116992770998689846),(1241,247617327739620402908436430882),(1244,8634058125577939419334),(1246,990912328639307915),(1248,6308626461),(1249,1089966777805250616),(1253,3468240113826888073230),(1254,1612398074918617126),(1255,69823804979453883109982342),(1256,8633787858466026315806),(1257,8929278060856559296542),(1258,8634085096041432768608),(1260,132505111175335),(1261,6863008500583537827867),(1263,8855446075509857976462),(1264,3481969),(1265,120960977617055),(1266,123159933321309),(1267,131957301846188),(1268,1121528813870399654),(1269,3383659),(1270,4464630041924447559754),(1271,1040445877024571527),(1272,16616688715104353277841031299877453839),(1273,1117005969499996217),(1274,111829881506892948957519927),(1276,1040455772629491847),(1277,113812742193233),(1278,132502963167313),(1279,19109680895795185690677187267669344262),(1280,2028448957264014187361744988487686),(1281,2028404384168011861222355525255174),(1282,1116979576859156510),(1284,73450582451812417672675496),(1285,11437499272096421175334),(1286,136349642858551),(1287,71032730817082911062605962),(1288,118211661652110),(1289,990912328639144095),(1290,132505379938511),(1291,1711434386572542012),(1292,1040445326933483655),(1293,1693419988129865753),(1294,8855495625552529318092),(1296,129207784136843),(1298,1058466322848465038),(1299,8117553796212875042955),(1300,1693419987928932408),(1301,13651113095330943262770),(1302,1099011914909573335),(1303,1044962122311319758),(1305,11031450212346624032774),(1306,837768498281513018),(1307,13651108582383788974135),(1308,9150666051479267893455),(1309,1085496168627437740),(1311,1094503917571063974),(1312,11585073225236054728730),(1313,13355960682153647882282),(1314,1094503917638443174),(1315,1878064824006230066),(1316,596757829619378413292138127536),(1317,15089945614031377539106),(1318,1058466323049865370),(1319,1085495068646342832),(1320,1053929181807484958),(1321,1711429987989159996),(1322,544998783139414076),(1323,13577312603838504894481),(1324,8560329705972183711912),(1326,1085496168627699916),(1327,1094495120404332698),(1328,3449191),(1329,1040449725315760270),(1331,123709890977992),(1334,8486321992267675230262),(1335,1810641),(1336,936862535503962271),(1338,73448811005867911578877978),(1339,120410617782426),(1340,9150670557827942711496),(1341,15101255884),(1342,968389382498336903),(1343,120410819149978),(1344,1085496717980590253),(1345,16711950540),(1346,8043618171433854951451),(1347,114363102478495),(1348,1085491219147604166),(1349,8486430102296889712670),(1350,886437913989574825051809439842),(1352,132506252378321),(1354,120960977641674),(1355,117661570023519),(1356,1008923428546789520),(1357,71032878391039350506381512),(1358,2271889873848535090615370251567138),(1359,1085496168560730313),(1360,86446239585475346231975958),(1361,968388282986668167),(1362,11437499272096421175318),(1363,1094498968963555482),(1364,1058466322915647686),(1365,1842027227269890082),(1366,1121528814205984944),(1367,8117553798961654456474),(1368,1288077324264357913),(1369,8929215044004330725581),(1370,2842911),(1371,3468253625725281845262),(1372,66528171769912),(1373,794716),(1374,8670987639219748421766),(1375,53332421525578),(1376,1053965465691201632),(1377,21475295261),(1378,1085496168627806416),(1379,423371354281426970),(1380,1630365194696540234),(1381,1121528813870252208),(1382,12765628834750780792858),(1383,1819518574713471015),(1384,981870484633411611),(1385,66528171491384),(1386,3473502),(1387,86446239585475346231975950),(1388,6308692016),(1389,15101165721),(1390,391851654179446810),(1391,75264524642109965081100456),(1392,13873392827815452155929),(1393,990912328639144093),(1394,940900323176949429703350386746),(1395,10551960980964509982742),(1396,1040449725517127830),(1397,120960977616923),(1400,13577312604388663763017),(1402,6308716592),(1403,51679127093270),(1404,8265123242997524987979),(1405,986399382491603098),(1406,508965588745044048),(1407,13577312604388730871887),(1408,1540348726613663766),(1409,963853886832238615),(1411,1630361895557636173),(1412,423388396711567382),(1413,711654509138894875),(1414,981871586695684126),(1415,133606435250377),(1416,16711778457),(1417,3407966),(1418,6510329885),(1419,8966203116541158547657),(1421,1094503917168582871),(1422,63778922938460),(1423,132506990485703),(1424,423370803921633306),(1425,846849518089057877544720253000),(1426,6862891406993494630427),(1427,1085496717980852429),(1428,963870386016215063),(1429,1085495067438088337),(1430,1040445877025063113),(1431,3514711),(1432,9150679564477508780242),(1433,1094495120403939478),(1434,16711868620),(1435,981871590654828571),(1436,1094504467595583690),(1437,1499230),(1438,1121523315976364201),(1440,423369154989801494),(1441,990912328638914717),(1443,11437373169657520111647),(1444,175925887426585),(1445,133053390143549),(1446,123616354679162591376637986),(1448,8486466158589753508040),(1449,794715),(1450,62128917299279),(1451,1121529913046130869),(1452,1292583126337576989),(1453,1089957431218159640),(1454,1085496717980950733),(1455,837769598330101899),(1456,66526762164272),(1457,232760536037143348928926007322),(1458,8966104026352293486731),(1460,127008761258150),(1461,193520556818461),(1462,21476286523),(1464,1085484072322023622),(1465,27649310768),(1466,8929215044004330766538),(1467,8929282601297611768013),(1468,13208413748962376736809),(1469,208914994790459),(1470,1302622),(1471,75264524642039040674857019),(1472,21475319864),(1473,14942313113000029519938),(1474,132506856513737),(1475,21475319856),(1476,10551960978765486702617),(1477,130306826453197),(1478,2434178864865948503441732438204450),(1480,282280554205729115229634494482),(1481,8117553796213210980506),(1483,819750800968704143),(1484,15052993577442286829634),(1485,1121529913046376658),(1486,1693419988130078793),(1487,1085496168627699915),(1488,9187564043225576104141),(1489,1058460275534569670),(1490,9187564044874642219212),(1491,1085485721589465289),(1492,136354475983053),(1493,10551947485560669921311),(1495,1324114368224616471),(1496,9187469461035794251871),(1498,1094495670428459155),(1500,8966131047950527881366),(1501,1914089222441812010),(1503,1058466873409659027),(1507,1058466322915647623),(1510,1094498968694874259),(1511,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c099871f1585 0x24f20b3c0290086 0x9c21b80290252 0x10bc48c811e84eb) (w 0x11c13a84df12de 0x47e0138029086e 0xa40238531150d 0x1d5c4f6875a84eb)) (q (w 0x19ec53888cf065a 0x87c514871d1386 0x10dc03b821904ea 0x4bc09981350e3e) (w 0x11c0148043004e 0x1dc53c4219823e 0x265c2f68555086e 0x59c1678673114a))) (q (q (w 0x25743ae8a0d055e 0x4bc09981350f3e 0x47c0238029004e 0x2284021882510fe) (w 0x2a1c01440778432 0x1dc01380470416 0x47e0ae88ee80ef 0x11fc21781210719)) (q (w 0xffc533802908f2 0x11e03b8047004e 0xc3403bc2bb0041 0x4860148043008e) (w 0x4cc22e840d13c6 0x299c02380270052 0xa2023c0270242 0x10f4013412184ae)))) (q (q (q (w 0x55c08f415d808e 0xa41608a96823f 0x12ec3c6415d82ba 0x12ec42f41678f1e) (w 0x4a4487420b90de 0x57402382e10646 0x2ccc54b40478052 0xa409181270582)) (q (w 0x12ec40941218242 0x1dba093c043102a 0x1da094c76d0976 0xa4021830d087e) (w 0x2ec203bc047004e 0x48403b86e70246 0x28ba090c0470052 0x11d441441238a42))) (q (q (w 0x10c01084bb0166 0x4a410582bb024e 0x4bc023843f02ce 0x48401380290266) (w 0xa44c58b748053 0x11c3738449087e 0x134403b8121004e 0x7dc3a34027804e)) (q (w 0x10e15084228053 0x157c407404784c6 0x15203bc81f0e8a 0xdb42a5405594ce) (w 0x49e01388648243 0x4a601380ef08d9 0x7dc05682630c85 0x4e409d87690e8e))))) (q (q (q (q (w 0xa84529415d804e 0x82e01388e082cf 0x2d8a10cc2a1024d 0x87e01380e50552) (w 0x29d2014c12d0051 0x95e072802711fa 0x22e213ac02716f9 0xb3e0138b49015a)) (q (w 0x7b417ec02715e9 0x3bc0c68128861b 0x95e1548256831b 0x942195c0270a21) (w 0x7e2133c26702d6 0x1eea0fcc62512ae 0x9c36e434794a2 0xdde013899e86ab))) (q (q (w 0x13e21c3cac1110d 0xe7443d438d848e 0x9c47443b590a6 0x9c4be81168787) (w 0xf260ff83c8878f 0xf4e3d6839d0f75 0x13121f5cb0b0515 0x9c4c643fd804e)) (q (w 0xf7a210c1ed083f 0x1c7c1ef4423804e 0x98c3b843df804e 0x112e0138b12887b) (w 0x9c179444f9356 0x6013800085e7 0x602207c40f0831 0xae40004181804e)))) (q (q (q (w 0xc2c0bd85088833 0x11d65a9881888db 0x12de013825b15b1 0x258a25cc0271675) (w 0x4d43a244bb804e 0x12fe0138b60897b 0x1bf2262c2b90fe9 0xccc0c044cf804e)) (q (w 0x13c0b481ea8303 0xb3408d825103da 0x9c33d89150cbe 0x13c6013871689df) (w 0x46a08bc027022d 0x9c212411b804e 0x132601384c8884b 0x248208cc0270231))) (q (q (w 0x9c2374507804e 0x131e01384c688df 0x10b2215c0270855 0x9c214442d804e) (w 0x11c601384708853 0xe0a1c0c0270701 0x9c1bf4383804e 0xdf6013837c86ff)) (q (w 0x239a1c2c0270709 0x9c4e54509804e 0x157e01389c08a23 0x2ae2321c027156d) (w 0x9c573464d804e 0x19660138b408caf 0x17c2333c0271201 0x9c56a45f1804e)))))) (q (q (q (q (q (w 0xcbe013832e8cef 0xc7a341c0271641 0x9c57b431f804e 0x18f6013863c8d1b) (w 0x24ea366c02716fd 0x9c59146dd804e 0x1bae01388f68dcf 0x1142377c0270e65)) (q (w 0x9c57e4451804e 0x75601381d48def 0x3322f1c0270bc5 0x9c37f40cd804e) (w 0x1bfe01389068dfb 0x2c72380c0271711 0x9c56b4715804e 0x1cb60138a548e2f))) (q (q (w 0x14ba332c0270cc9 0x9c08a452f804e 0x1bee01386fa822b 0xd6a08ec0270239) (w 0x9c563435b804e 0x17e601385f88e67 0x1042019c0270065 0x9c5504411804e)) (q (w 0x1dbe0138b6a8e6b 0x2c522dfc0270b7d 0x9c580478f804e 0x1f4e0138b548f4b) (w 0x260a330c0270cc1 0x9c58447d5804e 0xf961f28bce804f 0x1e9a3edcb2f0855)))) (q (q (q (w 0x188a0efcb2903be 0x188e21f83bb1316 0x282210fc493043d 0x162a3fdc18b0b8e) (w 0x10b23ffc5670a6e 0x255422848159302 0x45c3368b2488a3 0x219602b811a9057)) (q (w 0x131a434c33f12c1 0x22d432b486b91be 0x22dc08c48718ce2 0x1a2a39bc0df0e6e) (w 0x1224263468b869a 0x37c08c48a9872e 0x100c0458a009167 0x102403f8a009173))) (q (q (w 0x233e1fa8ae88813 0x2b2a46dc9a9098d 0x2ab20e8c66303a2 0x182408b48e18ace) (w 0x35403f811691c7 0x24542f8407f814e 0x23a64cb844a91cf 0x1272477c67b0be1)) (q (w 0xc8c55448f78d7e 0x6fc30148fd864e 0x241e4c9842a9203 0x11c2485c3d9099d) (w 0x7f4000491787b2 0x248655a84709233 0x2022496c13d0eb1 0x245408c48098a42))))) (q (q (q (q (w 0x4cc3bd469b8d36 0xb9433189a4926b 0x20da1a9c353142a 0x96416149398422) (w 0x70c0de828c84b3 0x70e15e8820837b 0xdc249dc21104a5 0xe0249ec381135e)) (q (w 0x14844d0469b8d36 0x14ae295858c927f 0x250607789210825 0x20b24a6c3c316e5) (w 0x1aaa39ac7351056 0x131a4aac54b06c6 0x278433b495d890a 0x259e17684f292c7))) (q (q (w 0x95a4b5c1390ed9 0x4e43c642578926 0x238e471865c92db 0xd7419e82b500d5) (w 0x4a423881bb007e 0x182c320828f0516 0x3bc2d087090e0e 0xad6597842c8253)) (q (w 0x263a19ec8e90bd1 0x124424784710672 0x1a5c17882e91356 0xbc619983db0896) (w 0xce627584e50bc5 0xd760a5814f0a81 0xf6c19c82d105e1 0x112c374835d07b2)))) (q (q (q (w 0x38438042f18666 0xd764a386768673 0xff21edc3bf0b15 0x14942c6448f8916) (w 0x1a5e37686768923 0x19da4bac5570679 0xcfc4ca497d9206 0x260e489838f0722)) (q (w 0x17f24c5c3ab098d 0x934128822f010a 0x7c433d865f0592 0x26364a685f103ea) (w 0x77a4c7c22f0bf9 0x7dc52b4993825a 0x26660c98a9c932b 0x1baa4cfc2650845))) (q (q (w 0xa4c23e49a1872a 0xae43fe42938b4e 0xccc23840218042 0x1ff647485ec8b4f) (w 0xdc00d81a11405 0x18243468119051a 0x269622589570416 0x2b8249ec0571279)) (q (w 0x141a4d4c6710e26 0x12641bb49af8d86 0x26de0fb841e936b 0xbbc3edc7db0415) (w 0x26fe0fb82fc9377 0x5c0df82371405 0xb3403f80d50322 0x1ff20c8c11b01ae))))))) (q (q (q (q (q (q (w 0x16d438a42378542 0xe941d4899c8e2b 0x6460c882c8874b 0x32606480cf0d1d) (w 0x1ec2067c6970a81 0x150625a842b10c6 0x20b234bc2651075 0x3bc41b47fd923e)) (q (w 0xd84158491f90f6 0x270e01c85f29383 0xce24e2c2110d05 0x2564475433996b2) (w 0xb5c29d8848938f 0x99433049c985a6 0x275e13285be9397 0x229c28682bd1046))) (q (q (w 0xef433088888a1b 0x143444c83050722 0x208c03288a704ca 0xecc59a450d857a) (w 0x2b4013887c8767 0x111c59a877d067e 0x19428683b3071e 0xae441c82bd1046)) (q (w 0x6da1d9c2c10f7a 0x7ac02281cb0a8e 0x162c182845f036f 0x2a8c1c783910b1a) (w 0xecc45183bf03fe 0xece03282bd0572 0x227c23e848502cd 0x21f4216807b07a2)))) (q (q (q (w 0x136c5d580bd01ba 0xaf416088230f7a 0x90a03dc39105ce 0x111c444877d04c6) (w 0x208c13a87bd087e 0x59e40582a1057a 0xe541ce8acb1145 0x1df422988890992)) (q (w 0x1b0c5c38b4903da 0x26ec44c83c30ce2 0xa840b3886f017a 0x1ef440582bd1046) (w 0x15941a9416784ea 0x117e4778b8086a7 0x8dc2f484070a3d 0x14361e187230542))) (q (q (w 0x22223becb4b083d 0x1ec1ca83bd11b2 0x1ef41d9806510de 0x98c5ad407b84ea) (w 0x17ec1dc86588767 0xecc164829b0506 0x213406f80eb0f3a 0x9d43de87ed1126)) (q (w 0x56a1d9c3c30ce2 0x196c2ff828b0536 0x46405a80b900b2 0x17c430589150d1a) (w 0x2cbc03d885f0766 0x82c3618723122a 0x224c42683c30be2 0x208c13a87bd0fda))))) (q (q (q (q (w 0x7c4405875b057a 0x20e43be81f503ee 0xe4401881b680f7 0x19459583db071e) (w 0xc61df82bd03fe 0x20dbc8e70825 0x1ee03d88a30062 0xa741d9c46b0231)) (q (w 0x245405c825d04c2 0x17c4284894d083e 0x12941fa868a87b7 0x21f406e89730f46) (w 0x2f4209811910de 0x17c42848915014a 0x17ea345c2750f7a 0x44c1dc828b0536))) (q (q (w 0x1964234872a8efb 0x182c32d877d0d1a 0xa7420f465b8be2 0x19c4362865b03de) (w 0x1a2c02880530786 0x1ef43f68893109a 0x11a408c468b84ea 0x17c428489150172)) (q (w 0xb240f7829b0bf6 0x1fb4449884d059a 0x1cae36282750f7a 0x245405c81ef0765) (w 0x9742f8850907b6 0x1ef43f68893109a 0x208c362872b04ea 0x1a2c02788ef057a)))) (q (q (q (w 0x20e400082bd1046 0x154a03dc07b0eb6 0x27021d9c34f0362 0x59c453468b8382) (w 0xf0c3388b8104ca 0x442f82bd1046 0x16402d865a82cf 0xb341ed829d04c2)) (q (w 0xf6e1e186710596 0x63c12682810591 0x1ec0b34281830e 0xd2c28e407b9072) (w 0x1476056802682cf 0x1442395c34b1161 0xca288c263015a 0x4f43a7475b84c6))) (q (q (w 0x2f440a841a8efb 0xd260fd83488f3b 0x10a23f6c9d51105 0x12ec4bf8abb0e1a) (w 0x208e51588788e1b 0x221a41ccb0d0f65 0xdda3a1c743117e 0x291c225484d9072)) (q (w 0x1ef63de87b713a6 0x602057c0af0ee5 0x113413f41818916 0x5942a285c5179e) (w 0x5d40e8485f82c2 0x9e42e38bce82eb 0xc5418b857a84f3 0x21f6059842a90df)))))) (q (q (q (q (q (w 0x22261c983630721 0xe4a44cc9c70cad 0x227e0368307067e 0x1632451c1ff0b19) (w 0xb8c1eb452d8a5a 0xdbe1b7872887af 0x1b2a14ac9bd0529 0x139c4cc46cb8296)) (q (w 0x229e16a88b88e53 0x27fa2a0c41d0a81 0x5941f248b985aa 0x3cc01a841a87cb) (w 0x2b2c42f856c917f 0x9943d3456d955a 0x23be4a283fc90bf 0xe3a4ccc7b30592))) (q (q (w 0x18e231ac8b10c6a 0x155c36e42a7854e 0x2be4077893c8c73 0x1e2236ec37510e6) (w 0x121424c847f01ee 0x1b743a840f788c6 0x250c26489048dbb 0x22ea482c20b165e)) (q (w 0x7e43e148bb8a4a 0x7142c241f98542 0x25442b289550b16 0x1dc40568816838b) (w 0x1da4139883a8f87 0x169e07785a6927b 0x20643b9851d105d 0x6d24aac7b310e6)))) (q (q (q (w 0x2a1408c49bd96be 0x89c2d847178e2e 0x1b74417422787ee 0x1b763d98855110a) (w 0x1efa28ec51d0ed9 0x1a5c40749c190be 0x208413288a48d2f 0x12362468aba938f)) (q (w 0x22924e9cb0b0e65 0x147441449d58fa6 0x27761328b808a3b 0x147440949e390fe) (w 0x1cfa28ec7ad10a6 0x170a39fc7bb03ee 0x30404e49ed809e 0xa84157878893ef))) (q (q (w 0x2806245885293ff 0x10921a4c1fd0691 0x1f7c2a94a0385de 0x29bc0bb45538a96) (w 0x2cc3bb4177882a 0x10565018429103a 0x20da1a8c35116c9 0x7f429647df873a)) (q (w 0x1062e3804083fb 0xe645cc452d8aa6 0x17ea503c3fd0992 0x63c2f687c10382) (w 0x1b2a3e0c2cb0592 0xa2401d8a098372 0x1cfc20f4a1f8516 0x28a629081769447))))) (q (q (q (q (w 0x274c39189ab0229 0x45658583c30896 0x1e22179c5b305e5 0x2b4441680e11616) (w 0x28ae14f878c81c3 0x1d1a518c13b0e9d 0x276c40b4a3d8276 0xf5e1eb8a7a93b7)) (q (w 0x275643089d51115 0x13d23afc2730ebd 0x2b2a27ac1950312 0xd4a523caad06da) (w 0x2854295435385c6 0xeac4da452b85ca 0x295626e809894a3 0x71252bca0d0591))) (q (q (w 0x135441941c596ba 0x29b440f4a5b906a 0x1c6447e82e494cb 0x29a618d840891fb) (w 0x2b7a535c04f0f39 0x29b64f48aad032e 0x200e4018b0f05c9 0xfb435d891d1211)) (q (w 0x11c235dc2e10e62 0x1fb45644a7381de 0x219a53ac887110a 0x139443a88930b36) (w 0x4e43cb459b89d6 0xbf441747978eee 0x224e2348ab090cf 0x2a165c088b70cd9)))) (q (q (q (w 0x154236cc34f0db1 0x8da022c34f008a 0xd3e17e83770aee 0x29aa543c9ff0845) (w 0x15cc38a4a6b85ce 0x2a3e1e186c3098e 0x1e542b98aab0bd1 0x2402549c1950f06)) (q (w 0x8ce2f4857f0466 0x158428c822d09ad 0x2e0c54982330aae 0x17440ca85171732) (w 0x1e2c3c187950dfe 0x1c4c37a84950b6a 0x12ec38283c30e46 0x8cc326879e8467))) (q (q (w 0x9ba119c7930f3e 0x1e4c11983c3151e 0x1e1a119c79f0b6a 0xbf425f8789056e) (w 0x8cc09e873d03ee 0x1d7c32642338f3e 0x2692119c79f0466 0x924137c81b1022)) (q (w 0x7cc116814b010a 0x108c39986650d1a 0x2cd226bc2a105fa 0x249c4f44517948e) (w 0xb43d1400b8016 0xb64bd89cf172e 0x6d228cc88905c9 0x15943ff858b03b6)))))))) (q (q (q (q (q (q (q (w 0xc861d883210682 0x14622b0c0ad0cd9 0x25421a4519860a 0x176c2d585af09f6) (w 0x53c49187e48aff 0x1c3c286473d8296 0x1bbc52585950a1b 0x1bb42ab82a50a7a)) (q (w 0x25d42f8860b0cee 0x292c286470f8542 0x1d7e12e8b808a1b 0x12723d1c5f10cf6) (w 0x29041d388eb01de 0x143435f86890422 0xa842f8860b1496 0x12763d1823706be))) (q (q (w 0x1c3c2ca85e70af9 0x2784152853d0dde 0x17c430586770dda 0xd7c1508975080e) (w 0x168a152c557046e 0x9841af82a50632 0x278416386fb0afa 0x101c2f8867b0cee)) (q (w 0x155c11b82a112ea 0x218451c8562854b 0x14e42c9837d084a 0x10aa163cb2f0d32) (w 0xf842ff83830036 0x2b24232808b0676 0x143c44d82c70b42 0x213c3f88689062e)))) (q (q (q (w 0x82c5978699112a 0x112c38186770dda 0xa844ba84070ae2 0x20ec0d18557046e) (w 0x146a163c6a50d26 0xb1c16d8b0709aa 0x8dc33b86ed0af2 0x20ec2ab850d1496)) (q (w 0x7d43f881f102b6 0xb043df42c7912a 0xb1c37b849d05b7 0x16441088a4109c6) (w 0xa94387850d0002 0x182c44a884f0fe2 0xa844ba84070be2 0x20ec4508557046e))) (q (q (w 0x20ec2f8867b0ebe 0xb6e16d880c858f 0x46c08b805308d1 0x52c0a7853c862f) (w 0x15d42bb80cc8707 0x11963f9846a819b 0x262203dc2b900f5 0x9a6056870104d2)) (q (w 0x35a235c167141d 0xe64344407580ea 0x22a455d86eb090e 0x11c224ec20b1286) (w 0x1904074868d010e 0x236c1c040878416 0x120c23e832d090a 0x1b0c4ae84788703))))) (q (q (q (q (w 0x46434d88b5065a 0x202a1c0c38101ba 0xa0c127407b80f6 0x17c432f80ad0d1a) (w 0x14e617389068a37 0x28ca2bcc39d1369 0xa2c0de806b010a 0x8d421141bd851a)) (q (w 0x8d65258aab12ea 0x1ca2146caab133d 0x2e0c55d457d8632 0x187c0f783a902b6) (w 0x16561e186710186 0xd2c183806d0725 0x19e0ce8066860f 0x19620cec3af1745))) (q (q (w 0xe4e34684230506 0x21d7c8bf022d 0xae43b241e183c2 0x415e83de8b47) (w 0x10fc2d187690542 0x168e2da897487bf 0x1cea2f3ca71027d 0x2d744a9461f83ee)) (q (w 0x7fc595469389ba 0x1afe51f807a8d37 0x12244ce46f785ce 0x1af403d46fb890e) (w 0x1d1402b88128d7b 0x1d7402b88608e03 0x1dec05988208e1f 0x1d9605683de8ebf)))) (q (q (q (w 0x1da23d1c6df08a9 0xeec1c747ff815a 0x16c62d8807a9017 0xa2a02ac05500f5) (w 0x82151c2a3041a 0x149c318480d817a 0x18c63b28b028a4f 0x1e7a3b2c1390f3d)) (q (w 0x4e431848a98256 0x20dc48d841e917f 0x133c39186f891b7 0xac2267c3c30cca) (w 0x3bc3e746f98382 0x2cc42e483348f9f 0x84412e8a1e8b93 0x24745134901831e))) (q (q (w 0x268c03d4907869a 0x10626e80409247 0x20843c385791031 0xfcc03d49279026) (w 0x87610e807a87e7 0x1ea110c22100f5 0x16b403d45c78b8e 0x16ae2d5807a8b5b)) (q (w 0x1ea2d7c5af00f5 0x16442e544dd89ba 0x138e2c884e28b97 0x1ea2d2c5a500f5) (w 0xfb403d43e987d2 0xfc61f8807a87db 0x1ea1fcc3f900f5 0x171403d43f787ee)))))) (q (q (q (q (q (w 0x896112807a8b8b 0x13824aeca5f00f5 0x2a9c03d44e18b22 0x25be4b7807a9313) (w 0x1ea4d1cb3100f5 0x234c03d49b5962e 0x1f8e3f1807a91a7 0x1ea3f5c7eb00f5)) (q (w 0x16445ba49cf9672 0x62e0c5807a941f 0x1ea513c59116ed 0x179403d46b98d72) (w 0x16062c0807a8bcb 0x1ea390c72100f5 0x24dc03d419b8336 0x254e4a9807a926f))) (q (q (w 0x1ea307c60f00f5 0x28b403d46d78dae 0x132e265807a945b 0x1ea519cb3300f5) (w 0x24403d4a3f96ae 0x1ce639c807a8123 0x1ea52fcbb500f5 0xcd403d417382e6)) (q (w 0x29c658d807a866b 0x1ea3d7c5910f5d 0x16441b74a8f979a 0x57e0af807a86df) (w 0x1ea549cbb900f5 0x243403d40998132 0x95e12b807a921b 0x1ea1f2c59107c9)))) (q (q (q (w 0x1fec03d40118022 0x2916522807a8ff7 0x2aca149c29300f5 0x9e403d4a978b22) (w 0x15b62b6807a84f3 0x1ea3dec5910f79 0xd4403d4a9d9736 0x89e113807a86a3)) (q (w 0x1ea0fcc1f900f5 0x2c3c03d452d8a5a 0x295652a807a9543 0x166a401c80300f5) (w 0x1aec03d459b8b22 0x16462c889048d77 0x1ea2bfc57f00f5 0x1a4c03d440f881e))) (q (q (w 0x17262e4807a8d27 0x20da020c04100f5 0x7dc4a6407b9236 0x2a8e14f8422920b) (w 0x1c42553c2630845 0x13545dd445188a2 0x75441947118cee 0x13c4fd4ab3906a)) (q (w 0xe6e1d3839a93f7 0x20a255ac39d11f1 0x2ade41b882f0fa6 0x11e3bd80471041) (w 0x206455cc78f0f0d 0x1c7c22088189583 0x20943c3864d0f1e 0x2b563c78818958f))))) (q (q (q (q (w 0x2ae440c843f158d 0x118616f8460958f 0x283a56bc7d31041 0x1fcc5254a0f952a) (w 0x198c40788210dfa 0x1e9c40e86891426 0x204c34689bb05d2 0xdbc54b836301ba)) (q (w 0x1f1440d8a0f08fa 0x1f6c1e186711022 0xd6421483d507a2 0x2a0c25084530ece) (w 0x82c5978365102e 0x2b543c38ac70042 0x5bc22a42e98f0e 0x18ec370881d14ca))) (q (q (w 0x17ec31783c11596 0x7cc0f7826b1042 0x157c56181ed03ee 0x206c51381350e8a) (w 0xf0c33887870f8a 0x5be2e784bb14c2 0x17cc1b1c2af0f81 0x205c249890b01c6)) (q (w 0x77c05480b102de 0x2b0454184530ece 0x20443e2881b05d2 0xf0c39186710f0e) (w 0x163a054cac70042 0x15d42aa88210782 0xabc2af85e903da 0x1932058cadb0a16)))) (q (q (q (w 0x2a4071c8250e3e 0x174455c88190162 0x1c8c05488251362 0x2a63c383c30e26) (w 0x173c326871f0272 0x3745c988128163 0x4ec3a28ab110ca 0xd94214881707a2)) (q (w 0x1d9c1058609165e 0x114c0108b290952 0x2c4412843f1506 0x12ea058c7a70152) (w 0xba61b2816f92fe 0x2c6054812f0161 0x203a1e0c2070b5d 0x1c7c26284a188be))) (q (q (w 0x1fd416087a68953 0x18be0ef85088b1f 0x3740778965102d 0x1f064df87448dc3) (w 0x242e40788210276 0x4ec38081390c5d 0x18be21f812f0f4e 0x135c40f843f06a5)) (q (w 0x18bc54184cd0dc2 0x1e9c09d87451216 0x12a2266c80f025e 0x1314254c4cd0272) (w 0x18be13282c8899b 0x2b7a370c5b30ba5 0x242e0b08aad03f6 0x932378cb1f0de1))))))) (q (q (q (q (q (q (w 0x256a126c24f175e 0x2545194965818a 0x25639086bd0132 0x17941f9843f12dd) (w 0x1af41498a2c8133 0x29dc59a4293812a 0x4140a046bd87e6 0x25bc35e80ff088e)) (q (w 0x1f8c260809507e6 0x26614980991032 0xe541ce8a791041 0x150c40c8b3511f2) (w 0x204c26f8a71068a 0x29f417383010616 0xcb404c83f3086a 0x1a343d340ff921a))) (q (q (w 0x37407f80a50196 0x249a065c3f308fa 0x15cc2ec40ff887e 0x27ac463837d0a76) (w 0x1f9c3388675134e 0x2ad440c84410e3e 0x161441080ff104a 0x204c187881f09f6)) (q (w 0xb945c5833f068a 0xc8c2d98417115e 0x10d43c385af05ce 0x24c2c08097101e) (w 0x12c06587c714be 0xfcc486847d065a 0xf02025c09909a6 0x121455d40998b66)))) (q (q (q (w 0x12c18188190197 0xc7c4c081188097 0x181c30086a100b2 0x2dc05d8689133a) (w 0xdd4025869281ff 0x12c41cb80fe820b 0x20443e2881b0dd6 0x250c025802108c6)) (q (w 0x100c50140ff8416 0x12c01080ff07fa 0x20741058943165e 0x203c3e98821020a) (w 0x1f9c5c888ea81ff 0x7bc0f989570ce2 0xdc439b8625116a 0x206c09e87450e02))) (q (q (w 0x2dc08881df06ea 0x1e1c06f804b0042 0x3fc40c880f099a 0xdec0de857a81ff) (w 0x37c15488b300b2 0x206448a84cd0f0e 0x1f4c2f889e112ae 0x20443e286770896)) (q (w 0x2ec29a8821101e 0xbbc40e88d30a16 0x3fc173804b0042 0x245408500820b) (w 0x1fac19a84cb047a 0x2d7429182e507da 0x1afc4698199020a 0xb9c177881d09ba))))) (q (q (q (q (w 0x3fe025802101fe 0x2062082c6e3034d 0x25d20a0c0b11342 0x1e9c2c98ab1050a) (w 0xcb40968ac90a7e 0x1b9c3e380f908f6 0x5042ab84ed00c2 0x207c1058b2f0c12)) (q (w 0x1d1422586e911fa 0xe9c4ce86370756 0x206c375835f092a 0x1d9c59a80211022) (w 0x2b8c40789071622 0x121405482e5081a 0xdd405888191576 0x14ec0d1833a825b))) (q (q (w 0x4b440e8a650e22 0xb942068ae3101e 0x207c2ab84630152 0x112c374848511fa) (w 0x12541d3899d0d22 0xdd43758abb06be 0x204440d80b11032 0x1c44464853a825b)) (q (w 0x155c40f881d14ca 0x2e944ce88210d22 0x206c170831305ee 0x138c40f88131022) (w 0x1e9c449899c837b 0x13cc03782ed05ea 0x14840e98a65151a 0x1fd44078a5d0a16)))) (q (q (q (w 0x4b4206882115c6 0x204c47e81bd05ca 0x2a440887c51036 0x1bac1af84850282) (w 0x112c37484bb14c2 0x2cd4010820b0c12 0x2aec24a8b110ece 0x2c440c8b53102e)) (q (w 0x20744c989ba80df 0xe7c3a280210152 0x4b605888190dd6 0x2b2c5e781ed096d) (w 0x5041728417025a 0xe744108b11166a 0x2c440c86eb00de 0x5061e487f4825b))) (q (q (w 0x26ec1e88b4303bd 0x4b40a0881d082a 0xe741cf88210e8a 0x2a45a9881700de) (w 0x20643758abb090a 0x8425d897f0162 0x178a037cb11166a 0x259a096c3d5080e)) (q (w 0xa9c10b41418632 0x174411683dd0d0e 0x193432985e30b3a 0x4b40a0862d1362) (w 0x1f1440d881d14ca 0x1bac55d835f1022 0x298446380b11032 0x112c4cb84bb0e0a)))))) (q (q (q (q (q (w 0x168a0a0c81f104a 0x18b437181a71366 0x19342e88319032a 0x1f1440d84951362) (w 0xd7c05888191022 0xf643734195904a 0x2e0c4d88104834f 0x41641288111036)) (q (w 0x205c47e8195103d 0x2aec40984ed16a6 0x231c05888190dd6 0x11d20cac06f0976) (w 0x38a0dec8170162 0x502071c06f088a 0xe7c409819511fa 0x8422d81370e8a))) (q (q (w 0x1bac0de80a901c6 0x1be03780b11032 0x2c423081370151 0x7fc52340e380de) (w 0x65609b87448283 0x3f43e341bd873e 0x6f4375429381f2 0x1a2405d8606837b)) (q (w 0x12541d4842b0232 0xe3c3a282e7009e 0x204c19f88c30716 0x20443e2881b037a) (w 0x1e9c3fa83590152 0xb7c22c84c5101e 0x25fc55d806f05c6 0xe5410586090976)))) (q (q (q (w 0x2c440c80210dd6 0x26744e1891685c7 0x3bc18a8023016e 0x150417481b7090e) (w 0x25fc4d582e3102e 0x2aec25d844b0dd6 0x20443e2881b0042 0x1bc1ac80b11032)) (q (w 0x8e262880f0f4e 0x23042cc80cf103d 0x1d14409828f08e2 0x14402c80370072) (w 0x112c4d5895701de 0x17201cc1b7009e 0x18042f9849d074a 0x121c05580a70072))) (q (q (w 0x2aec37581b7004e 0x206440887c51036 0x203c3d3806f0162 0x8c2238767098a) (w 0x1643008a06851f 0x5444f80a71026 0x3741498119022e 0x2a440887c51036)) (q (w 0x1d9c3d387f500de 0xa3c40b8023088e 0xf0c36180b11032 0x2bea171c20b0c12) (w 0xb7c0ff858b06ce 0x204c19f88c285db 0xbb617688210fa6 0x204c19f8aaf0715))))) (q (q (q (q (w 0xb8c1768745073e 0x205c25386eb072a 0x20640548023051e 0x8e3fa806f0162) (w 0xe3c149842f0711 0x36419f889f0716 0x1fd405481bd1026 0x121403784611752)) (q (w 0x8c37583951576 0x1c02054c0b11032 0x1bac1ca80e3071e 0x203c3d381b7009e) (w 0x20640548817098a 0x17ca06cc0230162 0x1d1419683a5010e 0x121c00d80e301b2))) (q (q (w 0x205c0db80270072 0x8c55d86eb0152 0x206c3d384c5101e 0x2c440c88110f8a) (w 0xb043fa402380de 0x16d419740238046 0x204c56b88188073 0x2a638284ba80df)) (q (w 0x36622b8a4705c9 0x82a071c6af1115 0x23a452941bd856a 0xa4e477862e851f) (w 0x174a15ac5570e21 0x36c13f42e38a2a 0x9fe4a282cc81b7 0xbb633680ef1241)))) (q (q (q (w 0x841058b2f0851 0xbd625c83d1014a 0x1a32180c42103d5 0x1a4000430f8522) (w 0xc8e15c88268627 0xe4a17ac43105e9 0x10ec487432f84ca 0x2c9c0e243358866)) (q (w 0xcee1b58ac4838b 0x108c20f84071719 0x1f9a1acc975051e 0x35a1c4c0bd10e2) (w 0xe961af80d514d2 0x1e921e0c73f0595 0x27221eac83f017a 0x1a64374837d11ca))) (q (q (w 0xb4c168820b0896 0x198c42744078a6a 0x27241ca8555097e 0x112c34c86e906fa) (w 0x14d416982d10416 0x101e41e840703da 0x1eaa20acba11669 0x17e405e84218582)) (q (w 0x8442d08707165e 0x1a9a218c2d505ae 0x98c5a48ab10506 0x136c14182c88867) (w 0x2db406c42838d4e 0x114c5e78417170a 0xa0c12d8265109e 0x245432f84330ed6))))))))) (q (q (q (q (q (q (q (q (w 0x2f42fc86b10cf6 0x14d420e82750f56 0x2102141c419104e 0x2224434804f1282) (w 0xb5416984450762 0x175c4274417860a 0x189c28b8729118e 0x1d2410481ed03de)) (q (w 0x1943ad85110b86 0x15c416c87cd009e 0x1dac131800109da 0x209c141883f082e) (w 0x512104c4070832 0x210c1048391077e 0x20fc20b8111060a 0x101c20c88270506))) (q (q (w 0x8241ff8a888413 0x1dac05682ed1082 0x209c16a82d3082e 0xa0c41f83050832) (w 0x8260008421080e 0xc8a141c0bd0379 0x17e435889150cae 0x98c03a42d9817a)) (q (w 0x18644a3837f0a22 0x15c43286270c52 0x1dac318813b0e92 0x1d616982d10272) (w 0xae441380df0c29 0xf9c23e42ed80ae 0x210441f80dd14ce 0xabc19c82d9059e)))) (q (q (q (w 0x163409e802b0ed6 0xf2c0ff83c90d6a 0x1d43c582ed0e92 0x1d6104884905aa) (w 0x2544245819f0319 0x25417288410542 0xb5426e89b50bca 0x2e1a0c6c2b9104e)) (q (w 0xb661508b811202 0x1684384867b0c16 0x211416b818d0422 0xae4413824505aa) (w 0x82442480751086 0xb5416b8a3680eb 0x213a176c827031b 0x26242a689dd1596))) (q (q (w 0x2eac42082ed09ba 0x7fc06e82b9104e 0x2454381874909b6 0x1ac435480570cf6) (w 0x20fc05e85f90f3a 0x212416a82d100ea 0x2c9c40140758412 0x1c645b842ed89ba)) (q (w 0x210419cc3050696 0x8442188129107e 0x212416a82d705da 0xc8c03a883d0412) (w 0xb541698a7280eb 0x2a6054818c8253 0x63626e8b5d1005 0x1eaa03ac0750ff1))))) (q (q (q (q (w 0x1e2a1bfc0750576 0x26240878841043e 0x8a404780970fc6 0x7240e2860f05ca) (w 0x20040cf8165038e 0xb4c49186f114da 0xdfc41384dd048a 0x1eac10488490582)) (q (w 0x1594401408f80ea 0x2a41048849011e 0x23c15d8826811f 0x247203ac0750f56) (w 0xfcc1a58909174e 0x209c5d58840811f 0x13c06e82b90e62 0xb54168879d022e))) (q (q (w 0x1e943588915017a 0x20fc16087ab017a 0x7264518748838f 0x13cc02b83950a16) (w 0x251c481838506fa 0xb4405e87a50d5a 0x211c41f82d705a6 0xd741c2420980ea)) (q (w 0x20f41048420843f 0xe540e441c7838e 0x20f41c2837d00ae 0x1f9c420878b011e) (w 0x17c4320867b0252 0xb4433b89470416 0x209c16087ab05a6 0x23e28581c70572)))) (q (q (q (w 0xb44047897d09e5 0x2a403a884705ae 0x2a4413408f8646 0x71e28586e08153) (w 0xb92047c08f0ff1 0x111c3d241c98b8a 0x12ec53084f90496 0x994131884f0ed6)) (q (w 0x1d442382d705a2 0x23e047816f0413 0x19ec4bf82090599 0x142c2c381ed0be2) (w 0xb4425d8a6109e6 0x19dc376853b0aaa 0x211c047884905ae 0x1daa03ac2d300ea))) (q (q (w 0x4a2047c0b30266 0x826420816f889e 0x822125c2b90ff1 0x137c15c8827012a) (w 0x210a104c7f9048a 0x1d2421f83c3135e 0xb9447d87f7109e 0x10d42d782f90b66)) (q (w 0xb5c1688093012e 0x1d442588470ff2 0xfdc52683f70412 0x209c0b788410e32) (w 0x19ba049c2090496 0xfcc5c586d9060e 0x5bc42088fd0126 0x1fe4104824b104e)))))) (q (q (q (q (q (w 0x1fe2049c7f90842 0xa0c3d540978582 0xb44049883f012e 0x92c054409385aa) (w 0x1eaa049c093012f 0x1d2421f83d5026a 0xdf442788430742 0x29844a386d11156)) (q (w 0xb4425d867712fe 0x24c41e82d705a6 0x24e03a884b108e 0x2cbc3fc83d50841) (w 0x15843d540a98416 0x31c3b58841104e 0x183419a8a250572 0xc1410586090ff2))) (q (q (w 0x29ea063c0930152 0x1d242838843033a 0x1d442580c700ca 0xc1410589430ff2) (w 0x1e2a054c0930152 0x11c43d580e5025e 0x31e16a82d30252 0xf543d2808f0f55)) (q (w 0x31c4208095107e 0x13741058641165e 0x24c04b82b9104e 0x19ba047c2450ff2) (w 0x1fe405483b313f2 0x24e049809709ba 0x20f4455808f1085 0x212c16982d10126)))) (q (q (q (w 0x23e105869900ea 0x212433b86ed1591 0x212c16b82d3011e 0xaf4408407580ea) (w 0x1a4a03ac7f900ea 0x29bc4b0408f85da 0xc1421b890e8127 0x2a626e85e4812f)) (q (w 0x1afc063c17b0001 0x4a64a8880281cb 0x137428086bf03c6 0xfc454e416f81ca) (w 0x67626e812882f7 0xac29982df126d 0x154c10e8a3f0fd6 0x13740ce804d139e))) (q (q (w 0x5bc35f88d30332 0x8940b2860e809b 0x137415b8151036a 0x1afc0b7817901ca) (w 0x176c2d6404d809a 0x1afc02684dd04aa 0x1374094816f11a6 0x3962178372809b)) (q (w 0x1b5a094c2fb1195 0x16ac4d1843f0bb6 0x39602684dd01ca 0x137409486ab05be) (w 0x13742f289cf009a 0x39605480e48253 0x24415b800d0369 0x65c0eb823d14b2))))) (q (q (q (q (w 0xbfc49b8a4f0316 0x137416f8b69064a 0x4a40e58547009a 0x2048c0a9033a) (w 0x244072863503ca 0x2a40ce81290a8e 0x58c29485cc82df 0x5e43fd84fc82f3)) (q (w 0xc140b7818b0a06 0x24417280e5164e 0x67409481cb0152 0x462026c4dd009a) (w 0x123a048c05901da 0x15342c540a991be 0x45c45b82c881cb 0x5be46281188253))) (q (q (w 0x28741a58121178d 0x5e61f38a7e8243 0x42e23f88070215 0x21ca0c5c34b12b9) (w 0x66655d882f004e 0x262a0cec8a70851 0x1bcc01041b584fe 0x16b20e5c2e7060a)) (q (w 0x16fc44541c7838e 0x275c40b41d79336 0xcb40eb8abf10fe 0x142c35c8565139e) (w 0x66a0ebc04d11a6 0xf441f981d70bb6 0x234c35f843502fa 0x13741858aa11006)))) (q (q (q (w 0xfdc2f289a282fb 0x277441b41d789ba 0x20f2c821114a 0x5f40eb81530362) (w 0x75e26e880312a2 0x137459e8a3f001d 0x140421784ca801f 0x6c40d681b3001e)) (q (w 0x200c4a8817d001a 0x26f2007c1d709ba 0x8840f1817f02c2 0x2a3c2bf85b1148a) (w 0x3c0a983f7044e 0x200c4a8817d03ae 0x294306400f89ba 0x5fe28985d082fb))) (q (q (w 0x1bea0d6c1350e8d 0x18241cc80910772 0x1d410586eb1576 0x6ce471824e8363) (w 0x28e20ebc35714c5 0x1ec21141e3888e 0x63c4f888b28413 0x236c304820d0372)) (q (w 0x1a3433287330412 0x1eec44887e90416 0x1d403d879b106e 0x88605e868c843b) (w 0x1a3410482490cc9 0xaf4410807b106e 0x1eec08380dd0002 0x221a03dc10101f2))))))) (q (q (q (q (q (q (w 0xfe403d847d0196 0xfe403d8a771506 0x1eec05e870c8203 0x20dc4e3845e820f) (w 0xa841794209848a 0x8961fc82250b5e 0x40641081010411 0x11f42428225106d)) (q (w 0x10641fc810100f6 0x1f6c1bd86ea8203 0x1e6a112c5090413 0x11dc4b942279132) (w 0x26c03d8009001a 0x2b3c0b685fe8013 0x1d405e86a704a6 0x128c0838886847b))) (q (q (w 0x89c3dd410790da 0x11f441b8107044f 0x12e441087bb017a 0x81c00082c110da) (w 0x26004809b00f6 0x225a04dc2910439 0x11cc25241078a0a 0x5a419481068497)) (q (w 0x1684129839109aa 0x6f4381860505ce 0xf4405e844b0976 0xb043dd83f510da) (w 0x1ec39884e3113a 0xcfc17281c30202 0xae441b410787de 0x41c15e88210422)))) (q (q (q (w 0x92c23f8101009e 0x2f4284807b009e 0xb043dd82bd1042 0x41e00083f510da) (w 0x6f63988a6b1551 0x14220e1c9570895 0x12ec3028253003a 0x98412e85fb08d2)) (q (w 0x20dc3dd88910fd2 0x684108804300ea 0xa2441b8a4d113a 0x84405281c30516) (w 0x41c15082750202 0x10a0e1c83700f6 0x1dec125c263015a 0x4040e1809d0142))) (q (q (w 0x2413a87bb106e 0x9d404d807b020e 0x208204ec10100fa 0xae404e81078972) (w 0x1064004409d8002 0x70e26a889c8013 0x106441b8139044d 0x1d6402b875a844f)) (q (w 0x2084108885d0276 0x2f4113877b061e 0x27425c88210422 0x1eec0808419106e) (w 0x89442e422790da 0x2f404e8227110e 0x41e08387bb10da 0x1ec00680c912e5))))) (q (q (q (q (w 0x11a064c10707ea 0x20843dd877b015a 0x27dc050809a844f 0x1ec03e80c9044e) (w 0x240808419106e 0x1baa004c10707ea 0x4c409988870e86 0x2204dc009013a)) (q (w 0xfd44b94009857e 0x11c052875f10da 0x20dc03d809b0012 0xb3a004c1010832) (w 0x106441b891f0a36 0x1dec25c882104c6 0x9d43dd80090272 0x247c10881b2808f))) (q (q (w 0x18740c8407b906e 0x1ac4028867b122a 0x26e03a83650cfe 0x872050c13d0c61) (w 0x23d403e80010572 0x9d43dd8009008e 0x271c05e81288013 0x2a426d40479042)) (q (w 0x45a064c82100fb 0x1441d640a98152 0x19f41dc869d0122 0x40603a84870df6) (w 0x12083c4470ef5 0x1d42ff400580ea 0x87603a86008323 0xb72113c0750d65)))) (q (q (q (w 0x1d44ce425580ea 0xa4603a868884ff 0x17da15bc0750be5 0x1d43f742bb80ea) (w 0xb0603a8606857f 0x2e62167c0751705 0x1d41dc42d180ea 0xb5603a846885a7)) (q (w 0x17ba079c07501e5 0x1d439742d780ea 0xbce03a840885bb 0x196a17fc0751349) (w 0x1d41ed430b80ea 0x17603a805c861f 0x281a191c0750735 0x1d4152432580ea))) (q (q (w 0xca603a8464854b 0x165218bc075062d 0x1d41d7435780ea 0xd9603a89b286bb) (w 0xe921b9c0750df5 0xc4c347407580ea 0xc4e3068ae907ee 0x26633380990cb1)) (q (w 0x382018c2b90061 0x37c39940e18222 0x1e9c137881e86f7 0x10440a6820d042a) (w 0x60c55981850cca 0xc04173800702d2 0x37440284e102ce 0x12e402482b913fe)))))) (q (q (q (q (q (w 0x40c034834d14c6 0x160c0f5418581fa 0x58c0b281830ade 0x12ac2a8840f0452) (w 0x254533836b09be 0x12407e8185121a 0xe3c458800d000e 0x1a41a68a630572)) (q (w 0x7dc42841638972 0x19ec0c1c41f0592 0x58c25241858be2 0x11a0b1c069069a) (w 0x4fc5118453030a 0x8440581ab13fe 0xd3403481630972 0x3f4081810901ba))) (q (q (w 0x9be53782948453 0xfb41374295881a 0x1de03b882084df 0xae605e881509b5) (w 0x11e41e88a2300ee 0xa54172891306d6 0xe5440282e71162 0x58c25c8021071e)) (q (w 0x40c06e834d00d2 0x1de08480fd13fe 0x28541378a29141d 0x17d41c788b100ee) (w 0xd34003806902c6 0x9be3ea87b280ef 0x8a4081805f0285 0x23cc137405f81fa)))) (q (q (q (w 0x27044cc41438042 0x2f4147881e84df 0x840a1826f008e 0x1e1c31c88188287) (w 0x11c141881f101e 0x11e41e8812713fe 0x27fc02f8143090a 0x2014173822900ee)) (q (w 0xd34034838f072a 0x37425c81630042 0x11e07e81030212 0x7ac2c185370add) (w 0x154439c84ff06da 0xe3c402804702ce 0x1241a680690bea 0x1a42528163000e))) (q (q (w 0x27744504047869a 0x2024c81f106a 0xe544354047808e 0x2af202fc1bd0836) (w 0x11c0ab8047177e 0x6fc3944069900e 0x90c4a683990472 0x1de37586670b7e)) (q (w 0x9fa07ec3f308f9 0x93c2db8213056e 0x4264be87248207 0xec42b280450641) (w 0xc541af88a6808b 0x17542cb824e824f 0x4e43b4414384ca 0xab413885fa82c7))))) (q (q (q (q (w 0x19c4061841f129a 0xcdc2f041678786 0xa2401d828a837b 0x1994124868c83d7) (w 0x9be21382ca8453 0xa0e13180ad00f5 0x294145c60d0ac5 0x20dc108807b0da6)) (q (w 0xdc365407b923e 0x1fc00b80f2852b 0xbca03fc03501ae 0x132418d80170912) (w 0x250c06b80d507fa 0x6cc01a865d0c36 0xce0568033049e 0x132400b80ed00e9))) (q (q (w 0x35c08b85c307fa 0x2b430d86091286 0x12242cb894e802f 0xadc12a821b01da) (w 0x27c30886130c9e 0xc7400c80810816 0x6611880d701aa 0x122418c810305ad)) (q (w 0xff426480ed003a 0x22d436781170b86 0x8c400c86170c3a 0x197450d85d704a2) (w 0x2b401980170e36 0x6615b85fa802f 0x2352019c4dd0995 0xe741c040758916)))) (q (q (q (w 0x27e177821e8103 0x1ada06ac9391041 0xf9414c40d78d86 0x84413441038a42) (w 0x2904498862e822f 0x80e1018490843f 0x8c608c805b04bd 0x8c212ac1ff0001)) (q (w 0x40634681190202 0x16c05fc2bb017d 0x8c604884130cda 0xe5c1cc839d0201) (w 0x40610586410c12 0x293212fc0c112c9 0x1dca07cc3f501f2 0x8cc3cd426987be))) (q (q (w 0xa6619a860c8467 0x104215dc2cf02b5 0x2434742f3966e 0xc060fa85fa8013) (w 0x2dea18cc0650001 0x180c148431b8b6a 0xc865088434863b 0x1c03083090f09)) (q (w 0x1860d88026800f 0x1322184c0bd004d 0xcd6168842b062a 0xb021a6c0dd0e19) (w 0x27f42df436b80b6 0x3bc054436d8dd6 0x7400f81d48153 0xec01e80ce83ab)))))))) (q (q (q (q (q (q (q (w 0xdf64b6876c8077 0x21da0fdc1fb0001 0xa84553437f9376 0x136c03f841a870b) (w 0xe860b486f68737 0x18144bf81430851 0xec08c4143918e 0xd41af819c8077)) (q (w 0x2aec5978315003e 0x82c3ed868d0a12 0x1f6443a859110e6 0x1f44093419d85d2) (w 0x89455d86eb10ae 0x1a342848035003e 0x49e1058b2f0852 0x21d4439821d0669))) (q (q (w 0x250c0cc84670fb2 0x1a34214808b006a 0x82c597842b003e 0x49c21541998a12) (w 0x82c4dd8b2f10aa 0x21641128882866b 0x1d44164335866a 0x7261a081c880eb)) (q (w 0xc540d3863706e5 0x2aec3758b2f096a 0x7b456541a78416 0x1a8413f435f872a) (w 0x12541cc831f04ff 0x1bac4bf89470c7a 0xc7e25d86771576 0xdce19a8a8b0fb5)))) (q (q (q (w 0x203ac075105d 0xf404f43a583fa 0x280c45c80590232 0x25fc4a3863d0732) (w 0x2aec37580bb122a 0x26ec2f884bb0cee 0x64431f43af85de 0x21ca1dfc1710773)) (q (w 0xb1448043cb91a2 0x175c4768a0a858b 0x148434d43d58a16 0xf9605e893a87b7) (w 0x1efc4e086610f75 0xfbe41c834e87cf 0x204a1fac4850901 0x206c05e87c5075e))) (q (q (w 0x1b7a1b9c373017a 0x26fc41643af856e 0x19c416c43f78e9e 0xb6622589570786) (w 0xbc640f82f1102d 0x133440b83690f0d 0x101e266878686d3 0xba20d3c1a71031)) (q (w 0x1c0c2cd81a7017a 0x1c5a0d3c0210896 0x9941c442e9809e 0xe2640b879110fe) (w 0x2214204c2a106b1 0x1f7444088870817 0x103e2048878881b 0x49e05e81270de5))))) (q (q (q (q (w 0x105e41d86430f7d 0x2082210c2190f51 0x1f14407881f0812 0x3fc40944279036) (w 0xe8c12640ff817a 0x10a638085088747 0x1d14215c39f0dd5 0x87436a442f817a)) (q (w 0x25e444a443189b2 0x1e1c24688168867 0xddc1bc846e886b 0x10d621a881886f3) (w 0x20ec4a681ed06d9 0xdb61e580ef0d2e 0x6c641881b1101d 0x182408c848b06f1))) (q (q (w 0x277440c43798416 0xde4417888b089f 0x6c60d8882e88af 0xaf422b82bd06d9) (w 0x17c433d844b1356 0x12e440b436d8002 0x17c4150867b0c5e 0xdb422bc82d10fe)) (q (w 0x116609e874686db 0x20ec22dc93d0c99 0x4e44ff8ae488cb 0x20ec225899708ca) (w 0x284387446586da 0xa845204467904a 0x206c5044469904a 0x108c106818f08df)))) (q (q (q (w 0xfac20f82f313a6 0x11c6225895713fe 0x2fa239c8bf0999 0x85429a82f104e6) (w 0x11c41798423029a 0x9c23989ff07d6 0x255c0db805b00b2 0xaf423481110896)) (q (w 0x3bc22589570002 0xb5a178c36d08ca 0x1424346865900b6 0x24f415e880f0c62) (w 0xedc06187890272 0x17c433d844b1356 0x20ec10586090122 0xbc40268001106a))) (q (q (w 0x1c7c3f343eb86da 0x11963808787027a 0xf8c05e83b7080d 0x21c20180050d46) (w 0x12419985a7159a 0x6dc02d8001057a 0x2441f580ef004e 0x1ba4304867b0e7a)) (q (w 0x112c10585f11356 0x161b682f1009a 0xbc63fe81390f85 0xe4a1dbc1390ee1) (w 0xaf440b826505e2 0x21fc2f8867b0002 0x161b68005105a 0x29405e800f0ac5)))))) (q (q (q (q (q (w 0x5f6027817c85e3 0x20a443089dd1025 0x20ec34b864c86db 0x9c0be81b687d7) (w 0xda2203c3eb02fb 0x158c0d383d90476 0x2cbc33d836d080e 0x112c10585f11356)) (q (w 0x8ee00284ed0972 0x144029822f05ad 0x108c284868d0cb2 0x12e44f98422845f) (w 0x1600288290542 0x16221b4c48f105d 0x142c50a8b7106ce 0x175c21d844503da))) (q (q (w 0x19ec4638769059a 0x47436786c7002e 0x5e3e48831091e 0xeec53d81551511) (w 0x203c34b8017105e 0x6bc12f40179076 0xf443128ae91356 0xcb402789410826)) (q (w 0x25841c884610686 0x2a120d7c305130e 0xfa438f8ae9014a 0x6bc1d88a15088a) (w 0x7b40b741af85da 0x1104524804f0e3e 0xbb40d783bb012e 0x8ec182801701de)))) (q (q (q (w 0x49200bc4b9000a 0x13426e83690a72 0x17f20b7c83b0ac6 0xb34353892f0326) (w 0x19ec32f88c7055a 0x1b1c14980e90b82 0x122c03e84f10d9e 0x20c42b1882f06d2)) (q (w 0x26e203ec83b0f92 0x5561dd8a8902aa 0x4a607089ff0251 0x1da44d4898510f9) (w 0x55417381290272 0x2f40b7807d0776 0x8ec41d880f0d2e 0x1f625c8563000a))) (q (q (w 0x55635f81e90721 0x172400883490921 0xbec17283f10fd6 0x57c5938a8102aa) (w 0x55626e89f90766 0xfc42e488bb0021 0x27e40af8155142a 0x4626e8a810766)) (q (w 0x2a120aacb531115 0x55423a8265017a 0x1e1c249811482ab 0xc24150881f099a) (w 0x12e42b181550222 0x1400b801100fa 0x12e408882c30476 0x130c0b483d4800b))))) (q (q (q (q (w 0x1422b401192f6 0x5e500834e800b 0x20a44178727106d 0x45616985fa80fb) (w 0xa7414d803703ea 0x1a0c18781b7004e 0x209445282110cca 0x55607788950fe2)) (q (w 0x3bc105864106f1 0x5be4f9866082bf 0x1f40af885d10c2 0xc2a0c9c0050972) (w 0x12fc02c81af83ea 0x6cc14e80b9036e 0x222c4438211043e 0x20644cd87dd1102))) (q (q (w 0x1f4077819310aa 0x21ca03ec4b9000a 0x1f4429887b0fa6 0x4ec415407d800a) (w 0x18243a3813d0c62 0x1a5c41b820b120a 0x4e448d4193901e 0x2084141821f0ef6)) (q (w 0x1f425c819301de 0xa740d741b3800a 0x6143a08753097e 0x18c405841858e02) (w 0x16402d8185027a 0x6cc31581b7004e 0x12e40c980ef02aa 0x28aa0aac00500fa)))) (q (q (q (w 0x204c10f811712d6 0x64c077815510c2 0x45e03e80050972 0x2a94482877d0f85) (w 0x197c25c881704ca 0x20b443f887b0be2 0x1f6002807d022e 0x1ec08bc04f036d)) (q (w 0x144108837138e 0x20ba03dc4b900fa 0x55641d86970cc2 0xdd427681a702fa) (w 0x5f603d84b900fa 0x21ec43989cb102d 0x12e4002817d10fe 0xae409d80e082fb))) (q (q (w 0x25c173856307b2 0x1d1c1de80650722 0x203c34b8001120a 0x1f425c817d00f6) (w 0x158c5d580b080f7 0x6dc48a804f012e 0x12e403e807b0be2 0x241443d407b82fa)) (q (w 0x158c09d83888327 0x64c3a78065012e 0x21fc40b82650002 0x12e40be807b105a) (w 0xa6203dc00500fa 0x158a03ec1b7009e 0x9c02780bd012e 0x184410417d836e))))))) (q (q (q (q (q (w 0x20dc42e88870972 0x1443d88910fd2 0x15c496863080c3 0x12e40db80271042) (w 0x217441b887b00c2 0x1c9c4174061800a 0xa7414d83008327 0x2064211894d05a6)) (q (w 0x1f4c3ee88811336 0x64c0db802700b2 0x21520c9c0610972 0x12e40c9886102de) (w 0x117c416416f80c2 0x5bc43f881704ca 0x2e41dc416f8972 0x21c4c78659049a))) (q (q (w 0x18bc19981f103ea 0x203c34b8835097e 0x197c33d88311076 0x1cf42f889150122) (w 0x207a0c9c44b0dd2 0x12a423240a18142 0x87435283e3017a 0x169c56680870806)) (q (w 0x119c0c280a10666 0x6dc013862b00b6 0x24439e819301de 0x19042f889150cf6) (w 0x24622586e90416 0x9944828a310ff9 0x17c433d887f102e 0x2860b780610972)))) (q (q (q (w 0x1474482813d0e95 0x12e4050809113e6 0x444030816f009a 0x342030c07b09da) (w 0x183414c81d7001a 0x20da003c065000e 0x12e4002800d82aa 0x2a2048c07b009a)) (q (w 0x14443882105e2 0x24403d804d0972 0x209417880268143 0x346048807b0972) (w 0x10d44d7813710a1 0x266c38f82650786 0x34405084b9009a 0x198440c416f80f6))) (q (q (w 0x291446381c6830b 0x1b4c0b48627040e 0x61417883c71756 0x5bc2b180ef09ba) (w 0x24405080d11472 0x1ec002804d09ba 0x1a9a048c4b900c2 0x25c0438563131e)) (q (w 0x1d1c0d58065065a 0x432f81f103ea 0x17c425f8423120a 0x203c34b883702aa) (w 0x1441887c91076 0x21e25c806100f6 0x277c052806d0625 0x44418280070152))))) (q (q (w 0x158a050c001110e 0x1444380a10192 0x24425c806100f6 0xa2a03dc08701de) (w 0x9c02780a5017a 0x1c7a050c825036e 0x24143a8407d80fa 0x1f43308001000e)) (q (w 0xbfa003c111060a 0xe9c05b8291169a 0x1bac013835b090e 0x206c3e2881f1576) (w 0x9944cd826d04e2 0x7d81de 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,174),(2,9150670555078358155295),(3,22655884880275353155991462852322921363885728948255),(4,8855450541172038983792),(5,9187564043223227007144),(6,9150666047628292571194),(7,1058472920454709362),(8,4685796232328693161147684136353847),(9,1053922586415644778),(11,8043708219789519994939),(12,247603725516224686323537100806),(16,14362787926),(17,12214755382),(18,1040418382992457758),(19,50031738740758),(20,6862904954079951667249),(21,8892398125847945208020),(22,69823804979453883109982376),(23,13826056343),(24,132505044115601),(25,71032915243979706371031154),(28,4464630027629118283801),(29,10552019549200142417931),(32,1121525515335147634),(33,517946396499173398),(34,1085496716705767610),(35,14698537099),(36,11807033228537045106794),(37,986406528108871734),(38,1058472921126355058),(42,70730462468694406227099762),(46,23575307942155871548686342),(47,319901816720906870535434266008458533003278),(48,9150625511934453563423),(49,932325396946477086),(51,127006882013353),(52,8670960626971927199878),(53,1342130966025822218),(55,1080987069697146934),(56,5050916749743348250800121921994896),(58,67707889516568129596506134),(59,299615343193583919777550975007),(61,614088083216754593187549110303),(62,337598992448158062511399517691664535068703),(63,3189387694595822031315563472855020985810862095),(64,66196436765371994835509262),(67,74961924193756042100162591),(71,8892389116448727548018),(72,74962071826273025494048799),(73,1040453024387555530),(74,8338914727845095194738),(75,1040455223410811022),(76,7748177509188844838934),(77,19109680905699914192738925119757533201),(78,1080984320984899696),(79,463918595677175822),(80,5030609572572538284399510445056031),(87,8264825944947636297751),(88,123707272880182),(95,212942008510136900825406062598),(97,21475827765),(99,15503515783),(101,1810529),(102,4464634545524209098801),(103,58830449360938),(106,8855274924974552252467),(107,226506979418191),(108,72846304036467440092774576),(109,101717040857256),(112,981886983817388059),(113,1117015867520909405),(114,1085497266796888209),(121,222846737750257574251306500102),(123,66196141946249930454310970),(124,8670956121173276205203),(125,1085496168560591049),(126,990912328974418034),(127,4766908536861892264854642502131735),(128,19109680920556404512522981911174570010),(129,9187564043223495475315),(130,62478746290117686690466504409036161078),(131,1121528263039909912),(132,517972787999858726),(133,66499000662538279307149450),(138,2028377149487147582856308617043978),(139,78621188775967),(140,157232243359758),(141,157232243326990),(142,6510018589),(143,1080993112984207494),(144,8855495625552529318023),(145,9187564043226314358990),(146,69823804902845401987997718),(147,927794855391191071),(148,8043618171433720733718),(150,517967839459205205),(160,9187564043224904753297),(161,15532703508846111809558),(163,80273610948643),(168,91819019944070),(169,94018043199622),(170,9150593969143264714810),(171,124804368777350),(172,1085496717511073962),(173,14905419600110310195234),(174,557129238521819793298523873311),(175,436899196936085535),(177,1013412181276311576),(179,1747463182584512546),(184,1324114368224616454),(185,9187537021625127215218),(186,1121528813870391469),(187,132506722214088),(188,120410953392282),(189,1121520566324584562),(190,571996307864988775972656832543),(191,1693419988130259017),(192,3948040130970779901969),(193,11807033199946923647036),(194,8264961066682097795126),(197,8670956121173276180594),(198,1085496718316494962),(200,1823976541990764550),(202,819741454112309264),(204,8265123232001066000406),(205,9187577556224219463794),(206,67707889642668919162658838),(210,30225285546889652440727562),(211,4543799557759349082959569777967135),(214,1013412181410529296),(216,4543720319922070792129748031234071),(218,4169401060403506970641),(219,50031738740750),(222,13355924648407215857675),(225,8855491060922825105507),(226,1085496717980836020),(228,75264672234066509316030578),(229,8523328116590299766815),(230,1121528813870096557),(232,1121528813870252205),(233,9187527987483609186358),(234,517972787932028935),(237,71335294263840300300902575),(239,963870386419859479),(240,1450127),(241,8855477611153751400601),(242,11807033231835579990128),(245,1414163272303001611),(252,4206294548001371447310),(253,16174686381),(254,1121528812326477993),(257,1085494517749325969),(260,436896997912526863),(261,428),(267,11289668611578937106450),(268,1116992773749694494),(269,11289920815357093109778),(271,4464630012784167804954),(272,47832447049754),(273,1585329197751689233),(274,436896997912600598),(275,123623216985037856336625674),(276,2213875032562933686298),(279,34456525933561299570180113),(280,47521746761534239977301491585122500626),(281,1117024659453141020),(282,123616834501696630471065634),(283,7248511035),(286,421969577030705656456758333513648002187274),(287,3579078221850168516630),(288,53330273828895),(289,53330340937759),(293,517946396431867929),(294,93702598165047054264844328),(298,16174686353),(299,62678270173213),(300,56221839815635784063762582),(307,11437526317883373985814),(308,118207701319704),(311,4243021385370123501594),(314,159),(315,614054529363309102598229131288),(316,9187564043223428407410),(319,1526775254897754184),(320,96725502816238651771805737),(326,15089981642828597755938),(327,62129588371516),(328,1837523629186318408),(330,32040223802813787805122575),(331,1058472916629209118),(337,11585073224685896048666),(338,2434168959229534236064487764787234),(339,1711431637256331309),(344,277331515939561726010775109666),(345,1085496166949920910),(346,517976086736068650),(347,1751918947952836614),(349,247617327739620395210714185762),(351,14942272545964605792262),(352,15089702383366206349318),(354,777461105199692869254003482673),(355,9150639005135377670199),(359,1824012831176761416),(360,1837523630058872904),(361,14351814606019314769930),(362,14351832620417824284678),(363,34456525915544701768908806),(364,517972237975248951),(365,16643981342),(366,1825612476385536330874805383479311),(369,13872496542763081728041),(372,10552519497145681829919),(373,8855364996965891448886),(376,71032915135853724371771415),(377,65892287042749350055206967),(378,1728663),(379,1121523315976560841),(382,483376),(383,17780452833154253255857309269266481170),(385,123709890978007),(387,8670956121173276352647),(388,409875398806396959),(389,16616546745664767841152857628687286278),(390,1450043),(391,30226060341671993282936863),(395,117578587760863920896786449),(396,13892722831),(397,1711434386572673083),(398,247613398103517349159771635746),(399,34458075644730321106755654),(400,968387732626915470),(401,279804675603033005058632851490),(402,1837662168725332047),(404,53171148218447224378777975823697911814),(405,62128917274683),(407,544967994196090902),(410,8486511193478461120534),(412,8892389116448727556303),(413,1085496168627806413),(414,7785513020),(419,1080992564033462302),(422,986341650546778134),(423,62128917282875),(424,8670956121169920614514),(425,9187564045424532250829),(426,14831853648),(427,36573695829050971809660945),(428,36271980955053269495283746),(430,389297983337219435691907687651816637612038),(431,1121528813869211697),(433,117279825469321911719968797),(434,30226724577590380878692386),(437,123615579906890551015989263),(438,11807033213143882317902),(439,1067473522573025395),(440,1288072926217846801),(441,38219848648653857460217653933961306143),(443,6510313552),(445,270248416054075421),(446,1013423171090743320),(447,8486484108109022879766),(448,66196436693305054948745230),(449,199018853261347),(450,3959873561),(451,1080992568462647392),(454,108202661326179745518772275),(457,265743168031678486),(461,3189387694596410226152479505917456351202844694),(464,1058472913676066855),(465,51509653890049997393332488773183012898),(466,136905372598441),(471,1625818158386462726),(473,1058470171138973835),(474,8855419053355559501905),(475,1013429773462618136),(479,30829084315358019092299782),(480,11806997157955764715550),(481,413),(484,1085494517279613073),(485,8265123232001669980187),(487,72543814313632103021019278),(489,8855364983771751915550),(491,1085496718383653079),(493,9187564043225038971025),(495,123709487775768),(496,12470404365078758055954),(498,93695994163116321102151711),(499,9150666024536668643358),(501,1116994974384021562),(502,120410819158130),(503,67707889390466241189601310),(505,120410953375858),(506,986399379404070995),(507,981886983012753498),(508,120410684416114),(509,792729752825872427),(510,23623114844),(511,1013430327111704779),(516,36271980955053269495275554),(517,4746638480664071684616232544722978),(518,72544183261976541432381499),(519,4746623625383600260052933352579106),(520,517946946456313882),(521,1288079525166702606),(522,1121528813870309583),(523,74960263716537143962845198),(524,187),(525,1288077325875011598),(527,491568),(528,1116994974384373790),(529,491576),(530,188022327492678),(531,72544183090873840855564342),(532,7600878292668978028566),(533,6510206993),(534,1540278906820018198),(535,55011437891655853712597015),(536,34458297014635613919461382),(537,25234964581),(542,981868287690743863),(546,14430077081),(549,416),(551,11806925113554323111995),(552,3394610782212584783901),(554,891425031574052344718489354278),(556,1013412181007876112),(557,9150422813661633339450),(559,483384),(564,94909827244530060749135898),(565,8670987648569691291822),(566,1040455773166362759),(567,450642212826580781818586660874),(570,123157516869686),(571,98416425255046),(592,102266795655222),(594,986402131404865678),(598,63778184716348),(599,12618009843415447429145),(600,193520556695625),(601,3579082725447916797974),(603,1515568),(604,183),(605,420),(606,1013409982387240976),(607,8120623152),(609,1044962122311327951),(611,193520556802128),(614,123707273224246),(615,4243165518150721036314),(619,6715096760428079038481),(621,1288077325875011610),(622,129208120270962),(623,15705358563),(624,15436898419),(625,15705333875),(631,130872677099352133174812694),(634,1612345298024603689),(643,193521630584849),(644,2080555022),(646,2434171436923296868801944423374882),(651,1121528813870309552),(652,8523364152535823220878),(655,13724918087124272185396),(659,136904701452454),(661,9187564032779678744752),(662,9187537018878160076914),(663,62129588420650),(664,74962293200719307437859016),(674,1121528812594897041),(678,132505379938449),(679,8670987641972487217325),(687,393245),(689,14362820694),(692,1058458625931321514),(693,111829881547431942942285874),(694,616566985978867816384903127154),(700,62128917176349),(702,277330306866190676790396420130),(704,990912325082046578),(711,12214255646),(719,1044962121035858055),(721,544998784414605372),(722,134705409581170),(724,1085496717511106767),(728,124258908258418),(735,8121024568),(738,136905641074802),(739,136905640812658),(741,134704402956403),(750,6510305360),(753,63779392733266),(754,15168348274),(755,62871780481830575305588880),(760,432),(762,8486466158039661658246),(765,14315123789751604543522),(766,2312442300355490579888528234397714),(769,15089887040847405711394),(770,3449143),(772,3514655),(773,3547451),(774,1040449725315334286),(782,3547417),(783,684626315781218328),(784,3318043),(785,9187564042676491477199),(791,175929981108279),(792,1013393482733314071),(793,14794739135668052885538),(797,3186983),(802,1010267275345448851108805279782),(804,8486488679886492393677),(805,277328793864097631546246447120),(806,8121114680),(807,3186995),(810,3350835),(811,1288061931101593622),(812,30790016974870),(815,3547447),(816,66528037576760),(817,1121528814205984976),(818,32989308665882),(819,8121122872),(820,1116992773615460380),(827,424),(829,3547457),(832,3285329),(834,1035908187906162790),(837,277331515939638287204775952418),(838,2080587798),(839,1080944184179867760),(842,113808983597131),(843,1116994974383554617),(847,1116972981198831736),(851,11437373169657520209951),(855,1117012562409168989),(859,193521630584911),(861,4766908538978287230469930816168050),(864,3394610777814538117142),(866,175925551767569),(868,8892375602350840471697),(870,9187564043217656315963),(875,71032952232058840738758770),(877,8670983144970063831185),(878,4746638510286148794878871739301968),(884,3416427),(885,794704),(886,3481963),(887,3959832618),(889,47833453879327),(892,277331515939561726011110653986),(894,3959816221),(895,66528239034471),(896,7600878292668978028559),(898,3449203),(902,986372987299749910),(903,9150512881256066441231),(904,517973337956999210),(906,66528171884636),(911,136351656902713),(917,1058466322848489614),(918,66528171753532),(920,1058466322848104590),(921,32989308600346),(922,10552519497145680912406),(924,1058472919582457970),(934,1008892638462214160),(946,1117016412914647068),(951,23623114781),(967,794653),(971,1035951616198672408),(977,960749673774033640112840310822),(983,8670987648570161209459),(990,70730646661362233630933022),(992,819734304602415158),(993,8043600154838469697559),(997,837749804301860922),(999,1414180314733232159),(1001,7584096335),(1003,5050916749138848424991060429242575),(1007,8855274878243026100282),(1011,175925820325917),(1014,8634112177563386011744),(1017,175925820301337),(1019,1058459725644292241),(1021,616562451916671906465533198450),(1023,6862873374452841963543),(1025,129208120082546),(1027,120960977551507),(1028,1121528814138876129),(1029,1085491219147604110),(1030,963870379506655255),(1041,916146359274931756155043266610),(1045,10552375365460568563734),(1062,8265123216608574701598),(1071,819742001720664094),(1073,8043744286519219970071),(1074,1288072926217814033),(1075,123157785346096),(1076,8523382168583667310797),(1079,1657386792527667271),(1100,265739867886166038),(1103,8080642292017880490119),(1108,1116980129030930460),(1110,196819561537571),(1113,1288061931101593614),(1118,2312442299146564760276648040136722),(1121,932357836364963985),(1123,3449209),(1126,13651113095330338922551),(1127,8523382168583599734931),(1131,66528171483192),(1132,193520556703775),(1134,8486484160886587252763),(1136,9187564045425672847533),(1139,287),(1141,1414162721943052317),(1144,436893146400636950),(1147,123313975794438577060413468),(1150,129207314800844),(1151,594245071879327059109264850984),(1153,3481959),(1154,7583760401),(1157,75264524664630714949877933),(1158,990912328974811250),(1160,3383667),(1161,116562259992721),(1162,3547423),(1164,16174686377),(1166,121510733349021),(1167,8855419042361449373723),(1170,1008924526245576761),(1172,1121523315976626377),(1173,1396182408629731366),(1177,32439351525418),(1178,1080987616298270744),(1182,1116994972370288697),(1183,75264524642109967228846280),(1185,3514721),(1188,544998783004934192),(1189,1080993118353596618),(1190,458800),(1192,129207784546474),(1193,8671010163818982113394),(1194,67707889516604968001536096),(1196,2580767),(1197,1008886590141939808),(1199,1013431426891784399),(1201,369),(1204,30225396254380090508771338),(1208,3383607),(1210,63779258589244),(1211,270246767659204630),(1213,1040455773166624934),(1217,8523382166934332252302),(1218,3383639),(1220,1017933926604423282),(1222,282284484801080870261500461090),(1223,2312442301262406305528384630046738),(1224,108207347069405839422177310),(1226,1657386792460754961),(1227,3416445),(1229,1117015865104793657),(1231,8120664119),(1233,9150643533480191475826),(1236,1855615551587426329),(1238,968388282987126926),(1239,226506979418129),(1243,7583793169),(1245,56630687948822),(1247,7583784977),(1248,1116992773749678110),(1250,517946396431958042),(1251,1117024661197946937),(1253,66528037576759),(1254,1612398074918617126),(1256,8633787858466026315806),(1258,1117024664017289336),(1260,132505111175335),(1261,8043618185727237677083),(1262,175929981100087),(1264,3481969),(1265,11807033219734508625975),(1266,123159933321309),(1267,131957301846188),(1268,1121528813870399654),(1270,10552181678238582693913),(1271,1040445877024571527),(1273,1117005969499996217),(1274,111829881506892948957519927),(1276,1040455772629491847),(1277,113812741693455),(1279,12483526717),(1282,1116979576859156510),(1285,11437499272096421175334),(1286,136349642858551),(1287,990912328907702387),(1290,132505379938511),(1291,1711434386572542012),(1292,1040445326933483655),(1295,6368939089060312379133258705018920),(1296,129207784136843),(1297,1080950781651681310),(1298,1058466322848465038),(1300,1121528813870358728),(1303,1044962122311319758),(1305,986406526230118514),(1306,837768498281513018),(1308,9150666051479267893455),(1309,1085496168627437740),(1310,1013412181276311568),(1313,13355960682153647882282),(1315,1121528813870227632),(1318,1058466323049865370),(1319,1085495068646342832),(1320,62128916766737),(1321,1711429987989159996),(1322,1058472916428152946),(1323,1441288230401441847),(1325,8634112156672665083962),(1328,3449191),(1330,8634112154473641828406),(1331,123709890977992),(1335,1810641),(1338,896341132625904374340834295882),(1339,120410617782426),(1341,15101255884),(1345,16711950540),(1347,12483526712),(1349,8486430102296889712670),(1352,132506252378321),(1353,8302003222002040750194),(1356,1008923428546789520),(1357,71032878391039350506381512),(1359,1085496168560730313),(1361,3959881757),(1362,11437499272096421175318),(1363,4026982425),(1364,1058466322915647686),(1365,1842027227269890082),(1366,1121528814205984944),(1371,1080987069697179706),(1373,794716),(1377,21475295261),(1380,1630365194696540234),(1381,1121528813870252208),(1384,981870484633411611),(1385,66528171491384),(1389,15101165721),(1390,391851654179446810),(1396,1040449725517127830),(1397,120960977616923),(1400,13577312604388663763017),(1405,986399382491603098),(1407,13577312604388730871887),(1409,963853886832238615),(1411,1630361895557636173),(1414,981871586695684126),(1416,16711778457),(1430,1040445877025063113),(1431,3514711),(1434,16711868620),(1443,11437373169657520111647),(1448,8486466158589753508040),(1449,794715),(1454,1085496717980950733),(1468,13208413748962376736809),(1472,21475319864),(1474,132506856513737),(1475,21475319856),(1477,130306826453197),(1486,1693419988130078793),(1487,1085496168627699915),(1493,10551947485560669921311),(1503,1058466873409659027),(1511,1121530463808970936)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x158c03e83090309 0x18403d80a1000e 0x1e04380910972 0xbfa03dc117012d) (w 0x1e1c013829f016e 0x206c3e284cd103e 0x3bc132826d04e2 0x1334551878680fb)) (q (w 0x1ec2b1807d02fa 0x24404380070142 0x1832003c4b900c2 0x294431874f00ca) (w 0x9941c989050002 0x20b443f887b102e 0x1403084b9000e 0xe5c24b84c6800b))) (q (q (w 0x18625c83ea800f 0x1824032c2d3062d 0xb1412e866b0bf6 0x191a03dc1f303de) (w 0x2e4035c06b0322 0x39c03d80431266 0x8440f7841701d6 0x1fc4412875d0e1e)) (q (w 0x8a03dc111112a 0x994569407d8972 0xbf403d82a100fa 0x1ee29a84b900c2) (w 0x235a043c2d91025 0xb62048c88b1336 0x25e41288950a6a 0x250c50b84b10209)))) (q (q (q (w 0x19d433c8997118e 0x70419e40a18ce6 0x2e1c5c0818f0c96 0xa842da80a10186) (w 0x286276881b0f8a 0x25c050826511ad 0x12e403d807300c2 0x27cc46b40738ae2)) (q (w 0x12e4030809700e6 0x1ce25c80610122 0xb64412407b956e 0x271c46b4091912a) (w 0x12e43e985350122 0x21a04bc07b00e6 0x25c42b8001057a 0xe8a043c07b0a6a))) (q (q (w 0x25e14e829b03ea 0x266c108862f061e 0x19c432f84b91032 0x222c42a83c30be2) (w 0x21c44387dd1102 0x1ce276807300f6 0x12e403bc69700ed 0x20ec3e484ed0ae2)) (q (w 0x1f4c41b407b905e 0x89203dc82f00f6 0x634002408781fe 0x16402d830a8143) (w 0xc3c28481f103ea 0x1fc441288a50153 0x21c2b140c9912a 0x137400284b9012a))))) (q (q (q (q (w 0x266c211408780e6 0x1ec1508001057a 0x272c409407b810e 0x2154050885d0972) (w 0x1ce039807b10c2 0x158c03dc0bd0085 0x28605e8142810f 0x1a4068ca190001)) (q (w 0x32e1a580cb022f 0x28640348093010d 0x20bc40c899b0002 0x1cc1a584b90196) (w 0x29545264087800a 0x11ac4fc815307f2 0x11c04384dd0e72 0x1ce00280730696))) (q (q (w 0xac0ac81d90b15 0x10dc54883d714f6 0x7b44a4402b8586 0x128c29189ff149e) (w 0x21e2428a67093e 0x92c44c87650efd 0x20ec41280bd0422 0x2bac26d40938ac6)) (q (w 0x28401c862707a2 0x1a5c54381390ed2 0x24c0438563101e 0x1cc08884b90056) (w 0x19a403d4039800a 0x87c01140878f0e 0x32e4ff808701be 0x2c438f8b030725)))) (q (q (q (w 0x24c01c80cb0272 0x14039802b0ac6 0x20ea015c4b90222 0x5744ff40398122) (w 0x20dc40786970846 0xac03980939052 0x1104318402b8972 0x2c413280430197)) (q (w 0x12e401c802b00e6 0x84c16e402b8a6a 0x142432c810d0287 0x1a5c05e8a870d1a) (w 0x118c3e48829101e 0x5f605e832e82df 0xac2b1816f0162 0x1429a84b90072))) (q (q (w 0x2954019402b80e6 0xce26e898907da 0xe626e8095011d 0x267c3c380df0d19) (w 0x1332047c0c913fe 0x24c064808f065e 0x2542b180ff0072 0x1401584b909ba)) (q (w 0xe84216403980e6 0x19c44b88985168e 0xe440989f306da 0x3fc01989a307a2) (w 0x137425c80950ac6 0x2cb2015c0050056 0xd2c08b8a6712be 0x14039802b0067)))))) (q (q (q (q (q (w 0xe605e82248057 0x113a039c8251116 0x1b0c1b6807307fa 0x192a047c3c30ce2) (w 0x63c12e81a10856 0x8441878b810dde 0x1fc441d88251116 0x1241b68571112a)) (q (w 0x12e401583c30ce2 0x1f14138864a8127 0x2e0406182a71036 0x19c421585b513ba) (w 0x113c17e83c30e46 0xdb4024809307d6 0x12e41e186710ae2 0x61c1d140938056))) (q (q (w 0x18bc505829d0536 0x20844e380d5097e 0xf0c33887e91122 0x2bfa064c4bb0c0a) (w 0x32206ac4e709d2 0x25a08bc4ed0fa6 0x204c12182cd0422 0x45c42b87d113e6)) (q (w 0x12ec30283c30ce2 0x18ba08bc4ed0192 0x12fc1088097812e 0x1f7444088191336) (w 0x275455b80c9022e 0xf0c25d86710c0a 0x24e27680930972 0x1a7a03dc99b00f5)))) (q (q (q (w 0x94c4fc80a5119e 0x25ec2928169005a 0xb641280470986 0xc2c14e81a10511) (w 0x1a9c075801d04c2 0x158c1f284db0836 0x1824302860b005a 0x82c25d85f10422)) (q (w 0x20ec45084b9104a 0x138c00288950fe2 0x16e42be402d8056 0x18bc33385bf037e) (w 0x203c34b86eb097e 0x32627687c9105e 0x4601182650021 0x2842da8b9d0209))) (q (q (w 0x15c427686eb07fa 0xf0c38986c30976 0x41627180110ac6 0x158c082807b1031) (w 0x19ec25c80c90022 0x138c2b8802d0be2 0x2092008c0930056 0x2e1a016c8a5058e)) (q (w 0x19c44c184010646 0x1bac1e187130866 0x26bc13687450632 0x2843e28821030a) (w 0x1a9a03dc3c30976 0x1ec40c899b0422 0x181425c800d005a 0x4451c85630976))))) (q (q (q (q (w 0x24c01584e3000a 0x11143ff8124801b 0xe02008c869060a 0x21843ae870f073e) (w 0xa7c11487e6805b 0x1ee1e1867101be 0xb4150813714ad 0x1e7c1e1867107e6)) (q (w 0x1cc2b1402d80f6 0x20ec0068005005a 0x218425c88251116 0x121406e80fc805b) (w 0x2ba40528abb0d1a 0x1a32039c00507e6 0x32605e8093869a 0x1441280730ac6))) (q (q (w 0x3444584b9005a 0x1f2403b8828805b 0x15c425c802d09da 0x12c132824080e7) (w 0x41605c811a80ef 0x1f1413882c105fd 0xa845c080c305a2 0xe6405e80b70176)) (q (w 0xdb40248433044a 0x1bac1e186710e26 0xb42b184b9011e 0x1cc03bc0770056) (w 0x12e4016800d000a 0x23e519856280e7 0x1cc417899b08bd 0x198441b40738972)))) (q (q (q (w 0x3400280770d2e 0x1de03984b9005a 0x2540c884d30379 0x158c374829b02b6) (w 0x7c40fa80b9016a 0x2a40be844b0846 0x20644cd8887061e 0x20bc3ee888110aa)) (q (w 0x140398077110a 0x12e4016800d0056 0x2ba4052809880e7 0x1de02583f304ca) (w 0x1dbc1ab81950f0d 0x77c40787c505fa 0x24c3758433017a 0x1b0c38980770ac6))) (q (q (w 0x1400681110786 0x24e25c8073005a 0x206403b817d0ac5 0x12e40398093105e) (w 0x36002800d005a 0xb6284836b0d19 0x22cc09e807b0e01 0x182434b871f0cd2)) (q (w 0x12e4006820b0846 0x50c414407393fe 0x1964284868d0f92 0x1c7c318810d0086) (w 0x118c03980b10272 0x1de25c800d000a 0x1a3413487c900fd 0x18c422e83930a12))))))) (q (q (q (q (q (q (w 0x43426681390e3e 0x82c30b860900e6 0x15426084630786 0x3401584b9153e) (w 0x86a02ac00500ee 0x193c12681710006 0xab40fa85fb0c76 0x12fc317898d0186)) (q (w 0x1f2441d880f0d2e 0x181403b84ed1062 0xf0c33881e50976 0xbfa001c4b900aa) (w 0x1f14039c22d010a 0x1ec47586571036 0x107c334818f01be 0x82c30489ff0846))) (q (q (w 0x158a03bc5f10c16 0x9940be83930196 0xc03b84cd058e 0xf0c33881e50092) (w 0x12e4006802b00aa 0x4fc19f8ada8007 0x243202ac0470216 0x18741cd407f87fe)) (q (w 0x4e438e86270ed2 0xabc2ea80a1017a 0x2b4c2da856313fe 0x1f2441d86970022) (w 0x2c41dd84e308c6 0x3400180050056 0x18c44bb40118972 0x37c56e40938e3e)))) (q (q (q (w 0x158c1c5808705ce 0x24c56d8441067e 0x4410883bb13fe 0x3400180050162) (w 0x18c402140878972 0x4404381390e3e 0x4625c800d0162 0x203c2668077103d)) (q (w 0x21e25c802b001a 0x24e4e38265058d 0x21c05e80610726 0x138c0088a390ac6) (w 0x4601580030972 0x17940ab806d13dd 0x1fc09c858108ba 0xb0c533803100aa))) (q (q (w 0x15602383bb153e 0x172030c30300fd 0x196400e80350112 0x2634284868d045e) (w 0xdd441887c9106e 0x2f40498393017a 0x15404380610ac6 0xac00281110022)) (q (w 0xe00184b9001a 0x2002c29f06f5 0x28c087400d87f6 0x15625c88248023) (w 0x3bc16a88750bf5 0x1b615e882480c3 0x11aa03fc1f70369 0x25a043c4e1057a))))) (q (q (q (q (w 0x207410884bf04ca 0x19c444b888d0fc2 0x25e25d86050786 0x203c34b82e30519) (w 0x20a42da83250972 0x20c43e4883b1066 0xc1e187130d86 0x28637c85e88133)) (q (w 0x17a43e282710df1 0x1c1508b810186 0x24417e85b513ba 0x15c404c84b906da) (w 0xf0c39186c30ce2 0x9c434540078a6a 0xbf406185eb0bd2 0x222c2da82a11702))) (q (q (w 0x1c048c82f0fba 0x14d41e186710e46 0x3bc26740078ae2 0x1b204cc87f0d5e) (w 0xa8404c846b05b2 0x1b629a88951076 0x2d4c416808707d5 0x7043ec82b0810f)) (q (w 0x17a42568271092e 0xbf45c080c31576 0x1c8c33885b50542 0xb542fd40998786) (w 0x152c2aa831a8147 0x1b404380990696 0xf0c391853509c2 0x19c439180910006)))) (q (q (q (w 0x1c2b885350786 0x3e418387ca800f 0x16d437f406d808e 0x20ec043c8371066) (w 0x225416c80548123 0x25c37f89c680ab 0x12e42da82a10846 0x14d4001809100aa)) (q (w 0xd5c1d64007800e 0x59c38a83770ab6 0x193c34082cf064a 0x15632886530caa) (w 0x15410b824507d5 0x30c0bf859d011a 0x19ec4a187130e0a 0x178c1e184bb0ae2))) (q (q (w 0x2442f885b50416 0x20ec41a883314b6 0x14f202ac8310f92 0x192a048c1a10aba) (w 0x97407585fb00ca 0x415e882508d2 0x182c374818f0122 0x112c17e84230c12)) (q (w 0x228410584d50be2 0x15c444a87f11136 0xc00380550542 0x9b413880a08133) (w 0x2aec2118723092e 0x1f9415083c305fa 0x1f140bf831c8143 0x9c4153881d1036)))))) (q (q (q (q (q (w 0x125c24a826504da 0x108c05087130e46 0x16d415083c31576 0x1542b880990972) (w 0xb4204cc003000e 0x8d42ab80a195e2 0x22844528a530163 0x1bd444a87f11136)) (q (w 0x2272065c3c30e46 0x5fc47f40cd819a 0x70406685a3112e 0x2aec2f48497092a) (w 0x63c06585b50186 0x1c8c15082fd1702 0x2641e186710e26 0x156003800300aa))) (q (q (w 0x63c58384030639 0x1cb4061817f054e 0x1c4c39186e90846 0xa8417e85e30ce2) (w 0x220c2da83c30896 0x20bc3ee88811116 0x1c02a87ed110a 0x70429e40078006)) (q (w 0x14408c40558342 0x2ac05383290322 0x56c2fd864b062e 0x29e0fb84588133) (w 0x182400282951165 0x85403540ab8416 0x52c0dc80370036 0x1432b88b311d6)))) (q (q (q (w 0x17c4305820b0c12 0x1d740f7809880d7 0x4e43bf87f30276 0x2e040c7806b0f3e) (w 0x22543f8883b05fa 0x18241e186710ae2 0x126c37c40cb8416 0x107c39685e904e2)) (q (w 0x4e44ff87890846 0x1c8c2b887c908b6 0x14d406580c30b6a 0x3361e18671000e) (w 0x161c158850b1159 0x15540e083610f2e 0x7b40c7806b04e6 0xbf45c0872d0bd2))) (q (q (w 0x16d406180cd0542 0x19c43918a610196 0x15c400183c30976 0x262065c535000e) (w 0x9da04cc18f04d6 0x1e7c12280df0546 0x2643bf813900ee 0x19c430586e900aa)) (q (w 0x112c211818f0c12 0x82c1e184d50be2 0x20ec45082a105fa 0xc44a87f11136) (w 0x1560658571000e 0x19442f4855d0c65 0x9c409c821713fe 0x1f24418893d04ca))))) (q (q (q (q (w 0x30c2ce808d0c9a 0x178c33887230e0a 0x20d452d83c30976 0x4b4148408d8b6a) (w 0x1354301856302fe 0x1de43b1877707be 0xac204cc3c30e26 0x12e403b40cd8fca)) (q (w 0x42e220856281f3 0x264066813901f1 0x17a427483610382 0x1c8c0c7826d04e6) (w 0xf0c17e84230e5a 0x23415085b50ae2 0xc00380cb00aa 0x1ac09d823280ab))) (q (q (w 0xbf44df875d0a6a 0x13ca046c8a51076 0x16ec148850f10de 0xa3c4ba8235160e) (w 0x234450855709aa 0x278448186ed031e 0xa8433b82fd0846 0x1fc444d883b114a)) (q (w 0x12e4266408d912a 0x108c132806b0466 0x1ae17e808d0542 0x178c0bf840311fd) (w 0x1ac2ab889709aa 0x9b42f483610382 0x1cb43898723031e 0x16d41e182fd0846)))) (q (q (q (w 0x1c04680870542 0xbfa003c00300aa 0x1a343328085041a 0x360f6800c80ab) (w 0xe4a035c16b1255 0x19a43c38087817a 0x266c0438818811b 0x27c08989ba810f)) (q (w 0x29405e808e8133 0x244c4d682e4811f 0x7d40f8830a813f 0x108a065c30f00b2) (w 0x12e4066c8250452 0x20ec150887f01de 0x20b45a983ca81f3 0x13444d48768821f))) (q (q (w 0x5b415f41178272 0x247c0fa898d02b6 0x20b4156810f022e 0x18bc41887c91066) (w 0x276c25f89dd04ca 0xf0c33880c301c2 0x18c409c89fe821f 0x20b440781b10c5e)) (q (w 0x45e1e186710f92 0x2774399827108dd 0x45c15082fd1702 0x19c4061853500b2) (w 0x43c08c868d0786 0x82c304800701f2 0x20ba02cc0030972 0xe3c1ca8a930bba)))))))) (q (q (q (q (q (q (q (w 0x1da421d82e50682 0xbe4416880f015a 0x2fa08bc0a50642 0x9cc3e28085006e) (w 0x2e044ee86650e66 0x1641b681170542 0x1a3408c804f0036 0x82c3388609021e)) (q (w 0xc20e84b90786 0xb5a02cc0f9000e 0x2d1c35380ed02da 0x20b4407869709b6) (w 0x2fe00380031066 0x199439980b71179 0x9c44ed881b0d1a 0xa8417e8b8113ba))) (q (q (w 0x181406184b9017e 0x82c25d86710c12 0x3e402c85630786 0x14c44054059800e) (w 0x93a05bc3bb0566 0x17ea07cc267131e 0x2e416982d700d6 0x1ae07680e901f2)) (q (w 0x1da45a98139105d 0xab4035868d015a 0x1a5c061862f13fe 0x20ec419882d101e) (w 0x12ec30288310f92 0x12e400183c30ce2 0x3bc4f1406b800e 0x8c440b40e993b6)))) (q (q (q (w 0x21401b801b00ba 0x1ccc08c8229029a 0x3a426b868d0cca 0xa845c0871f01a6) (w 0x82c304841d00d6 0x1641e186710092 0x30c05f40378972 0x133423a406b9076)) (q (w 0x1dc07484db102e 0x12401b856300d6 0x12ec33886090c0a 0x16425c83c30416) (w 0x3cc2428362806f 0x20c05d847f056e 0x2644dd832d007a 0xf0c391867108c6))) (q (q (w 0x13a42f4403d81ba 0x22416e404989d6 0x12ac08686590a12 0x20a4052880f0f92) (w 0x137c0c581790606 0x25451980fd14ee 0xdc231800307e6 0x37425c8697000e)) (q (w 0x224133898e80b3 0x108c32c8605055a 0x1642b180bd0976 0x20ec3e48831000e) (w 0x1a5c40780031066 0x1ae34680598972 0x47448684a70f11 0x1104222882f068a))))) (q (q (q (q (w 0x137c03580ad0ed2 0xdc0038003012a 0x1ae25c8697101e 0x16403582210ac5) (w 0x1a7a02cc4b9101e 0xd4451980c50182 0x8a426f866901ba 0x12c04a807b13ba)) (q (w 0xf0c33882a10846 0x32405b808680d7 0x13c43087310126 0x209405e841b1376) (w 0x158c10586091136 0xa84211871f00d6 0xdc00184b900b2 0xc542124077800e))) (q (q (w 0x11f411383d105a2 0x1bac38684850226 0x1f14266808707fa 0x3ac046807713ba) (w 0x1b0c33880dd01be 0x1241058b2f0c12 0x1ac2b183c30e46 0x16415084230e3e)) (q (w 0xc00380370972 0x9b404288bc806f 0x8a433287330d1a 0x1c8c0248037019a) (w 0xbf41e18423031e 0x1c25c80590542 0x3740278730800f 0x16626d841b006f)))) (q (q (q (w 0x122c11f86950d81 0x26ec25c80fe80d7 0x7b4375886680ef 0xc9c54c82e5148e) (w 0x2c440a24083872a 0x44404186630aca 0xbf43b44085800e 0x22612a8aca810f)) (q (w 0x23600384390a99 0x2c440cc86eb015d 0xe541e2808d0ac6 0x21600380850112) (w 0x2b2c4ec81dd0409 0x27a4041809983a2 0x20e003808509c6 0x48c04680070112))) (q (q (w 0x1c04284e30106 0x2160e288028107 0x177a044c04109ba 0x962046c5c704f6) (w 0x2f3c017893f0b4a 0x9f40fe8067032e 0x514223808d0016 0x4440e880fb1596)) (q (w 0xbe00380890a42 0x20b441481811069 0x19ec0f68b870e8e 0x236417286cf148e) (w 0xe5454c86dd170a 0x20c0448111005e 0x12dc2ef402f800e 0x80c0f6800b0b8e)))))) (q (q (q (q (q (w 0x20c29081d11596 0x15b2033c02f000e 0xbc03380790972 0xbe00380830112) (w 0x21743f488910201 0x32a033c3b5123e 0x206405481b70036 0x1e602d80ca8037)) (q (w 0x2154439801b110d 0x6e41787dd1102 0xb32041c96301a9 0x8443e7408983ea) (w 0x17c41ce860b1052 0x19e17583b500ce 0x20dc41082a10821 0x1774416408d923e))) (q (q (w 0x3bc2088022815f 0x2e412e8060816f 0x2a421181f503e2 0x1f6440b8411061e) (w 0x2bc04182a1016e 0x214c15080b680c3 0x19c04680af00c2 0x6e01784b90036)) (q (w 0x2172030c7df1051 0xed4030815f002e 0x19e1308088802f 0x177202dc05b0209) (w 0x1f640544017802e 0x20e416887b10ea 0x173c04182f1081d 0x205c43a87d9000e)))) (q (q (q (w 0x5c429882d10f6 0x5e25c802f0036 0x206401382f10815 0x1f744408873110e) (w 0x6c25c8017105e 0x5e00385cf005e 0x15342c585651669 0x9e5a9882c8037)) (q (w 0x6a017c061015d 0x10e4215874703fe 0x218c1bf401b9052 0xe1422387708107) (w 0x22404185628113 0x2d4c4168853102e 0x12e400b80070107 0x15c3a68792802f))) (q (q (w 0x20644aa81b700f6 0x5c417885510e6 0x40a00bc1110972 0x2e1c5c081ed04b6) (w 0x15e00383c30ce2 0x145a044c94b08fd 0x20a4215874704aa 0x2f4104841a816f)) (q (w 0x82c30480b70ac6 0x15c0038829101e 0x4441b9883280af 0x6940dc841e816f) (w 0x42419b816b12d2 0x142c11587110a76 0x15142c68a350aaa 0x20c40ff81fd01ca))))) (q (q (q (q (w 0x20d452d80010a9a 0xb942158b5d0e8e 0x13844198829101e 0x97432540b98872) (w 0x1354048818f0177 0x1d043ab82fd1702 0xf0c33887550ea6 0x30644782d8817f)) (q (w 0x1240c781b90175 0xa8417e8b810dde 0x3942aa80c10706 0x8c10880bf03fe) (w 0x19c42b882e516ba 0x427083c30e46 0x110c21c80b90856 0x2fe223876c8177))) (q (q (w 0x2ec40980c38496 0x207205cc4430172 0x2ee088803906e6 0x1bbc02781690019) (w 0x84420d83e505fa 0x158c05b80bb1026 0x182430286e90172 0x15c10584bb0896)) (q (w 0x3625c8017000e 0xf0c18780d71121 0x32c160811880af 0x2de105860900b6) (w 0x6205cc00d156d 0x98412e81b901ce 0x2e04377841103d6 0x1fa444880570542)))) (q (q (q (w 0x17c430583c30ce2 0x844105860900b6 0x53c29787e48033 0x1f4c00c40578296) (w 0x3403e80198172 0x2e406188288173 0x1ba03ec00700fa 0x12e403e8563024e)) (q (w 0x6e4051407d801a 0x1bbc208826104ba 0x224418782a11702 0x16c1e186710fd2) (w 0x2e6108820b0c12 0x28200cc0190045 0x19c05840a1846a 0xb64058c34f05fa))) (q (q (w 0x215c41487d110ba 0x19c4011801910b2 0x1c200cc3c30dea 0xb0c5c5890d0282) (w 0xfcc2908b350676 0x1c604a84dd0886 0x29dc05680dd11e1 0x1842238b350ed2)) (q (w 0x41a030c04b07e6 0x35406540bb870a 0x16c05d808100ae 0xf0c10586f50c12) (w 0x216a040c4dd07e6 0x215c3e8885d0812 0x137403880610102 0x173c088804b012a))))))) (q (q (q (q (q (q (w 0x1c03e84b9002e 0xf2436b856c80c3 0x10a2038c52103fe 0x1c40648813085e) (w 0x5c25c81110586 0x1842b1800700fa 0x1c4064806e80e3 0x12e400b80610ac6)) (q (w 0x206c231831e80c3 0x158c177804b0ac6 0x1be40e88130096 0x1c60c48149077d) (w 0x111c3e18b530ee5 0x39c03882528103 0x158a038c211154a 0x2ee05e80ad017e))) (q (q (w 0x2fe28489fb0dd5 0x104c3b440c38396 0x1834223804f0f86 0x29405e80ad0ac6) (w 0x31621c8518814b 0x32e17a84770b61 0x33619c835311f9 0x294a069c49308a1)) (q (w 0xa1419685a107ea 0x299415a8ac9050e 0x9fa06ac0dd103a 0x8f452983e1092e) (w 0x16840488285080a 0x84426a82b51046 0x12ec38286050e46 0x39c075844b0dd2)))) (q (q (q (w 0x2bc407788750fb2 0x35e1e186f50aae 0x2045bc80e31575 0xb4c27582390bf6) (w 0x13540dd81a30b3a 0x29842088211138a 0x1a3405684bb0e0a 0x2b65a988768103)) (q (w 0xc42071c14f0861 0x1cac51282e50d76 0xf44242805e81cb 0x158c04a802680bf) (w 0x137c40780bd01d3 0x18c405e810a81db 0xe541aa8bbe81e7 0x18e5128aa900c6))) (q (q (w 0x20b43a38223106d 0x3ee1e9884c81f3 0x1e2207ecb53063d 0x3fe41b874714a2) (w 0x1edc4e88a051199 0xbcc12b41018f52 0x4163c082a90f62 0x2083c1a90001)) (q (w 0x774000410983ce 0x4360ec80008217 0x2087c54f0001 0x1fdc00041119186) (w 0x46636d80008227 0x208ec1730001 0x13bc000412583b6 0x5063648000825b))))) (q (q (q (q (w 0x20a1c46d0001 0xecc00041458792 0xc6018800082bf 0x20b3c89f0001) (w 0xc1c00041698bce 0x5c64fc800082df 0x20b9c3db0001 0x1b4000401b8036)) (q (w 0x1c12284208003 0x7dc0d6406d84ea 0x13c398819c82f3 0x136c20d80bd01ba) (w 0x842f889150f52 0x2fc1e5417d848a 0x37402782e70e62 0x136c20d80bd0de6))) (q (q (w 0x167205fc5f1122a 0x1da20bfc4eb09ca 0x61613181818266 0x28a0c4c2750f51) (w 0xf9426d801d0292 0x4e43b0418b8836 0x27c2008322831b 0x40898319015e)) (q (w 0x24143c482ab0e8e 0x1f245618243129a 0x61e186711062 0x413184470ed1) (w 0x20bc3d4807d02fa 0x1e22000c83700da 0x19c4561894d0052 0x4c407f40298786)))) (q (q (q (w 0xa413187690256 0x641788370002 0x1c14014c17f05b1 0x84429a809f8976) (w 0x1a2000c00101ff 0x4861a581211296 0x1d1c3b482631209 0x20ac098c13b0272)) (q (w 0x20b421f8021017a 0x427082450242 0x1b441b820b0c12 0x107c053876882fb) (w 0x29e0ae89ff154e 0x1ea40be815d9052 0x27a0bec001106e 0x3fc0be409f8422))) (q (q (w 0x3dc55d417d84ea 0x8207bc34b02de 0x182412280f700b2 0x3de01380598416) (w 0x250c07b86b71051 0x20bc41b87a90416 0x8a401b850881ef 0xf044e68062806f)) (q (w 0x92401b87b70f66 0x63c12e8a1f048e 0xa8417e8b810092 0x19c429a812109a6) (w 0x17c430583c30e46 0x13da031c4bb14c2 0x1742ba801f803e 0x247c46e89b70a1a)))))) (q (q (q (q (q (w 0x29842848229006a 0xa8402482fd0976 0x19c45c0825d0e46 0xfbc3d9416f8786) (w 0x83c0b781938f76 0x287c0a682470492 0x2e04024818f04ba 0xdd403182a105fa)) (q (w 0x3dc0be85cf0a6a 0x182c1e187230ce2 0x2162031c06d0be2 0x2a402e8575003e) (w 0x12ec53089bf0a1a 0x974391804905fa 0x2e0411480eb0a12 0x7e15083c30ce2))) (q (q (w 0x16c01680e30c89 0x3ac00f889710ba 0x12ec53089150452 0x83c1248247029a) (w 0x17c4305825d143e 0x19c45c082fd031e 0xa841e187230092 0x1ecc35b87ac803f)) (q (w 0x14d400f802d8f76 0x1eca02ec3c30d86 0x17207dc01701f6 0x5f403685cf00c6) (w 0x13c02f405d81ee 0xd2c3988a4d08fe 0x98c0b189fe80bf 0x1d1c0fb8905083e)))) (q (q (q (w 0x20dc0ae88370232 0x4e4174811680c7 0x91405e86310042 0x3dc098873481ef) (w 0x20dc2f8891502fa 0x20dc3d4806302ba 0x92450f406380ba 0x1240c7825d006e)) (q (w 0x14d415082fd1702 0x182c1e187230ce2 0x14d400f80630be2 0x18c0be806d0b9e) (w 0xde09e8760803f 0x7c15083850782 0x18c1e1867100ba 0x3bc1db8ad0803f))) (q (q (w 0xa841c28b810452 0x18c02e83c30ce2 0x4dc3b0405d803e 0x41415083850782) (w 0x19c4031801f00ba 0x17a00fc2750786 0x1ea202ec4db01ba 0x20bc13a802700b2)) (q (w 0x8405f8760804f 0x7b42958439089a 0x7c022838505fa 0x9d4013824500da) (w 0xd04092858a804f 0x1f3a02cc5650762 0x1d202fcbab12b2 0x91401087690166))))) (q (q (q (q (w 0x784170852a80c7 0x1142d480e51536 0x13c035404584ea 0x164541406b83f2) (w 0x7c013806d00eb 0x20bc00687a8804f 0x7c01380ff001b 0x2cc02140bf84ea)) (q (w 0x1dc010404384c6 0x20cc41487a90036 0x2bea00dc275105e 0x37458882df068a) (w 0x1ec346876d0f1a 0x9c3d680bb070a 0x2d74588407780da 0x1edc545838c8167))) (q (q (w 0x98412e8039143e 0xa8417e8b810092 0x111c01080b309a6 0xf0c39186710a6a) (w 0x12ec53085f10c16 0x914013801b00ee 0x2fc036801f04ea 0x38c12387a28073)) (q (w 0x287c07580e705aa 0x98412e822900b6 0x1ddc3b187750ec2 0xbf41c282a11702) (w 0x15c42e785350072 0x182c48a83c30ce2 0x1dc25d8a610be2 0x9d412280270036)))) (q (q (q (w 0xe605f806d003e 0x287c01082491375 0x1dcc130825d088e 0xc3c1c282a11702) (w 0x1f7444088830f66 0x14d400d80770072 0x2fc13a8245004e 0x182c1e18671003e)) (q (w 0x1ec200dc06d0be2 0x6c00b87b316a6 0x2a9a00dc275004e 0x4cc097876913fe) (w 0xa610880288073 0x38202dc0bd1131 0x136c432803d147a 0x1ea421f8021017a))) (q (q (w 0x20c43e4824504ea 0x17c448a88291066 0x2ce036801b004e 0x1e5a05dcb5d1505) (w 0x264205fc07b1376 0x2ec26980bf1516 0x97450f82470492 0xbf45c08049031e)) (q (w 0x14d403b83850542 0x182c1e187230ce2 0x8425d8a610be2 0x9d412280b3087e) (w 0x1b400f80270036 0x2eac05f8852803f 0x41203bc5f1122a 0x287c1248077031a))))))))) (q (q (q (q (q (q (q (q (w 0x2e04024818f04ba 0x7c1c282a105fa 0x1c8c305843f0042 0x14d41e185f10ce2) (w 0x2cc00d8245004e 0x1eca00dc06d04ea 0x5e425f401f87ce 0x61c0a483a2804f)) (q (w 0x2534505829d0536 0x5fc2f8865f0846 0x1de10884bb0e0a 0x9143df885f11ad) (w 0x9d400d802b0f52 0x2ee07a8afa8167 0x6c0158275052d 0x14a4517402b8166))) (q (q (w 0x1ea4093882e8167 0x12ec38285350052 0xa459a80208053 0x9d40158121048a) (w 0x33459a812281c3 0x38600d802b01c2 0x201c510814302a5 0x25443d780891296)) (q (w 0x6c0708b5d068a 0x3741e884828113 0x1c1410889c50b42 0x1f43d440e18976) (w 0x1743d440e3905e 0x38413a805d905e 0x24541a58551033e 0x152407040e78be2)))) (q (q (q (w 0xa2070c4d3033e 0x15bc26980e704ea 0x9140448b350042 0x9541e640298056) (w 0x39e3318aad064e 0x29bc0a280990a4d 0x39c2a18a0f02ee 0xa459a80cd0a42)) (q (w 0xa6044801b0056 0x3440348109079d 0xa41a285510226 0x2ec3c440998036) (w 0x20bc41480e30af2 0x154404c80e1106e 0xa41a282df0112 0x84413a80e28133))) (q (q (w 0xf4425d87050b42 0xdbc4f38b8b10d2 0x224269801b0132 0x43452340898052) (w 0xac014808902b2 0x2c443b440298036 0x20bc41683d9095e 0xa41058b2f01fe)) (q (w 0x9140158b350042 0x3fc017882e8113 0x46c02982be805f 0x56c3d480a50966) (w 0xb2c4ff82ad0256 0x98433d89150ed2 0x7dc367825d04c6 0x122c07c83ab00fe))))) (q (q (q (q (w 0x20dc417882d0e8e 0x6c12287c91062 0x44c07f80538056 0xa401780290112) (w 0x18e5888062805f 0xbc20a83530052 0x38c07f801b0056 0x1b32014c0ff04ea)) (q (w 0x239c02e402f8916 0x1a40108485046e 0x3442aa8b3504ea 0x9141a585510ad2) (w 0xa4083802b0036 0x2cd40d387a880bb 0x20b4029811304ea 0xac00d84ed048a))) (q (q (w 0x14e07f805d06ea 0x10541a980cd00c5 0x17600d802b00a6 0xbc3b8801113c9) (w 0x27d443940118d9a 0x19c406e89110022 0xa840218b8704de 0x8451484d300ba)) (q (w 0x285448581ed039e 0x23840e68415064e 0x14c06681d10ace 0xa400d802b048a) (w 0x172c06d8bce8023 0x74447082011532 0xac12280110002 0xa40b081650036)))) (q (q (q (w 0x98c22987688003 0x1da2014c02b0023 0x4ec09c87470136 0x1f2405e80290252) (w 0x84019882d1062 0x6c0158001087e 0x2a9c0c04029848a 0x1ea409789ff0002)) (q (w 0x1e42014c0010052 0x16c029c7710272 0x34c3c0405b80be 0x1ec43b083d90272) (w 0x10fc010804300b6 0x6c01580010066 0x9d40148211048a 0x20a405387a88053))) (q (q (w 0x27c0148001106e 0x6c40482750a6a 0x14b2000c02b0002 0xb92014c19b0392) (w 0x3c0bd87fb021e 0x5c40af811f0196 0x137417b8121023a 0x6c000802b001f)) (q (w 0x10e030882e8067 0x2204443807910a9 0xbc403085090fba 0x14d401280330086) (w 0x9613a801b0002 0x2cc296834512a5 0x94026843f0242 0x400d802b09ba)))))) (q (q (q (q (q (w 0x940208084804b 0x6c015800109ba 0x914003801e8003 0x7e0b38b348037) (w 0xcb43a381111669 0x20dc4178ac9132a 0xf0c37a8a5b106a 0x96000844b0dd2)) (q (w 0x1a3c0a380b10025 0x1bd4338895b0d0a 0x2843b940138786 0xe1417e82370eee) (w 0x19c406080670aae 0x8440bf83c30dea 0x111c02b84bb0e0a 0x8440bf8013013a))) (q (q (w 0x12ec382801f004a 0x6e023801b0002 0x1564096825d0349 0xcb4067853b033e) (w 0x13c06e8035094a 0x19c05e841b09b6 0x296c41a88370f52 0x24541e186711062)) (q (w 0x422586e90be2 0x7e122801b0042 0x1c419681a11485 0x3ac00e85f50616) (w 0x106c26d83e5009e 0x17c432f8915017a 0x914010844b0dd2 0x12ec382821102fe)))) (q (q (q (w 0x24457882ba804b 0x1ef41a3834f0b7a 0xae3db87b313a2 0x15c0608067004a) (w 0x1bd43388013013a 0x11c22586e90786 0x12ec382821102fe 0xc2c26a80908027)) (q (w 0x106c26d80eb00e2 0x17c432f8915017a 0x8440bf844b0dd2 0xac019c4bb0e0a) (w 0x1bd4338805700ce 0x5fc22586e90786 0x30425d87050422 0x1bbc14080328057))) (q (q (w 0xac3f487bb05fa 0x197c1e186710182 0x4a019c2110be2 0x8400f8033002a) (w 0x4e00082450036 0x1684198840311ed 0x1fb453a8237016e 0x1f741c3888710aa)) (q (w 0x1ba4122801900f6 0x8440bf84630896 0x6600084bb0e0a 0x1ecc3dd87d30f59) (w 0x38c06080e30032 0x1a52009c0010026 0x3e40578ac90632 0x296c41a8837105e))))) (q (q (q (q (w 0x112c37483c30d86 0x20200cc0130002 0x402b824501ae 0x1f3c439401b815a) (w 0x9400a802a803f 0x19c00f801b0042 0x914060808d00ae 0x17c430583c30ce2)) (q (w 0x6410880130002 0x3ec00980190326 0x226a009c2750026 0xaac4b44019812e) (w 0x9740f881a48037 0xfc00d8423083e 0x20dc03382b51592 0x20c44198a5b106a))) (q (q (w 0x112c37483c30ce2 0x70c44b401b8002 0x98c03d8796803f 0x82012c0770f6e) (w 0x1d841ef802b8316 0x9141c280910b7a 0x1ba42f8865f122a 0x1c142ce817f0896)) (q (w 0xaa019c2110976 0x288c12e844703e2 0x27fc2118183083e 0x24541228139027a) (w 0x8440bf85f10cbe 0x19c403384bb0e0a 0x1c502402b8786 0x19c0158032806b)))) (q (q (q (w 0xae26a83c30ce2 0x63c00a80a30821 0xa845c080910b7a 0x1fa43dd82fd0012) (w 0x9426a859d0056 0x112c37483c30ce2 0x1c14108817f0026 0x406080470976)) (q (w 0x2032004c2750036 0x216400c80a9087e 0x53c00f84d50f6e 0x1c14108817f048a) (w 0xa841e040158976 0x19c22980328033 0x30400a83c30ce2 0x1eec05c885c803f))) (q (q (w 0x542ce8035003e 0x425d87050182 0x2400d82110026 0xe1430f82fc8013) (w 0x2400981350266 0xe1449a40158036 0x4c00d8009002a 0x15ac21f80208013)) (q (w 0x1ec09d8790802b 0x543d8887b07ee 0x9426a859d006a 0x84406084bb0e0a) (w 0x412280130012 0xb6a004c2750036 0x4e1e186710c5e 0x1c200ac0070201))))))) (q (q (q (q (q (q (w 0x106c26d80eb003a 0x1da200dc3e5017a 0x38c0f180c513da 0x245400484e30f52) (w 0x7641780010be2 0x28344e0829f1151 0x99412280030026 0x1cea001c4ed00ee)) (q (w 0x24943bd83190a0e 0x4e49481e3018a 0x7401080bd0185 0x91441780e305ee) (w 0x1ea4003800109c6 0x28f4543401d8012 0x20dc0038011120a 0x45200ec7a9003a))) (q (q (w 0xa8405481f103d6 0x1f744438855054a 0x17c4305800900c2 0x12ec382821102fe) (w 0x9941e186c3005a 0x260a00fc26104ba 0xc641a78b0d089a 0x643d987610f76)) (q (w 0x7c00980210036 0x1b0c33884e3048a 0x17c432f89150786 0x1dc13180010182) (w 0x2400e800309da 0x98c22983de8027 0xdc00c401f80ee 0x4c00f80210036)))) (q (q (q (w 0x7403b800304c6 0x19c400484ed048a 0x17c432f89150786 0x9c3d4400384ea) (w 0x1baa004c0071076 0xd6455d8365074e 0x1f2441781550b9e 0x19c00480139062)) (q (w 0x441a83c30ce2 0x444824009848a 0x27fc41b813b0e8e 0x20c43e485cf06b2) (w 0x19c403380130012 0x441a88370786 0x1eea004c2450006 0x24c5c0401384ea))) (q (q (w 0x412283c30ce2 0xbbc07e40198012 0x15dc375401b8042 0xbf42e780570a1a) (w 0xa841e187230092 0x8a4064891e803b 0x4c00482a10846 0x1dec12284470042)) (q (w 0xa84211825d003a 0x241c280030032 0x24001840d0002 0x4e00c85cf0002) (w 0x1e6c3ca87830811 0xc03d81390f32 0x642e780130012 0x1ed4204401d8002))))) (q (q (q (q (w 0x7e3dd87b90f42 0x1de43bd87630811 0x9615083850092 0x7c1e18723003a) (w 0xc00480190b9e 0x1c8c012401d8002 0x4c00481330786 0xc00c85cf0002)) (q (w 0xd7c4a64003803a 0x22c07840098dd6 0x1c13a81008027 0x6600084bb0e0a) (w 0x17c448a80510075 0xb4c1098658803b 0x1b9422a816d0322 0xab4555815b0bf6))) (q (q (w 0xf0c33882c90556 0x157a00fc4bb14c2 0x7541ae823d03de 0x15ac05e841b07ba) (w 0x16742d084470042 0x17c432f8915048a 0x9600e84bb0e0a 0x46c22a81d5075d)) (q (w 0x941098249048e 0x7400f82630ed2 0x3401887470d8a 0xf0c33885710f52) (w 0x12ec53085f1122a 0x1f2400180190b9e 0x452d88351062 0x1682006c2751066)))) (q (q (q (w 0x27445a9878f0026 0x188403287b30f6e 0x6e40ad85fb0c96 0x1bbc20881eb0296) (w 0x97413082a105fa 0x182c48a857108be 0x1c14108817f0be2 0xc00682750976)) (q (w 0x7400f400d8002 0x27fc09d87470d8a 0x19c400185710592 0x20d441887c90786) (w 0x4400385cf0002 0x1c0008a5b1066 0x3401c800d0f52 0x5600080148027))) (q (q (w 0x19400cc4530ec1 0x52c0dc85fb0c96 0xa8437782fd03d6 0x117c12e826304c2) (w 0x24540068571002a 0x5fc00185f10c16 0x12ec38280130422 0x1a9c074400d84ea)) (q (w 0x17c432f84df048a 0x17f2009c001001a 0x19c4362822f016a 0x3b412840158786) (w 0x4c00a864b02d6 0xb244a682ab055a 0x19c40068571048a 0x42f8865f0786)))))) (q (q (q (q (q (w 0xc41988310f92 0x17a424a851e8027 0x18cc2aa870b0bda 0x107c0f681ef0b16) (w 0x562e783c30e46 0x8432480bd0331 0x11341228a15088e 0x4c13187691622)) (q (w 0x4e0038003105e 0x1a3404a803d0041 0x4c07680831052 0x426f8245000e) (w 0x20cc41887c9001a 0x1d1a009c189105e 0x4e409d8631045e 0x19c400682c913fe))) (q (q (w 0x4600380110786 0x4bc4ff81850591 0x19c400980110f52 0x1c10c40118786) (w 0x111c5a84013848a 0xb7c1d8858b06ce 0x543b9401d9622 0x1cec21e8989142a)) (q (w 0x124018801d0ec6 0x98412e83c30e46 0x23c19a8020802b 0x91400a8017012a) (w 0xe14006800309be 0x3bc06e82fd03da 0x19c45c082a10452 0x4c00880010786)))) (q (q (q (w 0x6c3d640158022 0x7b43d8801d012a 0xe1417e8b530ec2 0x543d987b70f6a) (w 0x3426f82450026 0x5600180110002 0x6e311801d0ee1 0x2541be80bf0041)) (q (w 0x3426f824501e6 0x44000838500f6 0x7b4077801b00a6 0xe1417e8b810452) (w 0x19c4001807b0542 0x3600880130786 0x4c00683850031 0x3613a8011002a))) (q (q (w 0xa008ca150fad 0x26036800d0012 0x107c3a383a906c9 0x7b412a86eb1576) (w 0x2412d82610206 0xc3e48831105e 0x40a009c00d00da 0x4c03b825b0216)) (q (w 0x427189e909da 0x4e036800d0006 0x3640fd89191469 0x2e142e285c7088e) (w 0x96c1318bcf0ed2 0x1b4000882f0012 0x260098003001a 0xc34523401588be))))) (q (q (q (q (w 0x2f3c5c285c505ca 0x4004801504b6 0x4c006800300da 0x114c13180868013) (w 0x5d451d81ed129a 0x3403685210002 0x167a000c0090006 0x5444f44003818e)) (q (w 0x2e1448e858102ae 0xe2908003008e 0x4004c4b90f4d 0x9d4009c007001b) (w 0x20641958816802b 0x66000880f1042 0x6e25c84e10242 0xa8406a84f500a9))) (q (q (w 0x1f143d380190942 0x299440f88211036 0x203c40e83c30e46 0x12ec3828a610002) (w 0x9d400d844b0dd2 0x444072401b8972 0x26fc025834b0e8a 0x2084407801b0032)) (q (w 0x542e784270002 0x1f0200cc0010036 0x203c41080190632 0x6613a84b90002) (w 0x12e400dc0010045 0x3c2e78426803b 0x400a8019003a 0x8b4055400f8972)))) (q (q (q (w 0x199421181b903ea 0x37c14f8005083e 0x206c4078535002b 0x3c26687871042) (w 0x66000858f0002 0x203c20f81f500a9 0x109c000881b0f8a 0x1e9c00380df0b9e)) (q (w 0x13343c3829f1042 0x6440f880f001e 0x3e25c82750002 0x205c58881df00d5) (w 0x206400d8b35008a 0x1e9c0038059101e 0x1a00cc001001e 0x6400787a700ea))) (q (q (w 0xa200cc2750002 0x8c26e811d05ee 0x163a00cc0190002 0x660008019000e) (w 0x276c4c4804b0021 0x1d1400d84d701ba 0x203c00780070062 0x6400084df103e)) (q (w 0x1e1a008c0010b1e 0x1b3440b84990006 0x64407800f005e 0x1e9c003801b0022) (w 0x114c0b440038002 0x20641dd84cd173e 0x1c0e981730006 0x400785710f4e)))))))) (q (q (q (w 0x9d400884ed0032 0x1f440c40038972 0x12e400180010f4e 0x5c030806e800f) (w 0xc00087a71032 0x1e13a80070972 0xa7c20f81f70979 0x1ca007c4cd0f0e)) (q (w 0x1a34332842303ea 0x5406f829f0dfa 0x208426687a70f0e 0x440787c51036) (w 0x2082008c4b9000e 0x1c000880f001e 0x1ba003c4b90022 0x12e400b881900fa))) (q (q (w 0x192a007c0030002 0x6e40c7822d06e2 0x108c20f8665122a 0x37c14f85f1000a) (w 0x1f1440d88130f0e 0x15c40018001101e 0x3c00084cd000e 0x2062002c00d0972)) (q (w 0xc00080610972 0x9e42664003800a 0x5041d2813f0016 0x114c0ba85210002) (w 0x4c00384491522 0x240028003003a 0x20c82750002 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h23 h32 h55 h59 h61 h62 h80 h95 h97 h108 h114 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4025 u23 23),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1224,Z2117,Z3327⟩,⟨⟨(R u1 Z414 1),Z4133,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1452,(R Z2327 u125 125),Z3633⟩,⟨Z657,Z1781,(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨Z966,(R Z1982 u55 55),(R (R Z2884 u55 55) u64 64),Z3940⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1271,Z2183,Z3447⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,(R u62 (R u32 Z1504 32) 62),Z2357,Z3697⟩,⟨(R u80 Z752 80),(R u98 Z1826 98),Z2678,Z3868⟩,⟨Z1032,Z2021,(R (R Z2938 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4083,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1332 82),(R u108 Z2256 108),Z3506⟩,⟨Z542,(R u127 (R u95 Z1599 95) 127),Z2435,Z3756⟩,⟨(R (R u80 Z826 80) u96 96),Z1881,(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨(R u18 Z1089 18),Z2051,(R u62 Z2978 62),(R Z3981 u23 23)⟩⟩,⟨⟨⟨Z333,Z4112,Z333,Z333⟩,(R u32 Z1399 32),(R u108 Z2275 108),Z3582⟩,⟨Z622,(R u98 Z1736 98),(R (R Z2538 u97 97) u114 114),Z3794⟩,⟨(R u82 Z906 82),(R u34 Z1922 34),(R u62 Z2768 62),Z3919⟩,⟨(R u95 Z1163 95),Z2086,(R u62 Z3194 62),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4030 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1236,(R u34 Z2135 34),Z3337⟩,⟨⟨(R u1 Z423 1),Z4138,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1469 u31 31) u61 61),Z2331,Z3641⟩,⟨Z664,Z1791,(R (R Z2646 u119 119) u123 123),Z3841⟩,⟨(R u18 Z972 18),Z1997,(R Z2908 u119 119),Z3945⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4053,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1282,(R (R Z2193 u44 44) u59 59),Z3464⟩,⟨Z516,(R u62 Z1510 62),Z2370,Z3718⟩,⟨(R u95 (R u80 Z758 80) 95),(R u98 Z1837 98),Z2682,Z3876⟩,⟨Z1053,Z2029,Z2958,Z3965⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1344,(R u108 Z2261 108),Z3525⟩,⟨Z554,(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3761⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,Z2745,Z3904⟩,⟨(R u82 Z1108 82),Z2056,Z3001,Z3985⟩⟩,⟨⟨⟨Z342,Z4118,Z342,Z342⟩,Z1404,Z2294,Z3594⟩,⟨Z631,Z1751,(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z917,(R u98 Z1938 98),Z2789,Z3924⟩,⟨(R u95 Z1172 95),Z2093,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1248,(R u98 Z2151 98),Z3412⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1484 95),(R u62 Z2337 62),Z3661⟩,⟨Z724,(R Z1796 u97 97),Z2654,Z3854⟩,⟨(R u18 Z982 18),(R (R Z2009 u111 111) u119 119),Z2912,Z3951⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4057,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1297 18),(R u108 Z2200 108),Z3489⟩,⟨Z521,(R (R Z1548 u96 96) u126 126),(R u63 Z2390 63),Z3724⟩,⟨(R u80 Z808 80),Z1855,(R Z2697 u114 114),Z3882⟩,⟨Z1065,Z2040,(R (R Z2964 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨Z302,Z4103,Z302,Z302⟩,(R (R Z1366 u31 31) u59 59),(R u108 Z2267 108),Z3559⟩,⟨Z559,(R u34 (R u1 Z1663 1) 34),(R u108 (R u80 Z2479 80) 108),Z3765⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R (R Z2750 u119 119) u125 125),Z3909⟩,⟨(R u82 Z1115 82),Z2064,(R (R (R Z3092 u44 44) u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨Z347,Z4122,Z347,Z347⟩,(R u32 Z1412 32),(R Z2302 u61 61),Z3614⟩,⟨Z640,Z1764,Z2610,Z3813⟩,⟨(R Z940 u23 23),(R u98 Z1950 98),Z2859,Z3930⟩,⟨(R u32 Z1197 32),Z2100,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4041,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1259,(R u98 Z2160 98),Z3434⟩,⟨⟨(R u65 Z450 65),Z4155,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1500,(R u62 Z2345 62),Z3686⟩,⟨(R (R Z748 u16 16) u31 31),(R u34 Z1811 34),Z2665,Z3861⟩,⟨(R u82 Z1000 82),Z2016,Z2932,Z3956⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4062,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1306 18),(R u108 Z2252 108),Z3496⟩,⟨Z529,(R u127 (R u95 Z1594 95) 127),(R u63 Z2398 63),Z3738⟩,⟨(R u80 Z816 80),Z1872,Z2719,Z3886⟩,⟨(R u18 Z1077 18),Z2044,Z2969,Z3976⟩⟩,⟨⟨⟨Z315,Z4108,Z315,Z315⟩,(R Z1391 u123 123),(R u108 Z2271 108),Z3574⟩,⟨(R u108 (R u80 Z598 80) 108),(R u34 Z1714 34),Z2512,Z3787⟩,⟨(R u18 Z890 18),Z1905,Z2757,Z3914⟩,⟨(R u95 Z1157 95),Z2076,(R (R Z3097 u44 44) u64 64),Z3997⟩⟩,⟨⟨⟨(R u80 Z399 80),Z4128,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1424,(R (R Z2323 u111 111) u125 125),Z3618⟩,⟨Z651,Z1777,(R (R Z2620 u55 55) u59 59),Z3829⟩,⟨Z961,Z1962,Z2878,Z3935⟩,⟨(R Z1205 u23 23),Z2109,Z3321,(R Z4020 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4026 u23 23),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1227,(R u34 Z2122 34),Z3328⟩,⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1453,(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z659,Z1782,(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨Z967,(R Z1983 u55 55),Z2901,Z3941⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1274,Z2185,Z3460⟩,⟨⟨Z498,Z4162,Z498,Z498⟩,Z1506,Z2359,Z3703⟩,⟨(R u95 (R u80 Z753 80) 95),(R u108 (R u98 Z1827 98) 108),Z2679,Z3873⟩,⟨Z1043,Z2025,Z2946,Z3962⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4085,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1337,(R u108 Z2257 108),Z3517⟩,⟨Z545,(R (R u95 Z1600 95) u96 96),(R (R Z2456 u44 44) u64 64),Z3758⟩,⟨(R (R u80 Z827 80) u96 96),Z1882,Z2732,(R Z3900 u23 23)⟩,⟨(R u18 Z1094 18),Z2052,Z2989,(R Z3982 u23 23)⟩⟩,⟨⟨⟨Z335,Z4114,Z335,Z335⟩,(R u32 Z1400 32),Z2276,Z3589⟩,⟨Z627,(R u98 Z1739 98),(R (R Z2539 u97 97) u114 114),Z3799⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2776,Z3920⟩,⟨(R u95 Z1166 95),Z2088,(R u62 Z3195 62),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4031 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1239,(R u34 Z2137 34),Z3339⟩,⟨⟨(R u1 Z424 1),Z4139,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1470 u31 31) u61 61),(R u62 Z2332 62),Z3642⟩,⟨Z665,Z1792,Z2647,Z3847⟩,⟨(R u18 Z973 18),(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z3947⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,(R (R Z2195 u44 44) u59 59),Z3465⟩,⟨Z517,(R u62 (R u32 Z1513 32) 62),(R Z2381 u126 126),Z3719⟩,⟨(R u80 Z804 80),(R u108 (R u98 Z1839 98) 108),Z2690,Z3879⟩,⟨Z1058,Z2031,(R (R Z2959 u123 123) u125 125),Z3967⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1349,(R u108 Z2262 108),Z3546⟩,⟨Z556,(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨(R u82 Z1109 82),Z2057,(R (R Z3016 u114 114) u126 126),Z3986⟩⟩,⟨⟨⟨Z344,Z4119,Z344,Z344⟩,(R u32 Z1406 32),(R Z2297 u61 61),Z3595⟩,⟨Z632,Z1752,(R u34 (R u18 Z2561 18) 34),Z3805⟩,⟨Z926,(R u98 Z1942 98),Z2795,Z3926⟩,⟨(R Z1178 u119 119),Z2094,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4038,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1251,(R u98 Z2152 98),Z3417⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1485 95),(R u62 Z2339 62),Z3670⟩,⟨Z735,Z1799,Z2655,Z3858⟩,⟨(R u18 Z983 18),(R (R Z2010 u111 111) u119 119),Z2920,Z3952⟩⟩,⟨⟨⟨Z194,Z4059,Z194,Z194⟩,(R u18 Z1299 18),(R u108 Z2205 108),Z3491⟩,⟨Z522,(R (R Z1549 u96 96) u126 126),(R u63 Z2392 63),Z3733⟩,⟨(R u80 Z810 80),Z1866,(R Z2699 u114 114),Z3883⟩,⟨Z1069,Z2041,Z2965,Z3972⟩⟩,⟨⟨⟨Z305,Z4104,Z305,Z305⟩,(R (R Z1367 u31 31) u59 59),(R u108 Z2268 108),Z3560⟩,⟨Z565,(R u34 (R u1 Z1666 1) 34),Z2488,Z3773⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),(R (R Z2752 u119 119) u125 125),Z3910⟩,⟨(R u82 Z1120 82),Z2065,(R (R Z3093 u59 59) u64 64),Z3994⟩⟩,⟨⟨⟨Z353,Z4124,Z353,Z353⟩,(R u32 Z1413 32),Z2307,Z3615⟩,⟨Z643,Z1765,(R (R Z2615 u55 55) u59 59),Z3823⟩,⟨Z950,Z1955,Z2871,Z3931⟩,⟨(R u32 Z1199 32),Z2102,Z3317,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4042,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1260,(R u98 Z2163 98),Z3437⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1501 32),(R u62 Z2349 62),Z3688⟩,⟨(R (R Z749 u16 16) u31 31),(R u34 Z1812 34),Z2670,Z3863⟩,⟨(R u82 Z1007 82),Z2017,(R (R Z2933 u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4063,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1316 82),(R u108 Z2253 108),Z3498⟩,⟨Z530,(R u127 (R u95 Z1595 95) 127),(R u63 Z2399 63),Z3739⟩,⟨(R u80 Z818 80),Z1874,(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R u18 Z1081 18),Z2045,(R u62 Z2971 62),Z3977⟩⟩,⟨⟨⟨Z318,Z4109,Z318,Z318⟩,Z1394,(R u108 Z2272 108),Z3575⟩,⟨(R u108 (R u80 Z610 80) 108),(R u34 Z1719 34),Z2513,Z3789⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1906 34),(R u62 Z2761 62),Z3915⟩,⟨Z1158,Z2077,(R u108 Z3111 108),Z3998⟩⟩,⟨⟨⟨Z402,Z4129,Z402,Z402⟩,Z1436,(R Z2324 u111 111),Z3619⟩,⟨Z652,Z1778,Z2623,Z3830⟩,⟨Z962,Z1965,(R (R Z2880 u55 55) u64 64),Z3936⟩,⟨Z1212,(R Z2112 u97 97),Z3323,(R Z4022 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4028 u23 23),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1229 u96 96),(R u34 Z2125 34),Z3333⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1455,Z2329,Z3637⟩,⟨Z660,Z1789,(R Z2643 u119 119),Z3837⟩,⟨Z970,(R Z1984 u55 55),(R (R Z2906 u119 119) u128 128),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1277,(R (R Z2191 u44 44) u59 59),Z3462⟩,⟨⟨Z512,Z4163,Z512,Z512⟩,(R u62 Z1507 62),Z2362,Z3706⟩,⟨(R u80 Z755 80),(R u98 Z1828 98),Z2680,Z3874⟩,⟨(R Z1044 u23 23),Z2026,Z2947,(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4087,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1341,(R u108 Z2258 108),Z3521⟩,⟨Z547,(R u32 Z1617 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3759⟩,⟨(R (R u80 Z828 80) u96 96),Z1886,Z2733,Z3901⟩,⟨(R u82 Z1103 82),Z2053,Z2994,Z3983⟩⟩,⟨⟨⟨Z336,Z4115,Z336,Z336⟩,(R u32 Z1401 32),Z2281,Z3591⟩,⟨Z628,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),Z2782,(R Z3922 u23 23)⟩,⟨Z1167,Z2089,(R u62 Z3196 62),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4032 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1242,(R u108 (R u98 Z2145 98) 108),Z3341⟩,⟨⟨(R u1 Z426 1),Z4141,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1471 u31 31) u61 61),Z2333,Z3649⟩,⟨Z671,(R Z1794 u97 97),Z2652,Z3848⟩,⟨(R u18 Z974 18),(R Z2006 u111 111),(R (R Z2910 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1290 18),(R Z2196 u59 59),Z3467⟩,⟨Z518,(R u62 (R u32 Z1515 32) 62),(R u63 Z2385 63),Z3721⟩,⟨(R u80 Z805 80),Z1852,Z2691,Z3880⟩,⟨Z1059,Z2034,(R (R Z2960 u123 123) u125 125),Z3969⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4097,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1363 u31 31) u59 59),(R u108 Z2265 108),Z3547⟩,⟨Z557,(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),(R u108 (R u80 Z2474 80) 108),Z3763⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R (R Z2748 u119 119) u125 125),Z3907⟩,⟨(R u82 Z1113 82),Z2059,(R (R Z3017 u114 114) u126 126),Z3989⟩⟩,⟨⟨⟨Z345,Z4120,Z345,Z345⟩,(R u32 Z1407 32),(R Z2299 u61 61),Z3596⟩,⟨Z633,Z1754,Z2594,Z3806⟩,⟨Z937,(R u98 Z1943 98),(R (R Z2804 u114 114) u126 126),Z3928⟩,⟨Z1182,Z2096,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨Z88,Z4039,Z88,Z88⟩,Z1254,(R u108 (R u98 Z2154 98) 108),Z3424⟩,⟨⟨(R u65 Z446 65),Z4149,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1487 95),(R u62 Z2341 62),Z3680⟩,⟨Z737,(R u34 Z1800 34),Z2656,Z3859⟩,⟨(R u18 Z985 18),Z2011,Z2921,Z3953⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4060,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1303 18),(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z524,(R (R Z1550 u96 96) u126 126),(R u63 Z2394 63),Z3735⟩,⟨(R u80 Z812 80),Z1867,Z2700,Z3884⟩,⟨Z1070,Z2042,(R u62 Z2966 62),Z3973⟩⟩,⟨⟨⟨Z307,Z4105,Z307,Z307⟩,(R u95 Z1378 95),(R u108 Z2269 108),Z3561⟩,⟨(R (R Z588 u16 16) u44 44),(R u34 (R u1 Z1668 1) 34),Z2499,Z3774⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),Z2753,Z3912⟩,⟨(R u82 Z1121 82),Z2067,(R (R (R Z3094 u44 44) u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨Z372,Z4125,Z372,Z372⟩,Z1414,Z2311,Z3616⟩,⟨Z648,Z1766,(R (R Z2616 u55 55) u59 59),Z3826⟩,⟨Z952,Z1958,Z2872,Z3932⟩,⟨(R u32 Z1200 32),Z2103,Z3318,(R Z4017 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1265,Z2170,Z3439⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R u32 Z1502 32),Z2351,Z3691⟩,⟨(R Z750 u31 31),(R u34 Z1815 34),Z2671,Z3864⟩,⟨(R u82 Z1009 82),Z2019,(R (R Z2934 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4079,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1323 82),(R u108 Z2254 108),Z3503⟩,⟨Z531,(R u127 (R u95 Z1597 95) 127),(R u63 Z2401 63),Z3741⟩,⟨(R u80 Z821 80),Z1875,(R (R Z2722 u55 55) u61 61),Z3896⟩,⟨(R u18 Z1083 18),Z2046,(R u62 Z2972 62),Z3978⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4110,(R Z323 u23 23),(R Z323 u23 23)⟩,(R u32 Z1395 32),(R u108 Z2273 108),Z3578⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2525,Z3791⟩,⟨(R u82 Z902 82),(R u34 Z1910 34),(R u62 Z2762 62),Z3916⟩,⟨(R u95 Z1160 95),Z2080,(R u108 Z3113 108),Z3999⟩⟩,⟨⟨⟨Z406,Z4130,Z406,Z406⟩,Z1440,(R (R Z2325 u111 111) u125 125),Z3620⟩,⟨Z653,Z1779,Z2630,Z3831⟩,⟨Z963,(R Z1979 u55 55),(R (R Z2881 u55 55) u64 64),Z3937⟩,⟨Z1215,(R Z2114 u97 97),Z3324,(R Z4023 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4029 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1235,(R u34 Z2134 34),Z3335⟩,⟨⟨(R u1 Z421 1),Z4137,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1464,Z2330,Z3639⟩,⟨Z663,Z1790,(R (R Z2645 u119 119) u123 123),Z3840⟩,⟨(R u18 Z971 18),Z1985,(R (R Z2907 u119 119) u128 128),Z3944⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1280,(R Z2192 u44 44),Z3463⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,(R u62 Z1509 62),Z2364,Z3716⟩,⟨(R u95 (R u80 Z756 80) 95),(R u108 (R u98 Z1836 98) 108),Z2681,Z3875⟩,⟨(R Z1046 u23 23),Z2028,Z2948,Z3964⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4091,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1343,(R u108 Z2259 108),Z3524⟩,⟨Z551,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3760⟩,⟨Z830,Z1887,Z2736,Z3902⟩,⟨(R u82 Z1107 82),Z2054,Z2995,Z3984⟩⟩,⟨⟨⟨Z341,Z4116,Z341,Z341⟩,Z1403,Z2283,Z3593⟩,⟨Z630,Z1746,(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1937 98),Z2783,Z3923⟩,⟨(R u95 Z1169 95),Z2091,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4034,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1247,(R u98 Z2148 98),Z3385⟩,⟨⟨(R u65 Z440 65),Z4143,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1473 u31 31) u61 61),(R u62 Z2335 62),Z3654⟩,⟨Z722,(R Z1795 u97 97),Z2653,Z3849⟩,⟨(R u18 Z981 18),(R (R Z2008 u111 111) u119 119),(R Z2911 u128 128),Z3950⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4056,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1293 18),(R u108 Z2198 108),Z3488⟩,⟨Z519,(R u62 (R u32 Z1516 32) 62),(R u63 Z2388 63),Z3722⟩,⟨(R u80 Z807 80),Z1854,(R Z2696 u114 114),Z3881⟩,⟨Z1064,Z2039,(R (R Z2961 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨Z300,Z4099,Z300,Z300⟩,(R (R Z1364 u31 31) u59 59),(R u108 Z2266 108),Z3553⟩,⟨Z558,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R u80 Z2476 80),Z3764⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R Z2749 u119 119),Z3908⟩,⟨(R u82 Z1114 82),Z2063,Z3071,Z3991⟩⟩,⟨⟨⟨Z346,Z4121,Z346,Z346⟩,(R u32 Z1411 32),(R Z2300 u61 61),Z3613⟩,⟨Z634,Z1763,Z2598,Z3809⟩,⟨(R Z938 u23 23),(R u98 Z1948 98),(R (R Z2805 u114 114) u126 126),Z3929⟩,⟨(R u32 Z1196 32),Z2097,(R u62 (R Z3202 u61 61) 62),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4040,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1256,(R u108 (R u98 Z2157 98) 108),Z3432⟩,⟨⟨(R u65 Z449 65),Z4154,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1490,(R u62 Z2343 62),Z3684⟩,⟨(R (R Z747 u16 16) u31 31),(R u34 Z1802 34),Z2664,Z3860⟩,⟨(R u82 Z997 82),Z2013,Z2922,Z3955⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4061,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1305 18),(R u108 Z2250 108),Z3495⟩,⟨Z525,(R u127 (R u95 Z1592 95) 127),(R u63 Z2396 63),Z3737⟩,⟨(R u80 Z814 80),Z1868,Z2710,Z3885⟩,⟨Z1074,Z2043,Z2968,Z3975⟩⟩,⟨⟨⟨Z309,Z4106,Z309,Z309⟩,(R u95 Z1379 95),(R u108 Z2270 108),Z3572⟩,⟨(R (R Z590 u16 16) u44 44),(R u34 (R u1 Z1669 1) 34),Z2511,Z3784⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),(R u62 Z2755 62),Z3913⟩,⟨Z1156,Z2070,(R (R (R Z3096 u44 44) u59 59) u64 64),Z3996⟩⟩,⟨⟨⟨(R u80 Z387 80),Z4127,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1418,Z2320,Z3617⟩,⟨Z650,Z1769,(R (R Z2619 u55 55) u59 59),Z3828⟩,⟨Z953,Z1959,Z2875,Z3934⟩,⟨(R u32 Z1202 32),Z2106,Z3319,(R Z4018 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1268,Z2181,Z3445⟩,⟨⟨(R Z484 u2 2),Z4159,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u32 Z1503 32),Z2356,Z3692⟩,⟨(R u80 Z751 80),(R Z1824 u44 44),Z2673,Z3866⟩,⟨Z1023,Z2020,(R (R Z2935 u59 59) u61 61),Z3959⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4081,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1325 82),(R u108 Z2255 108),Z3505⟩,⟨Z536,(R u127 (R u95 Z1598 95) 127),(R u63 Z2402 63),Z3749⟩,⟨(R (R u80 Z824 80) u96 96),Z1880,(R (R Z2724 u55 55) u61 61),Z3897⟩,⟨(R u18 Z1087 18),Z2047,(R u62 Z2977 62),Z3979⟩⟩,⟨⟨⟨Z330,Z4111,Z330,Z330⟩,Z1397,(R u108 Z2274 108),Z3579⟩,⟨Z621,(R u98 Z1735 98),(R (R Z2537 u97 97) u114 114),Z3793⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),(R u62 Z2767 62),Z3918⟩,⟨Z1161,Z2083,(R (R Z3119 u123 123) u128 128),Z4000⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4131,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1441 u96 96),(R (R Z2326 u111 111) u125 125),Z3632⟩,⟨Z654,Z1780,Z2636,Z3832⟩,⟨Z964,Z1980,(R (R Z2883 u55 55) u64 64),Z3938⟩,⟨Z1218,(R Z2115 u97 97),Z3325,(R Z4024 u23 23)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
