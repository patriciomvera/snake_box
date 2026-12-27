import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2536501 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 1523770) (lf 141838208024582) (lf 141838208024582)) (lf 97318524477583) (lf 120410819158163) (lf 68727329415253)) (node (lf 113811198697607) (lf 828762948696850582) (lf 1794139) (lf 8658034785)) (node (lf 85232590957988797898440714) (lf 127008023109831) (lf 70925010313297) (lf 3342663)) (node (lf 127005338427527) (lf 44535523139655) (lf 129758144512202) (lf 3424627))) (node (node (node (lf 13355835527) (lf 1966192) (lf 13355835527) (lf 13355835527)) (lf 132503030833297) (lf 14832804051) (lf 1117027414004367540)) (node (lf 3422740499) (lf 1414163272302936090) (lf 990912328639266970) (lf 3490065)) (node (lf 85837127663781805736280076) (lf 5973286921) (lf 1013430876934635680) (lf 3473751)) (node (lf 15637815465) (lf 113813011087502) (lf 132507057873101) (lf 3219847))) (node (node (node (lf 5033517067) (lf 128657222615126) (lf 5033517067) (lf 5033517067)) (lf 102816619602099) (lf 119311441748167) (lf 13872528070710125199448)) (node (lf 188423) (lf 68723570860061) (lf 105181121517887267174711324) (lf 3326245)) (node (lf 1288081172219478030) (lf 58829174300683) (lf 15638257863) (lf 3539297)) (node (lf 129205167055019) (lf 123709085573325) (lf 13577380161132188991568) (lf 113259361976336))) (node (node (node (lf 1140973579) (lf 138553498501216) (lf 1140973579) (lf 1140973579)) (lf 12416622771) (lf 5973401673) (lf 14020102025498287898684)) (node (lf 5973155863) (lf 14228750536) (lf 139103053717661) (lf 3473719)) (node (lf 1417385) (lf 1679437) (lf 132506789404873) (lf 3441003)) (node (lf 15906218155) (lf 8855446076609906966728) (lf 64329148424243) (lf 131951865233436)))) (node (node (node (node (lf 9799024774) (lf 123157785346106) (lf 9799024774) (lf 9799024774)) (lf 96768768688270) (lf 1089988771796639890) (lf 13724918087124272185396)) (node (lf 82209907429036952849072140) (lf 66524279136297) (lf 50033349713947) (lf 3227907)) (node (lf 120407060603019) (lf 963883583378350214) (lf 106389051217826615441096736) (lf 3440975)) (node (lf 1384489) (lf 12322848423588720623686) (lf 1941613) (lf 3195253))) (node (node (node (lf 7305658333200028598407) (lf 117661569302606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1080961229026295952) (lf 14564368533) (lf 2040039)) (node (lf 14161191059) (lf 103916399583387) (lf 53332555817037) (lf 3522845)) (node (lf 121508719730829) (lf 13490512009) (lf 194621209395299) (lf 3391835)) (node (lf 58827026571307) (lf 53331750412361) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 11476787339) (lf 138552827412566) (lf 11476787339) (lf 11476787339)) (lf 133603213631667) (lf 14430134471) (lf 16712114409)) (node (lf 3691175955) (lf 139100906021037) (lf 139103322218715) (lf 3359023)) (node (lf 6509830173) (lf 12175328519691929477130) (lf 15503777959) (lf 3342691)) (node (lf 1053944579064430763) (lf 132505178595529) (lf 132507057856721) (lf 128652524994576))) (node (node (node (lf 43433863553039) (lf 136354877866086) (lf 43433863553039) (lf 43433863553039)) (lf 12685090997) (lf 66526963769417) (lf 139104127525053)) (node (lf 1946378259) (lf 56630687899719) (lf 6510338139) (lf 3440955)) (node (lf 1368103) (lf 6241787981) (lf 132506789159081) (lf 3178861)) (node (lf 15906349229) (lf 50033618231379) (lf 1666395641519685682) (lf 1425454)))) (node (node (node (node (lf 4764852231) (lf 133053390143546) (lf 4764852231) (lf 4764852231)) (lf 62125695688749) (lf 6241820755) (lf 139104664576213)) (node (lf 97317584773257) (lf 136901614297269) (lf 12765570287405265141786) (lf 3350935)) (node (lf 837755303000948874) (lf 1646665) (lf 123709890961617) (lf 3211601)) (node (lf 7046832169) (lf 114912858300615) (lf 68726792478797) (lf 3342709))) (node (node (node (lf 109962438189190) (lf 128656685744206) (lf 109962438189190) (lf 109962438189190)) (lf 63225878454323) (lf 1761367) (lf 1990871)) (node (lf 12013756563) (lf 103366643826842) (lf 68725718605901) (lf 3473695)) (node (lf 8117414155484147122316) (lf 14564270217) (lf 16242262243) (lf 3539291)) (node (lf 58827026554891) (lf 62127843434513) (lf 1080994218401956012) (lf 3441023))) (node (node (node (lf 13624500363) (lf 131956025983066) (lf 13624500363) (lf 13624500363)) (lf 1089973376486105234) (lf 1777753) (lf 136905641238713)) (node (lf 5838921751) (lf 851282596235411612) (lf 139103053766861) (lf 3522863)) (node (lf 2214830097) (lf 129207314800843) (lf 62129454243913) (lf 3506535)) (node (lf 3288703019) (lf 132505178595473) (lf 132506990739664) (lf 102265050841116))) (node (node (node (lf 5301723143) (lf 138554169589866) (lf 5301723143) (lf 5301723143)) (lf 16443220149) (lf 136903762043093) (lf 139104060407996)) (node (lf 50031738724379) (lf 56630687883271) (lf 6376087639) (lf 3547567)) (node (lf 56628540203047) (lf 14832738507) (lf 59930565173323) (lf 3285391)) (node (lf 26941189316623) (lf 63228026216531) (lf 16309313747) (lf 117659958689846)))) (node (node (node (node (lf 11208302727) (lf 1785946) (lf 11208302727) (lf 11208302727)) (lf 132503030849709) (lf 7852499029) (lf 139104933028021)) (node (lf 7674638256168252833928) (lf 33539064422427) (lf 120410684874907) (lf 3547567)) (node (lf 981886983751221386) (lf 5973352521) (lf 123709823844560) (lf 3375445)) (node (lf 11342766217) (lf 114363102478534) (lf 13429734148749316948012) (lf 3424633))) (node (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (lf 63225610002451) (lf 12617996333166656897094) (lf 1761463)) (node (lf 98966516703378) (lf 1548349) (lf 68725987057741) (lf 3195173)) (node (lf 1812127759) (lf 50033081294923) (lf 1612345848116297766) (lf 3375457)) (node (lf 102816082665643) (lf 53331750363153) (lf 70926084186217) (lf 85771570872336))) (node (node (node (lf 918828891648401546) (lf 128657893703776) (lf 918828891648401546) (lf 918828891648401546)) (lf 4094107701) (lf 53332287348809) (lf 68727329235005)) (node (lf 117659959222418) (lf 178126521466952) (lf 123709890928797) (lf 3326259)) (node (lf 123705863938193) (lf 981897982156300426) (lf 66528037642281) (lf 3309929)) (node (lf 7315267629) (lf 132506252353737) (lf 1085497268139327664) (lf 119857237147676))) (node (node (node (lf 96216999387271) (lf 136355683172466) (lf 96216999387271) (lf 96216999387271)) (lf 1396146674501828630) (lf 136904298930389) (lf 8658067577)) (node (lf 6107127819) (lf 118211393167559) (lf 778327) (lf 3293509)) (node (lf 96218610196615) (lf 15906513101) (lf 1630362445917470762) (lf 3506545)) (node (lf 1360113478899384334) (lf 12470404365078758055954) (lf 1099011914909499570) (lf 128655075131446))))) (node (node (node (node (node (lf 1138823) (lf 113262180548666) (lf 1138823) (lf 1138823)) (lf 96218744414351) (lf 133605361377491) (lf 68727329415221)) (node (lf 783705509597364358) (lf 1515577) (lf 51133398278219) (lf 8657969249)) (node (lf 102814874558611) (lf 118211393151111) (lf 53332555735073) (lf 3162443)) (node (lf 1035923583082487942) (lf 44535523139599) (lf 129758144512170) (lf 3506547))) (node (node (node (lf 11208417415) (lf 1982578) (lf 11208417415) (lf 11208417415)) (lf 132503030800529) (lf 16443416787) (lf 1135041812513849524)) (node (lf 5570224147) (lf 1414162721943142426) (lf 120410617757850) (lf 3522833)) (node (lf 103914654638235) (lf 14027399367) (lf 1859683) (lf 3490135)) (node (lf 15637881001) (lf 1712209) (lf 132507057873069) (lf 3375485))) (node (node (node (lf 11476770955) (lf 131955757547606) (lf 11476770955) (lf 11476770955)) (lf 102816485367955) (lf 14564384979) (lf 13872528070710125199416)) (node (lf 450583) (lf 103916399665309) (lf 105181121531399715324264476) (lf 3162411)) (node (lf 1318945) (lf 58829979607051) (lf 15638257831) (lf 3162467)) (node (lf 129204361715851) (lf 132505178595533) (lf 13577380161132188991536) (lf 119856431841296))) (node (node (node (lf 25839664226311) (lf 128658296356966) (lf 25839664226311) (lf 25839664226311)) (lf 12685058227) (lf 8120901719) (lf 139104664527069)) (node (lf 10330573028833030750228) (lf 1630279) (lf 139103053652125) (lf 3506487)) (node (lf 1482921) (lf 5436448843) (lf 132506789404841) (lf 3457387)) (node (lf 12685025453) (lf 8265082710607389065360) (lf 63228563054643) (lf 133051376877596)))) (node (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 96768768655502) (lf 1089990970819895442) (lf 13724936101522781667380)) (node (lf 82209907429036952849072136) (lf 8120639543) (lf 12765570287955625001034) (lf 3260675)) (node (lf 120409073885339) (lf 1035941177416278150) (lf 106390194929471084095537184) (lf 3457359)) (node (lf 3825541159) (lf 12322848423588720623630) (lf 68727060930667) (lf 3228021))) (node (node (node (lf 92918464454791) (lf 119860592590926) (lf 92918464454791) (lf 92918464454791)) (lf 1080961228892078224) (lf 16443482325) (lf 2040023)) (node (lf 10403111059) (lf 102816351084699) (lf 68725987057755) (lf 3359007)) (node (lf 6936696433977169445004) (lf 14564335817) (lf 133606435250403) (lf 3440987)) (node (lf 58827831877675) (lf 44535523123217) (lf 139104396091565) (lf 3359103))) (node (node (node (lf 13624270987) (lf 123159932829786) (lf 13624270987) (lf 13624270987)) (lf 133603213598867) (lf 14430134423) (lf 16712114393)) (node (lf 5838659603) (lf 139100906021021) (lf 123709890977949) (lf 3408175)) (node (lf 270353) (lf 120410416455883) (lf 1044962122311188646) (lf 3408231)) (node (lf 1053937981860438154) (lf 114912858284177) (lf 132507057856689) (lf 136349106503696))) (node (node (node (lf 3154239499) (lf 138553901154406) (lf 3154239499) (lf 3154239499)) (lf 12416622741) (lf 8120967257) (lf 139104597410012)) (node (lf 1946378251) (lf 56630687948871) (lf 6510338135) (lf 3473723)) (node (lf 30239724216359) (lf 7315529805) (lf 1117020816129196200) (lf 3244397)) (node (lf 15906218125) (lf 63227757764691) (lf 1666395090623021106) (lf 102266795671606)))) (node (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 62125695688745) (lf 7852433491) (lf 139104664576181)) (node (lf 114910844690577) (lf 1531963) (lf 121510733439179) (lf 3449251)) (node (lf 981870491076804746) (lf 5436416071) (lf 123709890961569) (lf 3244369)) (node (lf 7046897705) (lf 114912858300559) (lf 68726792478765) (lf 3252619))) (node (node (node (lf 109962438246537) (lf 131955220676686) (lf 109962438246537) (lf 109962438246537)) (lf 63225475784723) (lf 48934106587207) (lf 1990839)) (node (lf 14161240211) (lf 103366643761306) (lf 68725718605853) (lf 3490079)) (node (lf 8117414157133615890572) (lf 15638012041) (lf 1892455) (lf 3244381)) (node (lf 58827831861259) (lf 62128917192781) (lf 1135037413930401964) (lf 3473791))) (node (node (node (lf 7453250302387237781643) (lf 136354072559706) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482805) (lf 53332287348821) (lf 1121530463204868280)) (node (lf 47832446984199) (lf 1135011022027194524) (lf 121510733389981) (lf 3244337)) (node (lf 6509830173) (lf 120410416439435) (lf 62129454243881) (lf 3539303)) (node (lf 4094009387) (lf 132506252353741) (lf 132506990739632) (lf 1277980))) (node (node (node (lf 5301985295) (lf 133057014022256) (lf 5301985295) (lf 5301985295)) (lf 1499191) (lf 123709622509769) (lf 1139544861982818492)) (node (lf 3959644179) (lf 12027664488512367419398) (lf 6376087631) (lf 3178821)) (node (lf 56628003266567) (lf 15906480331) (lf 59930565173291) (lf 3375473)) (node (lf 25841409253391) (lf 50033618214931) (lf 16309313715) (lf 119858981978166)))) (node (node (node (node (lf 13355786375) (lf 1835104) (lf 13355786375) (lf 13355786375)) (lf 97318524493969) (lf 6241820693) (lf 136905641074869)) (node (lf 1204243) (lf 32439015923739) (lf 120960977617098) (lf 3383707)) (node (lf 1286173) (lf 7047094345) (lf 123709823844512) (lf 3359063)) (node (lf 15637749927) (lf 936862535504150670) (lf 13429788191944845393964) (lf 3449251))) (node (node (node (lf 5033287691) (lf 119861129461846) (lf 5033287691) (lf 5033287691)) (lf 63225878437907) (lf 12617996333166656897046) (lf 1117025763931635894)) (node (lf 116560313360530) (lf 33539064504349) (lf 53332555702301) (lf 3227941)) (node (lf 1288081172622163990) (lf 58829979623499) (lf 1612345848116068390) (lf 3408225)) (node (lf 129204361732267) (lf 62128917192721) (lf 62129722695761) (lf 100065222246416))) (node (node (node (lf 918828892453707914) (lf 131956428636256) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825639445) (lf 66526963769431) (lf 14020102025498824900700)) (node (lf 117659959222406) (lf 1679561) (lf 139103322218701) (lf 3359031)) (node (lf 10805805200) (lf 1053955576194228362) (lf 13282160193960348811304) (lf 3342697)) (node (lf 7315365933) (lf 123709085524113) (lf 1990771) (lf 123155772080156))) (node (node (node (lf 113809185431687) (lf 138555109113976) (lf 113809185431687) (lf 113809185431687)) (lf 1396146674501730326) (lf 136904298930377) (lf 8658067569)) (node (lf 6107389979) (lf 127007486189767) (lf 778319) (lf 3342661)) (node (lf 127005338443943) (lf 15906611405) (lf 1630362445917274154) (lf 3539313)) (node (lf 1360112928808026126) (lf 12470512453668838203410) (lf 2007157) (lf 131953610063926))))) (node (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 96768768688294) (lf 120410953375891) (lf 68727597867093)) (node (lf 927820697673220230) (lf 3825655861) (lf 51133398278171) (lf 3162371)) (node (lf 120407060603027) (lf 127007486173319) (lf 53332287299617) (lf 3342667)) (node (lf 1035927981128999046) (lf 44535523106831) (lf 129758144315562) (lf 3539315))) (node (node (node (lf 13355901063) (lf 2031736) (lf 13355901063) (lf 13355901063)) (lf 797232803100295312) (lf 14832836821) (lf 1135043461982617780)) (node (lf 3422773267) (lf 103916399648939) (lf 1810525) (lf 3522841)) (node (lf 121506840682651) (lf 14564270279) (lf 63229100089443) (lf 3539287)) (node (lf 1400875) (lf 53331750412365) (lf 139104127639757) (lf 3391869))) (node (node (node (lf 13624254603) (lf 133055269191766) (lf 13624254603) (lf 13624254603)) (lf 133603213615283) (lf 14564384967) (lf 13872528070710125068344)) (node (lf 712727) (lf 139100906021045) (lf 123709890978005) (lf 3309867)) (node (lf 270365) (lf 12175256455500821782538) (lf 128108608413863) (lf 3260771)) (node (lf 129205167022219) (lf 114912858316945) (lf 13577380161132188794928) (lf 123154966773776))) (node (node (node (lf 3154255887) (lf 131956831289446) (lf 3154255887) (lf 3154255887)) (lf 12148170901) (lf 66526963769429) (lf 139104664527037)) (node (lf 10330573028833030750216) (lf 47834058006599) (lf 8265136760400524181660) (lf 3522871)) (node (lf 1482925) (lf 6241755211) (lf 136905372803273) (lf 3506539)) (node (lf 15906250925) (lf 8855378520966094717072) (lf 1666395641519816786) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 1744981) (lf 13724936103172250435636)) (node (lf 97317584773263) (lf 8120639541) (lf 12765570287955625000986) (lf 3293443)) (node (lf 120409073868947) (lf 1035945575462789254) (lf 106390194929471084095471648) (lf 3490127)) (node (lf 7046766631) (lf 12322848423588720590862) (lf 62129722712141) (lf 3277173))) (node (node (node (lf 110510650499207) (lf 123159127523406) (lf 110510650499207) (lf 110510650499207)) (lf 1466419) (lf 16443416725) (lf 2039991)) (node (lf 12013723795) (lf 846779546229620890) (lf 53332555816989) (lf 3408159)) (node (lf 8117288054694580748428) (lf 15638077641) (lf 15705358563) (lf 3473755)) (node (lf 32438747488267) (lf 62128917192783) (lf 132507057627309) (lf 3383707))) (node (node (node (lf 11476885643) (lf 126458467762266) (lf 11476885643) (lf 11476885643)) (lf 837769598330101906) (lf 14430036119) (lf 16712016089)) (node (lf 3691175943) (lf 139100905971869) (lf 139103053766869) (lf 3440943)) (node (lf 794657) (lf 129206509478091) (lf 1908841) (lf 3424615)) (node (lf 1053944578930204810) (lf 132506252353743) (lf 132507057660081) (lf 138548129792016))) (node (node (node (lf 5301723147) (lf 131957099724906) (lf 5301723147) (lf 5301723147)) (lf 16443187381) (lf 8120901705) (lf 139104597409980)) (node (lf 3959660571) (lf 47834057990151) (lf 6510338127) (lf 3522875)) (node (lf 56628003282983) (lf 7315628109) (lf 1117024664621220008) (lf 3309933)) (node (lf 1433647) (lf 63228026200147) (lf 16443662547) (lf 1490998)))) (node (node (node (node (lf 4765048839) (lf 1687630) (lf 4765048839) (lf 4765048839)) (lf 62125695688721) (lf 6241853525) (lf 134706483601589)) (node (lf 7674566190327676371080) (lf 33539064487979) (lf 121510733439131) (lf 3482023)) (node (lf 981886983818403986) (lf 5973286983) (lf 123709890896033) (lf 3293523)) (node (lf 11879653543) (lf 114912858267791) (lf 68727060930637) (lf 3375481))) (node (node (node (lf 1138699) (lf 133054732320846) (lf 1138699) (lf 1138699)) (lf 32439284424723) (lf 48934106587159) (lf 1892567)) (node (lf 14161436819) (lf 846779546229620890) (lf 68725987057749) (lf 3522847)) (node (lf 2214813719) (lf 8560262142083443769480) (lf 57731273482311) (lf 3293533)) (node (lf 10994520702001000833034) (lf 53331750395921) (lf 1135039063399170220) (lf 3506559))) (node (node (node (lf 42333143965709) (lf 138553095848026) (lf 42333143965709) (lf 42333143965709)) (lf 3825639475) (lf 66526426882133) (lf 2072701)) (node (lf 118209782145159) (lf 630857) (lf 139103053766813) (lf 3277107)) (node (lf 53328528777233) (lf 129206509461643) (lf 66527500755017) (lf 3178857)) (node (lf 7315234859) (lf 123709085556881) (lf 132506990543024) (lf 113260167282716))) (node (node (node (lf 81605370723237347941498886) (lf 136355548954736) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 31339772796951) (lf 136904298930391) (lf 1056863)) (node (lf 6107127827) (lf 12027736546106405347334) (lf 778331) (lf 3195205)) (node (lf 56628540137479) (lf 13758980237) (lf 59930564976683) (lf 3457393)) (node (lf 1360113478899417126) (lf 63227757748243) (lf 16309182643) (lf 123157516910646)))) (node (node (node (node (lf 10134610055) (lf 1884262) (lf 10134610055) (lf 10134610055)) (lf 132503030849705) (lf 102762974726248130400632852) (lf 139104664330421)) (node (lf 1812111379) (lf 1414163272303001642) (lf 120960977617050) (lf 3326221)) (node (lf 51129237069837) (lf 5436416009) (lf 123709823778976) (lf 3408215)) (node (lf 12416589993) (lf 114363102478478) (lf 13429788193594314162220) (lf 3539321))) (node (node (node (lf 2885902347) (lf 123159664394326) (lf 2885902347) (lf 2885902347)) (lf 11289668611578937106450) (lf 12617996333166656798742) (lf 2039929)) (node (lf 1237015) (lf 68723570860085) (lf 68725987057693) (lf 3260709)) (node (lf 1288081172622163982) (lf 58829979639883) (lf 1612345298024710182) (lf 3490145)) (node (lf 129205167038635) (lf 101553901350691461298487368) (lf 62129722695729) (lf 102264245534736))) (node (node (node (lf 918828892453732493) (lf 133055940280416) (lf 918828892453732493) (lf 918828892453732493)) (lf 7852204085) (lf 6510288983) (lf 14020102025498824900668)) (node (lf 5972877333) (lf 1745097) (lf 123709890863261) (lf 3408183)) (node (lf 15033704592) (lf 1053962173263995018) (lf 13282196226605859799080) (lf 3359083)) (node (lf 11879686315) (lf 132505178546321) (lf 64329148555347) (lf 126454307012636))) (node (node (lf 113811198713999) (lf 1396146124410372118) (lf 9150593986187843240136) (lf 8658067553)) (node (lf 50031738707987) (lf 113812943986823) (lf 1843297) (lf 3162439)) (node (lf 100617059360903) (lf 15906480269) (lf 1630361895557480490) (lf 3359091)) (node (lf 97318524510375) (lf 120410953392339) (lf 68727597867123) (lf 136351656640566))))) (node (node (node (node (node (lf 1204363) (lf 119859250413626) (lf 1204363) (lf 1204363)) (lf 792729753094504590) (lf 133605361344659) (lf 68727597867061)) (node (lf 1187857) (lf 66524279136309) (lf 51133398212635) (lf 3187075)) (node (lf 102814874558603) (lf 1035945575865450695) (lf 106390194929471084095537232) (lf 3408207)) (node (lf 1035927981531652230) (lf 43435743043599) (lf 129207784521898) (lf 3178869))) (node (node (node (lf 13356032135) (lf 2064508) (lf 13356032135) (lf 13356032135)) (lf 1080961229026328720) (lf 16443449557) (lf 2040051)) (node (lf 5570256915) (lf 103916399648923) (lf 53332555817045) (lf 3244315)) (node (lf 121508719763613) (lf 15638012103) (lf 194620672491619) (lf 3359067)) (node (lf 32438747504683) (lf 62127843434573) (lf 139104127639725) (lf 3416479))) (node (node (node (lf 10403045515) (lf 136353804124246) (lf 10403045515) (lf 10403045515)) (lf 102816619585683) (lf 14564384919) (lf 13872528070709319761976)) (node (lf 5838921751) (lf 103916399599773) (lf 123709890977997) (lf 3326251)) (node (lf 2214830097) (lf 12175328513094859710474) (lf 15504007367) (lf 3309923)) (node (lf 837765199746654346) (lf 123709085573321) (lf 13577380161131920359472) (lf 126453501706256))) (node (node (node (lf 5301739535) (lf 133056342933606) (lf 5301739535) (lf 5301739535)) (lf 16443154611) (lf 8120901717) (lf 139104664395965)) (node (lf 1269787) (lf 56630151028807) (lf 9298154428528259072156) (lf 3391803)) (node (lf 12081004712) (lf 7315497035) (lf 136905372803241) (lf 3539307)) (node (lf 12684992653) (lf 1728595) (lf 1666395641519816754) (lf 138548935098396)))) (node (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 5973385299) (lf 139104933028083)) (node (lf 114910844559501) (lf 8120639529) (lf 12765570287955624935450) (lf 3326211)) (node (lf 120409073868939) (lf 1035945575865442438) (lf 106390194929471083827036192) (lf 3539279)) (node (lf 3825606697) (lf 12322848423038629232654) (lf 62129722712109) (lf 3309941))) (node (node (node (lf 92368641532038) (lf 126457662455886) (lf 92368641532038) (lf 92368641532038)) (lf 63225610018867) (lf 9003002018649834406036) (lf 1990887)) (node (lf 14161207443) (lf 103366643826858) (lf 68725718605909) (lf 3440927)) (node (lf 8117414157133615939732) (lf 15638143177) (lf 16242229475) (lf 3490139)) (node (lf 58827831894059) (lf 53331750412305) (lf 1135039063399416012) (lf 3408255))) (node (node (node (lf 13624369291) (lf 128657491050586) (lf 13624369291) (lf 13624369291)) (lf 1089971177462849682) (lf 972895731106496662) (lf 136905641238745)) (node (lf 5838659591) (lf 139100905906333) (lf 121510733455517) (lf 3457327)) (node (lf 6509830161) (lf 129207314784459) (lf 66528037642343) (lf 3457383)) (node (lf 1417261) (lf 123709085573265) (lf 132506789224625) (lf 100066027552796))) (node (node (node (lf 3154239495) (lf 136355146301546) (lf 3154239495) (lf 3154239495)) (lf 12685058197) (lf 123709622509781) (lf 139104597278908)) (node (lf 6107144219) (lf 56630151012359) (lf 794719) (lf 3350935)) (node (lf 56628540153895) (lf 14027432139) (lf 1925227) (lf 3342701)) (node (lf 26941189349391) (lf 63227623530515) (lf 16443662515) (lf 113261912113206)))) (node (node (node (node (lf 9597689991) (lf 1753174) (lf 9597689991) (lf 9597689991)) (lf 11216124826914660876304) (lf 7852466261) (lf 139104933028053)) (node (lf 7674638247921714299016) (lf 33539064487963) (lf 121510733373595) (lf 3514795)) (node (lf 981886983818403978) (lf 7047028807) (lf 123709622460577) (lf 3342675)) (node (lf 12416524455) (lf 113813078204559) (lf 68727060930605) (lf 3408249))) (node (node (node (lf 1812062219) (lf 136353267253326) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 47834326425623) (lf 1892535)) (node (lf 7748434236364146507923) (lf 102816283967642) (lf 53332555767837) (lf 3178789)) (node (lf 2214780943) (lf 1663051) (lf 1612345848116297798) (lf 3318163)) (node (lf 10994736881380184383498) (lf 62128917192777) (lf 1974385) (lf 3539327))) (node (node (node (lf 9887797121271134789642) (lf 126458870415456) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 7852171315) (lf 5973401685) (lf 68727329366109)) (node (lf 117657878806662) (lf 696397) (lf 139103322218709) (lf 3309875)) (node (lf 6509830161) (lf 129207314768011) (lf 66527500754985) (lf 3211625)) (node (lf 4094042157) (lf 132505178579089) (lf 132506722107568) (lf 117658213859356))) (node (node (node (lf 113809185431691) (lf 138554572243056) (lf 113809185431691) (lf 113809185431691)) (lf 1396146674501828646) (lf 136903762043081) (lf 25636634718)) (node (lf 3959644171) (lf 12027736550504451858438) (lf 6376054863) (lf 3227973)) (node (lf 100617059377319) (lf 14832771277) (lf 1630362445917470794) (lf 3482023)) (node (lf 1360113478899417102) (lf 63228026183699) (lf 133605898215603) (lf 126456051843126)))) (node (node (node (node (lf 11208351879) (lf 1917034) (lf 11208351879) (lf 11208351879)) (lf 132503030849681) (lf 14564368595) (lf 1135043461982863540)) (node (lf 1812127763) (lf 1414163272303001626) (lf 120960977551514) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 7047159881) (lf 123709555343520) (lf 3424599)) (node (lf 11879653513) (lf 114363102445710) (lf 139104396091627) (lf 3187075))) (node (node (node (lf 5033385995) (lf 126458199326806) (lf 5033385995) (lf 5033385995)) (lf 11289920815357093109778) (lf 12617996332616565440534) (lf 70926621024345)) (node (lf 188435) (lf 68723570860077) (lf 105180088500219139439820828) (lf 3309861)) (node (lf 1288081172622131214) (lf 50033081278475) (lf 128108608643239) (lf 3514795)) (node (lf 102816082649227) (lf 101553310987325458780586000) (lf 70926084186193) (lf 1179664))) (node (node (node (lf 1171471) (lf 136354475212896) (lf 1171471) (lf 1171471)) (lf 7852236853) (lf 66526426882121) (lf 14020102025498824769596)) (node (lf 5972877321) (lf 1745101) (lf 139103322218653) (lf 3424567)) (node (lf 160532187676712) (lf 1053962173398212746) (lf 136905372803303) (lf 3391851)) (node (lf 12684992683) (lf 132506252353681) (lf 64329148555315) (lf 128653330300956))) (node (node (lf 113811198697611) (lf 12282388647) (lf 1117012018962530504) (lf 8658034801)) (node (lf 50031738707979) (lf 127007083520135) (lf 53332555800657) (lf 3211591)) (node (lf 127005875364007) (lf 1695823) (lf 130307900137643) (lf 3391859)) (node (lf 97318524510351) (lf 133605361361107) (lf 66528306159669) (lf 138550679928886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21f63df82150fd1 0x21fe1d684ed0711 0xe72440c32b05c1 0x14da441c3a10646) (w 0x21f42e3488585c6 0x222603281f6910f 0x4ea355c7ad0d55 0xf141ce488b81f6)) (q (w 0x1e663cd8798878b 0x1902446c4ef0a1d 0x1aac39c488f8a9e 0x1a6c3d586769123) (w 0x22563d687949127 0x1ce43d5c7ad0f55 0x143c44cc677112f 0x227634a874e9137))) (q (q (w 0x1eac3ca489f8a7a 0x223c450c6770f57 0x225644a86da9147 0x2202452c3510935) (w 0x22a61cf88a786de 0x4f435ac6990d69 0x22ae33b87b701f6 0x166c37b87930ed5)) (q (w 0x1cfc350459b85b2 0x832456c7790d43 0x5c40fa48af8382 0x22ce0d282b29163) (w 0x1a5c45ac7b50ced 0x1ddc35848b78d66 0x55c28748b98d9e 0x3ec09e48bb8776)))) (q (q (q (w 0x22a645483a0917b 0x7da443c54f110d 0x92c00441f7835e 0x23061e7839e917f) (w 0x19e430382bd0cb9 0x84c2ac85c2857b 0x534061813e9187 0x206c2648826918b)) (q (w 0x167c2e848c79032 0x147420f88a69193 0x232e24f849d0a36 0x1ccc466c7930ded) (w 0x160225fc4bf05b2 0xb2c40048cf8b3e 0x1e9c39d48d1904e 0xf3428f473b8f4a))) (q (q (w 0x235616582b091a7 0x1cf246bc69b0f45 0x1ddc38548d98e7e 0x23761ec851e91b7) (w 0x1b7a386c73f0e19 0x42400448df8d26 0x1eb439348e1820a 0x1b9a472c73911c7)) (q (w 0x23a635688e78f4e 0x22470c8e1100d 0x2384475c103020e 0xb6434886fa91c3) (w 0xf1c17048ed8d82 0x147c26d84d711df 0xc041cc48f18a36 0x23be26388ee91e7))))) (q (q (q (q (w 0xb823d8c7b10ced 0x127a47ac4db09ae 0x1b3a47bc4d10696 0x23ee0fc88f98d2a) (w 0x45608b80070229 0x205408bc3c105c1 0x23fe27c881691fb 0x1abc38fc79b0e3d)) (q (w 0x1c6a481c43d1203 0x237c357471b8f5a 0x1b3c3bb87b2920b 0x241e0fc86cf8cee) (w 0x7e4368c6990da1 0x1c7c38449098e4a 0x243626882e09217 0x1fd43f8845b0ff9))) (q (q (w 0x244638d8738921f 0x1aca489c7a70f49 0x131417046978d2e 0x245637982d88d67) (w 0x1a460af86910d81 0x1612360c353093d 0x239c36e49178382 0x246e1ec88f49233)) (q (w 0x1c7448ec7a70e51 0x2092490c48d123f 0x19fc41249238cf2 0x249e46d86b0924b) (w 0x24a640d86811049 0x126a495c903027d 0xfc4411492d86a6 0x14ea498c819125f)))) (q (q (q (w 0x149442c49338a9e 0x1f6c077884a926b 0x1fc0df8208926f 0x7e445c813e9273) (w 0x174c196856a9173 0x3b43ee493b8baa 0x1cfc3da493d9016 0x24fe45b813e8f6b)) (q (w 0x2506195832f0bad 0x1f6c43084b31095 0x1d763d6875c9287 0xa824a2c305073d) (w 0x17424a3c2c1035e 0x2c412749498722 0x1e024a5c2af0566 0x1ba6374894d8f36))) (q (q (w 0xe7c1d0836f06b9 0x1eb63d6877c929f 0x175c2e983790b65 0xe7a0d1c1a312a3) (w 0xdc41ad49538606 0x8924aac49d0946 0x5c44264957833a 0x1d743d149598fe6)) (q (w 0x197c46b877c8ebb 0x19d411b82c10bce 0x98413482b091af 0xadc0ef81ca92b7) (w 0x1e7c342495d8562 0x57c00086b712bf 0x258e0d481b112c3 0x1dfa4b2c4ef1035)))))) (q (q (q (q (q (w 0x18d4423477f8f4e 0x18ac41f496790d2 0x21124b3c9670c52 0x211a422c6270c56) (w 0x211642288790c62 0x1a1634386850001 0x17a2343c3230619 0x225432348798bfa)) (q (w 0x1a1c1ce489584f6 0x7740e646878742 0x25ae3d386ca92d3 0x82a4a4c9490a95) (w 0x15f24b6c20d12d2 0xae40d2865f0eba 0x1d7633a82b1056e 0x197c2be82b91165))) (q (q (w 0x1a6c34987a30ec2 0x8b42f3877d0f02 0x128c25283370eba 0xb823aec675093a) (w 0x2ac004477d8792 0x1a6437648b3803a 0x1bb62fe865e8d33 0x161a4b7c1710a79)) (q (w 0xe824b8c04d009e 0x12c2c3497386a2 0x8542e349758092 0x167c2c149778776) (w 0x25ee2fd866a92f3 0x8224bec0270415 0xae4337497f8382 0x246648c82769303)))) (q (q (q (w 0x16024c1c59f0cd5 0x189c29749858cd2 0x18dc29749878c52 0x133448649898c66) (w 0x128a4c5c49b121b 0x18824c6c10d080a 0xb240b3498f884e 0x25ea4c9c2c51323)) (q (w 0x10ba4cac5e50b12 0x17ec33740b98172 0x43424e4997894a 0x266e1a984a29333) (w 0x112417c890d1259 0x1d8a496c3530742 0x1bae375899d8eee 0x267e33882710cd5))) (q (q (w 0x26860f081e50411 0x268e0ef81e30411 0x8224d0c9a10ce2 0x269e0c289a5832a) (w 0x25b44d4c04d0419 0x26b611b829e9357 0x6bc2bd86eb0541 0x26be3d3875e8dd7)) (q (w 0xffc24d49b18dba 0x26d621184089367 0x16c24dbc3c9073d 0x14942be49b98b9a) (w 0x1e043cd87609377 0x17423c0c5e50aee 0x25ac3af49bd8ac2 0x25ae2c485d08ebf))))) (q (q (q (q (w 0x1c0a4dfc42b0ce1 0x131447747038f3e 0x270628d851f11df 0x128a4e1c3cd0a31) (w 0xa2c41249c586a2 0x272631c88fe938f 0x20624e5c4fb1029 0x100c25149cd89ea)) (q (w 0x1d363cd874c8807 0x23f23cdc3010741 0x146247ec815078e 0xbe422082e1098e) (w 0xff447e839907fa 0x131c1704441902a 0x11bc2628518939f 0x274e263849a93a3))) (q (q (w 0x126a4eac2c10fa5 0xdfc47e89cd098a 0x276621282e093af 0xb824ebc9d712c9) (w 0x13d440c89d113a6 0x275c4b2839905f2 0xe624ebc9cb11fe 0xff44e649db85f2)) (q (w 0x23fc22089cc93bb 0x11064b284fb13ae 0x27461a589d105c1 0x13bc27a881b1032) (w 0x110447f839105f2 0x61e4d3818693af 0x23fa4d3c9d71395 0xf6c04249d78c6a)))) (q (q (q (w 0x259423983350726 0x110402589a711fe 0x275c0c281990336 0xe4c4e849d79392) (w 0x13ec40d8819102a 0x110447f84ef09ea 0x2ac24e49d193ae 0x23f423784c5089e)) (q (w 0x206440a8405073e 0x13bc27a84fb1036 0x244e889a711fe 0x61e31a818693af) (w 0x23fa4efc1650455 0x1444e889c9030e 0x113a0c3c44113ae 0x23fc47e846f13ba))) (q (q (w 0xdfc0c38023134e 0x15cc2e1444192ca 0xe7a2b9c1f50a72 0x61c00f89a70882) (w 0x1acc28c41879396 0xd2c222839105f2 0xe7c23788fc8883 0x13ec40a8441089e)) (q (w 0x23f2220c9cd12ca 0x259440a839f13ba 0x110627d84410892 0x17442ea81a10ad5) (w 0x110622088fe8d67 0x269e237847305c1 0xb824e4c47b05c1 0x269c22749d1864a))))))) (q (q (q (q (q (q (w 0xe5c24988ff13af 0x27764e6834b0882 0x277428c89a711fd 0x11041c989cd0696) (w 0x19ac413444192ca 0x110622089ca93bb 0x110c28c84fb11f9 0x23fc220849b07fa)) (q (w 0x275a4f0c9cd12ca 0x25941bb88fd0842 0x110440a839913c2 0x273a220c8ff09f6) (w 0x118c32249cf898a 0xbe44e7881893af 0x13ec40a88ff09ea 0x111447f49e38882))) (q (q (w 0x278e22089e30a32 0x89e1148161044d 0xddc17084c51399 0x11044f1832313c2) (w 0x149440f422992ca 0x15da4f0c81d0883 0x1d3c2b94995932a 0x1a4c34a87730d9a)) (q (w 0x1b6c36f86e10d36 0x19d4145854f04f6 0x7e22b9c21502e2 0x1dcc34d86c900ca) (w 0x1efc4108215110e 0x259433a83cf079a 0x5c40f6862b104a 0x18e43f68635103a)))) (q (q (q (w 0xd444e646938746 0x13ec40a86930732 0x2002349c229089a 0x17f43ae87d311ae) (w 0x129446384cb092e 0x259427e82290896 0x18ac41286390fda 0x208c31a881d0a4a)) (q (w 0x208234ac8190c62 0xf3c1e687bf0ae6 0x259405e86950a32 0x18e43f68229088e) (w 0x18d440e862b104a 0xe622b9c693103e 0x27042b9849b0a2a 0x112c22689651032))) (q (q (w 0x272c27a8229088e 0x128c03f88b28ae7 0x42c0ad46938742 0x12741e783931356) (w 0xd4440f86950a32 0x206440a89c10d26 0x15cc3f484f509f6 0x2594226844b088e)) (q (w 0x15ea0c3c229030e 0x61c47f4229933a 0x45e1e38116830f 0x1982223c3cd0731) (w 0x1bca2b9c69b0f46 0x1a4e16c800112be 0x189633382710c49 0x146a34ac3d905c1))))) (q (q (q (q (w 0xb7c23f851f06ee 0x92415b469b85b6 0x1b26476815e8493 0x19aa36dc4270cd5) (w 0x19f441346df8c1e 0x1d3e1dd850e8de7 0xe623aec73f0ef1 0x1324337477986a2)) (q (w 0x13e4062813a910f 0x235e3d386ac9167 0x1eae33b87ab0c89 0x226428548ed8bfa) (w 0x257e48e87ae91ff 0x12ac4d5c6770916 0x14ba4e0c4e90cfa 0x1a4a4e5c6310c6a))) (q (q (w 0xa824e6c339067e 0x13c1ad49e391d2 0x4fa4f2c49d0936 0xf92482c279120a) (w 0xb7428c851b02b2 0xdec2d943e585be 0x15f414d85ea93cf 0x122c2b9872693d3)) (q (w 0x15342fd86408ae7 0x27ae2c585768e4f 0x143a4f6c55f0bad 0x1ca24f7c43d1222) (w 0x123c445872991ae 0x233438948d781f6 0x1a4a1dfc3bf05b2 0x19da389c3f307d2)))) (q (q (q (w 0x23363bb87b38f66 0x1a524e4c4791391 0x3bc247469587a6 0x7944f349f1867a) (w 0x1cb24f9c5d70ba2 0x15f424587630eee 0x9c4157472d867a 0x2244287476384ce)) (q (w 0x27de076813a93eb 0x8324fcc4ab091d 0x11c1ce49a5934a 0x1bbc38249fb809e) (w 0x27f600083470d1e 0xd344ffc5a50b01 0x1cf63ae873c9403 0x1d762a883b70b81))) (q (q (w 0x280e21d8901027d 0x344481c9030275 0x281e1d4850e940b 0x14da504c8b70275) (w 0x1ebc33b4a0b8a52 0x1e943d3c7a70f5f 0x19dc3da87228f4b 0x222a506c43d0f6b)) (q (w 0x12f447f48b7916e 0x28460f081c6941f 0x196a509c4ab11fd 0x1bec16c4a158f4a) (w 0x16d40f085868df7 0x1c8e39f8722942f 0x1eda506c0d11419 0x286633b82a30d32)))))) (q (q (q (q (q (w 0x1edc372c6f10dc9 0xe6250dc67704f2 0x1dd250ec39d0042 0xf3450e4775919a) (w 0x287e372827c919b 0x28861cc8a1d0619 0x1462511c0d10275 0x191a512c37b06f2)) (q (w 0x153c29b48a19142 0x1bde37b82d8944f 0xa84373c7a70dcd 0x28a6063843a8f4f) (w 0x45c515c34d1441 0xd3c4e94a2d85c2 0x28be07d848e93a7 0x19da37cc6f905b1))) (q (q (w 0x7642cd4a3189ea 0x14f40c6855c8b37 0x22642864a338a6e 0xfcc1f489cc9133) (w 0x1ddc358813c946b 0x19c1c6870b8e16 0x1cbe39f872e8eef 0xd6239fc10f0945)) (q (w 0x28de2c1858100a2 0x19aa373c6e7053d 0x28ee3088a3989ae 0x143251ec3370b01) (w 0x225e2558a31112e 0x257e33b895f0919 0x28c628e84250a3d 0x21fa51fc2eb0711)))) (q (q (q (w 0x157c2e84a4185d6 0x2916033813c9487 0x223a312c42b0c49 0x13bc462488f8cfe) (w 0x222e27a888a918b 0x22ea4fcc4e913f1 0x19fc46148bb8d06 0x1d3e341874e9187)) (q (w 0x27ba1f2c4d907c9 0x13a450949ef89d6 0x1dde27d87769427 0x2277c4ef112d) (w 0x1a3c000468d8d1a 0x1a2634480008d1f 0x57a000c68b0001 0x1ae40af468b8d6e))) (q (q (w 0x1ae635d815e8d6f 0x57a35dc6bd02bd 0x1bd416c415f8d7e 0x107638c841c85b3) (w 0x1a8a33bc7b70ced 0x1bc435246a38de2 0x1aa637886a88d4b 0x1bf235ec79f0e85)) (q (w 0x1e7c36146bf8f3e 0x1bc63d087888d87 0xb6235bc7a10d6d 0x1e4c3c542d98f42) (w 0x1a263c986888deb 0x1bda35cc7930d71 0x1dc43a246f78f26 0x63b880008dfb))))) (q (q (q (q (w 0x1c5235dc7710d75 0x1cdc39a47158e6e 0x1a3639b868c8e33 0x1a7237cc7370df1) (w 0x1bbc363469d8dde 0x1b6637786d88d8f 0x26e2347c6ef0d1d 0x13e451146ef86f2)) (q (w 0x1cde27a88d68e6b 0x28323a1c67d1425 0x19f4277474589f2 0x117c22a86f889df) (w 0x10fc09c838e8ee3 0x247438f88db0922 0x1e263d787b10f66 0x1c1a3c5c33d147d))) (q (q (w 0x15ac2eb4793923a 0x1e7e2d981e502c2 0x26aa3d0c91d0f5d 0xdec2ea47b7867a) (w 0x235e18c86c8912f 0x26ae2aa85570d91 0x1b5a3bac7750b89 0x1a5c45949b98d1a)) (q (w 0x284e1a58a20941b 0x283613c8a0d0dc5 0x1cd2511c90b071d 0x16a43594a3f81de) (w 0x1c2e385838e948f 0xe7c1cc804b06b9 0x175c0f285b29493 0x7a42d84a4b8ba2)))) (q (q (q (w 0x28e4527c66f149b 0x33c065868e9473 0x56428e4a51827e 0x295626e83d514a7) (w 0x1c5a52bc0490395 0x3bc4594a598d1e 0x1dd62c5877494b7 0x39c52ec3e70939)) (q (w 0x51c3bb4a5f8876 0x29861fb89cc8eef 0x122c531c72f0ea1 0x299619e82eb0a6e) (w 0x122c2f285710cb5 0xc341cf45719226 0xd74533c04b0006 0x19ba535ca2114d3))) (q (q (w 0xb2c3374a6d8846 0x29c60f085b494df 0x2250bca170b01 0xb944e64a73803e) (w 0x1be43ac4a7585da 0x3140a58a0294ef 0x167c51b4a7988c6 0x29f637c876c94f7)) (q (w 0x1c8253fc1db0b32 0x149421c8577133a 0x2a061f8833d05d6 0x22ca541c12302b5) (w 0x16543644a858296 0x1c0417a4a878b2e 0x293c33542f58d1e 0x1272544c617149f)))))))) (q (q (q (q (q (q (q (w 0x39c24f4a8b81ce 0x185c3354a8d866e 0xf9c19b849a951f 0x2a4e1a88a169523) (w 0x19c254ac2eb0a6d 0x9c43104a9784e2 0x2a6e4a6872a9533 0x19c254ec54d0ba1)) (q (w 0x160254cc66b1532 0x4417b4a9f86e2 0x2a86038869285ef 0x1c022adc1930ab5) (w 0x138c1704aa38d1e 0x1a443b74aa589c2 0x1b6e21286da8edf 0x162c32d4aa79532))) (q (q (w 0x16663b585989553 0x25aa555c6350d65 0xc8c2e8496b8a9a 0xcb42e94aad864e) (w 0xbdc1c44aaf8baa 0x14ac2c042f78716 0x191c12e860a9563 0xd941c4460b8c82)) (q (w 0xdcc1ad4ab386d2 0x19042ad8644956b 0x9d613a823c8ab7 0x2ade37b87330981) (w 0x2ae62d0834f0b01 0xe341c4803b0691 0x171c1b6859a8693 0x15da2cdc54f0b82)))) (q (q (q (w 0x2aa21b2c36d06ca 0xb240e54aa98bfa 0x2a7429b4abb856e 0x2afe08582b0957b) (w 0x14ac5588371146d 0x2ac6131824e8a57 0x2322560c2b70566 0x9e2561c32b065e)) (q (w 0x1742562c6e5045a 0x41c1594ac7865e 0x127c05984089593 0x131c1a789d31597) (w 0x1a5428e49d385be 0x2b3e06789cc959b 0x1702568c2eb0871 0xe9e1d38ad38b2a))) (q (q (w 0x2b56566846f0a35 0x2b5e16d85611495 0x2a6256cc337093d 0xd6c24f4adb8b52) (w 0x102400380b315bb 0x15842974adf93ca 0x2b862cf88c9146e 0x134e26984cf05c1)) (q (w 0x16042c3837b14e1 0x2b8e2d4866a94e3 0x127c1f383371329 0xf9c24d4995893a) (w 0xfd4065843e95cb 0x2ba62d0858095cf 0xb82575c56505c1 0x2202576c47708e2))))) (q (q (q (q (w 0x1742440c42506ee 0x2b2c24d4aef8b42 0x22c06f813e9597 0x27fe1a789fe81bf) (w 0x2bc62d382c90ce1 0x2bce30c82c50cdd 0x2bd60a680c513dd 0x1b4038868f0e09)) (q (w 0xbac573838d0692 0x1ec44a685e48693 0x2be62a6853a95ef 0x19c257dc2710c45) (w 0x7741124afd859e 0x2c0634a88c895ff 0x2b42530c3ed14c1 0x1a545774ad187e2))) (q (q (w 0x1ed63da8ad095df 0x19ba581c2210bb1 0x30c09d4b0583d2 0xdec1b9849a960f) (w 0x2c2e1bb82e09613 0x1b7a586c5ab0cd9 0x2434587c2e10b52 0xb7c5654b1187fe)) (q (w 0x2882589ca9314e2 0x229258ac399064a 0xd2c5654b17883e 0x2c6e29285369633) (w 0x1dc0044b1d85c6 0x1c0c1a34b1f80f6 0x95c3064347922a 0xb82381c5e50bd6)))) (q (q (q (w 0x11745144b218c2e 0x2a2654482e09647 0xb82592c2df1631 0x2c4a547c90d151e) (w 0x134c24f4b1386a2 0x2ca6024839c964f 0x2ba258bc425162d 0xb6437f4ae9869a)) (q (w 0x2cae16e84e48dff 0x5be2ab816f0a71 0xe72596c0d1027d 0x1e3c3044b2f866e) (w 0xdc44ec46098df2 0x97c20b860893b3 0x18261aa839c84bf 0x97e330825f0cb5))) (q (q (w 0x2cc6203810d0945 0x17421e2c34d0789 0xf0c3be4b3386e6 0xf242b28a4a8efb) (w 0xf244ed4b3585c2 0x28ae16d8a2a966f 0x2b0c59cc6db05c1 0xb7c23e4b3b8b3e)) (q (w 0x344445447d85b6 0x1e7e1b9879e967b 0x1aca599cb331495 0x92c15b479f8f3e) (w 0x1b5636a823c967f 0x1e3a5a0c22d0bd5 0x116c2874b438df2 0x14dc2a68a4a968b)))))) (q (q (q (q (q (w 0xe7c1ce82e30696 0x2d260d9857c968f 0x2b6a5a5c7230f05 0xde45264adb85be) (w 0x16c2526c66f0cd6 0x1cf42e34b4d85be 0xe7a39ec3bb0e9e 0xfc421d4b4f85fa)) (q (w 0x2d4e1f8843896a3 0xac25aac54f0b8d 0xfc45014b57917e 0x247c21f4a03818a) (w 0xb6c23f4b598916 0x2c662638b1896b7 0x29225aec3251491 0x2d7e16d83251586))) (q (q (w 0x8f436cc6d90df5 0x11ec47a4b6184ae 0x19aa5b1c51f0a3a 0x1c343b24b658c96) (w 0xb841bd85d096cf 0x2dae327866a96d3 0x27925b6c5a90ba2 0x10225b7c2e1083e)) (q (w 0xf044e44b71816a 0x1e3e346878e96e7 0x15e25bac4c91385 0x18145434b77834a) (w 0xdd402c46078c0e 0x2a1e078848c86eb 0xada5bcc1bf0565 0x3dc3474b7b8382)))) (q (q (q (w 0x3e43464b7d81e6 0x13641704b7f81ea 0xdac2ce4b8189ba 0xacc13182b69707) (w 0x2e1e08582b2970b 0x82a5c4c5430409 0x87c1044b8b80f2 0x2e3e0e082b2971b)) (q (w 0x70448b85cd0411 0x150c2e7820a9723 0x2e5603f83a09727 0x2e5e4d281850419) (w 0x24825ccc2630cdd 0x832490cb5307e2 0x2cc24d4b9b804e 0x3144954b9d893e))) (q (q (w 0x11e457789c89257 0x2e8610f820a973f 0x2e8e212841f0939 0x2e9629685f90c75) (w 0x239628588e50915 0x288e1758a2315a1 0x247e248891f0871 0x161c2c1837306b1)) (q (w 0x2d0e5a1860a974f 0xac25d4c3cf0a39 0xdc44e84bab8496 0x6124e8c39d073e) (w 0x66c0c24bad8a92 0x2ec60bd8204975f 0x2ece15980b1055d 0x1625dac1e30ba9))))) (q (q (q (q (w 0x4be096812f03ce 0x4f20f3c7430ffd 0x8325dbc0ef09ea 0x227455e4bb982d2) (w 0x2eee486849c957b 0x93a348c1a90d21 0x86449d4bbd84ce 0xdbc1f14bbf82c2)) (q (w 0x2f0e13182d29783 0x2b40044bc583c6 0x127c2108b0a978f 0x2f261918b0b8946) (w 0x2b025e5c5930cb9 0x246414f4bcd837e 0x2f3e1bd85b49233 0x28462c38a110b01))) (q (q (w 0xe723afc75f0af5 0x161a5e4c3a11792 0x5b44b04bd186a2 0x8dc2f4416d82e6) (w 0x1bfe37f82f282e7 0x7d25e9c77f0bd1 0x8dc13b4bd58da2 0x2bee3338afa97af)) (q (w 0x128a5ecc1e90b69 0x2aec1584bdb8812 0x1024210849e9577 0x2f7e1a98bdd8e7e) (w 0x26da5f0c4210811 0xc9c1cf49b785fa 0x2eea5f1c3c91496 0x29b616e84cd14da)))) (q (q (q (w 0x2f9628f84d9022d 0xb6616c87110779 0x6bc1dec5250af1 0x2f9e193830c8e23) (w 0x17425f4c3250619 0xdcc2c34beb8aca 0x1943e04bed8b06 0xbac1c647c180e6)) (q (w 0x2fc6183802897df 0x24fa367c6cf03f5 0x5c44834bf380e6 0x2fd63a18818920f) (w 0x2fde40d814f0f7d 0x160a5fcc4bd0a15 0x3444824bfb8b46 0x2ff633d85c0920b))) (q (q (w 0x146428f812509cd 0x30061d6838a97ff 0x20cc43282eb071d 0x160c5ec82b29807) (w 0x1cc40a4bd997da 0x301e34686c4980b 0x11c5394c09836a 0x2ecc539c209040a)) (q (w 0x30360dc8c0b8566 0x102e24a84210815 0x1256336842b0c41 0x6e40b34c0f8ce2) (w 0x304e22d88169823 0x205a60ac0b50945 0xaba60bc81d05d6 0x65c1024c1984d2))))))) (q (q (q (q (q (q (w 0x12545784c1b833a 0x252a24ac2c90b4e 0x26fc3104c1d8592 0x2c16582866a937f) (w 0x307e10681bb12d9 0x160a610c5ab177d 0xaca611c1bb0b4e 0x30624d1c1b91346)) (q (w 0x26fc30f4c1984c2 0xebc1dd88328c3f 0x12ac25687e6937f 0x309623587e48fcf) (w 0x174a613c6950bad 0xcf41c44c298b3e 0x1f6425e88549857 0x183c33647e78fce))) (q (q (w 0x30be17587ee985b 0x1eea618c5250fed 0xdec2d84c3380d2 0x30de16282ae986b) (w 0x2e9a156c2430559 0x7042c34ba78382 0x2e963178ba49873 0x30ee31785310a95)) (q (w 0x19ba3f3c7e71285 0x9b44a1c66d186a 0x8140e08950986b 0x2e2e0bc8b8a987b) (w 0xf561ea83db05c1 0xddc47a890d09c9 0x2fea61fc42b154a 0xda446b4c418376)))) (q (q (q (w 0x17040eb818f04b2 0x19ec2e1865d0cb6 0xd5c084849e91af 0x311616f83e29887) (w 0x732623c3ad0a19 0x58460d820b0092 0x170a624c19d032e 0x242c1c44c4b8a9e)) (q (w 0xb2c5c34c4d8872 0x9540508274970f 0xb7434a8ad684eb 0x167c54b898295af) (w 0x19b461f8670952f 0x313e2af85d2987f 0x314630c82c50cd9 0x19b2629c6950a31))) (q (q (w 0x18643354c558b3e 0x31660ad851e98af 0xb8262dc33d091d 0x42c24e4c5d87ba) (w 0x3186197856c98bf 0x19c2631c1af0af1 0x13c08c4c65894a 0x31a61a8839c98cf)) (q (w 0x31ae1e7807d0739 0x1422379c6f31035 0x19d42568a5b1122 0x227c3d9467588ba) (w 0xfc45ac48918a4a 0x31b61f88a86913f 0x217a637c32d0ad9 0x20f2638c46308ba))))) (q (q (q (q (w 0x211e638884708d6 0x2162639c33d10e1 0x117442e4c7588ba 0x31e6024820498ef) (w 0x18b431c8c131049 0x31e663c820a9827 0x31ee1e683df0f81 0xfc45a88b4b0bd5)) (q (w 0x6840cd820a9697 0x2f8e16d8be298fb 0x31fe16d835d1105 0x2c1a640c56712a1) (w 0x90c1584b07828a 0x129424e87e69907 0x1fec1d687ee990b 0x232e26588ca990f))) (q (q (w 0x1fc2644c9a70a3d 0x1ac34747f1818a 0x18741704c8b8df6 0x1bbe0f286ee8c3b) (w 0x102a57dc42b15f5 0x1141ba440b8166 0x2eb60138bac86eb 0x2faa517c4f5145d)) (q (w 0x19e43764c8d8792 0x28a627c8a288ddb 0x27c25a8c4f116a1 0x13cc3c549f189e6) (w 0x291627d8a448f17 0x2b4245ec4f51179 0x13e45734ad189e6 0x296e0a28a5a95cf)))) (q (q (q (w 0x2cb25afc32b16bd 0x1a0c6234b2d89f2 0x12560b28494988f 0x2bd2555c62b1555) (w 0x13cc3da4af588ba 0x274621289d08f6b 0x320233ac1450ce9 0x19fc4514c8182c2)) (q (w 0x23b633c88ec9147 0x284a396c4f30e59 0x13e453c4a1385b6 0x247e278891e94f3) (w 0x280a5acc4f116b1 0x13e44954a0389ea 0x313627b8c4c9257 0x2992528c4f914a1))) (q (q (w 0x13ec3c44a6589ee 0xd2627d83488f13 0x36606c800501b5 0xe9a06dc6830eb9) (w 0x13ac59143a78cf6 0x2c8e2788b528ebb 0x311a5a9c4ed1801 0x19fc5544c0189da)) (q (w 0x2f360038bcc9553 0x2b823dbc4f30f6d 0x13c44904ae185b6 0x288e27b8a229243) (w 0x2a0244fc4f1113d 0x13dc4494a8189ee 0x166e33f859a988f 0x1d2647c1e10b61)))))) (q (q (q (q (q (w 0xd72648c6890d3e 0x442649c04f092e 0x309a088c003000a 0xd446354c95843e) (w 0x325e252849c98d7 0x2eba64cc5250a71 0x1f322a2c0270a8a 0x1f5264dc839075e)) (q (w 0x16ca64ec7b9075e 0x1d242944c9f85b6 0x58c31b81829943 0x327e64f856a8307) (w 0x1a1a651cc7f0619 0x54c3e94ca580a2 0x160402881c682a7 0x2fb42da4ca78b06))) (q (q (w 0x31b44634ca98b06 0xd543434c6d894a 0x2d4441e4cab8006 0x1242656c85d1096) (w 0xcf42be4caf867a 0xc2e16e830a9963 0x44a659c1c11815 0x6ec1024cb58156)) (q (w 0x32de1b7879e8377 0x25a02dc37d00b5 0xe4c2c0437d80fa 0xa3c3644cb98baa) (w 0x32ee2d586708d93 0x2c3265ec3f10bc9 0x22a30fc5ab0c3e 0x9040b3408b915a)))) (q (q (q (w 0x21dc2fe8872915b 0x2044be83a090e7 0xacc027811292fb 0x3145a84cbf9766) (w 0x330e2928a269983 0x190a662c5171629 0x30541584cc78a9e 0x245c3fc4c15821a)) (q (w 0x1a3a664c5890b16 0x127a074c0eb01d2 0xd5c39f40eb8216 0xacc16388ac9997) (w 0x1e41064ccd856e 0x30d60b28c34999f 0x1882668c46316a1 0x18864a18c0f169a))) (q (q (w 0x29925a6c497197d 0x327c4a84cd387e2 0x335619b84a2993f 0x1bb264bc3e7192d) (w 0x14e23d2c6790f4a 0x1cec3764cd78a9e 0xf342eb4cd98a16 0x33760868a7299b7)) (q (w 0x144e57d85130ca5 0xa2c23180c71129 0x2bee11b8278912b 0xe3a66fc2c50561) (w 0x22aa670c8b50e1a 0x6e45d948ab80ce 0x20bc0b887ee99c7 0x339e07687d899cb))))) (q (q (q (q (w 0x7da669c52519a5 0x212a3afc1af0ebe 0x339a674c82d067a 0x26c413b4ce781f6) (w 0x1cda4d8c17118c6 0x14944d84737867a 0x104c53b49b1846e 0xc5c0c8855d06ce)) (q (w 0x14f42be85eb0bce 0x6bc4d881f50a72 0x267444e88f90a4a 0x9dc36e877f0dc2) (w 0x142236ec171046e 0x31c22e8b511222 0x1fd422e8a029223 0x25964b289050fe6))) (q (q (w 0x26c63f581af0ff1 0x1f6a53bc6811131 0x226a0a8c7c502a2 0x7341044ceb8d02) (w 0x2012676c003003e 0x30c3f84cef818a 0x1940b888b88fe3 0x33c63de880b0186)) (q (w 0x175a5eacbd50ced 0x13ec3854cf387a2 0x33d6068827a8e17 0x33de0c5825d02bd) (w 0x33e637986191251 0x32b245cc0731171 0xfc40b94cfb8e46 0x21f643e882082e7)))) (q (q (q (w 0x7dc3fc817110c5 0x5e41054cfd83f2 0x2b4e1d98ad299ff 0x32a2680c1e91815) (w 0x12d437d41cf839e 0xd5c2c34d038972 0x281e2348a069a0b 0x22683c5bb0cb5)) (q (w 0x101c4cc4d098206 0x251603d89449a17 0x15e2597c05f165d 0xd445ce4d0d933a) (w 0x119423486fe9a1f 0x344e1a88a1c9a23 0x345603b83530739 0x233268bc0f70d09))) (q (q (w 0x8ac4be4d1986a2 0x166635c85989a37 0x87468ec21902cd 0x146c26c83d49a3f) (w 0xf045094d218a3e 0x2c6616f8b189a47 0x81a692c0cd0d09 0x1ca44f84d27834a)) (q (w 0x34ae34a85d49a53 0x2eba696caaf1219 0x45c28c4d2f803e 0x1836209860c9a63) (w 0x146a699c565184d 0x19ba69acacd08f2 0x8dc3734d378c1e 0x34ee33f8cc69a73))))))))) (q (q (q (q (q (q (q (q (w 0x157257cc2e315f1 0x157629c853d062e 0x17544a0837b05c1 0x1a2c0798d169a7b) (w 0x34fe14489609a2f 0x14e2692c0c91a49 0x12ac32f4d418a52 0x35164e488dc9a87)) (q (w 0x45c6a3c9c90a3d 0x27226a4c4d909ba 0x137628e851f09ba 0x18362f3860d0bd5) (w 0x352e037806b0d19 0x17526a6c6110cdd 0xf7c5294d4f8b3e 0x354e26f86709aa3))) (q (q (w 0x146a69ec4251a79 0x1345e44d5591ea 0x17526abc58712ea 0x7942c24d59843e) (w 0x16b45754d5b83ba 0x31722d6c5d50bae 0x16b62d68aeb87ae 0x317613682690cd9)) (q (w 0x19ca6aec5250bd5 0x16726afc4a50572 0xf742eb476f8ede 0x26bc2be4d618ac2) (w 0x15726b1c5250f5e 0x132c5294d658eb6 0x359e03988bc94a7 0x29a26b4c56905c1)))) (q (q (q (w 0x2cbc2bd4d6b96be 0x35b64e4851a965f 0x35be26c869509b9 0x8fa5facbf5104d) (w 0x12ac429423f9372 0x6e44a849b990f6 0x2b260df8ac89ae3 0x143422d83af106d)) (q (w 0x158c6794d738a16 0x1a2435381009aeb 0x1a9e040820a8203 0x7c46bbc20b0fd1) (w 0x83c02f81691af3 0x8fe052823e9af7 0x2692506c0d11419 0xbac4b74d7d80fe))) (q (q (w 0x1b403881009aff 0x333e0e08cce9b03 0x27ba6c1c169115d 0x27be17284590752) (w 0x36163f48c05127d 0x2cb26c3c0810419 0x116c3e54d8980be 0x2d126b9cd730a16)) (q (w 0x2d126c5c7e5193a 0x362c25e887b1936 0x88c2eb4b459ae6 0x2fea6b9c3d10ace) (w 0x1cc09f41bd837a 0x5dc1054bfb818a 0x1bc6454d8b8436 0x2edc1fb840f06c6))))) (q (q (q (q (w 0xc6435a848d091e 0x226433b88ff123a 0x322e07784ad0f5e 0x282439184850875) (w 0x32ea6c6c8b511fe 0x15fc55a4cbb8592 0x12ac3e14ab580a2 0x1a143b447cd8f9a)) (q (w 0x34a66948bb69b1f 0x12ee25d84b70df5 0x1fca5b5c5a916d5 0x1a4a6c8c83b01a2) (w 0x1a5c5db4d9381ea 0x197c1b58a7e9b2b 0xd8c2474a7f8cb6 0x12a43d78899123a))) (q (q (w 0xc00281129b2f 0x350635e8d409b33 0x33ca6bac2231ae9 0x20ca6cdc2230ad2) (w 0x226a6cec8310b16 0x1bea6cfc4590752 0x368e2548da1894e 0x36962e981e912a1)) (q (w 0x369e43884ab109d 0x12826d4c8d10fa5 0xfac34944a187ce 0x17ac37482a287d7) (w 0x1ba625687d28547 0x12326d5c5a91485 0x36b61f88b51026a 0x3e46d7c3430921)))) (q (q (q (w 0x36ce0ee81669b63 0x5c464c4db58342 0x20c456888629b6f 0x5240a787b89b73) (w 0x36ee1ab8008829f 0x363622e80c51b19 0x27d26dec2cd02cd 0x21924facbfb075a)) (q (w 0x1cc4fa892b05d6 0x36fe235883693eb 0x1f2a6e0c3ad1135 0x14346df83af08d6) (w 0x1a8c06f4dbf8a16 0x11ac43d40df8d6a 0x370e22e88488d47 0x1ec4504871f14bd))) (q (q (w 0x37161a88a1094bf 0x27d622e814d13e9 0xda43cc84191685 0x1ec42a788a3076e) (w 0x329a5a1cceb11fe 0x25d46554ca78b3e 0xac45368b709b8f 0x2dc608584d518be)) (q (w 0x1943e180fb0f79 0x188a3dec13f0276 0x7142c346238856 0x372618088a8838b) (w 0x25426e5c26704a1 0x8440af4dcd8ac6 0x143c62387389b9f 0x153c4bb4c47875a)))))) (q (q (q (q (q (w 0x27dc44587d892ef 0x374629289948fb3 0x24f407687e30fbe 0x6bc4dd47e381ce) (w 0x28524ddc337127b 0x12f45544dd38b16 0xd3c5388aca9553 0x12f464e434f85be)) (q (w 0x31d44204c9b9936 0x1f5e22e87d6993b 0x324a6eac5fd1145 0x7ac02d4c9386e2) (w 0x7ae0f6887c80b7 0x30d243ec4f717dd 0x13cc6154bef84d2 0x13d627a8db09857))) (q (q (w 0x2b4a45cc4fb1171 0x13b45034ad38cf6 0x281e33f8c4a89db 0x28e24bbc67f12ed) (w 0x59430f4a3989ae 0x241627c89048c3f 0x2fea61ac2dd1a65 0x13e450244f789ee)) (q (w 0x1cf6341873c89f3 0x2fca488c4eb1221 0xb2c5b844fb89f6 0x2d365a682b2940b) (w 0x33825b8c18718d9 0x13ac5a24bf389e6 0x37e0a580de89d7 0x2d1a5a2c4f11b59)))) (q (q (q (w 0x13a46454b4798d2 0x13b634084ec89d3 0x316a5fdc67d1a85 0x184451c4c4b89e6) (w 0x13c62788b4a9473 0x16b23bac67b0ee9 0x2ae41a745ad8442 0x13ce27988aa869f)) (q (w 0x31120a4c14909d1 0xb7c56e44e985ba 0x10864aa84090842 0x21d4421887313ad) (w 0x22ae50388509087 0x18724ebc1e102cd 0x2b76486866f15b6 0x15c25a5c58b10b1))) (q (q (w 0x11fa2b8c91d0efe 0xa02622c51f1462 0x1a520c1c2630306 0x52c3dc4c5b898a) (w 0x1f860a287e098db 0x322e28e88a71595 0x3112636c14518d9 0x281a5aec51f16ba)) (q (w 0xec443e4ce18b16 0x2d7634d8b5c9a67 0x226a1c4c90a39 0x116c4044dad848e) (w 0x436a4805900a 0x1b5664f893a8003 0x21220a8c14f02a1 0x1bfa424c86108b6))))) (q (q (q (q (w 0x1f6a37fc539002a 0x1c041794c9f828a 0x309661287da9b63 0xa7a6ebc1ff0739) (w 0x214a6ecc2c101da 0x19c2455c84d1156 0x2eec6734ddb91ea 0x2a8c1794ddd81ce)) (q (w 0x201640288129547 0x208a409c2e3144d 0x207441088271baa 0x18e431984fd108e) (w 0x377e03b8caa9bab 0x20626f0cdc11029 0x27d46c6881517be 0x18cc31c87e9102e))) (q (q (w 0x52440c49f58012 0x27d4083810f0fa6 0x18cc41187e90012 0xd444c28b9c8293) (w 0x20640868abb0562 0x205c62388151b1a 0x52400382470c72 0x53423586330a5e)) (q (w 0x36b415841499baa 0x5260a48820930b 0x142c34783b71b41 0x27d623580bf0a1e) (w 0x205a304c0770c11 0x2f7e22d8abb8c72 0x22f4037806b13e9 0x22d46cb87390d2e)))) (q (q (q (w 0x27d607d88b71126 0xcdc1a8893d103d 0x142c5a184a5093e 0x1ebc4d788930e72) (w 0x27d440c846b1bc2 0x53440087e90caa 0x24f60a48dd5103a 0x18241cd8b1d103d)) (q (w 0x2d0c6e083a3102a 0x1ec43a6854f19d6 0x1dcc4bb87bf08d6 0x20743f486551126) (w 0x207a304c04f008e 0x20644528b9d1376 0x3704252881513ea 0x2cc32a88ff1686))) (q (q (w 0x2460987af135e 0x207440087e90c12 0x37540a4893d029a 0x70c68240b39042) (w 0x177421c8aba8293 0x1f41cf82e3144e 0x1d3c1d188150f7e 0x228c5a18ceb1b82)) (q (w 0x22d439188930e72 0x207460987b10e9a 0x2ce0598dd50caa 0x17760e08247056d) (w 0x23fc304c6e91031 0x229626a849c8dd3 0x207c40c8caf1029 0x2ce0a680b2927b))))))) (q (q (q (q (q (q (w 0x1a7c6cf83b900e9 0x32c34786890df6 0x2cc4104075801a 0xba46d140b3904a) (w 0x32c591850b0d1e 0x205c22d8b51019e 0x2364391881d1046 0x32c17486928773)) (q (w 0x1a265a88b23019e 0xee601a83b91169 0x60a34fc0511651 0x11ac3a1418392b6) (w 0xfc46ae49bb904e 0x17762ee800893eb 0x20744118891103d 0x2ca66b3882e963b))) (q (q (w 0xee2623c743104d 0xc4c38943b98c72 0x219c21e843b05e2 0x1d445e4caf96a2) (w 0x1c8c34b86891022 0x23fc25484a7116a 0xee631983b89a0b 0x2322523ca4705c1)) (q (w 0x12941d189830e4e 0x1ec447f8ceb0f32 0x2bdc1898b608e4f 0x1c8c1f88b230bd6) (w 0x2d863d8894d116a 0x143c25384a91576 0x224c39c82730a16 0x202c40685250136)))) (q (q (q (w 0x143c31c88048a1f 0x143e408800909fa 0xfc46dc84f50d11 0x20146b38834900b) (w 0x1a1c02f88bc900b 0x20164028b289abb 0x311a594c8171aba 0x77c30f4c4788b6)) (q (w 0x2d826b3cca712f2 0x2044406809b0a4a 0x1aca5b0c80b0012 0x29241cc82db06e6) (w 0x36e427a86849b3f 0x4c18989151b3e 0xfc45a88b2305c6 0x24411809b0746))) (q (q (w 0x1c8c39784a70952 0x2cc45a88ff1136 0x26e1dc881708b6 0x82a1dccc47102d) (w 0x311e10e81771972 0x2a5c56d816706b2 0xee265cc59f0b02 0x205c22d809b0e4e)) (q (w 0xf0c523409b8166 0x18e404d43b985be 0x5dc102409b8c66 0x168c5df4da1843a) (w 0x26e04d88189b47 0x329e4bc81df194d 0x207a4c2cb791309 0x25344d78b799ba2))))) (q (q (q (q (w 0x1ec43d78727094a 0x1c9e40e882311fe 0x22696c6691a59 0x10e41ab8817080a) (w 0x2bdc2928535103e 0x129424e849f07ce 0x1e542fe88ff0c82 0x11ac45a87231126)) (q (w 0x26c40e8823104e 0x99e1338b9886af 0x2cc1ab87270135 0x2de4411409b97be) (w 0x305c40a4357903a 0x26e319809a8e4f 0x2fd25bcc77d0731 0x26ec40c4b9997be))) (q (q (w 0x43408780089377 0x209c25e87d29ba3 0x4246f0c8ff1bab 0x240828de09bc7) (w 0x26c5cc8bdf1bc6 0x378608680089733 0x26c00481070dd1 0x378c08186e89bc7)) (q (w 0x26c6e8846b0136 0x124419e882e8dd3 0x1a261f88db90d12 0x219c40888051a09) (w 0x32bc25386870d12 0x319c07388171032 0x26c08c8047006a 0x22d439787230d2e)))) (q (q (q (w 0x1ba447f889b06d2 0xb3433941198c72 0x4665ef811890cf 0xd7455b8b2916c1) (w 0x10e416d83110822 0x1a5c40b82e3061a 0xda445a872f0e46 0x143c25388049653)) (q (w 0x1cbc3918697102e 0x2ca46cf8369116a 0x45408d88ff0fd2 0x2e641398655000e) (w 0x4645ef889b0746 0x206405986e90136 0xb6c1ae8d5c822b 0x1a22287cd9f061a))) (q (q (w 0x1a261f88db91b5e 0x20d445e806d00e9 0x2d8445b850f0d12 0x1cbc3918697094e) (w 0x226c1b483a3116a 0x4540f6881911fe 0x2f7c00380e704e6 0x205c059809b0232)) (q (w 0xa0208ac6390dd2 0x24ec0fe816718ba 0x32e41b88a37188e 0x2efc00480b10156) (w 0x25e46b389710b02 0x14bc04d81150b3e 0x2ae37480b31732 0x4561f387270871)))))) (q (q (q (q (q (w 0x279208cc9fb0011 0xe8c56d8119022a 0x22d444d84a50e46 0x2ac059809b11fe) (w 0x358a08ac8171732 0x2004411881f035e 0x1d208cc7e9103a 0x297c09e84b70366)) (q (w 0x208c40f87d31ac6 0x129440b881d1002 0x226c1b488b50d2e 0xcdc08c81ed11fe) (w 0x41447f84a5173a 0x2ac04d80e7022a 0x11c34340758dd2 0x1c444114115809e))) (q (q (w 0x46640f881d1002 0x1d65ef863900e9 0x2a5c338810505a1 0x16045df84970012) (w 0x1d42cf8d6712e2 0x14bc5cc86e90156 0x1d6319809b0166 0x1d204dc39306b1)) (q (w 0x14946584075829a 0x2e3225bc8150157 0xf441cf450f80fa 0xfae1fa83ea8d13) (w 0x299a374c2e30d11 0x1a1c1cf80950652 0x209204ac3d100ee 0xf4468a432980ea)))) (q (q (q (w 0x20161a589c88e23 0x221a52fc3511791 0xd442c38a930552 0x5f4040896c9653) (w 0x2e66085813096c3 0x2efe003810f17b9 0x2b2a5eec02f0669 0x291a623c2df06e6)) (q (w 0xf3423a846f08e6 0xd4c4fd849e948f 0x32be202899898cf 0x11d44d38379154d) (w 0x34160e087e89973 0xd2c4d34d158b06 0x36be1a98bbe9abb 0x269a6dcc34d134d))) (q (q (w 0x36e447986b30b42 0x45a479c9c308e6 0xe6a6e8c3c11472 0xbe447a439b8926) (w 0x32fe65f85869bc7 0xba6f2c4df02b5 0xbe2eb8335033e 0x1fe43e789470fd5)) (q (w 0x379e2c5857a928f 0xada6f4c1bf172d 0xdbc1ad4deb9562 0x37be14186529bdb) (w 0x25ca52eca5d10f1 0xde42c04973860a 0x224e0c388929be3 0x21da6f9c9c70fd9))))) (q (q (q (q (w 0x21d233fc67f0cf2 0x12326fac6790cf6 0x1ca46fbc18701f6 0x61c45a4df99116) (w 0x1e826fdc8d9116b 0x5143e947a1830e 0x23fe0c388fe9bfb 0x1b3e0c381710d9d)) (q (w 0x1aca44bc377112d 0x225a6ffc37706f6 0x20826adc3711ab6 0x19fc43d4e018cf6) (w 0x22660c388988cff 0x21425a5cb4b10b5 0x27aa701c82b075a 0x24944104e05867a))) (q (q (w 0x37cc50d87ec924b 0x53440d4e07830e 0x382e2cf8aae9c13 0x2082595c2db1655) (w 0x11cc47a4e0d8d06 0x248e49188269c1f 0x1eea33fcdf50cfd 0x1fb26fac7c702e2)) (q (w 0x3846602881d0d9e 0x3732608c2451821 0x2b245ab4dcd82c2 0xacc60882b096af) (w 0x384e10e8cfe9823 0x20e44188d9d0af1 0x2b246848b569b3b 0x2d2e5a588609593)))) (q (q (q (w 0x225abce01104d 0x148c5084d09837e 0x1ec60c387b09c03 0x34a63e98d29103d) (w 0x1aca4afc18712bd 0x174270ac59f187e 0x61c09d4e178ace 0x4fe0c3813e8277)) (q (w 0x142a21cc1870871 0x61c09e450b830e 0x5060c38140827b 0x123a45dc1871175) (w 0x61c246448f830e 0x122e0c3848a891b 0x1422286c1870a19 0x61c2834509830e))) (q (q (w 0x10f60c3843c8a0f 0x10ea21fc187087d 0x61c248443b830e 0xe2e0c3838a8923) (w 0xe221c6c1870719 0x61c1c74389830e 0x24fe0c3893e871f 0x1d3a2b9c1870ae5)) (q (w 0x61c476474f830e 0x27de0c389f691db 0x1eaa50dc1871435 0x61c33b47ab830e) (w 0x1ebe0c387ae8cef 0xbda3d9c1870f65 0x61c50c42f7830e 0x28260c38a089433)))))))) (q (q (q (q (q (q (q (w 0x300a559c1871565 0x61c44d4c03830e 0x2a1e0c38a869137 0x2bda448c1871121) (w 0x61c4514af7830e 0x2c1e0c38b069147 0x33c250ac1871429 0x61c3d24cf1830e)) (q (w 0x1cf60c3873c8f4b 0x33aa373c1870dcd 0x61c53b4ceb830e 0x1dd60c3877494ef) (w 0x2f526b1c1871ac5 0x61c4834bd5830e 0x36160c38d84920f 0x1e9a6cbc1871b2d))) (q (q (w 0x61c6df47a7830e 0x37e0c380de9b7f 0x34e26c6c1871b19 0x61c5a14d39830e) (w 0x374e0c38dd29687 0x1ef23ecc1870fb1 0x61c5fc47bd830e 0x22860c388a097f3)) (q (w 0x15c2507c187141d 0x61c66c4571830e 0x1d60c3807499b3 0x24f258ec1871639) (w 0x61c059493d830e 0x37060c38dc08167 0x22da481c1871205 0x61c47248b7830e)))) (q (q (q (w 0x61e0c3832891cb 0x29a2194cd951169 0xf342ea8a2106e6 0x38665218a209b2b) (w 0x1742481c0c51205 0x8243f44e1b8c9a 0x387e391843c9c3b 0x11d41e688051629)) (q (w 0x33c667887ea900b 0x31c0b889090879 0x3396672827c9213 0x208a710c1691aed) (w 0x240421f4e238c4e 0x389e175843e9c4b 0xcd2187c30f17b9 0x1fda5eec021002e))) (q (q (w 0x146241fc83f120a 0x1ad409f4905939e 0x38ae43e870f1c53 0x38b6104801f0309) (w 0x61463c80850415 0x202c11b883e98f3 0x172451b483f8fee 0x24742464e2f87a6)) (q (w 0x2e7c3294e318d5a 0x81469782089c67 0x38d631687f09a5f 0x4fa71bc62b102d) (w 0x70465f4e3980ce 0x36ae1e98daa997f 0x147a71dc077073d 0xdb42e24e3d9a7a))))) (q (q (q (q (w 0xecc39c87730a1a 0x3906039838c9c7f 0x390e1d284a90a19 0x4c2722c9270719) (w 0x3b409e40a98152 0x33360858ccc9c8f 0x35e001800701ad 0x392635587391119)) (q (w 0x392e20880a70d25 0x1a4a726c18b03e9 0x2ed220dc41b013a 0x27409d4bb58b56) (w 0x141a04ec0bf01c6 0x141e340845b1bf6 0x1472047c08f0265 0x39c0a041339a7a))) (q (q (w 0x394635a86769c9f 0x244c3d74e538282 0x395e0e089a49cab 0xcc40184e598fd2) (w 0x396e0d78a188063 0x1de204dc36f0135 0x222272ec32b064a 0x5f44574889842a)) (q (w 0x361c03f80089cbf 0x398e1d887be9cc3 0x2552732c5251039 0x1efa733c10d015e) (w 0x2a6c2484e6980ce 0xf345a34a9b8bd6 0x39ae3168824968f 0x2b42736c5fd104d)))) (q (q (q (w 0x2f62737c87d1216 0x257a5ecc5830b46 0x38940a04e7187e2 0x382c6ed4e73818a) (w 0xf5c5474ddb8b3e 0x1ca45834e7587ba 0x283611b8a0c9cef 0x36a273ccd691601)) (q (w 0xe226d4c0fb01de 0xfc42484e7b8746 0x39fe134866e9cfb 0x296a3bbc3b10eed) (w 0x14944374e818d6a 0x3a1610e87e89d07 0x2992394c7290921 0x17c4954a658a4a))) (q (q (w 0x3a1e223839d05c6 0x39a26c7cd8f0b39 0x12cc28e87d302b2 0xf4c511848b094a) (w 0x2b4438e891d07e2 0x11ec23c8a2d102a 0x2e7c2af881d08a2 0x176c4e98819104e)) (q (w 0x205c4e48b571c46 0x28f4379892308ea 0x2e7c2d0855f0a5e 0x248c4e48e230bb6) (w 0x207251ec6f316ae 0xb8c2a6855f1636 0x20541ce839f1666 0x1efc5018e3900be)))))) (q (q (q (q (q (w 0x1f4c26e8a550286 0x1c8435a889d14b6 0x388c0628b510e4a 0xf4c23a881708a2) (w 0x1bcc5ab89231392 0x3a1a2afca3d103e 0x1efa51ec3d30696 0x1cc03387e91ab2)) (q (w 0x205452187271256 0x273c28e8143147a 0x157c40c83d308f6 0x248c4e48475102e) (w 0x28f63798b5708a2 0x28f258dca550f7d 0x388c2ed8475188e 0x11ec2af8819139e))) (q (q (w 0x157e37989231392 0x58c0ce86231c65 0x28f60ff8afe8c47 0x31a45cfc587011a) (w 0x2e7c1ce4d5986a2 0x1fb40a18d88973f 0x122c39886b50c5a 0xfc42528b9f066e)) (q (w 0x27cc3118d591032 0x270c314852f19b6 0xf344918e230bb6 0x1bcc5ab855f11a6) (w 0xb8c063889e9b13 0x2e7c19b8d89073e 0x1fb43118d591032 0x234c66d89f30c5a)))) (q (q (q (w 0x18a429784a5079a 0x388c2ed855f1386 0x2e7e379892316ae 0x31c6acc62d0fd9) (w 0x1294171889f1b13 0x28844e783371032 0x157c71189c30c52 0x2e7c2b286f3079a)) (q (w 0x39a65ab8923102e 0xe7c02f8b2d1ab1 0x1ad446981431cd2 0x288419b848b0e62) (w 0xfc42528629079a 0x15944e788191c46 0x270c4918817173e 0x2e7e2af8b570de6))) (q (q (w 0x10fa1acc37106b1 0x1aa438f811f01ba 0xb0449087310e56 0x209c3e980f1150e) (w 0x20644918e2307e2 0x147c0a18a3e81bb 0x1f4c37988170abe 0x31c21f87250d6a)) (q (w 0x2074175862d0fda 0xfc45cf88150c52 0x248c71188171032 0x1c4b88bda823f) (w 0x1bcc2af8c589243 0x14bc4908a11192a 0x273c2b284c50c52 0x388c2ed8519023e))))) (q (q (q (q (w 0x248c5ab855f0de6 0x645d683349243 0x5c445c4bdb830a 0x207428f81430fd2) (w 0x248c2af86f30c52 0x15fc49048b9841e 0x2f6c45c820d115e 0x18b431187ed018e)) (q (w 0x273c2b28beb186a 0x2e7c40a8817023e 0x388c2ed85190c52 0x248c5ab855f0de6) (w 0x37e445788009173 0x1fc41f8822517b6 0x206431685a30c46 0x5642b28beb186a))) (q (q (w 0x205c45c8b810996 0x18a4252851f0286 0x1bcc71185db0a32 0x22e64918b570abe) (w 0x20641f88a65103d 0x27cc2a68565139e 0x12945cf8815102e 0x388c28c8629103a)) (q (w 0x248c5ab855f0de6 0x2f74311830e9243 0x2e040ac8565186a 0x2341874a658c52) (w 0x159461a8bdd0c46 0x22e4532811f139e 0x147c28c86291242 0x248c5ab8e230bb6)))) (q (q (q (w 0x47e5cf855f0de6 0x1c7c311c0c7087d 0x21f41f887ed0e12 0x207440c862d05d6) (w 0x248c7118629139e 0xe8c5cf8815102e 0x22e65ab86f307b2 0x1c7c490c0c5087d)) (q (w 0x2074175887d0e12 0xe8c5cf8815102e 0x47c491862900be 0x356635a813c94cb) (w 0xcdc073838b0e1e 0x206424d849d1cd3 0x50c53283e707e2 0x248c71188b90a36))) (q (q (w 0x205440b855f0de6 0x17c08f83a3173e 0x36266c4843e94cb 0x7044008c6d01b9) (w 0x22e43e087e90412 0x14bc1758a370b9a 0x18a45c089cf103a 0x248c71185db094a)) (q (w 0xf7c5cf8815102e 0x2d5c08f83d907a6 0x38ca06eca650de6 0x2bec0b982830bf6) (w 0x1c9438e86e50efe 0x206471783f1087e 0x18a4297811f173e 0x31c5ab8e230bb6))))))) (q (q (q (q (q (q (w 0x1bcc491862d0fda 0x2a4421f4173902e 0x1b8c46d87230712 0x186c71948b98dc2) (w 0x310410e85cf02ce 0x5a40b887e90416 0x22e457d827d0506 0x2e7c40a823702e6)) (q (w 0x299408f86950746 0x176c314852f103a 0x1fb40638b571c46 0x1bcc06e89230c5a) (w 0x249c39a4173902e 0x127419b80e70712 0x1f0443e461b8936 0x25fc39087e911b6))) (q (q (w 0x28dc1f885cd087e 0xe8c5cf88151032 0x299408f83d307be 0x176c314852f103a) (w 0x1fb40638b571c46 0x205c37989230c5a 0x1fa2620c1731002 0xe243e083371722)) (q (w 0x2e7c40a881710fa 0x1bcc5ab83df0746 0x10fc1f3861a9723 0x31045c887090e3e) (w 0x1fb406381731002 0x248c314881d0c5a 0xe8c5cf8815102e 0x146c0a18a65023e)))) (q (q (q (w 0x376379855f01ba 0xbac40e86291245 0x2e7c40a881701ba 0x1c9435a8e3881bb) (w 0x1fb40b9c0c7087e 0x146c1f381430c5a 0x157c49189cf13ca 0xf4c5cf8815102e)) (q (w 0x47c1ef87bf07b2 0x157e06e86f316ae 0x30ac384871f1b11 0x388c2af881907e2) (w 0x2e7c40a88171246 0x37440f811f0746 0x47e314881c81bb 0x205c49180dd05d6))) (q (q (w 0x38e206ecb9f102a 0x3722afc0671c8a 0x16a06ec9230c56 0x1bce1ce8097008a) (w 0x56a1bec21f06f9 0x78c0b34923811a 0x2d5e706881a94cb 0x207c41186dd0fd9)) (q (w 0x2e463f486dd903a 0x19b25cfcbb50449 0x264606e8c511322 0x39e47058a3d0b05) (w 0xbe41cf8d9f0b3e 0x132426b84db11ea 0x24941e68a471386 0x272c31a862b1252))))) (q (q (q (q (w 0x37944694a3d81ba 0x37449289291386 0x36262fc88229883 0x10e26f2c3e707e2) (w 0x2a1c395871f08c6 0x137c25288250fa6 0x132452482e31032 0xf3406e89c309b6)) (q (w 0x38be40b89251252 0x38ce40c86b5147d 0x5d421e863f0a75 0xd0c19d871301a6) (w 0x1c943988753091e 0x3c431987ed1c66 0x209440e87d31046 0x205c1f88311103e))) (q (q (w 0x137c2528e2f1032 0xbec17188d30286 0x23d426d84c91492 0x24a41e680dd1386) (w 0x375c0e540d3924a 0x14ee0ee869f06ba 0x37426b84db11fa 0x31740b3463f86fe)) (q (w 0x1df430b8653033a 0x1d4e0ee85cf0b9a 0xb6c2d483711c31 0x18fc5ab87530a76) (w 0x19245714dd781ba 0x14ec5ab85a90ba2 0x37270cc0dd0a32 0x185c47e47538ea6)))) (q (q (q (w 0x7fc63e819d0ca6 0x1d4c5ab82270456 0x3740ee8dd71c32 0x7766208a3d06fe) (w 0x2a22113c8fd16ad 0xf1c1e0822709ae 0xf061bf80dd16ae 0x238c39c845d0a11)) (q (w 0x208c0aa83f1150e 0x200440d87bf0fa6 0x16ac0ef8991185a 0x129406e861702c2) (w 0xc03f8ca482ab 0x26420e6c1c9039a 0x1d4e2e985098ace 0xac448e80e70919))) (q (q (w 0x259409f822d0d5a 0x82c02f8bf70fe2 0x28f440b881907e2 0x295c0018ca491fb) (w 0x80c47e49658396 0x24e41ae897d0d0e 0x208c329828312ca 0x19a42e4862d0c4e)) (q (w 0x2a940aa81cd0ea6 0xf0c1e483a3094a 0x185c40c8a3d102e 0x7741e6877d0c52) (w 0x55662083c101ba 0x23f62d581df0ce5 0x388c5a883bd18e9 0x1ab435789af0e3e)))))) (q (q (q (q (q (w 0x2fdc3f8805f027e 0x18b41ae897d0d0e 0x25943a989390b12 0x55440e88fd039a) (w 0x20643be86170c52 0xf041e683c3102e 0x6946208a3d01ba 0xd74510415583ba)) (q (w 0x175c34f85a90aca 0x31621dec9ed0baa 0x3745ab851909be 0x23f61f888c68783) (w 0x383406e8655102e 0x5541de83c09273 0x37451e8c4103ba 0x1fb40688df882ab))) (q (q (w 0x37432a88c71002 0x38340e08817094a 0xb8c31141dd8286 0x1c7c24583370732) (w 0x7d436586cd123a 0x207446387ed02e2 0x12947068655102e 0x7743f481eb01ba)) (q (w 0x18b431388231272 0x28f428c851f0c52 0x2d5c0aa81a51882 0x1cd4474829c83bb) (w 0x1954468823701f6 0x56c15c814301ba 0x189c411862d0fda 0x58c68d43bd834a)))) (q (q (q (w 0x205c1de88188c47 0x185c26b88f10cde 0xdfc5ab81dd044e 0x77606e8c41147a) (w 0x122c395871f0eb9 0x1604411833707e2 0x18b44c386270fda 0x260c25288f51036)) (q (w 0x28aa1dec0dd0b3e 0x1b2e3be82e11486 0x205c40c83bd0c2e 0xef606e859f191a) (w 0x3102365cc8d0d95 0x5540ee8a3d077a 0x31745328c3e82ab 0x1bbc2e78653033a))) (q (q (w 0x3c415141dd81ba 0x6bc3f687d3046e 0xfc42928d2f0fd2 0x206431686271046) (w 0x374552881f103a 0x208c50687ec8547 0x205c151866a877b 0x1d4c40085d3147a)) (q (w 0x18a40aa80dd0c2e 0xf0c170861703ba 0xa8e62083c901ba 0x1fb40a784ad1221) (w 0x53e165881b0fa6 0x306c3f486dd1002 0x208c141826902ce 0x172431386530c5a))))) (q (q (q (q (w 0x55431e82a30b56 0x28f440b83a30b6e 0xb8431486171032 0x37462083c90786) (w 0x30644a542a3879a 0x189c36e88010d9b 0x1b76141863d0c5a 0x1bbe32985c9187d)) (q (w 0x306c395ce2d0409 0x16dc31686dd0fd2 0x5540ee82a30dde 0xf0c17086290c2e) (w 0x77606e8c410792 0x25e2151c0f11231 0x310406e81dd130e 0x6742eb41dd82aa))) (q (q (w 0x159453546ef8ace 0x17544f685d70b52 0x9a40b347539a9e 0x244606e8bb50ebb) (w 0x1d4c2e586510cd9 0x2fdc07d83bc8ca3 0x18b413082af1002 0x174431385ab02ce)) (q (w 0x205c40c89110ca2 0xa0c06e8a3d02aa 0x194662081dd0dde 0xbf43168923172d) (w 0x167c1128a490c52 0x136c47a8c8d0b56 0x19444e188d309be 0x7743a981550dde)))) (q (q (q (w 0xbf606e8a3d1882 0x1b440fa81710fd9 0x1fa40d781190ece 0x59c40f881d043a) (w 0x1864332894b1002 0x172c329862d0c52 0x83c2c485ab0b3e 0x59a328c0dd0c4e)) (q (w 0x374338899f176a 0x25e41ae83711233 0x2884297856714ce 0x19446468a430ba2) (w 0x7743a982fd0c4e 0x5546208a3d01ba 0x23c20eec3c102ab 0x23a439a42fd82b6))) (q (q (w 0xae46d488d1135a 0x189c33787ed1046 0x310430b86550c5a 0x374478814309ae) (w 0x2d5c1bf81dd044e 0x206451e881702aa 0x3bc3948a3e83bb 0x2d5c0ee82fc8783)) (q (w 0xb420aac0dd02aa 0x48c00481c70c46 0x127c5ce85871652 0x371c1a885a70cde) (w 0x89c5448a8f0c2e 0x146428d8d23078e 0x3741bf8b570992 0x28f40aa89870c52)))))))))) (q (q (q (q (q (q (w 0x1a443c841239882 0x1c0c2f5857904ae 0x10ec63b85250bca 0x1abc4d7877f0e3e) (w 0x1fc43f4813b0d5a 0x19541548cdd17ee 0x776073881701ba 0xa0c4008c491721)) (q (w 0x2c2c1f381dc85fb 0x2e20eec0dd1316 0x2ac205cc10d0932 0x2e45dd895d0802) (w 0x36bc0ee83930416 0x6240cb82fd140a 0x1734329826902ce 0x189c316863d0b92))) (q (q (w 0x28f4314881d0b6e 0x1624582866f081a 0x207c16f82dd151e 0x2dd462086171306) (w 0x2e606e81550246 0x65e2b386ef0ca5 0xe7c17187f1087d 0x2fdc3f8813e83bb)) (q (w 0x18b40ee805f05fb 0x48c5ba88171882 0x1c7c51e80dd02aa 0x4643b387610d6a) (w 0x10bc69783e70fd2 0x2bcc13785cb039a 0x65c48881670ca6 0x2c144c185890172)))) (q (q (q (w 0xb7c30b8a8f0cde 0x189c314862d05ba 0x5540918c41147a 0x1dfc1ab40b981ba) (w 0x774390871d133a 0x1024002802f072e 0x205c316849d07ce 0x15941a8877d0c52)) (q (w 0x189c565834b05c2 0x31040aa80b9147a 0xef20eec12301ba 0x25a45fb86510506) (w 0xf1e07389991002 0x24311cbdd136d 0x175c0ee8499078e 0xd441708c8d0aca))) (q (q (w 0x2b2c3be834b06a6 0x3104313862d0172 0x5540918b75102e 0x14a05cca3d01ba) (w 0xd4c4fd869f00fe 0x237c57d87ce80a7 0x4fc1de86af01da 0x2fdc3f8805f1002)) (q (w 0x205c3168883182a 0xa0c33486271046 0x89402980090ca6 0x1354268805d0bae) (w 0x16ac3318197147a 0x31042b28623191a 0x2dd405c890d0792 0x77609180dd02aa))))) (q (q (q (q (w 0x125c1cb895b12d9 0x894017805303ba 0x65c329816717b6 0x167c2eb862300ba) (w 0xf242b285ab0cc6 0x243426884d5191a 0x18b431481230172 0xbe06e8c4102aa)) (q (w 0x14e492847b16ad 0x1324195815b0a39 0x2e6202ec02f01ba 0x2ec3af88010596) (w 0x8940418163000a 0x17c10780dd0fd2 0x414054849c8173 0x59c16680090153))) (q (q (w 0x207c05c821d0102 0x22a44a084c900ba 0xc943bc858905ba 0x16ac1ba8353066e) (w 0x374195832f0ba2 0xbf202ec02f00a6 0x14942bb87670d6a 0x16244118629103a)) (q (w 0x1de440f833700be 0x28f419282dd1152 0x174402e89290c5a 0xbc19780530656) (w 0x17602e89290c4e 0x2e649486ef1221 0x14c5bc805d16bd 0xbc06e82dd064a)))) (q (q (q (w 0x2fdc3f8813a80bb 0x2eec0738a3d0c5a 0xb8406e841f08f2 0x2ee017805d0696) (w 0x388a091cbf70279 0x1ab44d785770a4a 0x18a440f881d0176 0x1b6c2c48351066e)) (q (w 0xbc02e834b05c2 0x2a0c28e40bb81ba 0x19bc05d8929079a 0x107c5dd890d084e) (w 0x174017834b05c2 0x8343f440bb81ba 0x24944e48b5682ab 0x2ee017834b0176))) (q (q (w 0x2b2c28e8a831a6d 0x132423c849f022e 0xbc51e892516ae 0x10220eec0bb01ba) (w 0x262c5ce841f1622 0x1740178a3d121a 0xdd60ee80bb01ba 0x23346338b9d0011)) (q (w 0xdd449483cd0992 0x2ee06e80bb03ba 0xbc228892b102d 0x17c22382e3147a) (w 0x23d428e8143073a 0x24a41e6805d01ba 0x28846d582e083bb 0x28821bac3cd08f2)))))) (q (q (w 0x28f402e81dd0c52 0x3fc009878e877b 0x2d44591870301fa 0x1a6438f894d0542) (w 0x4640d787670ec2 0xfc406e86551002 0x207c4118525102e 0x3740a783c7903a)) (w 0x208c1d1802f08a2 0x2ec40c8a3d102e 0x14f8572 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(23,118761148514433),(24,119308287025286),(41,131955959603329),(45,130302598029450),(46,113812943536257),(58,74961887142613322904313953),(69,111526358554691710335696904),(71,544756790596415182150296567953),(74,4888630231583292869182582126895238),(77,981899631356141706),(78,10552798666439797243923),(84,8117553784115227156620),(85,109412029908202684592807978),(89,74962256289190918019350625),(92,8892339564206429249665),(93,120410415956097),(105,74962034865228686050730043),(107,14362534027),(108,14362787991),(109,13577312604388663763017),(110,2064513),(111,15975281232182994149390),(116,224852074258438),(117,990912328102273181),(128,27202970889757340920266758),(136,102265051635847),(138,8486466158036507517062),(139,123709286916303),(140,109416715953224384858914863),(143,2039910),(145,1288152648394162190),(151,544755278406032920444406988938),(153,8892344072755133939872),(157,157232310468630),(158,157232310468622),(159,157232310435854),(160,157231907782670),(164,1058470171944280203),(167,181107275898184785194351233208656955208681199709618223),(168,123155772473377),(169,10469777441),(170,93469629595694),(175,222104838832168),(182,31131758528153741401669642),(183,13208413748962376736809),(185,26297162198469130076815377),(193,467997858884264306003884032134),(195,9150620989088540393569),(203,9187577559522083471529),(209,76171219020309195453202601),(221,1058442681200779430),(222,1085496717980688557),(226,1058470170803527819),(230,70730646913613845308473515),(231,9298240006267967193133),(238,9150670541883144536193),(243,76169041687463665823301664),(245,131951059410991),(251,11142315338119512449038),(275,1080980472828272718),(276,1914089222441615402),(287,34456525915544701768908806),(292,1094477526070542490),(303,63140926257734053179022696360545189960),(307,139102986346675),(314,1378133375638200343),(337,225323223214201461986046558237),(342,6936818044362321772691),(350,14020088512500382261301),(364,33853465102418673280843848),(378,30830486416546749686562822),(379,827042477460455760500823244872),(382,10552546534138353680398),(389,1035945026109628550),(391,38552277366826182375814960731800076422),(404,576510782230208526),(419,32039633624114613744893962),(420,56831271429371022594851252093598687308),(423,76171255918323485374070989),(427,7505387898413048040905252072546458),(428,995415378242396298),(434,1630361895557636173),(442,5132066196709519380648912190259400),(446,72845455409657410814574728),(452,1504246261309063238),(453,1504246261309063182),(454,1504246261309030414),(455,1504245711217672206),(461,66801232157986431163744398),(467,13577366650333038239821),(476,76473708761179823164465352),(478,8892267506063507587201),(479,29017319088589939268976656),(480,27506272499037494252404765),(482,1058459725644046478),(483,22107821764913472909736536740882318206540890734639),(490,123709286916241),(498,8855450584058294812829),(501,34759827421229969580310534),(513,1094495120404332698),(517,133055739748507),(525,28110329535413350150782982),(526,124523639479311455545344020),(528,599233709255209296722970951818),(540,1540279456911474758),(541,1540279456911474710),(542,1540279456911376406),(543,1540278906820018198),(544,128650578813027),(547,1085491219147604166),(574,1117015867454570701),(581,1558296054712647754),(582,1558296054712647706),(583,1558296054712582170),(584,1558295504352788506),(586,9335169527061300076717),(592,990912328102002771),(603,109415387251655096578826282),(605,1837521980522823709),(607,29017651170518961222123548),(617,121510733349021),(622,1121520016233332893),(628,1008923428546789520),(629,58491143595836943550005854831098126368),(630,12987052816778052313120),(631,563003285842821152),(632,34760233285634986286137366),(633,4722776353870404911121),(634,1558304301049856011),(635,1288077327485755424),(636,3247018808627060539418),(637,576504186167099414),(643,544988887400505424),(644,75264635367615904592912513),(645,12987084341976316444704),(646,12987084341976316379168),(647,1085481321395208337),(649,616567288136508743590943850657),(661,73450951463264434129682638),(669,70730204164734479723012267),(674,128106460790951),(685,7627077366491404415415201427030088),(686,891425031574052344718489354278),(687,2951834874649145163793),(696,8458081755156015649691427482067026),(697,316950432973831408656149200956),(716,33853944816841031007174696),(717,61147003124512628533347499552801423432),(726,1121528812594897041),(750,71031291808897980798419078),(771,37783396502006285545832488),(772,119857237205085),(773,7627107077052457967525339046019156),(774,921139219441970303187357696050),(781,4462672394012390113397063830396960),(782,1139545409590984885),(783,9335169527061702738093),(784,626472622208523650349258932396),(785,72846340893923491622494343),(786,136355885326525),(799,579423948617354070653589086337),(826,4759696870214537445405),(827,3539072),(831,138555110064257),(834,213856219643910),(835,8486466158039661658246),(836,1085481322938507406),(837,213308745809960),(838,222652312666118),(839,224851335921670),(841,3099395317538511470598),(842,132506252378321),(843,3514655),(844,3547451),(845,1117016417008984224),(846,3350797),(848,3514641),(849,1135043453861503065),(850,3547417),(851,932341891634348167),(852,3547421),(853,3383583),(857,9150670557827942711496),(858,3547423),(859,216057524879400),(860,218256548134952),(861,220455571390504),(862,3187043),(863,3187015),(864,990912328437547147),(865,3186987),(867,3350827),(868,36573105438660073663922220),(869,75264524664632913168072911),(870,8929070911222122463402),(871,4722830383870988599310),(872,3547439),(874,623996742093032377854448730280),(876,168780672630856),(877,139104060383445),(878,616564870210915885059058565167),(879,1139547611231781084),(882,3547447),(883,576493741612089370),(884,1085481319381712967),(885,32644945066126123295170586),(886,14020088512500852293692),(888,3219829),(889,586846450401634976841080094856),(890,3252597),(891,218258695880776),(892,222656742391880),(893,224306009833544),(894,3285347),(895,59485062437019035034756677438475403335),(897,921139219441970303187357958226),(901,2914918868503589240846),(902,3514703),(904,1085487920612253835),(905,27506272503542194532073478),(906,3318099),(908,3318109),(909,3383639),(911,3449175),(913,3514711),(915,126458200178759),(917,8486322025807343861928),(918,32342381650910976496230442),(919,3514715),(922,1288077325875019802),(923,32342160285471893740584982),(925,3121505),(926,34155991763778151360233489),(927,986403780672577675),(929,563003285842886688),(930,576509136654090295),(934,3449191),(935,12987016787981636993041),(937,626472924402985975673557475504),(942,103916265373864),(943,32644945066125572801159182),(945,134702725243050),(951,37480832969660159670714408),(952,1824024375511933004),(954,563012083009585200),(955,4169319983513774276625),(956,1058466322915647686),(958,132505379938511),(959,3416435),(960,35063092006408789468790858),(964,38688983926947801589170246),(965,100949254004974105169363023),(969,2842959),(972,3449209),(973,1040449725315760270),(975,623996742093032377856596467912),(976,2842752),(978,563016481593065532),(979,576493741612023834),(981,576527280542253112),(982,3383667),(983,3408000),(984,3440768),(985,3473536),(986,38689869442725882091987023),(987,4722848418613416312911),(990,86446239720610822038487062),(992,113259361722383),(998,9298140877039728304144),(1003,963856088674541596),(1004,10552519480646496944150),(1008,131951865233441),(1009,4126130632637211089326710769436594441137119259),(1011,1135030266030686301),(1016,14362787863),(1026,75264524637605818181296335),(1033,13208765039629923311714),(1055,4665484103398464085158647520559118),(1057,7626810007715158032282966800859192),(1058,8053997654),(1059,136354475982937),(1060,9298167937122211668057),(1075,9335151509363249029277),(1081,9298249016208954138736),(1084,13651153631026661179442),(1086,12322888959833724805134),(1087,12322934001327489499206),(1088,14832836817),(1089,113813011112078),(1090,1612398074985767010),(1091,1139544861244612796),(1092,1360149213027319825),(1093,1288079525166710806),(1094,12987084341976047943712),(1095,13872496542763753201752),(1096,4722884455657577693222),(1097,3383424),(1098,4722911475605000609830),(1099,132505983885488),(1100,576514084792041504),(1101,576514084523606048),(1102,3481959),(1103,34760011924705551143452694),(1104,576527279736946744),(1105,544999334170386520),(1106,1139531116342124698),(1107,119311240405195),(1108,977397681265098894),(1109,911198831170329092483483123760),(1110,842273747646120104),(1111,1058448728514674830),(1112,11142297321521979711530),(1113,157236001505306),(1114,3506304),(1115,576510784042172438),(1116,770065203435651097029996232726),(1117,1585329197751664657),(1118,1288079525166710798),(1119,1094477525801844870),(1120,1013423728900579470),(1121,13577348635934796931113),(1122,157236672782350),(1123,121504357154906),(1124,1139543212648366288),(1125,1013430323420307610),(1127,1139543212648317130),(1129,1085491219751624864),(1130,1139513522008596634),(1131,63145794036037720617211347521329856569),(1132,3514721),(1133,3481935),(1134,1085491219751575712),(1135,3449143),(1136,707150362641645626),(1137,3383643),(1138,316941969902793790644325793824),(1139,3416379),(1141,102814874558598),(1142,563016481593032760),(1143,1013431426891784399),(1144,1139534415280070816),(1145,614091105937163543278098448591),(1146,139103322218696),(1147,1139531116141191322),(1148,3481903),(1149,1914056233065955342),(1150,8154019390161777516627),(1151,576514084792107040),(1152,2810143),(1153,396364600662294554),(1154,1013430327178821832),(1155,4722830383871055749134),(1156,255042247670868609510232416270),(1157,2810191),(1158,139103053766856),(1159,9150593984536427307062),(1161,3416445),(1162,213310893555784),(1163,1062978718233223343),(1164,8892393614000302391425),(1165,1139543211977187537),(1166,3416411),(1167,27506309415048039130251290),(1168,188022327492678),(1170,16644964481),(1171,2744607),(1172,16644833409),(1173,396364600662294542),(1174,9335038907826819940491),(1175,133047014580307),(1176,133055537406035),(1177,13208413754460270542886),(1178,8634085096041432768608),(1179,1008926173768187931),(1180,8855432568554635812947),(1181,9150670557827942449320),(1182,12766200861180406939674),(1183,70370891841550),(1184,132505715417264),(1185,9335151511563211866284),(1186,1040445877024596103),(1187,6369256027706776000641441565368346),(1188,596758434119240261596547211430),(1189,8929070911221921120426),(1190,3449203),(1191,8634058125027579117706),(1192,9298244509318241452204),(1193,968388282986643591),(1194,8634062630277010899082),(1195,833263249520951440),(1196,8486484158686758821927),(1197,102816753819802),(1198,8633918497494601515146),(1199,576511335945879578),(1200,1918659564040838266886),(1201,32340684347767820887670790),(1202,70730646913613844503167147),(1203,8053899350),(1205,132505110683753),(1206,8633913992245169733770),(1207,13208332681418425950255),(1208,129207784136843),(1209,8671010166567827783815),(1210,129207784038539),(1211,111225640025575111036100625),(1212,1139543212648317098),(1213,139104060407925),(1214,932356185352691847),(1215,1058448728581857422),(1216,139104597278781),(1217,1139544862318485724),(1218,6936818045462168944774),(1219,2040035),(1220,1859767),(1221,1139531116342493384),(1222,986406529451647123),(1223,1117027414004408500),(1224,9187577556771357917313),(1225,139100906021032),(1226,7505387898412236316570225952514146),(1227,139100838338653),(1228,990912328639144083),(1229,986403781007851659),(1230,3481963),(1232,1139531663749259406),(1233,842269349196808334),(1234,96218677321870),(1235,123709622509772),(1236,788221204657979531),(1237,36573880323514957748928556),(1238,11585073225236054728730),(1239,3416427),(1240,8633913996085943459883),(1241,1094495670428672202),(1242,1103514963975757970),(1243,1085481323139809415),(1244,9298276025712023183453),(1245,1135026960985759776),(1246,1085497268072218825),(1247,1080977166776803345),(1248,563003285842837578),(1249,1085491220020134095),(1250,1058466323049865370),(1251,16643465271),(1252,136904298930380),(1253,1859799),(1254,27506161805062804009533446),(1255,123709890977992),(1256,995414828620832910),(1257,8929282601297611768013),(1258,85770296074299),(1259,130304208887976),(1260,121510599155912),(1261,968388282987135177),(1262,134156258082940),(1263,1080963428250878096),(1264,128658296430691),(1265,1292566082363932698),(1266,8634067138824709456076),(1267,1135037413930541228),(1268,7505387856700126030729720984199195),(1269,13356005721448725102666),(1270,1121528813870252208),(1271,38689205287875036433350678),(1272,12765628834750780792861),(1273,9298244509318241820880),(1274,111829881547431942942285874),(1275,1288061931168702486),(1276,12765709902292852490266),(1277,114363102093451),(1278,32039412254177976394006534),(1279,1139539913509396685),(1280,1139539913509298381),(1281,4243161012903637942286),(1283,13577348635934797389872),(1284,70370891874326),(1285,108211921663782136115421254),(1287,4722929486155286315037),(1288,8670987639222433071242),(1289,8486488679886492393677),(1290,576529479565672540),(1291,9298240006267967471818),(1292,576493191252230170),(1293,576491542320398358),(1294,114363102478471),(1295,1950088878576943126),(1296,8486466158589753508040),(1297,284757342233196325944452268046),(1298,130307229155533),(1299,13208413754460270772294),(1300,1540279456911474743),(1302,71032878418060948539039944),(1303,1558296054712582203),(1304,123709354016928),(1305,891425031574052344718489616454),(1306,27506272503543844001349638),(1307,8707921672962785788108),(1308,76473524289237686672859340),(1309,1139544312227045589),(1310,118211392700545),(1311,10551947485560401297437),(1312,100949475365906288218857546),(1314,1288072926284955665),(1315,76473450457220447221768399),(1316,8634058125577939419334),(1317,9298244509318241714380),(1318,9335151511563212128465),(1319,9335151511563212128460),(1320,15090724729618744590346),(1321,1013430326641533073),(1322,123708816728209),(1323,1053937981860438159),(1324,186368428949510),(1325,157236270391325),(1326,916142128071627735384957280306),(1327,1058466322848104590),(1328,34759974995184208725999622),(1329,2941275),(1331,69521130771167260804972683),(1332,4746653365566915466453483746058440),(1334,1139531116543705242),(1335,1139544860908806301),(1336,9298240006267967611082),(1337,792729753094414482),(1338,27506272508047443628711954),(1339,544988887400448032),(1340,544983389170704398),(1341,76473450479738995181469900),(1342,200666509836360),(1343,63140926257732844179407098236942032968),(1344,284758853980834210783664201807),(1345,103914654621840),(1346,157236001456145),(1348,76473745650166570851860680),(1349,120960977616923),(1350,120960976511003),(1351,9335174027361318961352),(1352,120960976576587),(1353,76171182131347190535807180),(1354,13208337187768711700559),(1355,1139543212648267957),(1356,9335169527061367455956),(1357,34760233285631686878838810),(1358,132506990542953),(1359,1062978719844114637),(1360,25390357139784014084825098),(1361,25994783138088232987738118),(1362,139103053611165),(1363,9335169527061367455961),(1364,940872213253382008009491488797),(1365,1085497266998477000),(1366,132506990485703),(1367,132506990485680),(1369,1504253408134668358),(1370,130305953980587),(1371,37480131907821365445066780),(1372,1085496717980950733),(1373,1499222),(1374,128457260727661745998151750),(1375,986391685037965469),(1376,8929066404872709161106),(1377,1139543212648243401),(1378,1950157048700657686),(1379,1085497267132694729),(1380,8965964399368870273158),(1381,8929215044004330766538),(1382,1085491220020101280),(1383,225331384385924658206475477010),(1384,103367400792108542938767439),(1385,13577366650333038387277),(1386,1085491220020125856),(1387,9298244509318174744777),(1388,120960977158219),(1389,9335169527061703000269),(1390,626472622208528145703354466485),(1391,599233709292125307270466224332),(1392,626470808782878213465190285513),(1393,1139544862318362829),(1394,120960977551443),(1395,1540294300318351379),(1396,1085496717980852429),(1397,132505379938449),(1398,136903762043084),(1399,8892389116998885998797),(1400,1139539913106481325),(1401,1139547609687875765),(1402,576514084456497222),(1403,576524531696156754),(1404,1612416773058781222),(1405,11437499272096421175318),(1406,1139540462862180509),(1407,797232803033186448),(1408,9335137998015416770772),(1409,8892393620597372199057),(1410,139104597278893),(1411,157233853997082),(1412,130306826453197),(1413,986403230916870298),(1414,1139544862318100653),(1415,76473745663681218024734920),(1417,623994928667413969166757707983),(1418,8486479672687237652682),(1419,1058466323519676623),(1420,8929237562002467578061),(1421,123708816728080),(1422,8929278100440655380518),(1423,113809252556943),(1424,1139547611365736648),(1425,12618090910408166268998),(1426,8929215044004330725581),(1427,986399382491603098),(1429,1008927827197239452),(1430,1288077325875019790),(1431,109415461452963107158966287),(1432,1094495119531794579),(1433,9298244509318241714379),(1434,76171514199766512648708300),(1435,1085485721589465289),(1436,1139540462661107912),(1437,1139543212648243404),(1438,10551947485560669921312),(1439,1094477525197996179),(1440,1666430276136091730),(1441,2596455474971368998528150712025120),(1442,856757874586225719177231654945),(1443,7261726632733180496448369571192930),(1444,13355924648406880313355),(1445,9298240005718076661856),(1446,8154375214670621786268),(1447,936862535436583047),(1448,12618090910408166268950),(1449,12322934001327489499150),(1450,111225898316026437949849648),(1451,16107962497),(1452,27808651550416138681237526),(1453,1117012018962530509),(1454,614088989948012807706455433376),(1455,9335137988668561154249),(1456,70729798237272470224715911),(1457,1139547610023592096),(1458,1139547610761887961),(1459,2974031),(1460,8892375600151817486536),(1461,76473745654669620723523789),(1462,76473745654662473696542925),(1463,70730278001255868154872008),(1464,856721304912327355511609974813),(1465,1121520016837714127),(1466,9335137992516986142927),(1467,1630397080600928354),(1468,1085484072322023622),(1469,1058448728716075162),(1470,224854087524358),(1471,222657211752454),(1472,123709890822301),(1473,13429788193594314203180),(1474,102816485294234),(1475,1139531114798727325),(1476,1049465718582927530),(1477,792729753027223687),(1478,1085463728873414798),(1479,1058449279075868826),(1481,8892380109248801398926),(1482,932356186829086859),(1483,8486322025257252274310),(1485,896312544523829383),(1486,120960977551507),(1487,626470505333731012817936777360),(1488,1085463728604979342),(1489,120411087610010),(1490,614092012926716688527107997874),(1491,71032730812578761746538634),(1492,1013430876330262673),(1493,1094478076094660755),(1494,109413622153383),(1495,1049465169229701254),(1496,1040428282691272873),(1497,103366643761299),(1498,1139543210836074669),(1499,1288079523354746894),(1500,96218677100583),(1501,1139531116342476954),(1502,1103514961828012178),(1503,8929210537655118815371),(1504,8265082710607321956496),(1505,1135011021960085660),(1506,1135011021960126620),(1507,98416425255046),(1508,986402131404865678),(1509,114852675792886373519163437),(1510,8929066404873044705419),(1511,1135039063399309484),(1512,1058470171944542378),(1513,1878064824006098994),(1514,576487143736950822),(1515,11437499272096421175334),(1516,76170997623352613229904026),(1517,574473699432974587808892387495),(1518,8560262142083443318919),(1519,100613434908761),(1520,1089992620221554834),(1521,9298244509316563935374),(1522,8302030247448095752349),(1523,1049465171377447046),(1524,1035947225669755014),(1525,1121528814205796553),(1526,129207784546474),(1527,1139542662825058485),(1528,4665484109443757495728421985124487),(1529,4722776353871411855374),(1530,1135026959375073312),(1531,15033565217),(1532,106390195055573522660458525),(1533,14020088509750865256508),(1534,13577366650333306880080),(1535,623989789920938291659305222299),(1536,12987016787981905813536),(1537,827016490278240978391219650574),(1538,13824811023),(1539,164378196393990),(1540,17531121683048928624328710),(1541,846779546095444138),(1542,846779546095444141),(1543,9335169527061367193780),(1544,8965964399368870363290),(1545,12281716825),(1546,986399381686542483),(1547,126458199138375),(1548,102816753819818),(1549,101716571013289),(1550,76473487157030168680571050),(1551,6862977020473640075402),(1552,9335169526511208620205),(1553,1139539913509036205),(1554,1117015863359905820),(1555,1085495068646342832),(1556,1139543212648366256),(1557,12322906976431257542726),(1558,1139547611231781052),(1559,7600878270131204579382),(1560,8486321992267675230262),(1561,6715263404610951700495),(1562,1121528813467541680),(1563,1139513522210095274),(1564,1058470170803527855),(1565,1053969871657287846),(1566,623994626140594960057253593254),(1567,1139540462124204220),(1569,1058466873409249419),(1570,9150598488137800417440),(1571,8929291605748087439565),(1573,12765628834750780792858),(1574,26599578134329822517215302),(1575,1121528814205984944),(1576,1139547610761617589),(1577,1085491220020134100),(1578,1139544862318485692),(1579,1139547610761887925),(1581,1085491220087267537),(1582,139104060121269),(1583,990912328639144093),(1584,1117024664621359272),(1585,13355929156955920621615),(1586,139104060145757),(1587,990912328505090187),(1588,1058466322915647630),(1589,8670983144970063831185),(1590,10470162465),(1591,1117024664621293736),(1592,136354474958935),(1593,9298212923638247186507),(1596,569514684466392652439331405958),(1597,1085491219280551951),(1598,128104850071694),(1599,8634058125027780444298),(1600,9298280541963685331113),(1601,846779546430816403),(1602,9298167934925336166493),(1603,8855364996965891448886),(1604,1013428127618662560),(1605,599230989209031176004224843936),(1606,1121528814205788361),(1607,1080994218401956011),(1608,23575750664013640577925126),(1609,128657693171867),(1610,8892375602350840471697),(1611,120406858768467),(1612,13208386729564038815782),(1613,76169927396920719559073873),(1614,1053965472469172313),(1615,123155772080161),(1616,224308023345251),(1617,4746653365566915461945481910894726),(1619,76473450479738993235148974),(1620,9298240006267967209642),(1621,8671005660219421343883),(1622,846824135148410040490903928854),(1623,990912328974688403),(1624,13355924648408021327914),(1625,1058449279075877039),(1626,981870491076845706),(1627,623996742093032377856395141320),(1628,76473487328187847724949713),(1629,1139543211641364653),(1630,13651113095330339184727),(1631,71032730812568866141888668),(1632,1540294300586934359),(1633,108203325485551235583762502),(1634,69521536640073127620591777),(1635,113643749955257346237980728),(1636,500184299868763656465291255862),(1637,1058466323049701515),(1638,8080516178031825715357),(1639,8670811983992216232071),(1640,12618117945200271351830),(1641,284758551638698843234070356047),(1642,120410617364555),(1643,13208413754460270772262),(1644,2596457950851484390713205973286944),(1645,1085495068646301872),(1646,8080516174183870578843),(1647,1139513522210095258),(1648,111225787635561995961163824),(1649,846779546028318867),(1650,6288116491816483782657345130455062),(1651,119857236893723),(1652,8265123242997524987979),(1653,544988887132012576),(1654,70729023428980979902242951),(1655,117660226895895),(1656,569508639837150399775897935904),(1657,1085495067438088337),(1658,1396163716999208998),(1659,1819518574713471015),(1660,134705208270977),(1661,1062225701984066208323351543830),(1662,747786514375139103323181146126),(1663,792729753027199111),(1664,8744598960837414461610),(1665,1837537373954220104),(1666,129205167022126),(1667,940873120095325175170542043217),(1668,842269349062525062),(1669,1094495670428459155),(1670,1914089222441812010),(1671,1058466873409659027),(1672,299610809242095478857383075846),(1673,1058466322915647623),(1674,1062978719843835950),(1675,2176950012070290743302),(1676,8892389113150192607367),(1678,1085466478122492072),(1679,132503232192687),(1680,1013428674152865937),(1681,8486515704233438339277),(1682,213858702778378),(1683,792729752825872427),(1684,70727916245988002899427342),(1685,1085497267669598384),(1686,9335137990317962666160),(1687,8597218666330316988586),(1688,1013430876934668495),(1689,100949475365900790123339790),(1690,1121528813467697312),(1692,4722884429816101527578),(1693,13872496542763753201720),(1694,1085489020795486384),(1695,299598718729367594470465421318),(1696,117581244339748101895807014),(1697,1139534415481405600),(1698,9187564039926302974112),(1699,1121520016233693344),(1700,9187491980133442781341),(1701,222654258888719),(1702,1139544311153205436),(1703,1139543212648169648),(1704,1085491220019650705),(1705,1139540463197847709),(1706,1139534415280013472),(1707,8670987648569691422859),(1708,238046415110158),(1709,1085496717645291693),(1710,8302021240799134081227),(1711,1139544861981777981),(1712,1085494517279621265),(1713,4722884455657577725994),(1714,1010267275345448851108805279782),(1715,626472622208528154501192302766),(1716,1085495617529675945),(1717,344405803064016111182632503848714100113611),(1718,1121520017038999712),(1719,9187564039927443488925),(1720,623994626214584604382704558251),(1721,1121528812259319953),(1722,1085494517682217105),(1723,96768164479022),(1724,6494001589552519897103),(1725,3288653839),(1726,932341341543014539),(1727,108202661326189092844003375),(1728,27203745788116975902408719),(1729,1058448728514478119),(1730,927837189340135446),(1731,932341341542989959),(1732,1099002567986659442),(1733,824254950418817166),(1734,576514084724989984),(1735,307042983687456023622700843014),(1736,981902378725490711),(1737,27506161791550352840015878),(1738,4888640139939974774716667598012592),(1739,4722803382066446860314),(1740,119857237680263),(1741,1085481323140030609),(1742,896344759624742151614636867626),(1743,614091105900292572028834799814),(1744,1085468127255675049),(1745,9150670557278186627245),(1746,9298244509318241558704),(1747,9298212975316300472413),(1748,103912171069467),(1750,842273747645841542),(1752,15052930516600733884422),(1753,98967926169768),(1754,128105185681579),(1755,108203104088588605979025455),(1756,8670983143871089336523),(1757,1058466322579603590),(1758,1139514621117661341),(1759,871584748658430967627746344992),(1760,4722875442959758254112),(1761,1135024762163830873),(1762,71032730817082911062605962),(1764,8523373161384681005198),(1765,1103514962096447634),(1766,9298244509318174343337),(1767,14905478146905801613352),(1768,76473524289237686672826575),(1769,4722929496602325114972),(1770,138548934877277),(1771,41376967999888152826274601177577775233),(1772,1414199006430904349),(1773,9335137998014946705584),(1774,9334998367180413165595),(1775,8671005660219421368459),(1776,986391133134340230),(1777,9335065932723656450247),(1778,9003029019348689412179),(1779,13356005721448724906026),(1780,69520134529876093897367686),(1781,73146985798218124566413458),(1782,1053957225595887754),(1783,1121530463204868153),(1784,1058470171273437386),(1785,16644489273),(1786,8486322008206566809616),(1787,1558296054712647739),(1789,2891904),(1790,1277985),(1791,9150670554528803823816),(1792,8670879544034477555811),(1793,8855419053355559501905),(1794,109412398870107956041179215),(1795,1116992771736354838),(1796,1835041),(1797,1139543212648112304),(1798,16107184225),(1799,1139534415615697111),(1800,8486430115493780512810),(1801,1085463728806281351),(1802,76473708761182573486997692),(1803,1121528814205796521),(1805,1121528814205870288),(1806,96768432914478),(1807,1932092624492609558),(1808,96766553079847),(1809,2039922),(1810,1292580927314640918),(1811,12618036865013211848726),(1812,238046415077390),(1813,31133049948876929757265934),(1816,1292583676697788442),(1818,16711860247),(1819,2039894),(1820,1288072926284922897),(1821,936862535235281035),(1822,8892344074954157195424),(1823,124524082295749764014538784),(1824,1504246261309030447),(1825,106390194929469433955590176),(1827,1288061931168702478),(1828,10589007612393806233632),(1829,28110587807869520008265734),(1830,11142090152090762821673),(1831,157240564826126),(1832,2351232),(1833,70370489188366),(1834,3121280),(1835,1058448728514699406),(1836,1058448728111824942),(1837,4722848400468722704410),(1838,1058466323519627465),(1839,8670811988390866698375),(1840,7637740269920173834383),(1841,79172421165135),(1842,126451555590243),(1843,70730241049204429214081162),(1844,7490076195854087356430),(1845,1499256),(1846,138546586230899),(1847,284757342233196325944519417870),(1848,4722884447410435317786),(1849,391858252255805454),(1850,76473745654671269923790993),(1851,190768958644250),(1853,1504317179809054790),(1854,12765664862997775466522),(1855,1139544860908789941),(1856,238050375032861),(1857,9150638968851158327395),(1858,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536501,get4 s2536501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf424cc9010875 0x25f4343805f0fe2 0x16242e6814f0fd2 0x1144316866f0db6) (w 0xf0c59d88810c7a 0x18a43be8427081a 0x205c41183f1077a 0x1740ee83751032)) (q (w 0x2ec06e8a3d005e 0x89a0a7c1dd0c4e 0x28f423c8b1506fe 0x53c492802f16ae) (w 0x53e0a789250c52 0x7763c187231981 0x14940ee897b0bc9 0xdcc36f882307e2))) (q (q (w 0x114406e8b571392 0x2ec40c8a3d102e 0x174017814f13b2 0x159c5cf867283bb) (w 0x16a43a985d10c9e 0xbc51e80dd0786 0x173433542278176 0x2ec1ae8a6701ba)) (q (w 0x89c1708427147a 0xbc0a7805d13b2 0x162431383c686eb 0x59c2b383750ba6) (w 0xae416582cd059e 0x206422880dd0262 0x28f408a80450c7a 0x103405d835d0006)))) (q (q (q (w 0x7b411382e10852 0xbc0a7805d13b2 0x4c433a87d28263 0x2724533881b0746) (w 0x205c0ee822706ba 0x207405d8819147a 0x174017814f13b2 0x29a2098c56f03da)) (q (w 0x24a449283b9079a 0x3742b7813103bb 0x53c05d805d147a 0x249423c8b568263) (w 0x3741a68b3b05c2 0x89e0a7805d005e 0xb8c29b85b90aed 0x1c844a7889d133a))) (q (q (w 0x314501843b00be 0x1b7c41183f10a4a 0x147453383730286 0x2d5c4108b731392) (w 0x205c19b845101ba 0x207405d8819147a 0x174017814f13b2 0x219a1a6c227103e)) (q (w 0x17440b3815b0c9e 0x36542d48219043a 0x3741e689c90a3a 0x53c4ec80bb147a) (w 0x4c43f4805d005e 0x4c61a68227103e 0x3745338b6d06b9 0x53c4ec80bb147a))))) (q (q (q (q (w 0xd34113805d005e 0x19d409687d286eb 0x11408a881b02ba 0xf0c214835d0006) (w 0x4c41ba83a3114e 0x206451e8817069a 0xbc0a789d90176 0x89c0ee822700ba)) (q (w 0x2ec02e8a3d01ba 0x18a4494412d829e 0x18dc6f54131825a 0x247a0eec0dd0cde) (w 0x205c40083f101f6 0x208a1a6c5db03ba 0xb8c1a683758c5e 0x12c02783cd073e))) (q (q (w 0x249440c800700a2 0x109423c822706ba 0x114451e82df084e 0x53c19b80bb005e) (w 0x11fa027c131025a 0x13c02e802f147a 0x2062017c12d0c52 0x37407380ef11ee)) (q (w 0x1b7c5018822809f 0xd2c1b9805f1032 0x240c17183991152 0x27243e9804f102e) (w 0x114406e847508f2 0x14740ac81430a32 0x2346e4405d805e 0xb7c2d485d508fe)))) (q (q (q (w 0x26f459c40bb85b6 0x4c604688a8825b 0x53e1708d61064a 0xcdc375837d0fd1) (w 0x1624388849b00b6 0x29241718902844f 0x205c4008ddd044e 0x107c33782b9058a)) (q (w 0x59c0a782dd084e 0x2cec40f812d0b56 0x35d401880bb134e 0x3744a2805d124a) (w 0x5640a1851908a2 0xc202ec02f0a3a 0xb44088822702c6 0x16ac01781591002))) (q (q (w 0x19bc15c881f0db6 0xd745dd80e7084e 0x14745238cc514ce 0xb7416f8b3b00ba) (w 0x249406e8519083e 0xac11186f28177 0xb14004816700f6 0x16ac1ae80bb1332)) (q (w 0x1b6c5338b3b0cde 0xb7416f8427083e 0x291c662802f02b2 0x147428c892501ba) (w 0x4c44a0402b80ba 0x291c015847f064a 0x147428c80dd124a 0x24ba015c05d005e)))))) (q (q (q (q (q (w 0x348c1b988190dbe 0x1c7c21d80dd198a 0x13c0a188b30d5e 0x11e417081590fa6) (w 0x205c01780c508f6 0x174015845108ea 0x81a015c5190a3a 0xc400c807d043e)) (q (w 0x39c37582270fd2 0x10ea00cc589093a 0xc622883e71c6a 0x1c7c01880191ad5) (w 0x73419b85770ec2 0x16245768817162a 0xae457988010b52 0x189c4118525059a))) (q (q (w 0x18a440e859f103e 0x16ac0b38cf90cde 0x2d5c6b980dd1232 0x660158929005e) (w 0x1ec379801b073d 0x10bc53384010012 0x18ac1708a210ea6 0x6432985650b96)) (q (w 0x2e4166826f0c52 0x16a40b38cf90cde 0x2d5c6b989190b56 0x374017802b1252) (w 0xf441e78b568033 0x259436e401b805e 0x198c10f86530fd2 0x18a42eb88c90cd2)))) (q (q (q (w 0x13342b28c8d0b5a 0x6c01780dd121a 0xae5ab85b71252 0x172c6eb86dd0ca5) (w 0x1fa42db859f0cd2 0x59c67c8629043e 0x6c01587530442 0x2d5c0178d7301ba)) (q (w 0x71c4bc40319252 0x299c1b8852f06ba 0x32346288a210c4e 0x87c0b386290062) (w 0x37401587530442 0x2d5c6b9801b0032 0x24a43158929005e 0x1d7c15688008057))) (q (q (w 0x17c03d8a570012 0x22a471d8337092e 0x207c1928b5f16f2 0x16a42cf866905c2) (w 0x59c10780dd0b12 0x24a46b984250b5a 0xac69e821f0fd2 0x2d5c017801b0032)) (q (w 0x24a45ab802b1c36 0x2341cf402b8036 0x2002018c5d5155a 0x136c52482f901a6) (w 0x2d7c46e80310b3e 0xac264802f11ea 0x13e06e801b0032 0x18b43f8889f1031))))) (q (q (q (q (w 0x129440b804f1c46 0xe7419b82f905c6 0x29241938cdb011a 0x237401884db0b3e) (w 0xac47a84c916be 0x374017801b0032 0x18fc046839d169a 0x19a4524832719b6)) (q (w 0x2d7c46e80310b3e 0x136c264802f11ea 0x6c00c802b09be 0x24e4711402f81ba) (w 0x22cc356891d091a 0x206449284a5102e 0xbc31589248063 0x2d8c0a180ef0062))) (q (q (w 0xbc49287d31032 0x6401584c909be 0x292200cc01b01ba 0x6440a401b864e) (w 0x162455e87208057 0x14941758a8115a2 0x1bdc1d587c4805f 0x312c24884110a02)) (q (w 0x59c129860d0536 0x1dac10f82190dea 0x6ac0d7859d0fd2 0x26bc3bf8c2b1962) (w 0x1d443a5870d0e5e 0x18f406e86550a6e 0xcf45ab85b71252 0x2a6a018c5250056)))) (q (q (q (w 0x363a027c3f70476 0x312a02ec1b30356 0x1cbc046c2a11abe 0x32c43b387650d32) (w 0xcf432a804f00ba 0x253420c85e48173 0x32c41f687610e5a 0x3f4342805d122a)) (q (w 0xb9c17780b901fe 0x16dc06e86550062 0xc6292802b16ae 0x121438184190f01) (w 0x2e62bb8761129a 0x23607f81b30119 0x122a027c0fd009d 0x1bec1f684910172))) (q (q (w 0x234027868f0f22 0x14e429b801505ce 0x1d9434c874d0e5e 0xc42bb87670ec2) (w 0x17442a6864f0ace 0x2bb41b085a90baa 0x1954292802f102e 0x18f45ab845101ba)) (q (w 0x388c015833d1252 0x2dba017c9291032 0x30ca018c90d16da 0x1b443a681f71afe) (w 0x1fa408c87670ec2 0xac5ab8223043a 0x207441185250526 0x1ada027c20f103e))))))) (q (q (q (q (q (q (w 0x15e40c687570356 0x267429b853d1466 0x1fc421e8721113a 0x18b4027816704a6) (w 0x14945ab85b70c7a 0x2074175881f1046 0x24a423b88170056 0x16242d584510622)) (q (w 0x189c018894117d6 0x6406e881f005e 0xbe40e8b571252 0x374017864d1191) (w 0x2642017cb571252 0x167c4648e170c9e 0x13e5ab892901ba 0x24a42e8864f0a11))) (q (q (w 0x2a04711408d96ae 0xac49484511032 0x1fc421e40bb902e 0xabc116860c81a7) (w 0x15e43ab81a50de2 0x22744ce877f1466 0x1fc421e87210e3a 0x18f4228865504a6)) (q (w 0x205c1758b570b6e 0x37431683110056 0x24a431388230a4a 0x1445df40fd903e) (w 0x252c10e80ff8396 0x2b7c33480fd02ce 0x162400c862d0c4e 0x2d5c2d48aed0b56)))) (q (q (q (w 0x3f616e892901ba 0x466307866315bd 0x2ec01880fd1281 0x2342c485a915da) (w 0xbc400804f103e 0x24a400c80dd103a 0xbe494862916ae 0x1f02018c6271251)) (q (w 0x17345b2404f8032 0x24a45ab80dd1102 0x39bc40c408d805e 0x1b7c73a881d1046) (w 0x2d5c49480dd189e 0x47a07ec3a30056 0xf5c59d881f0176 0x205c07e858901ba))) (q (q (w 0x2344948aeb08e2 0xbc5ab84511102 0xf5c20f8b3b13ca 0x2d5c00c80dd15d6) (w 0x48a05dc02f1102 0x14942f287850d6a 0x207c1f380e70bf6 0x2ae424d8b0b0cd6)) (q (w 0x208c1f183791782 0x2d5c00c84e9161e 0x15f207ec92901ba 0xcf40d7838b16ce) (w 0x2004653881f0a4a 0x7b40158b5701ba 0xadc0738122825b 0x15f42f381a5045a))))) (q (q (q (q (w 0x1c1c35a89af0efe 0x149419e838b0e1e 0x17ec3278c29103e 0x2064338812d0cd6) (w 0x313c40e852f01fa 0xf8c58783791046 0x37404680bb09d2 0xac5ab89290032)) (q (w 0xbc19588810746 0x1624540811e811b 0x11c440b802b08a2 0x2cec4f28819103e) (w 0x208c00c888107ae 0xbc575841f0c4e 0x1b6c06e892916ae 0x2d5c06e802f15d6))) (q (q (w 0x13e046804f0177 0x86410e8c5702cd 0x2365ab892901ba 0xde40468b6b0ba5) (w 0x13c3f480bb07c6 0x2d5c01788810656 0xbe00c80dd1252 0x144406e86db1599)) (q (w 0x2722027c02f0a2e 0xa8a046c02f07a6 0x1fb46f987d3046e 0x59c16282cd1002) (w 0xb8c2a5816902f6 0x18dc06e83f1189a 0x14c433788170572 0xe8c22880dd0bb6)))) (q (q (q (w 0x4ba05dc02f0a22 0x93405882d1000e 0x16ac05d837481fb 0xcf421389a70b92) (w 0x2b3420f89e51032 0x23400c85110a2e 0x3742cf881f0056 0x23601783d3009e)) (q (w 0x1c3c3f88c6d1c51 0xa94104805f0716 0x99c31980fd0596 0xf7c1d185f90cde) (w 0x109c4d385cd0b56 0x279440c833d0852 0x144428b8acd083e 0xf4c40f802b0032))) (q (q (w 0x167c046852d005e 0x205a05dc0dd009e 0x207405d88231502 0x107c4f28819011a) (w 0xac40f8acd134e 0x37402785890b3e 0xf4c28884510032 0x3342027c02f0a2e)) (q (w 0x1f04063838b1216 0x207431b88250fda 0xf7c00c85891502 0xe8c40b804f0fd2) (w 0x2cec40f802b067a 0x114401783d301ba 0x2cec4f28819154e 0x6406e846f08f2)))))) (q (q (q (q (q (w 0xbc41183d30a22 0x23634a802e809f 0x13e046841f009d 0x2362fc89891749) (w 0x1e2c384871f01a5 0x18bc319881d05d6 0x279440c802b08a2 0x2cec20f8817103e)) (q (w 0x145c0278acd134e 0x3741d1851107a6 0x1fb2027c02f0032 0x31c3fe40bb818e) (w 0x1fb46f9827881a7 0x2ec21e87250dca 0x18bc319881d05d6 0x109c228808d045a))) (q (q (w 0xb7c59d802b083e 0x11e4237881701ba 0x1418440fd805e 0x175c0ca81dd0a96) (w 0x59c40e81a50ac6 0x16ac1628a810af6 0x2004553866f0b12 0x247424880e701f6)) (q (w 0x1144390871d133a 0xcf4027842705ba 0xfc4298881f0056 0x11bc40b80fd1046) (w 0x107c59d89e51032 0x37400c842505be 0x2ea08fc02f08f2 0x2b4440e8b510c6e)))) (q (q (q (w 0x11bc40b802b023e 0x206407e882308a2 0x109420f8b3b13ca 0xb7c01780dd0032) (w 0x76c0ea82a081fb 0x48e2648ade823f 0x247455384a50915 0x2a041f8871d0b12)) (q (w 0x48c40c833d15a2 0x3744d3881d102e 0x6440a802f08a2 0x136c56d412d903e) (w 0x1b9413d87ec825f 0x37cc05d8b510e4a 0x152c40c863702d2 0xcbc19288170246))) (q (q (w 0x4b417089a70a62 0x6406e812f1676 0xbc41180fd08a2 0x4b601789c90247) (w 0x37409684db16d9 0x48e0178123009e 0x388c07e863108fd 0x174419781230bb6)) (q (w 0xbac484412d809e 0x53e317881c8263 0x6440a84510262 0x48c4d388170fda) (w 0x646024195805e 0x6541078940838f 0x6560e380fd05c2 0x16a40ca86330245))))) (q (q (q (q (w 0x6563f480dd025a 0x184c33782cd02b5 0x32544a0821d02ce 0x16a4170832f032a) (w 0x37407e812d0b56 0xbc027851d0246 0x4b6317812281fb 0x2d643928ac51bc9)) (q (w 0x1fb46f980bb087a 0x65640b88190c66 0x6540e3c6630ba1 0x4b4296881d05d6) (w 0x206440f8817067a 0x13247078ac3065e 0x205407e84a511ea 0x13c09185db1c46))) (q (q (w 0xbc228801901ba 0x13c3138924809f 0x48e314892481fb 0x1c9c626412d809e) (w 0x11d440b84510032 0xcf4027802f124a 0x3c0528c08832b 0x13c42be89e903aa)) (q (w 0xbac540853d006e 0x236c4328c030a4a 0x1dfc390899d113a 0x10ec38e891d0922) (w 0x20720e5c33d07e2 0x6540e585bf1502 0x7b42288019025a 0x205c07e882307e2)))) (q (q (q (w 0x13c017892508ea 0x249423a8817018a 0x208a07ec04f005e 0x72e3f681958c66) (w 0x7ac3e081311446 0x11d440b84510032 0x1fa419e802f124a 0x13c096881d01fa)) (q (w 0x3014077870a8263 0x4c452a87d31bfa 0x14c23c82e10032 0xbac07e87e9067a) (w 0x11d440b812d103a 0x3f6027802f124a 0x39c21d89010275 0xdcc584849f07ce))) (q (q (w 0x20646238b64825b 0x11e417084db01fa 0x249423a80dd00a6 0x4b2098c04f005e) (w 0xde45b18143018a 0x3f440c81310dbe 0x136c23a881708a2 0x14c492847905c2)) (q (w 0x3f606e802f009e 0x296c5428b1b0fa5 0x36a45a887250d6a 0x208c4e98819018a) (w 0x207c2d286df0ce2 0xb8426d802b01fa 0x14c23a8479102e 0x1144017804f124a)))))))) (q (q (q (q (q (q (q (w 0x146a017c0dd0caa 0x1c92027c4df02b2 0x1f4c7118b511d02 0x249401780dd009e) (w 0x28d41c5405396ae 0xb9438f88db0876 0x157c35786b105da 0x1f4a07ec067027e)) (q (w 0x50c0a3851b09be 0x14c3df83b101fa 0x20845ab802f01ba 0x24bc21f4053818a) (w 0x1c7c09187270c4e 0x1f4c0628a5b0d5e 0xbc00c80dd009e 0x3f62188b57124a))) (q (q (w 0x146c07e811b02b5 0x123208dcb57005e 0x1bdc07a87330986 0x236c1c58339139a) (w 0x1ac421982ed123a 0x115c09f855f0d5a 0x50c08d80c508c2 0xbc06e86550a36)) (q (w 0xec40298b571c1a 0x3f43df80671042 0x2edc2198e308237 0x1f4c0a380ef0eee) (w 0x19c08d84a509be 0x37402980fd0f7e 0x249471b882116ae 0xe24485843e80a7)))) (q (q (q (w 0x1fb4393881701a2 0xcdc31686290c56 0x6424e849f07ce 0x14641d18819124a) (w 0x19547068053118e 0x3f60178b5701ba 0x186c39a83e71c49 0x1fb4393881701a2)) (q (w 0x6431686290c56 0x14641d18819124a 0x14c463851b0286 0xbc06e86551c1a) (w 0x14e07e80e716ae 0x122a07ec23704f9 0xbac1f883890f26 0x48e45787e88237))) (q (q (w 0x3552096c0d10abd 0x71c629413191ba 0x51e30b86490d2a 0x71e2d4859f13c9) (w 0x37467c8c5d0ca5 0xdc34241cd805e 0xe8c615838b05de 0x2e425287870a32)) (q (w 0x17ac248848b014a 0x1d944a6870d0e5e 0x18f429285770ec2 0x298c24840b9867a) (w 0xcf440c41dd8a6e 0x23d428a8ae083ef 0x3bc73b42078992 0x231c3e9881f13e2))))) (q (q (q (q (w 0x195425284df040e 0x24a409884fd0032 0x82606e802f00a6 0x279440f81f70715) (w 0x1ac4211859f11b6 0x19c71c866f0ce2 0xf7c0ad87bf0596 0x82428c8c530746)) (q (w 0x208c0978afb1002 0x4c40a180190c62 0x37401780531252 0x7de3f680c31be6) (w 0x8243df83df0a31 0x18c44948053005e 0x7dc37186971c72 0x24a409881430186))) (q (q (w 0x1fb406e802f00a6 0x39a45dd41f78c72 0xf7c54142098936 0xf6410484230cde) (w 0x145434a81430746 0x37401789290262 0x18dc40e422780a6 0x2cb44ca87ed0a4a)) (q (w 0x1c1c35a89af0efe 0x127c19b838b0e1e 0x260c411881f044e 0x50c104842307fe) (w 0xf641d181f7102e 0x37401781310a2a 0x82649480530d2a 0x89e0a180c5027d)))) (q (q (q (w 0x17ec2918cbd1045 0x167c4c18a7b1476 0x236c1c5833d103e 0x89c35686b10efe) (w 0x145434a82091032 0x4c400c83a307a6 0x37401780531252 0x2072104c1f7102e)) (q (w 0x14ac2a68523152a 0x167c1038b0114f6 0x1d3426d84d70032 0x146426482270d5e) (w 0x4c40fb88170412 0x37401780531252 0x132426f88191a52 0x50c1048519094a))) (q (q (w 0xbc02989290262 0x10c605420981ba 0x1cdc04b880100b6 0xccc334881f1032) (w 0x129426488f5018a 0x14642eb85d51a9e 0x1efc1ef804f043e 0x17c03980670fd2)) (q (w 0x50c0fb88170412 0xbc06e89290262 0x28fc3fb404380a6 0x18b43dc80b90c52) (w 0x15945f58c950b12 0x135c017865511ea 0x1cc435a80dd09be 0x10c71183f10916)))))) (q (q (q (q (q (w 0x50c252833d00a6 0x159464a404f8a2a 0x1fa402787c311ea 0x10c029807300ce) (w 0x2faa027c0dd09ae 0x4e421f405b8b56 0x1c2448e871f0922 0xcf4175878b0e0e)) (q (w 0x25c31487c6812f 0xf7c03387c307e2 0xbc02785190746 0x13e02980431c46) (w 0x19c3e48b211305 0x14641e983d907be 0x7de10387c88173 0x7dc10f8c3511e9))) (q (q (w 0x2e403980670fd2 0xbc00c80dd009e 0x14c0218e230bb6 0x14c01780dd0262) (w 0x2e64c38a7a809f 0xcf4313811b1045 0x18a440e80b9103e 0x6406e83a306ee)) (q (w 0x129402988190086 0x189c66988228173 0x353c40e854d103e 0x129405c89ed0bae) (w 0x87c40c804301ba 0x14940ee40b980a6 0xc407d882307e2 0x59c19e8af31002)))) (q (q (q (w 0x159c2d5881f05d6 0x17546a7881d0a9a 0x14c06e89ed0bae 0xfc471140318086) (w 0x260c40e881f012e 0xe8c57586170c52 0x1efc10f80b90062 0x206403980670fd2)) (q (w 0x10c02980dd009e 0xc471b80428063 0x185c6f78cf48063 0x39d457588b90b92) (w 0x33b2027c0d10746 0x159c5d7816715e6 0xbac02785d71a9e 0x1fb440e881702d2))) (q (q (w 0x18a431589a10416 0x1efc10f805f0c5a 0xc403987e900ce 0x14c06e802f0086) (w 0x25e2b285d6809f 0x13c266890d15d6 0x19c3f487bf043e 0x14c06e803100e6)) (q (w 0x3fc0e440318086 0x194c334862b0dba 0x18a40b38cf9039a 0x87c11082230fd2) (w 0x175c31388c90b6e 0x134426682e10aca 0xbc02980430992 0x464556404f81ba))))) (q (q (q (q (w 0x67c32983350c56 0x232400c822512ae 0x133417085650bae 0xbc029804309a2) (w 0xb8402d804f01ba 0x14c02184d1099a 0x26bc5bb40b981ba 0xbf45ee86ad041a)) (q (w 0x20743158525061e 0x1624316862917b6 0x13c05c821d17d6 0x64464881f0bae) (w 0x159431388230062 0x14c26884cd05c2 0x3742648043005e 0x205c175812c809f))) (q (q (w 0x18a431587ed103a 0xf743df80430c5a 0x3824170804f0746 0x14c26484d1099a) (w 0x18b4021404f81ba 0x10fc548838e8173 0x1abc358871f11b6 0x4f207fcb2d01a2)) (q (w 0x2e43f6411981ce 0x18a440e82eb01fe 0x38dc02780310086 0x16ac57e40b98086) (w 0x2e670480b881ff 0xb2c40b8e2b107d 0x18b414187f102b6 0x17240e3865307fa)))) (q (q (q (w 0x185c3148a8f0cde 0xf4c1ec83df0286 0x146428d8c530746 0x37402780b91c46) (w 0x10c029802f0032 0x4c406e40198062 0x38240a18053005e 0xfc41758e24805f)) (q (w 0x1fb440b8b2d01a2 0x189c411862d0c56 0x6440c802f0062 0xac0218629103a) (w 0xae032813c8033 0x33f440589070fd5 0xc61f8848c805f 0x201a021c05f127d))) (q (q (w 0x1f62027c811113e 0x37f40278ce713c6 0x7fc1cf82e30fe2 0x59c6288817194e) (w 0x2ed41ae8979034a 0xdc42528aa50572 0x19ac336833714ce 0x159c32485cb1442)) (q (w 0x261c31686270aca 0x2062029c62b0ea6 0x89404a8143116e 0xe5c0018045041a) (w 0x24fa022c01906ba 0x23c440d40958032 0x13a05cc143029a 0x17c1ce8337008a))))))) (q (q (q (q (q (q (w 0x189c3f880b9012a 0x58c5d682e30b56 0x306440b862d1492 0x23242e885a90a76) (w 0x19bc252862b0ea6 0x1864029865304d2 0x1fa472887bc808b 0x2e5c1278d73056e)) (q (w 0xc003816713f6 0x189c316839d06ba 0x3761f8843e809f 0x1fc405c8043009d) (w 0x14ec2d5862d0032 0x17442d4862b0ea6 0x18a402280531192 0x1166468a8e8087))) (q (q (w 0x1ebc4a689af06ad 0x2bcc16681110f62 0x19bc2cf801902ce 0x13e2d58617032e) (w 0x9bc0048401085d 0x19bc0cb804f02ce 0xb8448683530c2e 0x1142d586271442)) (q (w 0x59a027c62b1426 0x16ac3328053832e 0x26bc3f18a088223 0x1ebc3f88cf1129a) (w 0x1fa4054894b0f62 0x87402c8bf712ca 0x44400481671ae6 0x2dd4313801918ce)))) (q (q (q (w 0x18b42cf862b1426 0x2a62eb820f0b56 0x16ac054866300a5 0x124c64980b680a7) (w 0xe7402f80948153 0x27ec4cd40a98152 0x2e405480090812 0x9a433787f101b2)) (q (w 0x1864329826104d6 0xb742b2862300a6 0x284c022859f009e 0x189c316862b0086) (w 0x117440b40438c52 0x18ac40d80191136 0xf441e68bf70746 0x167c61f40438086))) (q (q (w 0x13e22e889a808b 0x14e2c0836f146d 0x19c2054c2191819 0x16ac4bc8d5b03be) (w 0x4464a687b08173 0x10c40a411b8bce 0x65e1748536825b 0x67e23180c50875)) (q (w 0x10fc0e4c7231169 0x776391843e839b 0x22d20efce550cb9 0x2f4c3d741f78032) (w 0x124427a8d92840f 0xb9448e84b1095e 0x1e243d787b705da 0x10fa104c3f1067a))))) (q (q (q (q (w 0x88e2488141070e 0x1eca112c0ef160d 0x8a43d9422791b6 0x936255850a8453) (w 0xc22130c5630bad 0x26743d9426b8042 0x162c33d81de84df 0x7a40f28cb283bf)) (q (w 0x14e444e87b284f3 0xa8e05a824e8537 0x2262156c3bb0a19 0x178c24842d1894a) (w 0xba60c08d8685cb 0x152a176c05f1ab1 0xbf610585d7072a 0xc2616287630cd9))) (q (q (w 0x309a187c1c112f1 0xcae47a84d70ac2 0x82c2a5832304d5 0x9862b1817b04c2) (w 0x9ae2e98d0112a1 0x8a2191c28b0f55 0x3340744229867a 0x4f21a6c13d027e)) (q (w 0x6433b43579ca2 0x9ae6b8826a86bb 0x12421b0c9311279 0x1fbc3fc83f1067a) (w 0xb6c00d43798fe6 0x18d42228d9e8037 0x28841b88a6886fb 0xe5602f813c86e3)))) (q (q (q (w 0x25821dcca271039 0xa8401c800d0356 0x22d434b8a09027a 0x1bea150c7af11ce) (w 0x1e2a1dec45308b2 0x269c4e143c3844e 0x19f425e8898878f 0xbac70f88b487af)) (q (w 0x10262fe8a1487c7 0x2bda20cc59f122d 0x9fc15b44298a4a 0x115e5f78620885f) (w 0x67a230c0190f5d 0x11be1f886af0e3e 0x10f2137c26f0af9 0x1272238cb231b22))) (q (q (w 0x17bc2f682b10c4a 0x19a44f344778c4e 0x287c33b448583d2 0x130e00c87b28927) (w 0x1fa226bc57d133a 0x17f42f344e98432 0x5842d5893a89e3 0x142611b8a188a03)) (q (w 0x22d217fc2ff0a95 0x8745d845178cf6 0x11dc5bd808c8a57 0x4b2046c10d080e) (w 0x103c1fd453b9676 0x1b2a29ec43d087e 0x70c2c3455f8b42 0xd446ab457d86aa)))))) (q (q (q (q (q (w 0x16b606188b68b4b 0x23221f0c3e507c1 0x220a1f2cd4f0342 0x261c2c145b986a2) (w 0x26e025809a8b7f 0x2cb2047c093011d 0x34f2049c0d11c4a 0x347410245c99102)) (q (w 0x46a2f6c2411b42 0xeb43ba411b8a4a 0x20bc4fa88288c1f 0x185e41588351062) (w 0x10ea30dc93510ad 0x1ec438f88ff192e 0x29540ac8d6c8c47 0xbac06e46259702))) (q (q (w 0x189e6d4881881bb 0x160a31fce1f03ed 0x394472346498382 0x194672888bc8c9f) (w 0x28b2332c0c70879 0x253a339c117169e 0xc08a4675804e 0x14745af88f4822b)) (q (w 0x1a461e688f11a86 0x10e234fc07d073d 0x27d440c46b787ce 0x207c40e88171046) (w 0x207408d88228d97 0x2c9208dc019103e 0xaa466e46dd89a2 0x1bae0b28c1c8dbf)))) (q (q (q (w 0x223a377cd69184d 0x1bac2d846f188b6 0xd2c1d045b1991e 0x142a379c0810606) (w 0xbac35b46f588b6 0x1c1e2b385d68d6f 0x350c2138cb91915 0x2a341c744278a36)) (q (w 0x1c3e1658abe8e13 0x28e238ec2df15dd 0x19f45fc472985be 0x13462688ada8e5b) (w 0x932156c6830559 0xcb400d424d8cfa 0x1d634080748037 0x38fa1bdc37b188d))) (q (q (w 0x1c73346818d06 0x9e613c86488e63 0x23ca1a7c9ff069d 0xb6c6ff4649879a) (w 0x61e00c81868e67 0xdf2046c6310119 0x16c42d7437d8c56 0x5360a68d8c8b5f)) (q (w 0x374a2d8c67f1085 0x19f4507467b8cf6 0x19fe33c8cd88cfb 0x11c239bc5a90ce1) (w 0x87413044718862 0xf8616e83e084c3 0x1d23a5c0191c0d 0x6458e40758c7a))))) (q (q (q (q (w 0x102633c84088ea3 0x3702046c24b0119 0xb7c1f046798d06 0x1a0e00c8d8487c3) (w 0x2f623a9c0191c21 0x7a42d947578382 0x11de23b85f88ebf 0x33fa0b9c2eb02e5)) (q (w 0x34471345f98102 0x270c6e885188ec3 0x1d9e15f8bca8ecb 0x85a3bac3371cf5) (w 0x24ea10bc6b90da6 0x2cec4f246b983c2 0x350c56683d3083e 0x5de0bb87e887a7))) (q (q (w 0x226c6e183d70fad 0x217430d829a8da7 0x326c47f429b90ae 0x1a5c0fb47779136) (w 0x1e0e13381668f03 0x17423c2c5b5146d 0x168402985d51b6a 0xb2c56445a197da)) (q (w 0x1400380848f13 0x1e3e63988548f17 0x29ea11fc255047d 0x19e443a45a18b42) (w 0x1e4e724813c8f23 0x20543df84f31001 0x1fb2279c0191032 0x12ac41c47bd8186)))) (q (q (q (w 0x1f5e00c8dfa8f83 0x10e23e0c7c11055 0x398410647d985d6 0x127c5f084a28fc7) (w 0x14ec19386b29023 0x2bfc0ff8ae9073e 0x23246a7859f07ca 0x2c8a414c37f12f2)) (q (w 0x22d4391883588c6 0xdac2cc483f8032 0x196c0c981db04b2 0x1e8c320864517f6) (w 0x210e25585fd0f2a 0xd8c01f838113f9 0x123443c80a10026 0x238c3d6843b0916))) (q (q (w 0x116c25583f10e36 0x210c68386408027 0x17f400987950f46 0x1eba009c45b0956) (w 0x17f425580130ae2 0x1534599401387e2 0x20543cb84470c82 0x195400c87b70ae2)) (q (w 0x156a1c0c56f0bfa 0xbac3ac88930f2a 0xda425782d90df2 0x17f41d188210702) (w 0x206c18982e307e2 0x4e00c883f0026 0x9d42ac876702bd 0x1be421d86410dae))))))))) (q (q (q (q (q (q (q (q (w 0x96439187950f46 0x81c4768369095e 0x19ec0ef88b51126 0xfc42fe80190026) (w 0x4e231883f0626 0x190432d85bb14fd 0x17f444987950f46 0x76c2cc42758626)) (q (w 0x197c12d81930b76 0x107432086450cb6 0xb5c2fe87950f46 0x96e1f882751126) (w 0x190457b85350a4d 0x1be43a388930f2a 0x118c12d8369095e 0xfc441f83130026))) (q (q (w 0x26ca009c5fd0032 0x1de41a8811711de 0x11b414686c884b7 0x9d62ca859708ce) (w 0x9d420484af11ad 0x20642fe88a3198e 0x224c3d187950ee6 0xa36412854f0032)) (q (w 0x206431c82250fd9 0x89452d8816844b 0x209c28c84df0fa6 0x22d434b8819051a) (w 0x11cc28c42258032 0x55c44d428d8d66 0xb5e06387f682af 0xe060b4817102a9)))) (q (q (q (w 0x1076212888116d1 0x2052233c0d1102d 0x1c1a236c821075a 0x30bc16b4473843a) (w 0x10e621d84391452 0x142c44683a91a05 0x2a9439b82e0891b 0x156608588ca8a6b)) (q (w 0x189225fc36d097d 0xf821edc4dd07b6 0x269c1e783d507be 0x24121eaca551912) (w 0x18d440b43e1900a 0x2c8c070843e89bb 0x2d54412455b87e2 0x15c600c8821103a))) (q (q (w 0xcf4245891d08c1 0x165e00c8e708b2b 0x1f4a2cccc2d1045 0x6457b45bb96e2) (w 0x1ecc46d838e8c4b 0x1b2619e838a8cbf 0x2ff236bc2eb1985 0x16ac4de47078b16)) (q (w 0x643d083608e37 0x1fbc52287ba86c3 0x282445a80d10d2e 0x1e5e0d787a68e6f) (w 0x1fa23d6cc7d0fd1 0x26742bb483f9966 0x206440f833d0f66 0x18dc08d48438032))))) (q (q (q (q (w 0xabc1168af10bf6 0x2c14164867103c2 0x219e08a811290bb 0x1252447c62d181d) (w 0x59444744958c5a 0x1dfc365488f8592 0xabc116863908c2 0x132424a888f03c2)) (q (w 0x21320f0c2c910ba 0x214c427883b0dae 0x18cc31b81e0892b 0x3184637851e83c3) (w 0x1c7638e89a690bb 0x39fa37fc6ff0a6d 0x1e4442f488f84da 0x18a45164791906e))) (q (q (w 0x15da23cc47908f6 0x14e21b5c36306d6 0x157a0c5c1930316 0x1df404b447b85be) (w 0x22c2e3455f85c2 0x3532045c31f0642 0x54c64f431f89c2 0xc8661887f882a7)) (q (w 0x22c2270c45b1135 0x397417045c7835e 0x360c400489f962e 0x222c13d88a780be) (w 0x19dc35a86e5118a 0x13f47048df30032 0x402454c7ed0186 0x9ec57d800f006e)))) (q (q (q (w 0x1b94462813b013a 0x19143ce86b50d4a 0x232441385fd0e5a 0x11ac00c888d0746) (w 0x27606184fd1c12 0x231413d8afb114d 0x191606186b50dca 0x31a43df8b9d163d)) (q (w 0x208423688bb06a2 0xe8c252854d013a 0x1e74446850b0c8e 0x22a440c86450e82) (w 0x1fb4412846b0032 0x27627e8e091be6 0x3c035831d0835 0x4ec07280e304f6))) (q (q (w 0x1ad435286e5118a 0x2234285836906ba 0x13f4704846b0032 0x2743f487d70186) (w 0x2766f987ed104a 0xe3a071c9cb0b0d 0x305c32f40e58e1a 0x37cc13d431d8032)) (q (w 0xeac51a81cc8837 0x1b140db41cd871e 0x3e45bf80fb0757 0x1b3c4838e5303a2) (w 0x197e31987ec8c8b 0x2c06280190c8a 0x1fa440b805f0ade 0x191640c862f103a)))))) (q (q (q (q (q (w 0x34411381cd10f9 0x205439386330fda 0x191403c80810f7e 0x2c00c805f102e) (w 0x18c440c862f103a 0xd44168849e839b 0x96c40d87790746 0x11743c942d18032)) (q (w 0x18c440b82d101ce 0x96c3bc881b0746 0x734010801900be 0x17c22e892a8c8b) (w 0x18bc3188727102e 0xcdc18e46a58c8a 0x18c402f84a30f27 0x640e487d88f3b))) (q (q (w 0x39c27c865e8393 0x20740e483e70f3a 0x282a0e4c631102e 0xcd448a854d0d7a) (w 0xe8c1b18319139e 0x236c19b887d0936 0x1abc358870b0e9a 0x103c3ce813f01ce)) (q (w 0x176c02f83e7086a 0x207440b80170ade 0x1a940e484511036 0x191440a86310e4e) (w 0x5e010862f039a 0x5c0e4c0930cbd 0x205c02f86450e4e 0x37f200bc62f0c62)))) (q (q (q (w 0x1c240a043358996 0x1c9439086b511b6 0x146c22880c5087a 0x96c40a8727066a) (w 0x38240a1862f102e 0x840e68631002e 0x414004401780be 0x22fc5bd4105808e)) (q (w 0x205402f831c839b 0x4142518337138a 0x29441de425b802e 0x21f43ec83a50a0a) (w 0x22d435a870d0e46 0x6402f88150cee 0x97a19ac81b006a 0x226447f87a3076a))) (q (q (w 0x24c3f680751126 0x16142c482d105c6 0xcd403b87bf17ee 0x1354188881b104e) (w 0x310c59384a50996 0x101c00480490096 0x17c082825b07ce 0x10c400b80190bb6)) (q (w 0xb8c0e441058a66 0x17c03b8c6d05a2 0x12c25183e7020a 0x1f4c0768e728393) (w 0x1fb46fe809284b7 0x1c9c12d88010492 0x12c25183e70392 0x14cc218805f0092))))) (q (q (q (q (w 0x1e4c40a4093820a 0x2420389c50946 0x10c400b805f0126 0x6432740938a66) (w 0x17c6fe88010393 0x11c004810d0fa6 0x53c00b81050126 0x41631888168127)) (q (w 0x2a7c53d40938126 0x18e43de414f8b3e 0x18e43f681710836 0x18d440e86770dca) (w 0x1efa12dc62b0032 0x297c40c414b8296 0x222c02f80e704bf 0x20040688b2d0276))) (q (q (w 0x55e1d7815685a3 0x206c00c8e09009d 0x1ec1cf83a3079e 0x1c8c49043358012) (w 0x31a440c83f1116a 0x15da1dac01906c7 0x22744ce853712d6 0x106e00c85250f66)) (q (w 0xcdc20d8363103d 0x205c00c83d1143a 0xd8e03d881d1046 0x1ee411807b0769) (w 0xe8c1e78af51035 0xb8c40b801900f6 0x22745138e6a80f7 0x1ec40f85250f66)))) (q (q (q (w 0xc1440e83631042 0x2400c833505c6 0x1ee3198823102e 0x124219ac54d1109) (w 0x206419b83f101f6 0xd8e4008a1106a2 0xf3440d8bf7009d 0x2082027c3a30032)) (q (w 0x6bc50e804f1112 0x23e440f88010f7e 0x1fa21dac0190f66 0xed61da841b96c2) (w 0x18cc31b8e651045 0x6440081af04de 0xed420d881f066e 0x1ad454243b58012))) (q (q (w 0x106e3df80190cee 0x106c07380fb04bd 0xed440080090102 0x106e4c48dc484bf) (w 0xe8c182862d0ae1 0x124419b8a1d0742 0x1cbc319882307e2 0x7ac44988b50ee6)) (q (w 0x200440c80fb0032 0xcdc0278a1c8a0b 0x6445a872f0922 0x208c1f8880101f6) (w 0x20643f485050c66 0x26243d08362809f 0x106c02780171046 0x2400c83b504be))))))) (q (q (q (q (q (q (w 0xfc453c87be802f 0x18cc4118e6b00be 0x19cc36d8224809f 0xe8c40d8589104e) (w 0x15c44bb8a070026 0x20840f5862d104a 0x208c40c87bf102e 0x6440e88930ee6)) (q (w 0xc6416c40138c66 0x122c59189c10962 0x20a419b82e3104e 0xfc41d18a1d073e) (w 0x6445a872f0e46 0x20920f5c5b706fe 0xe7c31682e3106a 0x18cc411881b079a))) (q (q (w 0x2fdc609888c844b 0x10340f5822509fa 0x4c4db8ae905c2 0x224c45a87390e46) (w 0x208c02786370a5e 0x2400c87e90c66 0x4e40c881700f6 0x4f2027c0811cbd)) (q (w 0x42c63680650f02 0xd44319881101ce 0x2402787e90026 0x205c03d80170f7e) (w 0x42c636802a8027 0x231a027c7bf01ce 0x2244285816d0c06 0x1ce449f8437086a)))) (q (q (q (w 0x12941fa80191126 0x2fdc2658c6c82db 0x1274032848102da 0x358c1f381a90362) (w 0x8b419b85eb0236 0x1efc027895d1022 0x1ebc3bf81f70d2e 0x18dc40e85250032)) (q (w 0x5c3f486331046 0x4c40f881700f6 0x2940658140809f 0x95c03284f50002) (w 0x1b2c40c83f115ee 0x18dc40e8525009e 0x1ebc34b872f0efe 0x1fa4319882303ee))) (q (q (w 0x24005801904e6 0x1ec00b82930f7e 0x13e009881f102e 0x39c4252865713b9) (w 0x42bc80a50b12 0x358c3d98343133a 0x208c2ef8637103a 0x2c40b801904e6)) (q (w 0x17ec40c881f0526 0x361c0d2863304ae 0x444365416d82fa 0x640b686330c6e) (w 0x18dc214881c8223 0x44440f80191046 0x2064319882307e2 0x39c5424111902e))))) (q (q (q (q (w 0x22d419b86971022 0x208c31b881d1ac6 0x361c0d281110c66 0x4c40f804f02fa) (w 0x2403d87bf002e 0x14009c019102e 0x226c67d40178006 0x1c8c21d404f916a)) (q (w 0xa04319825080f7 0x5b60018b608223 0x7ae001807f1bd1 0x8965bd8bc3171d) (w 0x32a2128c16313bd 0x18d43f8425f84f2 0xb660ac83d484f3 0x97a102c2050fd1))) (q (q (w 0x116c396425f8382 0x131c6a289ce8687 0x16946e243639a6a 0x24fc4ce8b2e876b) (w 0x6444943d58f66 0x4ce09988d28837 0x1242214ce3d0a39 0x1cbc07a8a090146)) (q (w 0x116c21e4437916a 0x87417e44c785d6 0x22ba17ec56302f6 0x282200ec023003a) (w 0xa2c13d40238032 0x14161d683d689eb 0x260a2b1c4630cc9 0x274428f45859a5a)))) (q (q (q (w 0x11670580448c5f 0x18ce5578c3f0ba9 0x19160dc81e10dd5 0x88e1f980cb0445) (w 0x1461d08051129d 0x5fe0be817f00e9 0x15161058545073d 0x175a022c0451a9d)) (q (w 0x60466745458a8a 0x174c29f85828c9f 0x172e2e58d2e8a7f 0x27a232fc4630c7d) (w 0xfbc2f54665866e 0x1dac34286f70466 0x16f42ce876f0ed2 0xec00881d90322))) (q (q (w 0x32640fd8bd5062e 0x1ecc44e86770da2 0x9bc1b387af0efe 0x17f40ef41fb8a4a) (w 0x8ce318882283bf 0x146a137c2271855 0xfbe0a18dfd09be 0x24522dec5251c09)) (q (w 0x20da253c4a70952 0x214a254c7cb00ce 0x10f421f83f108c6 0x19ce0638cac8c63) (w 0x2c605885ef1779 0x17be0988e0f15a9 0x132434883d30261 0x19de19b83a087a7)))))) (q (q (q (q (q (w 0x4ca348c4c90939 0xf341ce4133879a 0x41608288228d4b 0x15ac19383c91b3d) (w 0x15ae2ed8c0e864f 0xaee15d8231053d 0x2f441a881ff1105 0x1af60338d328d63)) (q (w 0x289236dc0bd089d 0xdcc223437d86fa 0x1bde3c08734888f 0x15dc3db865715ed) (w 0x6419e87b3133a 0x395c4d181668e13 0x208a0e0c1c1170a 0x77c410470b967e))) (q (q (w 0xd5a0efc827103e 0x1fa21abc01900e6 0x17f457b472198f2 0x88a396c01907e2) (w 0xee4410422381ea 0x1da653a838a8773 0x124a0ddc2190375 0x64284823703e6)) (q (w 0xc8c4cb88fe8927 0x208a3b5c01908d6 0x18544114245848a 0x184e30988228c2b) (w 0x14c23c0c8bf1045 0x17dc41145318bb6 0x17c62f888228bef 0x93a2f9c5f31045)))) (q (q (q (w 0x64446424f8bb6 0x142e00c850a8f27 0x191a308c6111045 0x6432046478032) (w 0x190e00c86428c83 0x208a1ffc3ff1045 0x17d44114407880e 0x171600c85c48beb)) (q (w 0x196a2e0c0190b81 0x64330465b8032 0x170e00c85c28cc3 0x143232ec0190cb9) (w 0x176c31d450d8032 0x92e12588228c77 0x26d2201c4031045 0x176c297479d8bb6))) (q (q (w 0x1e862ed898e8a5f 0x23fa2b9c0190ae5 0x6450d47af8032 0x1ede51d88228f67) (w 0x208a3a2c0190e89 0x176c54c47298e52 0x1eae00c87aa8f7b 0x182a3d8c0190f61)) (q (w 0x6450c460b8032 0x20a62ed8ade8f97 0x208a41ac5db1595 0x643da48859662) (w 0x22262ed8b128f6b 0x2f32445c0191135 0x176c205488d8bb6 0x224600c88908817))))) (q (q (q (q (w 0x2262449cbab1045 0x176c30f48998032 0x21ce2ed88728c3f 0x144a44ac0191129) (w 0x176c31045138bb6 0x1b9e00c86e68c43 0x2c6244dc01917e5 0x342c41148a78bb6)) (q (w 0x22d600c8d629153 0x241a45cc01917a9 0x6453f48bd8032 0x13ee00c84fa917f) (w 0x1e9a462c0191b2d 0x644f747a78032 0x13ae00c84ea9193 0x532465c0191b7d))) (q (q (w 0x176c4a5414d8032 0x234600c8d38919b 0x16c246bc0191685 0x176c56e45b18bb6) (w 0x228600c88a091bb 0x1d421a7c5db069d 0x6405947518bb6 0x239e2ed8d668167)) (q (w 0xdea45bc019116d 0x176c268437b8bb6 0x239600c88e489a3 0x208a367c0190d9d) (w 0x644af48e99822 0x4be2ed812e91e3 0x208a479c0191c85 0x176c21042498492)))) (q (q (q (w 0x1b362ed86cc8843 0x2ef2017c019005d 0x6428448ff8bb6 0xa8600c82a08a13) (w 0xf8a2d6c0190b59 0x6410443e38032 0xca600c83288413 0x8a2046c08d1045)) (q (w 0x176c59242298032 0xf0e00c83c29203 0x188a37ac0190de9 0x176c2d746238032) (w 0x240e00c8e528b5f 0x208a365c5db0d95 0x176c30b47658eca 0x46e2ed811a8c2f))) (q (q (w 0x1b72369c0190da5 0x176c56046dd8bb6 0x109e2ed8426920b 0xa6e00c85db0535) (w 0x81a3bbc0190eed 0x11dc41142078032 0x1d9e00c876688ef 0x2042375c5db0dd5)) (q (w 0x6439b48118bb6 0xd862ed83608e6f 0x396a3c4c7891045 0x6419149078032) (w 0x194600c86508647 0x22a246c0190919 0xc7c411408b8032 0x1e5e00c8796863f)))))))) (q (q (q (q (q (q (w 0x208a049c0931045 0x176c6e541cd839a 0xa8e2ed82a29047 0x13a0abc01902ad) (w 0xf52027c0190bb6 0x6421b43d58032 0x19162ed8644886f 0x7ea270c01909c1)) (q (w 0x6413741fb8032 0x6600c822684df 0x19ca113c5db08ad 0x12dc40c44578bb6) (w 0x5840d144b7903a 0x224c68482b28347 0x20541d788988bb7 0x19bc2d4861c8ce7))) (q (q (w 0x8a43f745a98ce2 0x130c2928d0c8453 0x19be41788310c3b 0x224e425845b10a5) (w 0x1fe22efc5df0cb9 0x153c64c42298452 0x202c6db87ea9213 0x8dc08d490b901a)) (q (w 0x36dc3f649118fda 0x241a48bc81d103e 0x11bc4594907846e 0x11f626d847c88df) (w 0x8a256c4ad0f5d 0x107c41a49198fe2 0x39c011491f8936 0x1bb425f865c9243)))) (q (q (q (w 0x1c7c3d844bf8bfa 0x25a492cb511247 0x1fc404a4097843e 0x24ae0ac8d209253) (w 0x146a497c05f1251 0x116c412451b97ca 0x24c627e81510f5e 0x209440d845b0f5d)) (q (w 0x1354252822102a2 0x16ac40b8aaf0992 0x140249ac233121a 0x19c40f1893986ea) (w 0x24d671185ab126a 0x24ee58681e31a59 0x24fe44c83a317d5 0x8643f480691179))) (q (q (w 0x1f143198069841e 0x24fc42b805b15d6 0x243433384cd025a 0x16ac25284c91276) (w 0x1144285881a8ccf 0x1ce425284c90cce 0xf7458146678836 0xf740a8866687bb)) (q (w 0x13242d5890d0aca 0x1282333c62909aa 0x8dc46885e901ce 0x17ec5da836f1002) (w 0x159454787b1129a 0x32ec2d586710572 0x174c3338b05126a 0x16ac333867103c6))))) (q (q (q (q (w 0x1f4c07688d086df 0xdbc30f82cf0572 0x187c1648801126a 0x20621b7c93506de) (w 0x2bec371872316a2 0x205c4008847018e 0x12860a1813106de 0xcbc2ec81e30c3d)) (q (w 0x2204212847d05c2 0x12843d08b050b56 0xb242b5432f82ca 0x16ac197842582ca) (w 0x2fdc1108938865f 0x11443d5447d865e 0x11f441286950a3e 0x16ac33685fb0c22))) (q (q (w 0x34aa23ec32f0286 0x78c0a985ab0f6e 0xcbe197847d059e 0x50c2f782cf02a5) (w 0x54c30f823282a7 0x2d8a0a9c9c7065e 0xcbe0a18d351236 0x3fa1eec56507b9)) (q (w 0xf762d583dd154a 0x54e0a9832f1c11 0xcbe16785ab1aa5 0x16e07f805b1549) (w 0xf7436480670f89 0x226446d884b10b2 0x1664297814f0986 0xdfc25282cf0b56)))) (q (q (q (w 0x16c1d18629025a 0x3fc197815306de 0x1ebc38f845680b7 0x114457688170f62) (w 0x3fc25284e300b6 0xdbc2d58599065e 0x207202dc2cf02a6 0x19445e40ff8b8e)) (q (w 0x137c3b5881a865f 0x54c16785ab0ce2 0x1efa02dc05b104a 0x227426142cf8ce6) (w 0x5840dc872a87bb 0x29ec1bf853a82c3 0x69446640b98172 0x174222bc81f1962))) (q (q (w 0x153422b812d1102 0x149405487e9122e 0x200440f82c90ce2 0x59413980b91032) (w 0x1ec43a6852f0b56 0x2a61b784c3133a 0x2e62d584251001 0x2a605c80a91039)) (q (w 0x25e433685fb1221 0x142446881a50572 0x16ac139881901e2 0x1f4c054852f06de) (w 0x18a430f40a980b6 0xae467389ac8173 0x1a64054805b0172 0x1094400836f06ba)))))) (q (q (q (q (q (w 0x2a62d580a90c52 0x2e60548e231272 0x16641bb83750d65 0x10ac27280a91656) (w 0x78c338836f0cda 0x2e602d85ab0172 0x3c61198931102d 0x2e4711832b0a01)) (q (w 0x18c4fe41658152 0x1a40d68055046a 0x48414f848f117a 0x20743df80ff1162) (w 0x247440c87d319ce 0x118436886a90d32 0x16c0a9836f06ba 0x1fa4110820f094a))) (q (q (w 0x23d202ac1650432 0x1a5405c80550e36 0x2a405c85ab0f6e 0x19c40f18d2a80ab) (w 0x2e42d587b700aa 0x2a7432140558152 0x17ec3d8879900c7 0x15440082c90cda)) (q (w 0x2e42d587b70d2a 0x2a471189c70152 0x1560548e23104a 0x1ec43cc80631049) (w 0x19b421586950bf6 0x15415c85990ce2 0x16644e380a90b56 0x16ac02a82b90152)))) (q (q (q (w 0x206c25280f080c7 0x13941bb85d50442 0xdbc031866d0856 0xae42cc805b0ce2) (w 0x15605485ab00aa 0x7e202dc4931205 0x3494345816b0426 0x126409f4063826e)) (q (w 0x2a618d819680d3 0x2205cc1e70fe9 0x26e442f40f18c9e 0x4860ee81f681ff) (w 0x20643e984b30f49 0x77c4124153904e 0x65e4ea882682cb 0x81a018c4b30061))) (q (q (w 0xfc446885970cb2 0x162c30e41ad846e 0x79e2658c5e83bb 0xcba0b6c16d00e9) (w 0x30c04a41f9842a 0x17c05e8e4e846b 0xc6e1d185c4853f 0x4a195c39b0a31)) (q (w 0x112c06b844b015e 0xcbe424887a81af 0xdbe40d84e11049 0x14320cbc1971001) (w 0x3621bbc7c50f9a 0x129444c40d781ae 0xff408b832a81b3 0x35e22580d68657))))) (q (q (w 0x171a1cdc65f1049 0x215c404885b042a 0x1b443fa88590f8a 0x13d2212c35d1132) (w 0x68c36a4457818e 0x9e613c80228347 0x103c0538a5907f5 0x1c417583e30242)) (w 0xfee04a8023006e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(9,963884131992879242),(11,117661637206151),(12,335),(13,1053970420540760265),(14,1058448728514551943),(17,2147696662),(21,1288055334098911249),(23,747786514375157185341655736334),(24,104576695600647841765367834),(33,1139547611097399503),(34,1139543212648005808),(39,554663031952743786333545431062),(40,8634058125027579355278),(41,8707921672962785812686),(42,139104395567159),(45,4243016879570935824406),(46,2515296122368783587787465577086982),(49,6125567491376331656752387993034762),(52,3247018815222586720270),(58,1035928528602734689),(61,1932092624492707862),(69,279801350429790208583092281358),(70,9150571451694414192754),(71,66498631664601462463430801),(73,129207314276466),(74,2147663886),(75,9187564030580252598417),(77,119860794843279),(78,1117021912418902113),(84,13208332681419567013961),(85,109412029908202684592807978),(88,134702389682331),(89,9150666050926625734753),(92,76170591596771825752129568),(93,12214525975),(105,1116992771199787031),(107,14161666199),(108,121502545084448),(109,13577312604388663763017),(110,103367400792108542871592982),(111,15975281232182994149390),(113,129207046324394),(114,1932087675817869326),(116,224852074258438),(117,990912328102273181),(120,71032915140390865211629706),(126,11437499272096353927190),(127,9298276029017134923869),(128,27202970889757340920266758),(130,933974),(136,56221839838157080735432850),(138,1035945575932190859),(139,123709286916303),(140,157240564908046),(141,1053968764427460658),(143,1414190210337841178),(144,47834259308566),(145,1058448727910498350),(150,1139547611097399374),(151,9335169526510873321587),(152,1139543211977146528),(153,1085491219147391136),(157,157232310468630),(158,157232310468622),(159,157232310435854),(160,157231907782670),(163,9335174032310597853400),(164,1058470171944280203),(165,1179681),(166,6510305367),(167,76473450479738995382894798),(168,123155772473377),(169,9298140883638408863804),(170,93469629595694),(171,53332220174353),(175,222104838832168),(176,8486344547104082747565),(178,9298276037814301646908),(182,579425459257975626493840007265),(183,13208413748962376736809),(185,31133049957884130555592721),(187,100616656707630),(191,824254950284402785),(193,467997858884264306003884032134),(195,1117019163707097185),(197,1612345298024603689),(202,1499250),(203,138550948626493),(207,188024609235026),(209,623996742093032377855052742828),(214,37783175023969513712836634),(221,1085496714558021798),(222,1085496717980688557),(224,1058448728514576526),(226,1058470170803527819),(227,76473450488742895968469198),(228,32437740740622),(229,933942),(230,71031291772857637833588850),(231,9298240006267967193133),(238,4612203994514123972650),(239,9298240005711164497980),(240,1139534413333717165),(243,1013430326775996573),(245,8486434621845811880075),(251,428),(252,508963386433069073),(253,2515303550009019421672902249234470),(258,96768433111086),(259,63779392602162),(260,4612203991214515216463),(267,4132304886632550826000),(273,104584702257691367991533587),(274,76170997447705630625464474),(275,626472622134709627167687671923),(276,70729761325728686972256298),(281,1761394),(282,3691249678),(287,34456525938062699905761286),(290,102816485367922),(292,842273747041992818),(293,102816350888050),(294,12987070831177367224352),(295,819754100241612915),(296,131953543487632),(301,1761327),(303,9298240006267967332527),(304,72846304045474638944657577),(307,139102986346675),(309,76171219020335034714685615),(311,481935193277063238),(314,4612231016112022298681),(316,127005807083546),(326,614091105974079552172769075408),(333,70730646958599258543751206),(335,157240565883023),(336,264937304471315608136763785234),(337,950359589014364275),(342,12987016787981905428497),(349,11585073224685896048666),(350,14020088512500382261301),(359,927820694585835552),(360,86446867004508012766748704),(363,1035927976699158551),(364,123709487816849),(370,104576326593708772664172570),(372,1040445325121503367),(374,238053864243226),(378,30830486416546749686562822),(379,827042477460455760500823244872),(382,8892371099300633370793),(383,8560329705973458714759),(388,1139540460647653546),(389,1035945026109628550),(391,9335137998015013806255),(397,1657439569421631536),(398,1035945567341592590),(399,1139527816330846322),(400,8634112154473641828406),(401,66528238829623),(403,614091105900306089425457766568),(404,50029926785038),(405,557139214337006854426701906062),(407,9298276029016866521177),(410,1612416773058781282),(417,106390084357094681826557981),(419,32039633624114613744893962),(420,56831271429371022594851252093598687308),(422,15090724712026558668814),(423,8670987648570161209459),(427,43433863675930),(428,995415378242396298),(430,432),(432,8634058124472252817434),(433,1121528813467689120),(434,1630361895557636173),(437,1630361895557537869),(439,1117015858729320480),(440,579425459774628592790428836040),(442,1892466),(443,871585958248666644077842006032),(444,7018293144695921571928420030791706),(445,1067473522573025395),(446,4888647568789136306613495990444237),(448,765690008891220007),(452,1504246261309063238),(453,1504246261309063182),(454,1504246261309030414),(455,1504245711217672206),(458,157239759601690),(461,136345280888854),(467,13577366650333038239821),(469,14905446625006609326090),(474,8670987648569691291822),(476,13208949747138566045766),(478,1837521980254511180),(479,29017319088589939268976656),(480,27506272499037494252404765),(481,3948067152569081397327),(482,1058459725644046478),(483,8892344074404871397580),(489,1139543211977171104),(490,62871780058454819286024214),(491,563003285104230429),(493,1121520013012082833),(494,359),(496,616566985831266862540575596744),(497,463919145969901590),(498,1139543212648169641),(501,34759827421229969580310534),(503,139103322177569),(509,34458186293667916167774230),(511,120410819158130),(513,986406529451376754),(515,120410684416114),(516,563016481593196636),(517,121510196109427),(524,9335137998013403193519),(525,413),(526,1085495068377948360),(528,579422134970316159343226077299),(530,326709956828486495913371982854049432461344),(531,76473598008652290116026483),(532,1085491219214500000),(535,842273747042099354),(539,50032745381907),(540,103371644007166285533864018),(541,1540279456911474710),(542,1540279456911376406),(543,1540278906820018198),(544,128650578813027),(547,8892398120348642025670),(555,1396182410777255974),(560,416),(563,14361747479),(566,131955220553809),(567,4464630029828476895258),(568,103371201177185291808202822),(569,1121528812326477993),(571,68312389427989571186147442),(572,9187537018329411272911),(573,9187564045424532250829),(578,130307833176253),(581,1558296054712647754),(582,123323420671523352985853984),(583,1558296054712582170),(584,1558295504352788506),(586,59487983428382150590640564383324520527),(595,1747449987975569480),(596,1117005966950203407),(598,436899197539844125),(603,109416273159295822887477290),(605,1837521980522823709),(607,63140865400600210088290008187105935388),(609,424),(611,103367622153040725921095702),(616,9335169526510470668403),(617,121510733349021),(619,58830449360938),(622,1892438),(624,544988887064903712),(628,132503030833198),(629,7140032177226189398194071995605024),(630,12987052816778052313120),(631,563003285842821152),(632,13651153631026661310514),(633,981897980947857440),(635,1288077327485755424),(636,3247018808627060539418),(637,43433863675926),(642,4612194978516896579613),(643,544988887400505424),(645,1585320401323098144),(646,1585320401323032608),(647,1085481321395208337),(649,616564265563687257995042103411),(651,28723617905),(653,1013428677307007133),(661,1085494515534741673),(663,15436898419),(664,15705333875),(666,9335137985368885264541),(669,9335174030111171772494),(670,846853145309220564801958363154),(671,72846488553457116522037415),(674,72845455409661261185933454),(684,1013430325232271517),(685,12618090910408099020857),(686,891425031574052344718489354278),(687,9187564032779678744752),(689,1540297598853234743),(696,13577920662914648899632),(697,37782916774058281973399612),(702,1058470171138973835),(706,76473561187229983072297136),(714,481935743771099215),(715,517964540790104090),(717,61147003124512628533347499552801423432),(720,76473450479738995181469876),(722,1058470171944542347),(724,9335137989766931775669),(726,50031738937376),(727,72544293987523164351414387),(728,931007081019907730488117035064),(732,1058466322848489614),(733,856721306092959519071632285755),(734,896306371617738378730550288463),(735,136905037275306),(736,1657386792527921232),(737,1657386792527921200),(738,1657386792527724592),(740,132505983983792),(741,72846525437937515333279914),(749,6936818041062712983666),(750,71031291808897980798419078),(751,114852565067381536404766771),(758,72844680538322124993282214),(760,15235440754),(761,15235178610),(762,14161436786),(763,124808731189362),(764,932341891634372743),(771,37783396502006285545832488),(772,119857237205085),(773,931043344219167655751412547668),(774,921139219441970303187357696050),(775,4612194984015663063088),(777,139104664068210),(778,134704470073458),(779,7505070978810781986970028349177906),(781,8634112177563386011744),(782,517973337956999210),(784,626472622134709627167352127603),(785,66194370657973198062354454),(786,63779392733266),(787,119859452018715),(791,8302030243050049241230),(792,103372308143959300899389462),(793,1139543212715114672),(797,1117019165787865203),(799,48384350666774),(800,1693419988130267224),(801,1693419988130267192),(802,9335065914029274144883),(803,1693419987324829752),(804,74962293205220159091564751),(808,50031738748942),(813,1711436585663037532),(814,1711436585663037500),(816,1711436585126035516),(818,7505387883296789250697935456788507),(823,70730646877534465519370282),(825,927794855726546961),(826,70730204160208885702017159),(827,113812742193227),(828,508960090113040416),(829,563013732679901276),(830,563003285641101341),(831,309521584070576447957808676896),(832,15200626076826045120544),(833,113261374865430),(834,213856219643910),(835,8486466158039661658246),(836,1085481322938507406),(838,222652312666118),(839,224851335921670),(840,1139534415481421978),(841,3099395317538511470598),(842,132506252378321),(843,3514655),(844,3547451),(845,1117016417008984224),(846,3350797),(847,936862535235526801),(848,3514641),(849,1135043453861503065),(850,1085491219147604110),(851,932341891634348167),(853,3383583),(856,71032730817082912069263535),(857,9150670557827942711496),(858,3547423),(859,12618523262569463603279),(860,74962293182675219765354664),(861,220455571390504),(862,12322934004626561294353),(863,3187015),(864,990912328437547147),(865,3186987),(867,3350827),(869,111834272426527470155358258),(870,6936818046562150465651),(871,463901001343385614),(872,3547439),(873,9298122869238288482336),(874,623996742093032377854448730280),(875,886401642377635721902182555727),(876,168780672630856),(877,972895731106496535),(878,9335038907277064642675),(879,8080525187430506422427),(882,3547447),(883,32989308665882),(884,1085481319381712967),(885,9334894774494520754291),(886,14020088512500852293692),(887,8892344070006086434985),(888,113643491678320666228826199),(889,8080642292017880490119),(890,12987052816778924843040),(891,47832447057946),(892,222656742391880),(893,224306009833544),(894,3285347),(895,7261360160768925175141195976376392),(897,921139219441970303187357958226),(899,13577366650333239771216),(900,37783175096033157212422223),(901,842266599142613106),(902,3514703),(903,1139531114798792861),(904,1085487920612253835),(905,27506272503542194532073478),(906,3318099),(908,3318109),(910,8892389116998886039767),(911,3449175),(912,569514684466392648589430013998),(913,3514711),(915,126458200178759),(916,9335133493865563725938),(918,4612231017210795745367),(919,3514715),(920,8634062628076712550547),(921,1117025214175879373),(922,1288077325875019802),(923,7600878292671192629274),(925,3121505),(926,34155991763778151360233489),(927,986403780672577675),(929,563003285842886688),(930,48384350666807),(933,136351656067094),(934,3449191),(935,12987016787981636993041),(936,1053968764359983142),(937,1035941176207073322),(939,76170997623352613364146330),(942,103916265373864),(943,1135037413930401981),(944,12618036865013211848759),(945,134702725243050),(946,76473192180282668304949362),(947,14020088509751536082989),(948,6774550139004043850762386988482574),(949,9334899244553942261792),(951,37480832969660159670714408),(952,1824024375511933004),(954,1504317188130594886),(955,76169927396920719559032864),(956,1058466322915647686),(958,132505379938511),(959,3416435),(960,842271545871089778),(961,1139531664017686696),(962,623994324019996184319509495980),(964,9334894770645156020338),(965,113259563843727),(967,9298212975317508284491),(968,74962256262181963698995232),(969,1585320401054597152),(971,481918149437284378),(973,1040449725315760270),(974,1103499570611110003),(975,623996742093032377856596467912),(978,563016481593065532),(979,32989308600346),(982,128104447197230),(983,53332488683552),(984,420),(985,30790016974870),(986,4243215057748501389391),(990,9335169523761758765171),(992,9298140911124588765262),(997,32438948806682),(1003,353),(1004,12618036865563303231567),(1008,131951865233441),(1009,932341341542989970),(1011,1135030266030686301),(1016,14362787863),(1026,75264524637605818181296335),(1032,8080637785666051260531),(1033,13208765039629923311714),(1041,1103484175300837491),(1044,579422437386274564424498511987),(1050,8117553798412569755763),(1055,1058449279075876910),(1057,1053962166820683855),(1058,8053997654),(1059,136354475982937),(1070,9150666052578712027296),(1075,69521278372141445091123346),(1081,9298239943588489093232),(1084,13651153631026661179442),(1086,12322888959833724805134),(1087,12322934001327489499206),(1089,113813011112078),(1090,986399381619105906),(1091,1139544861244612796),(1092,623994324019996184869802205299),(1093,53332220182560),(1094,6899902034917157068915),(1095,139102986379445),(1096,517972787932479526),(1097,9150593986729276547159),(1098,544992735355396134),(1099,132505983885488),(1100,53332488618016),(1101,409871001766641678),(1102,3481959),(1103,1058466323519627468),(1104,66527433523256),(1105,544999334170386520),(1106,1139531116342124698),(1107,8302021239149329752179),(1108,990912327095312498),(1109,911198831170329092483483123760),(1110,842273747646120104),(1111,1058448728514674830),(1112,11142297321521979711530),(1113,157236001505306),(1114,517972787932512298),(1115,50031738748950),(1116,26391433527334),(1117,1585329197751664657),(1118,463901001410535438),(1119,7707625169460437423097580949741640),(1120,1013423728900579470),(1121,13577348635934796931113),(1122,436899196801646618),(1123,121504357154906),(1124,3579060206902842753046),(1125,106394622638968621897580576),(1126,6936818044912748806259),(1127,1139543212648317130),(1128,517946946456313882),(1129,1085491219751624864),(1130,1139513522008596634),(1131,307045703955184262902547415072),(1132,3514721),(1133,3481935),(1134,626472622171535567917967384691),(1135,3449143),(1136,707150362641645626),(1137,3383643),(1138,29319845736440270149992480),(1139,626472622171607639805522198643),(1140,6936818041063652671602),(1141,102814874558598),(1142,563016481593032760),(1143,1013431426891784399),(1144,50583642456090),(1145,12986944727088460570656),(1146,139103322218696),(1147,1139531116141191322),(1148,3481903),(1149,1914056233065955342),(1150,8154019390161777516627),(1151,1103481976277581939),(1152,8117553798412234236019),(1153,1745010702),(1154,6899902032168378056819),(1155,4243233054552609906714),(1156,108203325485551235583762470),(1157,7261682063565781206096727329161263),(1158,139103053766856),(1159,9150593984536427307062),(1160,8634112154473709068347),(1161,3416445),(1162,213310893555784),(1163,108207494967663784778072111),(1164,117659958247450),(1166,3416411),(1167,8117553800061971415155),(1168,10402136086),(1169,343),(1170,517963990832963606),(1171,2744607),(1172,117659958247438),(1173,123709554925713),(1174,9335038907826819940491),(1175,117659959156768),(1177,13208413754460270542886),(1179,1008926173768187931),(1182,12766200861180406939674),(1185,9335151511563211866284),(1187,6369256027706776000641441565368346),(1188,596758434119240261596547211430),(1190,3449203),(1191,8634058125027579117706),(1192,9298244509318241452204),(1193,968388282986643591),(1194,8634062630277010899082),(1196,8486484158686758821927),(1197,102816753819802),(1198,8633918497494601515146),(1200,1918659564040838266886),(1201,32340684347767820887670790),(1202,70730646913613844503167147),(1203,8053899350),(1206,8633913992245169733770),(1207,13208332681418425950255),(1208,129207784136843),(1209,8671010166567827783815),(1210,129207784038539),(1212,1139543212648317098),(1215,1058448728581857422),(1216,139104597278781),(1218,6936818045462168944774),(1219,2040035),(1220,1859767),(1221,1139531116342493384),(1222,986406529451647123),(1225,139100906021032),(1228,990912328639144083),(1230,3481963),(1233,842269349196808334),(1234,96218677321870),(1235,123709622509772),(1236,788221204657979531),(1237,36573880323514957748928556),(1239,3416427),(1240,8633913996085943459883),(1243,1085481323139809415),(1245,1135026960985759776),(1247,1080977166776803345),(1249,1085491220020134095),(1250,1058466323049865370),(1252,136904298930380),(1254,27506161805062804009533446),(1255,123709890977992),(1259,130304208887976),(1261,968388282987135177),(1264,128658296430691),(1266,8634067138824709456076),(1267,1135037413930541228),(1269,13356005721448725102666),(1273,9298244509318241820880),(1274,111829881547431942942285874),(1275,1288061931168702486),(1276,12765709902292852490266),(1277,114363102093451),(1280,1139539913509298381),(1283,13577348635934797389872),(1289,8486488679886492393677),(1291,9298240006267967471818),(1296,8486466158589753508040),(1299,13208413754460270772294),(1300,1540279456911474743),(1303,1558296054712582203),(1304,123709354016928),(1305,891425031574052344718489616454),(1306,27506272503543844001349638),(1311,10551947485560401297437),(1312,100949475365906288218857546),(1314,1288072926284955665),(1316,8634058125577939419334),(1317,9298244509318241714380),(1318,9335151511563212128465),(1319,9335151511563212128460),(1320,15090724729618744590346),(1321,1013430326641533073),(1322,123708816728209),(1326,916142128071627735384957280306),(1327,1058466322848104590),(1328,34759974995184208725999622),(1334,1139531116543705242),(1335,1139544860908806301),(1336,9298240006267967611082),(1337,792729753094414482),(1339,544988887400448032),(1342,200666509836360),(1348,76473745650166570851860680),(1349,120960977616923),(1351,9335174027361318961352),(1353,76171182131347190535807180),(1355,1139543212648267957),(1360,25390357139784014084825098),(1361,25994783138088232987738118),(1362,139103053611165),(1364,940872213253382008009491488797),(1365,1085497266998477000),(1366,132506990485703),(1367,132506990485680),(1369,1504253408134668358),(1370,130305953980587),(1371,37480131907821365445066780),(1372,1085496717980950733),(1373,1499222),(1377,1139543212648243401),(1379,1085497267132694729),(1383,225331384385924658206475477010),(1385,13577366650333038387277),(1387,9298244509318174744777),(1388,120960977158219),(1393,1139544862318362829),(1394,120960977551443),(1395,1540294300318351379),(1397,132505379938449),(1401,1139547609687875765),(1404,1612416773058781222),(1405,11437499272096421175318),(1413,986403230916870298),(1418,8486479672687237652682),(1425,12618090910408166268998),(1427,986399382491603098),(1430,1288077325875019790),(1433,9298244509318241714379),(1434,76171514199766512648708300),(1435,1085485721589465289),(1438,10551947485560669921312),(1440,1666430276136091730),(1442,856757874586225719177231654945),(1443,7261726632733180496448369571192930),(1444,13355924648406880313355),(1445,9298240005718076661856),(1446,8154375214670621786268),(1447,936862535436583047),(1448,12618090910408166268950),(1449,12322934001327489499150),(1453,1117012018962530509),(1454,614088989948012807706455433376),(1468,1085484072322023622),(1469,1058448728716075162),(1470,224854087524358),(1472,123709890822301),(1473,13429788193594314203180),(1474,102816485294234),(1475,1139531114798727325),(1476,1049465718582927530),(1477,792729753027223687),(1478,1085463728873414798),(1479,1058449279075868826),(1481,8892380109248801398926),(1482,932356186829086859),(1483,8486322025257252274310),(1485,896312544523829383),(1486,120960977551507),(1488,1085463728604979342),(1489,120411087610010),(1491,71032730812578761746538634),(1492,1013430876330262673),(1497,103366643761299),(1499,1288079523354746894),(1500,96218677100583),(1501,1139531116342476954),(1506,1135011021960126620),(1507,98416425255046),(1508,986402131404865678),(1511,1135039063399309484),(1515,11437499272096421175334),(1519,100613434908761),(1521,9298244509316563935374),(1523,1049465171377447046),(1524,1035947225669755014),(1526,129207784546474),(1528,4665484109443757495728421985124487),(1530,1135026959375073312),(1531,15033565217),(1535,623989789920938291659305222299),(1536,12987016787981905813536),(1538,13824811023),(1539,164378196393990),(1540,17531121683048928624328710),(1541,846779546095444138),(1545,12281716825),(1546,986399381686542483),(1548,102816753819818),(1549,101716571013289),(1551,6862977020473640075402),(1552,9335169526511208620205),(1553,1139539913509036205),(1554,1117015863359905820),(1563,1139513522210095274),(1564,1058470170803527855),(1565,1053969871657287846),(1566,623994626140594960057253593254),(1567,1139540462124204220),(1570,9150598488137800417440),(1573,12765628834750780792858),(1577,1085491220020134100),(1578,1139544862318485692),(1581,1085491220087267537),(1585,13355929156955920621615),(1586,139104060145757),(1589,8670983144970063831185),(1590,10470162465),(1592,136354474958935),(1597,1085491219280551951),(1599,8634058125027780444298),(1600,9298280541963685331113),(1601,846779546430816403),(1602,9298167934925336166493),(1603,8855364996965891448886),(1604,1013428127618662560),(1607,1080994218401956011),(1608,23575750664013640577925126),(1612,13208386729564038815782),(1614,1053965472469172313),(1616,224308023345251),(1617,4746653365566915461945481910894726),(1621,8671005660219421343883),(1623,990912328974688403),(1624,13355924648408021327914),(1626,981870491076845706),(1627,623996742093032377856395141320),(1631,71032730812568866141888668),(1634,69521536640073127620591777),(1636,500184299868763656465291255862),(1637,1058466323049701515),(1638,8080516178031825715357),(1639,8670811983992216232071),(1640,12618117945200271351830),(1642,120410617364555),(1643,13208413754460270772262),(1645,1085495068646301872),(1646,8080516174183870578843),(1647,1139513522210095258),(1648,111225787635561995961163824),(1649,846779546028318867),(1650,6288116491816483782657345130455062),(1651,119857236893723),(1652,8265123242997524987979),(1653,544988887132012576),(1655,117660226895895),(1657,1085495067438088337),(1658,1396163716999208998),(1659,1819518574713471015),(1663,792729753027199111),(1666,129205167022126),(1668,842269349062525062),(1671,1058466873409659027),(1672,299610809242095478857383075846),(1673,1058466322915647623),(1674,1062978719843835950),(1675,2176950012070290743302),(1676,8892389113150192607367),(1679,132503232192687),(1681,8486515704233438339277),(1682,213858702778378),(1683,792729752825872427),(1686,9335137990317962666160),(1687,8597218666330316988586),(1688,1013430876934668495),(1690,1121528813467697312),(1693,13872496542763753201720),(1695,299598718729367594470465421318),(1696,117581244339748101895807014),(1697,1139534415481405600),(1699,1121520016233693344),(1700,9187491980133442781341),(1701,222654258888719),(1704,1085491220019650705),(1710,8302021240799134081227),(1714,1010267275345448851108805279782),(1716,1085495617529675945),(1719,9187564039927443488925),(1721,1121528812259319953),(1722,1085494517682217105),(1723,96768164479022),(1724,6494001589552519897103),(1725,3288653839),(1726,932341341543014539),(1728,27203745788116975902408719),(1732,1099002567986659442),(1733,824254950418817166),(1736,981902378725490711),(1738,4888640139939974774716667598012592),(1740,119857237680263),(1741,1085481323140030609),(1742,896344759624742151614636867626),(1743,614091105900292572028834799814),(1744,1085468127255675049),(1745,9150670557278186627245),(1746,9298244509318241558704),(1747,9298212975316300472413),(1748,103912171069467),(1750,842273747645841542),(1752,15052930516600733884422),(1753,98967926169768),(1755,108203104088588605979025455),(1756,8670983143871089336523),(1757,1058466322579603590),(1758,1139514621117661341),(1766,9298244509318174343337),(1767,14905478146905801613352),(1770,138548934877277),(1772,1414199006430904349),(1773,9335137998014946705584),(1775,8671005660219421368459),(1776,986391133134340230),(1777,9335065932723656450247),(1779,13356005721448724906026),(1782,1053957225595887754),(1784,1058470171273437386),(1785,16644489273),(1786,8486322008206566809616),(1787,1558296054712647739),(1790,1277985),(1792,8670879544034477555811),(1793,8855419053355559501905),(1796,1835041),(1797,1139543212648112304),(1801,1085463728806281351),(1802,76473708761182573486997692),(1806,96768432914478),(1808,96766553079847),(1809,2039922),(1810,1292580927314640918),(1819,2039894),(1820,1288072926284922897),(1824,1504246261309030447),(1827,1288061931168702478),(1829,28110587807869520008265734),(1830,11142090152090762821673),(1835,1058448728514699406),(1836,1058448728111824942),(1841,79172421165135),(1846,138546586230899),(1854,12765664862997775466522),(1857,9150638968851158327395),(1858,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2536501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a1c6c7690719 0x1a5c044813d023a 0x1bec34e81f70d42 0x10542e2858f0b1a) (w 0x1dea02bc2150116 0x1d3c286805701be 0x48202bc7d7042a 0x17d424e408981a2)) (q (w 0x2b0c629408b8992 0x2a2206fc2dd0992 0x39c4e2411d899a 0x35e05e80d70276) (w 0x5f40a48de10bb9 0x1b407c813c842b 0x124e1618c8288fb 0x12662b789e109ad))) (q (q (w 0x8a250caeb0ba9 0xd8440b44cd8186 0x138e265852086c3 0x2a4c1a88df11a25) (w 0x22bc72b818489cb 0x93e133824e830b 0x10ea27ac46b0f5d 0xdc11f45019c96)) (q (w 0x1cd4596827d19ea 0x196a284c6b50dca 0x15ae255824d0e76 0xb8c1808745102d) (w 0x3d400882f48603 0x8c0908459006e 0x16661f88925012a 0x155429b83150c81)))) (q (q (q (w 0x53e0a78a968aab 0x1a4a2d5cab50f79 0x122c24880371566 0x117c22a89cd1136) (w 0x3494253445587e2 0x1ebc34b83a908fa 0x9ba2e3c1f71116 0x9be27f84a7062a)) (q (w 0x175a0a7c14f0b41 0x39c0e044ff843a 0x1686596873500be 0x17660b388ad186d) (w 0x222a00cc0191c81 0x2522f4c63f070a 0x31404a45ef81a2 0x1846292886c818b))) (q (q (w 0xe8c0fb870d0719 0x115e0b88456871b 0x136e64484db0a39 0x11e2046ce230119) (w 0x35bc69a44798c56 0x193e61187568c3f 0x207c40d806500ad 0x7243e940578f7e)) (q (w 0x45440841c99002 0x6541a980070862 0x2f2232cc6371576 0xeec40d465f86a6) (w 0x1fb202bc7bf00ae 0x2e5a333c80111a2 0xd4c3cd8003009a 0xd4c5e4865900fe))))) (q (q (q (q (w 0x26a45e4468b80fe 0x1a2c3438b950a92 0x1fe1a9800300fe 0x15260688e250e69) (w 0x1fec3fa82ad0f75 0x208402b87e88d17 0x197c03b814a80af 0x1a7605d80948d27)) (q (w 0x1a4c02f86591251 0x273c47789db0cbe 0x1092350c3530d82 0x2de41cc83a3120a) (w 0xff40248077000e 0x129431a852f0b4a 0x1a841a98403093e 0x1fc3f4865f0d26))) (q (q (w 0xd402b44258cb2 0x1a84349865f00ee 0x100c03f852f0b4a 0x83c44b405786a6) (w 0x24141ae86d1005e 0x109417c82e100ae 0x127c31a852f0b4a 0x1fc3f48659000e)) (q (w 0x100c32f804900be 0xd4c25183fd06a6 0x1fc463880688093 0x1a84349805f1c46) (w 0x204432f8659102e 0x128c1f38049000e 0x38c655404986a6 0x124023804d06a6)))) (q (q (q (w 0x37d444887c6809b 0x7dc34b802b0f92 0x54434382e30466 0xc38883a10d4a) (w 0x424073865906a6 0x1fa40268049008e 0x8cc48c402b80fe 0x1964024805781ce)) (q (w 0x1c142c6834480ef 0x1fac3478c6309ae 0xc843fc87fb1362 0x11844d780d10196) (w 0x251c49687fe81c7 0x1a64023810901ce 0x1964024810f06ba 0x54603f87e9009a))) (q (q (w 0x1a3c2a88db11121 0x203c405890b02e2 0x30c0a84345920e 0x4f400680e3102e) (w 0x1dc0fb80230d2e 0x39c01a848106fe 0x134015807f0fd2 0x1de32c8049021e)) (q (w 0x38e02482330229 0x34402d81450fa1 0x39c03b87ed102e 0x42432c807f0fd2) (w 0x456024810f01c6 0xd140a2c23904f9 0x202c406806f02e2 0xd74372805b1206)))))) (q (q (q (q (q (w 0x18a02dc7b10e9a 0x20343ef82110576 0x33409b8345005e 0x454218805b0192) (w 0x1ec436886990e9a 0x1fb43f080e306ba 0xdfc026802b00ee 0x1fc3f48659006a)) (q (w 0x124087810901ce 0x38241e78c6c8057 0x124023839d0212 0xdd4015402f86a6) (w 0x1fac4c087a6806b 0xf9c3ce85491362 0x1fa4003898b121a 0xb8c44180e700fe))) (q (q (w 0x1e6c40b802f0742 0x196402383530056 0x1e024810f006a 0x1fac3ff82c10f4d) (w 0x1bdc3f489b10f9e 0x424073807f000e 0x1e6c40b802f021e 0x12402383530056)) (q (w 0x151c2d240078cb2 0x11c01583a1000e 0x22003c3530092 0x1a3a015c0071a1e) (w 0x19e443b402f80da 0x15dc0ea8c08806b 0x1fa2023c33d1962 0xf7464c404992da)))) (q (q (q (w 0x7dc2f0807a809b 0xa2c06383230f66 0xc4c1b48e4a80b7 0x1de2f4809480c7) (w 0x1efa03dc62f0a39 0x1fe40e88210d7a 0x312071c0791741 0x1e431c88170296)) (q (w 0x6740b340c580be 0x34ea084c20b0222 0x207441288270bfa 0x44620d87950b62) (w 0x221c31c8637032a 0xa0c148826904da 0x140018c1f0212 0xa3c4b0411582fa))) (q (q (w 0xa7457382bf00da 0x20543938827063a 0xd7434c88171002 0x44441281f70e46) (w 0x221c2da8581066e 0x8b44118263069e 0x18b44c48639032a 0x31ac08a86370502)) (q (w 0x94c10681a50016 0xc60f810904a2 0x3141058005115e 0x24434d411582fa) (w 0x1e1416d83070052 0x307c08482510026 0x18dc10580050006 0x22bc31c89890c5a))))) (q (q (q (q (w 0x24608a817d018a 0x18c41f88df719dd 0x1c8c39782e31156 0x106c0fb80290ee6) (w 0x129447a8589005a 0x205c04887830cda 0x18e40ca882304c6 0x58c10782810c5a)) (q (w 0xc60f810904a2 0x45431b820b000a 0xb60be80c5115e 0x7dc39785bb1001) (w 0x13f432a888f09be 0x18e440b81950222 0x18dc01682830522 0x22bc0018c1f0212))) (q (q (w 0xb6002817d018a 0x14e1e685cd00a5 0x311419883250051 0x38c27940918a3e) (w 0x14bc02980910286 0x18b431c820b0c6e 0x31401688af032a 0xcc5f8411182fa)) (q (w 0x26dc2bf86b28067 0x14bc02981110d4a 0x65431b862d0416 0x3140be820d005a) (w 0x4462648a9680a7 0x247c2bf8ac70d65 0xf6401941158a32 0x38c0b1820d022a)))) (q (q (q (w 0x346431c862d0c6e 0xc60f810900a6 0x5f406288af000a 0x242019c02d032a) (w 0xcc62d84cb02b6 0x38c316863900a6 0xb60be80c5005a 0x1f4c228892b0f7d)) (q (w 0x20744fb83e31c72 0x200400988150c6e 0x4e40b80050006 0x3741758ae71b01) (w 0xd7435a80128067 0x22bc01680d5017a 0xe6a009c17d018a 0xf6c46086370e4e))) (q (q (w 0x4c0a1814b1bfa 0x35440b8025017a 0x2d22009c0c5005a 0x87c41040258682) (w 0x14e2528596805b 0x2d02048c1fb0c39 0x5a444840c58912 0xbac07281f681ab)) (q (w 0xb3455285a881cb 0x2fe05f868c8213 0x45603882ef071d 0x54640c80fb1001) (w 0x4418a8685094d 0x3d424383890716 0x12ac204416388fa 0x171c2328914833b))))))) (q (q (q (q (q (q (w 0x7dc34b847d1a4a 0x82e06184fa83f7 0x38246fe82d90295 0x98e67388d0841b) (w 0x1fa2134c50f0fd1 0x87c3f4426d80fa 0x140c0eb86608507 0x1be42e085c302be)) (q (w 0x75e3028ad30c0e 0xedc28386570b81 0xa24143864103ae 0x228448987730f2a) (w 0x75e22d84610836 0x2df2144c1fb0045 0x3d4011428b80e2 0x3c0088890851f))) (q (q (w 0xf401f84d68523 0xb060c78e4c8577 0x1fa20dcc1b90fd1 0x27440d42cd9346) (w 0xb662d087e8813b 0x20720e0c1c10fd1 0x20da183c81507c6 0x214c437887b0412)) (q (w 0x1a3c65080a8863b 0xaec09e40a9946a 0xdc1b485008577 0x1ebc39183130022) (w 0x7dc31f8023012a 0x13e492804f1096 0x443d780631115 0x10ec0118095006e)))) (q (q (q (w 0x20b421e81f70e46 0x18e0fb83e30e46 0x18c417807710ad 0xc4e0088c9080c7) (w 0x392191c4730fd1 0xfac036813d007e 0x236c55983a90fb2 0x222c06786b50e3e)) (q (w 0xd743d884c30f5e 0x1fa2192c2eb07c6 0x40c24943319872 0x3f606880fc868b) (w 0xeb41758ab30691 0xc943f743499802 0x8640b0434f81a2 0x213416b859882c3))) (q (q (w 0x20bc33c88648433 0xe2637c8cf686a7 0x2b9c1a08aa110f9 0x29041d683491566) (w 0xfaa1a0cc0105d6 0xedc445438f8d02 0x18c1a783528737 0xea606880dc869f)) (q (w 0x114409a80530a41 0x1c8c0a18b230242 0xde2029c3f103ee 0x235c3fe41358e6a) (w 0xeb41e143798fee 0xf0e10f84a0876f 0xf7660086f5106d 0xfee43483fb106d))))) (q (q (q (q (w 0x100e44c8383091d 0x109602f8ba10951 0x1a12239cd2504dd 0x1fe448a833d086e) (w 0x121e0fb869708fa 0x124e26f81591751 0x1432250c4df1751 0x2eea1d2c3a50972)) (q (w 0x382c17085850846 0xef2254c4d1008a 0x1c439c8b7d074a 0x25403b841b0046) (w 0x231c0cb86ec80ef 0x120425284cb0992 0x8dc3a544f389fa 0x18d440b87ed01a2))) (q (q (w 0x14061ba88010c6e 0xf2e17d83cb0731 0x21d203bc0d100ed 0x12321eec6f507ba) (w 0xe9427686fb08ca 0x27dc0368d248a07 0x141e55b89151c8e 0x188a286c0cd027d)) (q (w 0x8a287c02301ce 0x1a3a145c0950516 0xa2e14580cd0192 0xf4c2138a4d1a85) (w 0x30c3a543d38992 0x2ea40a544278fda 0x10dc02e45218286 0x194400684d70aee)))) (q (q (q (w 0x15dc517836d116e 0x15fe69387e88a8f 0x166a2c2c3e70cc9 0x19e460084ed08ca) (w 0xe8c27045a1875a 0x1d431c8d13102e 0xc9619288168b4b 0x1d0c2328469117d)) (q (w 0x106c3d184ab09de 0x6ac2c985788b63 0x2ab41cf83588b6b 0x19c40ff80df07b2) (w 0x70c2cf8ddb1c2a 0xdac2c685c081bf 0x19cc35888188387 0xb425287bf145e))) (q (q (w 0x16dc0228e150ce2 0xb646783370b3e 0x12a43e9821d1b79 0x1e9c073815101da) (w 0x368c0d2802d0572 0x200429788e712f2 0xb628081f70e5e 0xa6431c88b3102d)) (q (w 0x76c3b743598c3a 0x37cc27a836506b2 0x7dc34b88251002 0x1d340c58461135e) (w 0x964280881d0f62 0x18e4192881486b3 0x5420b6c81d02da 0xc9624c80e715b2)))))) (q (q (q (q (q (w 0x5b43f481af0f2e 0x37cc23584f5094a 0x207c41288010a02 0x39c24f815087b3) (w 0x754192811e89eb 0xd641ec43259002 0x209c01689e1103e 0x59a1acc5010b6e)) (q (w 0x54408884a9043a 0x37c15c87a701ce 0x25e46d188cf034a 0x2004280852f11ce) (w 0x57c06080be81bf 0x10414c81d30046 0x1d340c585770c3a 0x19c205fc2590f62))) (q (q (w 0xd9c51780c1918e 0x16240ed876f06da 0x209c15c8259017e 0x11844d781f70e5e) (w 0x4463d8874d0316 0x8760a884c909e9 0x1b9c05082310541 0x161434842598046)) (q (w 0xa860738151043a 0x207c0c5811104b2 0xd6440d80df13c2 0x16dc413881d1002) (w 0x26bc3d8894d0e9a 0x206a088c50108c2 0x191a016c02d01be 0x5bc2ab87ed17be)))) (q (q (q (w 0x17fc051868d02be 0x4f408d85eb001a 0xa640e982950046 0x20042bb861d0082) (w 0x1a5c20d8795103a 0x1ec44a6874d03ee 0x207c4f08461135e 0x1f4c26a87bc81bf)) (q (w 0x39c0a880ed14da 0x119453e43599002 0x1ebc1b583191706 0x76c63283d99132) (w 0x16dc15c80df0b12 0x278423089af104e 0x349457d40df903e 0x205c48a86390fda))) (q (q (w 0x1bd41b5831908ca 0x106c39c88990f5e 0x10440087b111be 0x187423089af0aee) (w 0x304c0b6436b903a 0xdac25284f50cce 0x318c2bb87e9066e 0x278423089af1002)) (q (w 0x13543e9416d903e 0x47c192815101da 0x10343de411f9002 0x200407d80ed0982) (w 0x172192c4a5104e 0x1b9c09e800d0476 0x1c6419280230f4e 0xf641b2859d0eda))))) (q (q (q (q (w 0x37c0b68589023e 0x1a5c2db88251002 0x26bc1ae869903ee 0x14044f0811108c2) (w 0x176413802d103e 0x1a9444388431029 0x4f408d805f0bf6 0x187419b8299052a)) (q (w 0x7dc34b881d0aee 0x207c4f08461135e 0x30441340df8572 0x15d435284b68183) (w 0x3042408547066e 0x16241ac813d00be 0x16dc40082b901be 0x26bc0fb872f0d2e))) (q (q (w 0x207c28089e108c2 0x17440d8827005a 0x2534150880081bf 0x44623089af0f62) (w 0x17c2ab8bb90099 0x4f412c87e9034a 0x37c08887970f4e 0x278440f805d1036)) (q (w 0x20040fb8697005a 0x209c280881d104a 0x17c3288818805b 0x3442026c39f0ef2) (w 0x29dc67585c106da 0x5402683a306de 0x153c1dc853905c6 0x1dcc40e88251042)))) (q (q (q (w 0x206c3d8874d0836 0x1f41da405d902a 0x37e073815114be 0x20640a882e50f95) (w 0x160c19b8351034a 0x7dc39788010b02 0x24cc6bd813c8223 0x1343df82e301be)) (q (w 0x281c2e083a30776 0x205402e81110b12 0x2004297881b0b42 0x207441288210a9e) (w 0x1a5c20d87730e72 0xb43d8874d03ee 0x72202ec56f0a02 0xe1426d87bf02b2))) (q (q (w 0x13440a87270762 0x1404413880105c6 0xe8c02e802d1042 0x4f402f8d78809b) (w 0x5a410781f70d2e 0x294c731881481bf 0x3b410e87d306a2 0x13449980df02a2)) (q (w 0x200450385c10746 0x207441288210a9e 0x1ec43a6841b0ee6 0x209c02e8501005a) (w 0x19ac21187bc809b 0x39c0a886910992 0xd9c530834681bf 0x28bc18883ed0076)))))))) (q (q (q (q (q (q (q (w 0x19c425288f511e2 0x7dc39788270182 0x160a08fc58909fa 0x47c15c87a7034a) (w 0x37c011813d001a 0x15bc02e804d0b12 0x1a5c41388010a5e 0x13d2026c50103ee)) (q (w 0x1f4c26a88a50b0a 0x2004073815101da 0x11844d787b1129a 0x7ec31c87ec80bb) (w 0x1ce440a872709da 0x11a445d40df8836 0x6cc34284a71922 0x126421b8a2f035e))) (q (q (w 0x7dc397841b0e72 0x200406f837f0cee 0x11844d7881f0386 0x54171841b0ee6) (w 0x20742a789e10a72 0x37e02f87b10e9a 0x18e423285070fd9 0x1c9c33c8c0109da)) (q (w 0x126208fc801102a 0x1220b6c05f0cee 0x47c003816d035e 0x1ce440080df1032) (w 0x1dcc23089af0386 0x5a41dc82e30836 0x2074410854f0a72 0x17c01187b10e9a)))) (q (q (q (w 0x278440f805d027a 0x1260fb8697104e 0x318c30e820f0afd 0x30c24340df940e) (w 0xb9c62584110c72 0x1cbc40a8727127a 0x1dcc23089af0386 0x153c29c80150836)) (q (w 0x7dc3d8874d103a 0x278440f805d0046 0x6bc0aa40159032 0xb8c00a816d034a) (w 0x1a5c02e813d00be 0x153c29c816903ee 0x20744f087b10e9a 0x190a00ac81f1002))) (q (q (w 0xae42fd82590316 0x120426480c10cd6 0x206c06f8589002a 0x17409e805f0092) (w 0x207c1dc853902d2 0x1d344d7804d13c2 0x153c3b987950d2e 0x106c0fb87b108c2)) (q (w 0x2004413802d1042 0x56280881d104a 0xa5c24e84a50f49 0x17f431285e707ce) (w 0xb607387b1129a 0x1974252829714b9 0x12607385fd0812 0xa2c00581870fd9))))) (q (q (q (q (w 0x44440a85030d1e 0x3cc01680490b12 0x2094400852f01ee 0x106c3d18739002a) (w 0xb628087b1129a 0x2f7c40a802f0919 0x28c11b87ed0b4a 0x17f440086250bce)) (q (w 0x1ec44a6841b0e72 0x11ac320402f801a 0x12e425a82bf1356 0x2004204865d057a) (w 0x106c3d187950bfa 0x1b411d868e809b 0x69440a87cb0a06 0x1342c485830222))) (q (q (w 0x8c09e800d005e 0x14bc2d88819005a 0x542fe881d1002 0x1a5c20d8739104a) (w 0x16dc2b7850103ee 0xe2c1d1828c805b 0x20540cf8067102e 0x1efc19b835107ce)) (q (w 0x354424f849d0b12 0x3b427987d30092 0x209440080e702a2 0x1c8c386841b0f46) (w 0x14043d8894d03ee 0x22cc55d87ec805f 0x7dc34b80230186 0x54016881b005e)))) (q (q (q (w 0x54413a8048805b 0x253420d87a31002 0x384011402f8f62 0x20844518d3b005e) (w 0x542fe881d005a 0x140420d8795104a 0x190425a89aa805b 0x1342c88bdf0a16)) (q (w 0x1d9c3ca8739103a 0x8c420d87a30bfa 0x104425f402f9002 0x3ec07682970f4a) (w 0x20643968aba8093 0x2e3435c86d4809b 0x1fa43df8d8b043e 0x17c40a8c05148a))) (q (q (w 0x19540268b47027a 0x12409e805f1036 0x155440f8911005e 0x20743d8874d0f2a) (w 0xb408d89e10c4a 0x5420d87a30bfa 0x7dc34b8801104a 0x162c05f402f8a02)) (q (w 0xbc41081651a76 0x26bc01689e1103e 0x200420d84610f2a 0x17f432a8501103a) (w 0x300200ac825002a 0x1fea016c3ad02c6 0x1fa2017c45b06f2 0x34426340498786)))))) (q (q (q (q (q (w 0x17603c87e8809b 0xf345f1879f0d49 0x1e602f8a5e80cf 0x22dc0ca82330fe1) (w 0x2fe00a88011032 0x19440fb872f0805 0x1cd40e540c1902a 0x143c06881ca81bf)) (q (w 0x2094119881708b6 0x1f4a070c015017e 0x39c076849d0996 0x3b41f3819e81db) (w 0x8cc40b80df1036 0x7dc34b872301c2 0x544008825017e 0x3740678454802b))) (q (q (w 0x1a5c3da82eb0446 0x7dc39787230e1a 0x37e7048014817f 0x14c20a81370719) (w 0x165c06e82230f6a 0x21a4429883705d6 0x1cbc3918697102e 0x1c4a070c20d03ee)) (q (w 0x1c403683e308be 0x205c24880e5026e 0x117c5674111841a 0x44424187d90242) (w 0x1c8c11184b1095e 0xbac0fb872f0d2e 0x182a08fc20d102e 0x123c1f483390ee2)))) (q (q (q (w 0x1cbc20d879511e2 0x1bf43c6874703ee 0x1dc424187d882c7 0x1d1c0b18ab30222) (w 0x7dc39787230e1a 0x58e106881705d6 0x312c19e8ab30221 0x446106881705d6)) (q (w 0x5b616a83690b35 0xb8c513807d1c01 0x24ca0d7c399073a 0x10cc0a08713001e) (w 0x21f20d9c43508be 0xcfc09b80cf0152 0x1cbc386811107c6 0xfcc3d8874d03ee))) (q (q (w 0x2052054c20d102e 0x123c19b80a9162a 0x147c252845111e2 0x50c0a583df1aa2) (w 0x8340fb872f1bfa 0x4440b185288393 0x4460fb872f0e1a 0xe9c19f81b30151)) (q (w 0x106c3b9820d102e 0x1ec43a6854f0d2e 0x7dc397848f11e2 0x58e3ba849a8153) (w 0x10fc22883e709c6 0x1ada0d9c4cb087a 0xcdc271849b08a2 0x4dc43e80e50746))))) (q (q (q (q (w 0x205c0a182eb0366 0x7dc391870d041a 0x47c05441378996 0x20841dc854f0222) (w 0x2fc3d881c90e9a 0x209440b881902a2 0x1c9c40a80df103a 0x2a62808015041a)) (q (w 0x2072088c9e10771 0x140440a80a9026e 0x2a606f80151bfa 0x209440b83f1033d) (w 0x47e0fb87231032 0x5209bc015041a 0x12945d441b38296 0x6bc19b848f0397))) (q (q (w 0x50c0d983cf1bbe 0x1d340fb872f0152 0x724410820d0f62 0x20740a88825026e) (w 0x140400a881901be 0xfa419d83be835f 0x2e04478848f0622 0x7dc39784fd094a)) (q (w 0x128441387070a42 0x6bc40f814b010e 0x4dc0e488210a9e 0x20640a8841b0ee6) (w 0x209410688170286 0x140440e80151bfa 0x4de054837f01be 0x2a409b84cb0a41)))) (q (q (q (w 0x5600a8dfd01be 0x34402740a98c52 0x4de038850c81bf 0x520d7c62d0029) (w 0x93470141b38c56 0x116c28741c98f26 0x876171847083f7 0x2e5a10fc17101f9)) (q (w 0xfe2111c3a11736 0x8c62f585e70826 0x19ec11985fd12cd 0x213443588650956) (w 0x96623286fe8477 0x5d404a80111265 0x463d8874d019a 0x5b61d9816d1131))) (q (q (w 0x339213ac90f06f1 0x11a41cd428b89f6 0xf4403e8544851b 0x103c20887ae80fb) (w 0x57c12e820707f2 0x22f45eb81a7031e 0x8c429381710d9e 0x2df434687490e2e)) (q (w 0x3ec11b80cd0272 0x253446f80f301ee 0xed44ac40f78f62 0x69e3f4828b04fa) (w 0x237c0d380d101ed 0x1fa42b780fb0f62 0x2a8a07bc2370a5e 0x69e06880cd0192))))))) (q (q (q (q (q (q (w 0x1bc11c822f12c5 0x1ec446f809504fa 0x9f411f827a8517 0x8fe01b817100de) (w 0xf40e8868d0755 0x33409c86cf117a 0x1dcc0b6403d8192 0xfc5a9416d8836)) (q (w 0x4fa01fc06d027a 0x1ad4372813b047e 0x201c06e880280db 0xffc24e40dd9016) (w 0xa5622d8678847f 0x3fc22d81c90069 0xbda01ac3dd0f82 0x245207fc26f0d7e))) (q (q (w 0xa3446b846502da 0x1c94372845682db 0x9be27787f28393 0x17ac1f38cd509ad) (w 0x1f5214bc7b1129a 0x55e3dc8c2502ae 0x55c35184bd1195 0x7dc46c81578eee)) (q (w 0x16e231805a8533 0x372150c54f1129 0x11ec6a340c7818e 0x15944f940dd879a) (w 0xf3440283e10a32 0x5f60be87e8857b 0x1fa2040c0810fd1 0x5e43f441818302)))) (q (q (q (w 0x20e0f6808282f3 0x1fa20dfc1bf0fd1 0x8043f442038406 0x7fe0ff87e88403) (w 0x1fa20bdc17b0fd1 0x7f43f4421b8436 0xafe4d287e883fb 0x1fa216acb890fd1)) (q (w 0x2e5c3f442e59726 0xbde44687e885cf 0x1fa2188cc210fd1 0x30f43f443259816) (w 0xcfe53987e88673 0x1fa21a3cc1b0fd1 0x2e343f44359974e 0xda666487e886cf))) (q (q (w 0x1fa21b5ccff0fd1 0x33743f4436d99c6 0xe2e6be87e8870b 0x1fa21c6c1ed0d05) (w 0x7b41da439b999e 0xe9e6d087e88743 0x60a1d5c9850fd1 0x5243f4418383da)) (q (w 0xec62ee87e88293 0x25721d9c8e90fd1 0x34bc3f443b583da 0xf0e0f68964877f) (w 0x1fa21e7ccbf0fd1 0x2dec3f443d9971e 0xf8632787e887bb 0x1fa2187c30f0fd1))))) (q (q (q (q (w 0x15f43f4426184c2 0x9ae13587e887d3 0x1fa21f9c4190fd1 0x384c3f4408d811a) (w 0x102629587e88807 0x1fa2174c2e90fd1 0x25fc3f4440d8dbe 0x10462f687e8881f)) (q (w 0x1fa2209c6f30fd1 0x1f8c3f444198bf2 0x10ce68f87e88847 0x1fa221acb8b0fd1) (w 0x7343f442fd85fa 0x7ae0f587e8839b 0x1fa212fc25f0fd1 0x1a9c3f44225844a))) (q (q (w 0x7600e87e888ab 0x1fa222fc6450fd1 0x15143f444638b96 0x11a63c487e888cb) (w 0x1fa20ddc1bb0fd1 0x34243f4417f82fe 0x5860b087e888f7 0x1fa2078c0f10fd1)) (q (w 0x176c3f44097812e 0x85610a87e88907 0x1fa20c2c1850fd1 0x38c3f4448789fe) (w 0x4e00987e881c7 0x1fa207bc1ed01ed 0x10943f4407d80fa 0x109634f87e883db)))) (q (q (q (w 0x205a111c2230fd1 0x13843fe448d841a 0x5b43a68d408923 0x158a0b6c54f0f62) (w 0x227c27344a18e4e 0x234c28e8a310e66 0x30c57d44a9879a 0x1ad41688e36895f)) (q (w 0xd22168c01506ba 0x388c3158817167a 0x20042b782d1102a 0x1ce4410881b103a) (w 0x1c341ae86b50836 0x12c600a81f70e46 0x28460344b99c12 0xe400681d3036e))) (q (q (w 0x22c45eb827704f6 0x5225fc171117a 0x2ec57d44c19c46 0xf9c07644c784e6) (w 0x34439a812102a2 0x3b6400835d0d6a 0x11441f381630a31 0xf8c0908819118e)) (q (w 0x1c9c26380bb0ab6 0x207440a862b102e 0x13f432a82731002 0x1c341ae86e50972) (w 0xb4400a81f70e46 0x1cd40078d168177 0x37f2007cb2d01fa 0xfbc4e4814b14aa)))))) (q (q (q (q (q (w 0x12e400a80bb01fb 0xaa05dc0151c46 0x58e1a884e514e2 0x9cc40a80f706ad) (w 0x206407d81ac81ef 0x2b9207dc827091a 0x34419b812114e2 0x1c3440d882110fe)) (q (w 0x222440a82eb03ee 0x2004246820d01f6 0x12c429780bb103a 0xd5e0ac83da835b) (w 0x2054315881700fe 0x6b46ec87d305a2 0x145c3868801046e 0x1a6405d88271042))) (q (q (w 0x52a05dc01506ba 0xf8e0a18dfd07b6 0x2ee00a81ad0176 0x6b60a18d490a41) (w 0x130210fc21f1039 0x6b46fe40bb8176 0xdfc500853a835b 0xcdc2c4857287df)) (q (w 0x1f2258c5870b06 0x12e65fb807d8506 0xe8407dc0fb1001 0xb4425c852f07de) (w 0x388c13980bb002a 0x83406e43a1802a 0x2ec1d082d10286 0x186462a40dd802a)))) (q (q (q (w 0xa747428db30572 0x25e454781a51c16 0x209a168cab90b3e 0x205c40d881500ee) (w 0xd7434c82d10c56 0x5440082370a5e 0x1de70480bb01ba 0x54441384ab0181)) (q (w 0x53c400881b1032 0x37405d852f00ee 0x2ec03b814f01f6 0xb3a03bc52f01ba) (w 0x1dc71140c19baa 0x3dc40d4077802a 0x3de06e880100ee 0xd74372821f1001))) (q (q (w 0x388c03b80f7091a 0x205c0768077802a 0x3b606e81b30e4e 0x5405d8363018d) (w 0x12340a1807701ba 0x65c13140c781da 0x53c0fb8723018e 0x50c06e852f06c6)) (q (w 0x5405d807701da 0x1dc07681430c3e 0x5471180bb002a 0x208414a881480ef) (w 0x1da05dc8251036 0x18a403b40c78a02 0xb7408e4077818e 0x20c42d08862818f))))) (q (q (q (q (w 0x1ce442c886d10de 0x219206ec41b0ee6 0x30c49040ed8c22 0x3ee315846681ef) (w 0x205440c85bd103d 0x47640e88271042 0x25820a8c1ad0029 0x14dc1fa818d02ea)) (q (w 0x942f586031122 0x278448887270b6a 0x20744138815103e 0x11844d7874d04e6) (w 0x963d8894d046e 0x2a220bac2570c49 0x12ba0c6c6dd121a 0x65e400835d0dca))) (q (q (w 0x6ac30e81db0539 0x18340c5878d0d76 0x46c40e89e104ba 0x1d341ae8699103e) (w 0x8dc0cb87b1129a 0x18f432a80771002 0x18a400a8e23002a 0x10745714015802a)) (q (w 0x39b408d419785b6 0x18415d41ab904a 0xfe2030c35d0d6a 0x16b438a802301e6) (w 0x62c007815f0186 0x180c2da85eb095e 0x20744f088270c02 0x1b9435a881f0236)))) (q (q (q (w 0x11844d7874d06ba 0x3e3d8894d046e 0x382403b80151002 0x18ac012881681e7) (w 0x940a8800e804b 0x3cc40082370356 0x3e2608077002a 0x563be8a131669)) (q (w 0x961ef82830851 0x6bc3f680a9001d 0x209c4f089ea801f 0x31a03bc821103e) (w 0x328c4a740a985be 0x1ee1e6807a818f 0x3ce0a584931bf9 0x24342dc83cb0105))) (q (q (w 0x54600383510056 0x1ffa0d7cb330739 0x5fc07141b384de 0x940a541db80ea) (w 0x87e1d784e0804b 0x8de43788310f92 0x20e212eccd11031 0x98e41687d50cfa)) (q (w 0x2052137c293001d 0x3c682858706a2 0x3c08c890484e7 0x2ecc3348cae8527) (w 0x39424688170526 0xcdc68a818500be 0x3c682852f0b0e 0x2084503882481cb))))))))) (q (q (q (q (q (q (q (q (w 0x144828385041e 0x1624682825f01ca 0x3c29782731a2a 0xd743b986b5103a) (w 0x125c12740e58836 0x5a40b6881c849f 0x206c0498e0902aa 0x15bc32a8821104a)) (q (w 0x20720b6c00f1a0a 0x24c0aa816919ae 0x97c2918821104a 0x3414261889d02da) (w 0x1cf2049c00f01ca 0x2fdc3df820f1826 0x2cc0bf839b040a 0x209440d881d0a9e))) (q (q (w 0x3c68280931042 0x221404080088127 0x34140f583510446 0xcc42978195001e) (w 0x2902072c00f06a2 0x206c40e82d9124e 0x3c40a87ed1042 0x3c127890482db)) (q (w 0x2d43348998849f 0x93e007824f1766 0x3824315816d102d 0x34142978587066e) (w 0x388c00780e50126 0x24e049862d0126 0x222a0b6c8ff1285 0xe641d1836f04b2)))) (q (q (q (w 0x153c19b82e30386 0x278424c83b9051a 0x2094410881b103a 0x227420d8773103e) (w 0x70e1bf84c3133a 0x1c3c26a82670c41 0x70a12cc00f0596 0x9ce0498267834a)) (q (w 0x30041c3834d0975 0x1f4c1dc84ed0527 0x206c4f08499102a 0x1ce441287ed1042) (w 0x22741ae86b50836 0x69412c82958986 0x24c139865501ba 0x966704800f0372))) (q (q (w 0xe04380805f0699 0x44146890905e6 0x20744f087d30772 0x207c3f688211036) (w 0x130c44e835d0d6a 0x18ec21882739c12 0x6d214ec82506fe 0x170425d81d90d8e)) (q (w 0xa342a78c010ae2 0x11b414a87d3007e 0x208440d881d102a 0x106c3b98739104a) (w 0x130c46d835d0d6a 0x3740ecc26f1c12 0x2e1c7048655052b 0x9645c3829d001e))))) (q (q (q (q (w 0x21ea12cc00f0126 0x18ea15dc86903ba 0xb4613382cf841a 0x135c51382930ffd) (w 0x1ce429281dd1b3a 0x22741ae86b50836 0xa4e14684c3133a 0xa4c4358505105d)) (q (w 0x135c1c1834c8527 0x21dc076850307ae 0x1ce414987fb1066 0xa4e1ae86b50836) (w 0x2072198c2bb10e9 0x18921a6c82703ba 0xf9c1a680ed10e6 0xa4c3e9810b12aa))) (q (q (w 0x3b6007881f0662 0xa4e42b8b4b0c39 0x205440e86d71041 0xcc414980ed091a) (w 0x6940df82d1103e 0x3b600784c3113a 0xae4159810b04e5 0x3b4412837f03be)) (q (w 0x96431d84310126 0x42c0ec4273801e 0x3b40ef82b90566 0x9cc412800f103e) (w 0x1f72076c09304b2 0x7660ee882f0a0a 0x8c3818d250f0d 0x127c24d80e707ce)))) (q (q (q (w 0x129420a84d7066e 0x19e4600803f0a4a 0x1ce43ff883910d6 0x236c1ae86b50836) (w 0x77e3d8894d0986 0xa8c4aa41d983b2 0x3c5c282b705ee 0x34464e850e84b3)) (q (w 0x382431588170ff2 0x9b4596868a84e7 0x127c44184a500be 0xb4402f811885a3) (w 0x1ce424c83371106 0x205c1ae86b50836 0xcdc5e441199c12 0x69408c82728703))) (q (q (w 0x3b4049862b031a 0x39c19b82d08233 0x215c42c8735116a 0x63470481190fea) (w 0x106c39c862b102e 0x3b4049835d0d6a 0x14944354119834a 0x9ce1498858831b)) (q (w 0x464410834d103d 0x3a08cc1a50126 0x90c00742418482 0x916122800e8487) (w 0x3a149c2c5001d 0x341400742c38586 0xb463c0800e858b 0x3a087c10f001d)))))) (q (q (q (q (q (w 0x42c007410d821a 0xaae155800e8217 0x3a153c2a7001d 0x40c0074107820e) (w 0xabe157800e8207 0x3a159c2b3001d 0xac400742b5856a 0xb2e165800e8563)) (q (w 0x6da15bc2b7001d 0x9bc11e41b784de 0x6d613781b4847b 0x3a0dcc1b9001d) (w 0x92c00741bf837e 0x91e123800e8497 0x3a152c2a5001d 0xb1c00742c98592))) (q (q (w 0xaa6154800e858f 0x3a1a6c26f11c1 0x1d8c007438792b6 0xe6e579800e8733) (w 0x3a1d0c999001d 0x2ecc00743af8e16 0xf2e39f800e8773 0x302217bc2f7001d)) (q (w 0xc9400743f584de 0xce619c800e864b 0x3a1acc359001d 0xb3400741238246) (w 0xfe660c800e859b 0x3a20ac8ad001d 0xda4007441d9996 0x10a660a800e86d3)))) (q (q (q (w 0x3a218ccdf001d 0xe14007436d86da 0x119e454800e870b 0x3a080c26f0201) (w 0x23ac00744979326 0x12be5a6800e8937 0x3a1d5c3ab001d 0xec400741838306)) (q (w 0xece1d9800e8763 0x3a1dac3b5001d 0x71400740eb81d6 0x926124800e838b) (w 0x3a25cc6cd001d 0xf3c00744bb919a 0xf661ec800e879f 0x3a1eec3dd001d))) (q (q (w 0x1cc400743e187c2 0x131e666800e8983 0x3a184c309001d 0xc3c00744cb9a2a) (w 0x135641f800e861f 0x3a135c26b001d 0x23400743f387e6 0x136e72c800e811b)) (q (w 0x3a217c42f001d 0x32bc00744e38b5e 0x1036206800e89cb 0x3a207c40f001d) (w 0x241400744118822 0x6f60de800e89cf 0x3a23bc477001d 0x78400744f38dd6))))) (q (q (q (q (w 0x13d62ac800e83c3 0x3a27dca6f001d 0x7ac00741cd839a 0x6137800083d7) (w 0x3a12fc25f001d 0x740074225844a 0x117e22f800e803b 0x3a27ecb85001d)) (q (w 0x11ec007446988d2 0x5860b0800e88f7 0x3a078c0f1001d 0x79c00744838906) (w 0x85610a800e83cf 0x3a27fcdad001d 0x26340074345868a 0x6160c2800e8a03))) (q (q (w 0x14220e0c1c1001d 0xb64007450384de 0x141e2ec800e85b3 0x3a023c26f008d) (w 0x9bc019400f91aa 0xf6137803c8067 0x2102036c26f00d9 0x20c443183490c56)) (q (w 0x1ce4240885910da 0x1c8c26188db0836 0x464076809303ee 0x1294600881484df) (w 0x135c19b862b106a 0x69420d87390a4a 0x24c054826f103a 0x25521a4c11901da)))) (q (q (q (w 0xbac073843f07ce 0x18ac40b873501a2 0xd243fa8857105a 0x1c8c1ae86b51042) (w 0x6fc076809303ee 0x129407543498232 0x19bc2bd8c01066e 0x1ce40ec81df0b16)) (q (w 0x2084261899d0836 0x24c137834904e6 0x4640d280ed0c7a 0xafc0b340eb9c12) (w 0x17c59687ec8233 0x74423685c483b3 0x77e20d87730b1e 0x28405183210bd5))) (q (q (w 0x77c1fa40a18192 0x77e16681188147 0x39c02f826f89fa 0x1fb4139c735165a) (w 0xd7435a862b102e 0x88a075c0ed01d6 0x141441840ed866e 0x3aa166c8710fbe)) (q (w 0x7ec41240eb9c12 0x8cc40b827501a2 0x3ac40d88210caa 0xb44203847684eb) (w 0xd0c3e7434988f6 0x21ea236c7fd0ffe 0x1fe2282c86f1bce 0x7ec06887ff1bce))))))) (q (q (q (q (q (q (w 0x206c261899d0a0a 0x1cd4248881a8a0b 0x2f241ce80e70746 0x2044108505066e) (w 0x8cc40b808d0012 0x3ac049835d0d6a 0x388c13a81bf034a 0x7ec1fd408d81d6)) (q (w 0x12043f680d11036 0x86c21a4275902e 0x2341198274873b 0x2360758e2301d6) (w 0x209440d8273005d 0x205c711835d0d6a 0x23407586550466 0x42c040826e805f))) (q (q (w 0x9cc003846d0012 0x209437a84a508ce 0x9d413987f484eb 0x1ce435a8233102e) (w 0x234075841b06ba 0xbe0758e23005e 0x8ca046c67904c5 0x2ec40b426381d6)) (q (w 0xbc1318e230177 0x5a017ce0901d6 0x70c0ca40eb8c72 0x18e42104263834a) (w 0x2cc00281bf04e7 0x89e113828084eb 0xaa411380bd0045 0x6e413a80e70556)))) (q (q (q (w 0xaea113c0b302fa 0x234166832f1552 0x9d408586390fa6 0x208420d87a3044e) (w 0x20f2046c195034a 0x215c113c6d70c72 0x654261889d10b2 0x98c046885f105a)) (q (w 0x23601788210126 0x13fc004810d056d 0xd72131c00701d6 0x39c13ac15505da) (w 0xc002817d04e6 0x89c42c42738166 0x9cc42f8857105a 0x65441084c3113a))) (q (q (w 0x24c017808d04c6 0xbe704802f0c5a 0x59c2728e851a59 0x2360b082930c76) (w 0x134c1e48569090d 0x10046b4409389ca 0xe8c1d08901090e 0x209437a84e1094a)) (q (w 0xb0c0b38093102e 0x106c39c847b02c2 0x1ebc23588248127 0x24c31d8405190a) (w 0xbc158847b011a 0x12741d180d8811b 0x24e18183fd073e 0x18ea06cce850831))))) (q (q (q (q (w 0x2f241a582e10126 0x234049c081136e 0x1d8441b408d805e 0x10e4487845b10d2) (w 0x34b424f4227902e 0x13440b3835b1d0a 0x98e0df82c50526 0x15a45938cb705c1)) (q (w 0xb0c0b38e8504d6 0x6fc162895507fa 0x9ce0b082b104c6 0x1b54060c2830181) (w 0xe740ab42bb858a 0x2413182730576 0x1ce43918227080a 0x25541f3841b03ee))) (q (q (w 0x584158881b011a 0x23616281bf005e 0x222c22886db0045 0xb841cf83fd0746) (w 0x18ec04084130606 0x55e0178081136e 0x1243df42739036 0x20542bc8a450b12)) (q (w 0xb140d289e1103e 0x1ad415dc8dd05ba 0x9cc261899d06ba 0xaa40df810d0012) (w 0x100a166c02f01ce 0x5841668167072a 0x241ae86b5005e 0xb3607381bf021a)))) (q (q (q (w 0x135c09e83831131 0x278440f88151baa 0x694166835d0d6a 0x6fc086800904e6) (w 0x206c16280e70216 0x284c170408d811a 0xb36040877d136e 0x241668923044d)) (q (w 0xf9c20383ff1036 0x8cc0df802f08ee 0xbb6162852d011a 0x59c1ff86151b11) (w 0xcbe11980d9059a 0x3a143198663038d 0x1b520e3c61302ce 0x71c2758283073a))) (q (q (w 0x205c11383e71b12 0x1ce408582a90466 0xcbc0fb87230836 0x6fc176810d0012) (w 0xbc0b0852d011a 0x1cd43fa41c7858a 0x39c1ae86b5038e 0x234119881705da)) (q (w 0xe5c1c88464811b 0x10cc31d85c9089e 0x90c21483a112aa 0xbc23d8bc7016a) (w 0x23415282ab037e 0x2341558093058a 0x186c14b4093805e 0x3a0c43441c790b2)))))) (q (q (q (q (q (w 0x25344f085ea85db 0x24c4aa83e70f62 0x6fc16281a5038e 0x24e04682ab045a) (w 0x215c41681730f89 0x205c49182270fea 0x3644aa823307ce 0x24c16883b3073a)) (q (w 0x6fc04682ab054a 0x206a046c02f058a 0x42c20680938182 0xc3c07282af056e) (w 0x49c04c42d18a5e 0x89204cc2d30252 0x66404c8aeb099e 0x10cc0b383a1040a))) (q (q (w 0x139c27e878b016a 0x1f1204cc1c107b2 0xa6435a882d148a 0x42c1c2828306ba) (w 0xc3c168809901ce 0x23401781610a5e 0x1cd43f6412781ca 0x13ac40d41298d6a)) (q (w 0x8cc40b81290e82 0x10341418e85092e 0xabc15b80e70216 0x10742f881c48333) (w 0xcfc0bc81cd1b76 0x92c2198167040a 0x3940938199048a 0x49e046802f02c2)))) (q (q (q (w 0x128c1df8393090d 0x2d421981670232 0x139c12c84fd056e 0x55c004419982c2) (w 0x664086810f01ce 0x49c40d802f011a 0xb46149816682af 0x58440d81570182)) (q (w 0x6641c28e850216 0x306017808d024e 0x129420d87391195 0x206c0d581610f06) (w 0xabc116800904e6 0xe141418e850182 0x664073810f021a 0x306093808d005e))) (q (q (w 0xf2a093c057056d 0x5e4004804b0bea 0x10cc0b382051c3a 0x30409382450496) (w 0x38240178161011a 0xb1404c83dc811b 0x1fc4393843c8183 0xfe4392865308a2)) (q (w 0x205c16981290732 0x1fc40314127858a 0xabc47f865308a2 0x42c08681270972) (w 0xc3c23180c101ce 0xb1407285bf1c12 0x261c315881702c2 0x18e046802f1c46))))) (q (q (q (q (w 0x1df40ff8be9073d 0x10c5d1855f059a 0xa6a021c62b11ee 0x1b4a060c2c30da6) (w 0x9940e3815d0256 0x5a406082b1045a 0x2c2c2a683931aee 0x17542e981670746)) (q (w 0x1f431581611902 0x3067118199034a 0x2f2419b8499103d 0x16cc02c80c103fe) (w 0x10c00a82dd05be 0x18ac0b08199034a 0x1f40038e2300c6 0x246200ac02f011a))) (q (q (w 0x39c04680598c56 0xbc03e8bf7002a 0x2e741b98828802b 0x3a142b38d2d0ba6) (w 0x388c315843102ce 0xdec17040c18562 0x9ac39085650092 0x100406080051902)) (q (w 0xbdc2108955016a 0x1260b08e230c56 0x3a146d983450125 0x2d420080c10092) (w 0xbdc0cc89550842 0xbc711862b02c2 0x3060318015011a 0x2417580d501c5)))) (q (q (q (w 0x1cd416b87f90fde 0xd7435a87370046 0x304073810f021a 0xbc711862b102e) (w 0x38240318015011a 0x10442978214802b 0x18e16283dd0492 0x2400e817d0501)) (q (w 0xabc24b82d307f2 0x4341c284e9082a 0xe9c2638063021e 0x1d440d401d858a) (w 0x2360758063904a 0x1082060c0150c5a 0x6fc131835b0852 0x10bc10240d589a2))) (q (q (w 0xc4431c80d5024f 0xa02094c01d0c5a 0x4ae36a81a302ee 0x18e421082470982) (w 0x18b400e81b9037e 0x13c443041578252 0x8140bf822d0c36 0x4a40ab8825056e)) (q (w 0x7431687b1129a 0x98c1618092803b 0x105415b82b11b66 0x65400e84e91d0a) (w 0xbc0608e090c5a 0x3ac004401d802a 0x5f41ca8d768127 0x3824073833f08f6)))))))) (q (q (q (q (q (q (w 0x74086835d0d6a 0xaec6d940c1802a 0x1ad470480e70552 0x24c261899d06ba) (w 0x3a1400e810f021a 0x54017862d0182 0x30474284e90a0e 0xaba094c02f002a)) (q (w 0xa6440d41578572 0x382406082830252 0x43c08680930216 0x54017862d003a) (w 0x188200ac015032a 0x99a00ec2a50486 0x19d422a402f813a 0x382401740938102))) (q (q (w 0xacc165829c805f 0x372017c09d005e 0x207a04ec655096e 0x4a60d280c1896e) (w 0xd640aec4c3133a 0x5417b852f005e 0xb2c704829482fb 0xbc1ac817d0566)) (q (w 0x14bc00a865505ee 0x1fdc0ee87fe805f 0x130c4ce811c82fb 0x209c2ba819c82ff) (w 0x26740e1881900ee 0x97c261881f104a 0x17f4378419d8a5e 0x12344108827103a)))) (q (q (q (w 0x106c4128795033a 0x97c0bf419d9036 0x54017819d0a5e 0xec0648c90805f) (w 0xab45db848f0046 0x18243e980111b52 0x1ad43f68819103a 0x1cbc20d873906ba)) (q (w 0x4632a82cb03ee 0x205c22d874506f1 0x2044a782e30606 0xdfc32a80110906) (w 0x2094162882103d6 0xbc70480151036 0xb240bc8166833b 0x13f415980090846))) (q (q (w 0xbc0f5819d075e 0x443048c0082f3 0x4620d87390596 0x235c01688f30511) (w 0x1fb440a8819103a 0x106c39c835d0d6a 0x67614681f70e1a 0x1c4c11341a38caa)) (q (w 0x23cc09b84ed102e 0x1fec419823308fa 0xbc00a81a310a2 0x106c39c835d0d6a) (w 0x70e0bc81f70e46 0xb460084730045 0x1e4441b8853007e 0x1c340e188750ffa))))) (q (q (q (q (w 0x7dc06e86b50e72 0x195400a835d0836 0x20820e1c2c502f2 0x205440e8819076e) (w 0x540e1848d103e 0x5e640d82c502f2 0x2094008c0111041 0x5e415980151c12)) (q (w 0x116c5fa41799036 0x8cc40b88250387 0xbe00a8179005e 0x209440e854f03ad) (w 0x12343f688271042 0x77a017c179005e 0xebc27e80090102 0xbe017881a82f3))) (q (q (w 0x4120d9cc870365 0xb141334035806a 0x1494409894e820b 0x1ad409e823b00be) (w 0x205c261889d06ba 0x116c10e41c783d6 0x4f402f81c7129e 0x1c8c1ae86b503d6)) (q (w 0x3441bc41c783ee 0x8c119881708b6 0x8cc39a881683af 0x34c40b41df8ff6) (w 0x8c0ef823303ae 0xd7435a80e70caa 0x34a0ebc105005e 0x8cc01188170386)))) (q (q (q (w 0x39c00a810503ae 0x17c02840d3805e 0x3443a2814105c6 0xd7435a845b058a) (w 0x1fb40738825091a 0x34e017801501a6 0x123c21284a5011d 0x94413288ab004e)) (q (w 0x12ec10784230012 0x13541e782af0772 0x7dc00887730e5e 0x162441281eb0836) (w 0x97c2c383370b06 0x19d2013c0e70a5e 0xc9421180090402 0x20940f580110772))) (q (q (w 0x207c0e38820811f 0x39c00a8027011e 0x9e0698825005e 0xba047c3a30ae1) (w 0x462013c02700ae 0x38240134057872a 0xb1404e817e804f 0x54261899d034a)) (q (w 0x25c41ac409d804e 0xee40b682ae81a7 0x11a008c4f30022 0x8c066803f0142) (w 0x1ff441b82ed10a6 0x195406e801110ea 0x1c341ae86b501ce 0x2534261899d03ee)))))) (q (q (q (q (w 0x14bc069809d0f62 0x5fc00a802f004e 0xbc00a852f01a6 0xb644224011804e) (w 0x2761ae86b50ffa 0xd432a819d1041 0x5420d8739013a 0x77a04ec011004e)) (q (w 0x4161ae86b50346 0x8c600803f08e5 0x1ff43c8883710a6 0x1ce438681df020a) (w 0x106c0fb80dd0d6a 0x44013865506ba 0x5401780e7013a 0x4420d8739006a))) (q (q (w 0x1d12008c027002a 0x207440a845b05d6 0x214201ac48d104a 0x34c04ec82b092a) (w 0x1fb2082c52f07e2 0x460138011006a 0x4401780f70fe9 0x17c34e40119c12)) (q (w 0x3642017c1c1004f 0x7dc011872f1cfa 0xbc0738035902e 0x14bc1628587066e) (w 0xe3c428402f902e 0xb8c107812107e2 0x31c4a7800b0126 0x13c02f803708b2)))) (q (q (q (w 0x1ad420d80d1165a 0x3c3e7414186ba 0x1fcc4fa80ef045a 0x205c0f581410ff2) (w 0x20b6c7b1129a 0xc841f889f502ea 0x364406580cf0ff2 0x4ec39a813d0076)) (q (w 0x1ad440b816d006a 0x8643d8894d06ba 0x6017881706fe 0x1a3c46283bd1175) (w 0x32c06787fb1922 0x1cd409e803b1b22 0x1ad440b80350276 0xbe20d873906ba))) (q (w 0x388c315800101ce 0xbdc1ac400186fe 0x388c4c3803581a6 0x3c06284d68197) (w 0x253441887d50a4a 0xacc41781a50f62 0x62c7d50596 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,344407132413706355533841021570050643312672),(3,14698537099),(7,139100167577754),(8,9150666050929377591342),(9,1058469619772219438),(10,126458871373870),(11,117661637206151),(12,43985767284783),(13,1053970420540760265),(14,5132063720527541225218153869631603),(17,2147696662),(18,1085491215992209441),(19,100065155407904),(21,1058466873409659014),(22,58492806847479776270408966350062223387),(23,39881261968734419433389884594557550618),(24,104576695600647841765367834),(25,6936868841790956866798478986231823),(26,71032730812578761410502702),(30,3911173644627768205335),(31,100955857984391787460165643),(33,5132066196709703857092997833506862),(34,1139543212648005808),(35,7342497225312352008637223834566662),(36,41377110008945446297490721744513876014),(38,103367622153040725921095735),(39,554663031952743786334015193110),(40,8634058125027579355278),(41,68009751716821545016410145),(42,139104395567159),(43,86444837705025118913429530),(44,136901411733530),(45,66528171712567),(46,79724190687278),(48,481939038346027019),(49,1117019166458962054),(51,623996742093032377857737351310),(52,3247018815222586720270),(54,130870426294833415283015702),(58,1035928528602734689),(59,109417084915129658790273098),(60,1058466322848104463),(61,1085491219147260046),(62,1085481321864765486),(63,12323506031602050981967),(64,113809051148334),(65,648596970684858415),(68,47834259308599),(69,9335065931621728469106),(70,1117019166459158711),(71,13577920662914649956400),(72,307043890308155370335036063782),(73,70730204160213833235882030),(74,2147663886),(75,9187564030580252352558),(76,2810221966267085034483691592925664496715718702),(77,119860794843279),(78,59487983443238640430624668910894342234),(80,111834272426507672301527059),(81,39881018329732619654267717923020816390),(84,9335174029561348972757),(85,109412029908202684592807978),(88,134702389682331),(89,9150666050926625734753),(92,76170591596771825752129568),(93,9150666047630171815968),(95,4464630036425815547983),(96,109416420787298211269074986),(98,42041582020059902404562320486964625435),(99,579425459663930110096941596806),(101,9187537014480382115886),(105,8670987648019868114990),(106,2821381867769849397510291530386195981804658734),(107,10552596076484711604256),(108,1085481320992268334),(109,13577312604388663763017),(110,5030631863655118206320157563633696),(111,554663031952743786334015381536),(112,5030607102133806601611902011580442),(113,1085458779393286190),(114,1058472370967797806),(116,224852074258438),(117,13893034119),(118,69520872399636293499838510),(120,8671010126431492587566),(121,139103322103841),(123,10402324512),(125,16710557719),(126,139104932864033),(127,3724370105957280796572412520803682689225408584),(128,3320540048901900681222),(129,10537361555),(130,3992170990526472480853507570258210755042762798),(131,10537361547),(132,1139543210299138205),(133,14698127515),(134,14698111123),(135,14698111115),(136,108207716346633456483983430),(138,1504258905692782599),(139,123709286916303),(140,810742502336348206),(141,1053968764427460658),(142,896344759624742164816830513267),(143,136354073329779),(144,47834259308566),(145,129203757498414),(147,824255500241813550),(148,109416420787298211269533811),(149,343045836812815443501566690359688878538798),(150,1139547611097399374),(151,9335169526510873321587),(152,1139543211977146528),(153,1085491219147391136),(154,57494912166266088324436146942078353434),(155,1288072927828508679),(157,157232310468630),(158,157232310468622),(159,157232310435854),(160,1471370839831002661696587174852637166050864865918285250587),(162,11437499269896189689875),(163,9335174032310597853400),(164,1058470171943985198),(165,1179681),(166,6510305367),(167,9335137998015014060238),(168,76473229100791863127883823),(169,9298140883638408863804),(170,93469629595694),(171,11946770493),(174,8634112174270958624883),(175,222104838832168),(176,1085493966248714286),(177,9298240006267967594703),(178,9298276037814301646908),(183,13208413748962376736809),(185,31133049957884130555592721),(187,100616656707630),(188,7637717743124064649262),(189,127004935774254),(190,623991299749592318643716669482),(192,127004801294382),(193,57128497300358411217584175),(194,8671005642622873157678),(195,1117019163707097185),(197,1612345298024603689),(198,9298194909241348546659),(202,1499250),(203,9335151512112833700045),(204,4888640139939753251634003684778030),(207,188024609235026),(211,2878016373708214689802),(213,9298276034515498328114),(214,136904298848289),(215,76171219020335036124225678),(217,623994323392716794022311936032),(218,1342097980676988938),(219,1342130966025822218),(220,11611234350),(221,1085496714423746606),(222,132506923581613),(223,11476754478),(224,129202952192046),(226,129207784521867),(228,12655011426750351990831),(229,1013423726350442589),(230,8670663344861400154158),(231,9298240006267967193133),(236,1288129558583369760),(237,72846266958293768692572206),(238,4612203994514123972650),(240,139103321907373),(243,123709756686493),(245,1035941725963640878),(246,74962293074583327592529935),(251,428),(252,508963386433069073),(253,8080218893171848118294),(254,97318256042030),(255,97318255845422),(257,94019452526638),(258,96768433111086),(259,63779392602162),(260,4612203991214515216463),(261,43434400669728),(262,1761313),(267,4132304886632550826000),(268,4665494005707380626330798604795936),(269,97318121644078),(271,4464548962835624099857),(273,69520872489714884996612142),(274,9298217453630516314158),(276,70729761325728686972256298),(280,916177787546131378791088799762),(281,1761394),(282,3691249678),(283,614088989246703207151989088288),(286,1378131176279400466),(287,990912328840200306),(288,12282405043),(289,12148170899),(290,12148170866),(291,12282388627),(292,100616723710066),(294,12987070831177367224352),(295,626469296813802820954270023795),(296,131953543487632),(300,579422134675060176569446064174),(301,1761327),(302,12618554797664271786006),(303,1135039063265132590),(304,72846304045474638944608302),(305,344406966280462051900908043597930692501550),(308,1085481321059459118),(310,113809185431598),(311,93468824289326),(314,765703199205359642),(316,127005807083546),(321,132503030603822),(325,2332742040212813377453618920423446),(326,544997683828957216),(327,50029926727699),(328,517972787932028935),(329,16980091061),(331,66194370739048437453832234),(335,157240565883023),(336,4464621029226292109350),(337,950359589014364275),(338,12685041835),(339,12685041819),(340,12684976283),(341,12013887643),(343,12617924778),(344,12617924762),(345,12617859226),(346,103366039781530),(347,11946770586),(350,623997044324487281515031126223),(351,93469830922286),(352,1360118426701742121),(353,12685058205),(354,15771983918),(355,12684992669),(356,16980091053),(357,16980091037),(359,1117019163639832609),(360,139100905898152),(362,1049465718582886446),(364,10552596003906742763552),(370,8892380109248801128494),(371,8486322022506594091054),(372,1040445324785672238),(374,9150639029324633497699),(378,30830486416546749686562822),(379,819739803905843246),(382,8892371099300633321518),(383,8560329705973458714759),(384,1040445326731444279),(387,1035941169899167766),(388,139104060088490),(389,1035945026109628550),(391,1139543212648316974),(393,23576673127319215200657418),(397,1657439569421631536),(398,623996741834705890030578982999),(399,1139527816330846322),(400,8634112154473641828406),(401,1121528812326428718),(403,614091105900306089425457766568),(404,50029926785038),(405,557139214337006854426701906062),(408,623996742056120814831286444074),(410,1612416773058781282),(412,76171219011297048127651886),(415,792727003308638254),(416,32156849903345165088018794460827794747628091670560),(417,106390084357094681826557981),(418,12147990675),(419,101716235460654),(420,559615092755095888628296859694),(422,86322065752154),(423,39881505382415720066005046353155776544),(425,72544035606949261717733408),(427,136904298438801),(428,8670987648019867975726),(430,432),(432,8634058128876406464538),(433,1121528813467689120),(434,1630361895557636173),(435,1085460978416599086),(436,61057469068393686743040046),(437,792726452680319022),(438,103365704048686),(439,1117015858729320480),(440,579425459774628592790428836040),(442,1892466),(443,871585958248666644077842006032),(446,4888647568789136306613495990444237),(448,986402128183541835),(451,12416622746),(452,35364179619045444489150503),(453,932338592696590382),(454,113252852039702),(461,139104932823221),(462,92918464438318),(466,12987070831176561827872),(467,1085468126920122414),(468,103367400792108542871593015),(469,846777345595457582),(471,93468824330354),(472,8670793958046955520046),(473,846769099258085422),(474,1053940179675463727),(476,12617859219),(478,1837521980254511180),(479,8597218666330316947502),(480,27506272499037494252404765),(481,70730646913613844368941103),(482,1058459725644046478),(483,8892344074404871397580),(487,8670987648018660163630),(489,9335106467319594090611),(490,62871780058454819286024214),(491,563003285104230429),(492,129205233991726),(493,1121520013012082833),(494,129204562903086),(496,1058470168857100334),(497,16711950369),(498,1139543212648169641),(500,1058470171138678830),(501,34759827421229969580310534),(503,9335174030111171952847),(505,1139543212648120366),(506,1697298636805591089158),(516,1085494515199189038),(517,121510196109427),(519,129204428587054),(522,100617327837352),(525,413),(526,129207314825355),(528,579422134970316159343226077299),(531,16644489266),(532,120410080772243),(536,139100369076378),(537,132503232192558),(539,50032745381907),(540,103371644007166285533864018),(541,1540279456911474710),(543,1540278906820018198),(544,128650578813027),(547,8892398120348642025670),(555,11437526317885521584175),(559,1139534412393635886),(560,416),(561,72846525437937515333238830),(564,1139497026381037614),(567,4464630029828476895258),(568,103371201177185291808202822),(572,1121525514932789455),(573,94018043166766),(574,1288079526508888075),(578,130307833176253),(581,1558296054712647754),(582,704545),(583,1558296054712582170),(585,1139534414675681425),(586,59487983428382150590640564383324520527),(587,16980091048),(588,1035891143395065898),(589,10537361542),(592,103371644043208278906953783),(595,1747449987975569480),(596,5111781311226158132898731801182364),(598,436899197539844125),(599,995407130696958108),(600,581900129045392941349270601788),(605,846776797584769139),(607,51513710409124042249651836107134205999),(609,424),(611,986388935117963421),(613,129758144512046),(614,3691249690),(619,58830449360938),(621,129203958825006),(622,1892438),(625,8855504637148823732339),(626,120960977658003),(627,819748601005752435),(628,132503030833198),(630,12987052816778052313120),(631,563003285842821152),(633,1139510772894089331),(634,123709756276893),(635,1288077327485755424),(636,3247018808627060539418),(637,139104597278877),(638,12148097178),(639,100617327558790),(640,120410953302163),(641,1072090531616979522691956654086),(649,616564265563687257995042103411),(653,1013428677307007133),(656,123709823770657),(663,15436898419),(664,15705333875),(666,9335137985368885264541),(670,846853145309220564801958363154),(671,72846488553457116522037415),(676,3210102802481504583706),(682,113652235457531251960594505),(686,891425031574052344718489354278),(693,37783211994024354503131168),(714,481935743771099215),(715,517964540790104090),(716,284757040223115861970487869462),(724,9335137989766931775669),(725,626472621396740794924316057715),(734,896306371617738378730550288463),(737,1657386792527921200),(740,132505983983792),(751,114852565067381536404766771),(759,47832447057934),(760,15235440754),(761,15235178610),(762,14161436786),(763,124808731189362),(772,119857237205085),(775,4612194984015663063088),(779,7505070978810781986970028349177906),(781,8634112177563386011744),(782,517973337956999210),(784,626472622134709627167352127603),(787,119859452018715),(792,103372308143959300899389462),(797,1117019165787865203),(804,74962293205220159091564751),(813,1711436585663037532),(814,1711436585663037500),(831,309521584070576447957808676896),(834,213856219643910),(835,8486466158039661658246),(836,1085481322938507406),(838,222652312666118),(839,224851335921670),(840,1139534415481421978),(842,132506252378321),(843,3514655),(850,1085491219147604110),(853,3383583),(858,3547423),(865,3186987),(869,111834272426527470155358258),(871,463901001343385614),(872,3547439),(874,623996742093032377854448730280),(875,886401642377635721902182555727),(876,168780672630856),(882,3547447),(884,1085481319381712967),(886,14020088512500852293692),(887,8892344070006086434985),(890,12987052816778924843040),(893,224306009833544),(900,37783175096033157212422223),(902,3514703),(910,8892389116998886039767),(911,3449175),(913,3514711),(915,126458200178759),(916,9335133493865563725938),(919,3514715),(922,1288077325875019802),(936,1053968764359983142),(937,1035941176207073322),(942,103916265373864),(943,1135037413930401981),(946,76473192180282668304949362),(949,9334899244553942261792),(959,3416435),(967,9298212975317508284491),(974,1103499570611110003),(978,563016481593065532),(982,128104447197230),(984,420),(985,30790016974870),(990,9335169523761758765171),(1011,1135030266030686301),(1016,14362787863),(1032,8080637785666051260531),(1057,1053962166820683855),(1059,136354475982937),(1070,9150666052578712027296),(1075,69521278372141445091123346),(1084,13651153631026661179442),(1091,1139544861244612796),(1096,517972787932479526),(1097,9150593986729276547159),(1101,409871001766641678),(1102,3481959),(1107,8302021239149329752179),(1116,26391433527334),(1118,463901001410535438),(1121,13577348635934796931113),(1123,121504357154906),(1124,3579060206902842753046),(1132,3514721),(1135,3449143),(1137,3383643),(1138,29319845736440270149992480),(1142,563016481593032760),(1143,1013431426891784399),(1145,12986944727088460570656),(1146,139103322218696),(1148,3481903),(1149,1914056233065955342),(1150,8154019390161777516627),(1153,1745010702),(1159,9150593984536427307062),(1162,213310893555784),(1163,108207494967663784778072111),(1164,117659958247450),(1166,3416411),(1169,343),(1172,117659958247438),(1173,123709554925713),(1175,117659959156768),(1179,1008926173768187931),(1188,596758434119240261596547211430),(1190,3449203),(1191,8634058125027579117706),(1192,9298244509318241452204),(1193,968388282986643591),(1194,8634062630277010899082),(1200,1918659564040838266886),(1201,32340684347767820887670790),(1207,13208332681418425950255),(1209,8671010166567827783815),(1210,129207784038539),(1212,1139543212648317098),(1219,2040035),(1230,3481963),(1235,123709622509772),(1239,3416427),(1243,1085481323139809415),(1245,1135026960985759776),(1247,1080977166776803345),(1249,1085491220020134095),(1252,136904298930380),(1255,123709890977992),(1259,130304208887976),(1264,128658296430691),(1266,8634067138824709456076),(1267,1135037413930541228),(1269,13356005721448725102666),(1273,9298244509318241820880),(1274,111829881547431942942285874),(1276,12765709902292852490266),(1277,114363102093451),(1291,9298240006267967471818),(1296,8486466158589753508040),(1300,1540279456911474743),(1305,891425031574052344718489616454),(1311,10551947485560401297437),(1314,1288072926284955665),(1316,8634058125577939419334),(1317,9298244509318241714380),(1319,9335151511563212128460),(1320,15090724729618744590346),(1327,1058466322848104590),(1339,544988887400448032),(1348,76473745650166570851860680),(1349,120960977616923),(1365,1085497266998477000),(1367,132506990485680),(1387,9298244509318174744777),(1395,1540294300318351379),(1404,1612416773058781222),(1430,1288077325875019790),(1433,9298244509318241714379),(1435,1085485721589465289),(1442,856757874586225719177231654945),(1447,936862535436583047),(1448,12618090910408166268950),(1453,1117012018962530509),(1454,614088989948012807706455433376),(1506,1135011021960126620),(1508,986402131404865678),(1511,1135039063399309484),(1523,1049465171377447046),(1524,1035947225669755014),(1526,129207784546474),(1530,1135026959375073312),(1531,15033565217),(1535,623989789920938291659305222299),(1536,12987016787981905813536),(1538,13824811023),(1565,1053969871657287846),(1567,1139540462124204220),(1577,1085491220020134100),(1590,10470162465),(1597,1085491219280551951),(1599,8634058125027780444298),(1604,1013428127618662560),(1607,1080994218401956011),(1626,981870491076845706),(1634,69521536640073127620591777),(1645,1085495068646301872),(1648,111225787635561995961163824),(1652,8265123242997524987979),(1657,1085495067438088337),(1658,1396163716999208998),(1681,8486515704233438339277),(1682,213858702778378),(1688,1013430876934668495),(1690,1121528813467697312),(1695,299598718729367594470465421318),(1701,222654258888719),(1710,8302021240799134081227),(1714,1010267275345448851108805279782),(1721,1121528812259319953),(1722,1085494517682217105),(1723,96768164479022),(1732,1099002567986659442),(1736,981902378725490711),(1738,4888640139939974774716667598012592),(1740,119857237680263),(1741,1085481323140030609),(1743,614091105900292572028834799814),(1746,9298244509318241558704),(1747,9298212975316300472413),(1748,103912171069467),(1755,108203104088588605979025455),(1756,8670983143871089336523),(1766,9298244509318174343337),(1767,14905478146905801613352),(1770,138548934877277),(1777,9335065932723656450247),(1782,1053957225595887754),(1785,16644489273),(1790,1277985),(1796,1835041),(1808,96766553079847),(1809,2039922),(1819,2039894),(1854,12765664862997775466522),(1858,132503030800430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2536501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ac42883411099 0x21941d487fa819f 0x33c07780c5005a 0xd3c09a845908a6) (w 0x1c8c397862b102e 0x7dc35a87390e1a 0x4065835d0836 0xb600a80111c46)) (q (w 0x1ad407381351c6d 0x32c0fb872f06ba 0x540168e230002 0xf5c08040018022) (w 0x1f0c04f80cd0776 0x17c136813d012a 0x69402083370446 0x215429281dd13d6))) (q (q (w 0x1fcc428884d109e 0x130c4ce835d0d6a 0x28ca016c52f04be 0x10669281a70eaa) (w 0x95c11e833b0db1 0x27ac2f2845908a6 0xc843ff80b913ea 0x50407a87fb0ff2)) (q (w 0x205c017821907e2 0x7ac1bf802d0c56 0x1ec44a684c3133a 0x4400a852f04be) (w 0xb60088e230002 0x4dc017c437008d 0x20e43c78525007e 0x21dc42a886b10e2)))) (q (q (q (w 0xd7435a852f04be 0x130c4ce81f70e1a 0x245436181b4813f 0x183c25a80db03a2) (w 0x300401f81dd0b16 0x2144426884f074a 0x1ce41ae86b51056 0x7dc386841b0ee6)) (q (w 0x10fc1c183128173 0x2cb407a80f90916 0x205c09a83f101a2 0x13bc25589bf0c56) (w 0x1c8c397809f0172 0xd740fb81b30d6a 0xb4711852f04be 0x600880150002))) (q (q (w 0x4fc073805f0381 0x382400040118276 0xd7435a82d88003 0x8b4007402d902e) (w 0x1cd44fa80e7126e 0x1fd4711862b102e 0x440d409f9096 0x46404d83e48003)) (q (w 0x167c1f9830902ce 0xe5c0e040b9858a 0x123c1f380e7089e 0x4405e83370916) (w 0x1e8c40b86b511c6 0x196c228845b0f52 0x209c2fe84ab0ad6 0x160c2c385891032))))) (q (q (q (q (w 0x20940b080b90a5e 0x9344134011858a 0x116c16c86ab0e72 0x58405c8233102e) (w 0x441280111032 0x17c07640cb802a 0x1ad4471813d13f2 0x205c37a87410e72)) (q (w 0x32c3ff84ab0466 0x440bc80e71032 0x40b080b903d6 0x461628825002a) (w 0x129c43582f10d09 0x3d407c84590956 0x39f45a8843f0916 0x247438f881907e2))) (q (q (w 0x34416c86ad0d5e 0xb144c38587066e 0x12ac22e88e48197 0x388c3f987ff07e2) (w 0x161c19b862b102e 0x205c06582c5130e 0x2e40088e230c56 0x206c00a800102c2)) (q (w 0x441348bf68023 0xd2008c2c50002 0x8cc01640358a5e 0x5400887ed006a) (w 0xb2c30440119c12 0x2aac1d18c3f14ee 0x187419b8589166e 0x18ec40e881f0932)))) (q (q (q (w 0x15a016c825034a 0x15e32a82931b52 0x5841ae86b50ed6 0x1fb440c802d104a) (w 0xb60008011002a 0x3640b382930765 0x8c02f80e7018e 0x14d205cc233012a)) (q (w 0x11a418f8081136e 0x34405c40cb8596 0x1fcc48784ac8173 0x205c06580b90f9e) (w 0x7ac00a802d0466 0xb6000801102c2 0x11443f680df102d 0xdfc0968e230c56))) (q (q (w 0x2e4016881a8173 0x2542016c001002a 0x209205cc161077e 0x32e00a802d1376) (w 0x17c4a78335035d 0xc6402083a3012a 0x1efc5fa806109de 0x207440f89e1104e)) (q (w 0x22741bf85b71032 0x5403e81eb0986 0x4401680cb0c7a 0x32c71187ed0002) (w 0x403e8bf71036 0x1f600a8818805b 0x4dc21b81d507e9 0xcf442180ab08fa)))))) (q (q (q (q (q (w 0x205440e881f13c2 0xd7435a807d0fda 0xb400a84c3133a 0x13440e407d8022) (w 0x1c8c41287ed102a 0x1f4119881703ee 0xfdc023404d805a 0x136026881a80fb)) (q (w 0xcc51980e90eb5 0x4dc17585251192 0x21344278d91165a 0x227439187f31056) (w 0x1ad440b81350986 0xce0fb872f06ba 0xef4347807114a1 0x3bc06288f30872))) (q (q (w 0xcc1f880f501f2 0x39c391841b0e72 0xd7435a8817026a 0x2162019c1f70e5e) (w 0x18ac0198857013e 0xd7435a863d0b6e 0xce71187b1129a 0x11f409b807d0e11)) (q (w 0x209c40a89e1103e 0x130c4ce835d0d6a 0x1fb440c8e2300fb 0x400a804d0066) (w 0x67048011005a 0x61a008c0eb030d 0x4600883590006 0x125c194805f09b5)))) (q (q (q (w 0x20f2016c52f04be 0x1f9c31c84b107e2 0xae4016830f10c2 0x126c1578e090fb6) (w 0x3ac1f483b109fe 0x212c29782c50002 0x25d40e0402d802a 0x44016835901a6)) (q (w 0x65400080150a5e 0x23400040118002 0x20ac31c8494805b 0xce41084c3113a) (w 0x2ac01f84370145 0xd7435a8815067a 0x130c4ce81f70e1a 0x136059800b1042))) (q (q (w 0x30041d6845b01fd 0x1344178353067a 0x7dc3868739051a 0xba026c41b1042) (w 0x20dc176833d007e 0x1c341ae86b5009a 0x2084261899d03ee 0xbe01980b30016)) (q (w 0x3002019c65501ba 0xcc01788311b4e 0xbe410841b0e72 0x207440a86d71049) (w 0x2084017848d103e 0x2102017c4c3113a 0x87c41d4033846e 0x165201fc82b0f86))))) (q (q (q (q (w 0x1a1437d84a707da 0x11f427684370d1e 0xfc40a833d11e6 0x1ce41ae86b50066) (w 0x76c00586390836 0x20940ed8bf700ea 0x440008015005e 0xbbc44d402f805a)) (q (w 0x10dc23e804700e2 0x33a441680bf091a 0x212c42c885f0c36 0x1ad44ce802f10ae) (w 0x44016835d0986 0x18b40008195002a 0xb241b640018002 0x454023401182ce))) (q (q (w 0x25200ac33d0a4a 0xe7c227805f017a 0x357447789cf05f2 0x4202850109ca) (w 0x1ffa016c47b0c76 0x1e8c25286ed046a 0xa8c20d849d0d22 0xb9c15b82b900be)) (q (w 0xb441284fd0976 0x23bc24e402d8002 0x3574181839f0656 0xb4040863b1792) (w 0x10144aa402d8002 0x1bba017c2c508f6 0x1a442628bcf0436 0x10142728167010a)))) (q (q (q (w 0x7045f684cb07c2 0xbc12c84e709fa 0x14bc000863b05ee 0x16ac24f402f805a) (w 0x21e40c640338992 0xae4158822d052e 0x69440f833102ca 0xf9c00083fd0066)) (q (w 0x10844aa87b1129a 0xb417b84e7058a 0xa201fc02f000a 0x2abc19981ff03fa) (w 0x314c4e789e713e6 0x110c224803f0d2a 0xff401981b90896 0xbdc162842112aa))) (q (q (w 0xb4017800509ce 0x2d3c17040298002 0x131411f402d822e 0x348c040802c805f) (w 0x5e429682330692 0x4017800701ca 0x10742f88148805b 0x97c2fb81e6805f)) (q (w 0x8140f18433044a 0x22c01781cd003e 0x7041ee83d909fa 0xd2200fc001058a) (w 0x1fc43d9402f837e 0xada01fc7ed1be6 0x7c296802f0bea 0x12c13740478052))))))) (q (q (q (q (q (q (w 0x2402384a30097 0x7c296802f075e 0x37b428c40478052 0x67c412404d893e) (w 0xf9c40b81f70e46 0x8cc00f800312aa 0xe0148047005a 0x19a428c8db90c75)) (q (w 0x11e1df8cda8053 0x26c014825f0866 0xf642c384cb09fa 0x14bc16280350382) (w 0x10b415280b680e3 0xb7c2718a4f0ce2 0x112422684451a62 0x6fc63f805111ea))) (q (q (w 0x195431382b080eb 0x18ec03a805f027a 0x403881f70d2e 0xc038801d0006) (w 0x292200ec0010372 0xf3409783c71bc6 0x204181805080eb 0x18ec03a801d08f6)) (q (w 0x76000800300e2 0x216261899d0181 0x22e000807102b9 0x236227830b0ddd) (w 0x76001801d0115 0xac4045c2b902c9 0x213a051c071013f 0x2ae426885503ba)))) (q (q (q (w 0x28c05bc22d0355 0xc0008071003a 0x205c3f886308147 0x2f9c1be85b2817f) (w 0x80c0ff83390baa 0xf340338d9f0102 0x400180710146 0x35da00ec01d0372)) (q (w 0x28e4a886d50336 0x4038801d02b9 0x2ac428401d8006 0xacc02b88188157) (w 0x2dc15a405788be 0x7402b81650572 0x403881f70d2e 0x1d404640578006))) (q (q (w 0x2d405680110866 0xadc31d89a7000a 0x1c409784e709fa 0x23b441340758002) (w 0x27cc4e184511be6 0x2062046c3cd064e 0x3a1404687ed00fa 0x209402b80750172)) (q (w 0xc0008071003a 0x15e49780c6803b 0x6fc16282330126 0x1f61b4822880eb) (w 0x1d600e800300e9 0x31fc47a847f0ec9 0x6fc001807503fe 0x411982c50e52))))) (q (q (q (q (w 0x28fc3e94075803a 0x205c046c8190fda 0x7dc34b84690466 0x2b612284308127) (w 0x8cc1b581d9102d 0x205205bc1f70d2e 0x205c0fb870d00fe 0xc05b809280ff)) (q (w 0x6e400e80ad02ce 0x86c119807e8127 0x2b40b380750126 0x15a03ac1b9003a) (w 0xb140df801d0466 0x162c41340578006 0x1c5c29e84890af6 0x48401b80a70d1e))) (q (q (w 0x1a5c0688735165a 0x130c4ce81f70e46 0x205c3f6881f1042 0x20402882e30606) (w 0x69400e80570016 0x2e162800300ea 0x34428181371029 0xdc02f8e20806f)) (q (w 0x1f43ff4037965a 0x7411940578fe6 0x7dc34b803680fb 0x208402b881706ba) (w 0x1d40d2801d00fa 0xb14001800b06be 0x3384413400b837e 0x1dcc4108825103a)))) (q (q (q (w 0x2c107881f0836 0x3652005c2c500ea 0x1fb202bccdb0ad2 0x7dc1ae8697006e) (w 0x15c7428233102e 0xc05681671d0a 0x2c11981b9058a 0x28a001c01d0002)) (q (w 0x5cc3df4037925e 0xf9c40e87ed102a 0xecc12282711b12 0xa0c742806702ce) (w 0x205c001803703fe 0x6e4296800b0466 0xe00e8001058a 0x109a005c1eb02f1))) (q (q (w 0xe00182b7045a 0x763fc817d0ff5 0x1efa01bc08112a5 0x1fb202bc815148a) (w 0xe00180e7099a 0x103c6cc84930455 0xf3a03ac185057e 0x26c014851909be)) (q (w 0x117c31d8db900ea 0x14bc265858704be 0xe5c65a844e8053 0x1924173840b024a) (w 0x18ec64480370e3a 0x132c01483cd08c6 0x14bc000858717da 0x137c27d402983d6)))))) (q (q (q (q (q (w 0xee415781130162 0x1f60ad84a8806f 0x7c03fc10b1bf9 0x7e001820d0c76) (w 0x401a802900e1 0xd62014c01f058a 0xf7400585f312ea 0xa400f82c50382)) (q (w 0x7e10d814a8017 0x5a4014cdf319e9 0x240c372805f0246 0x1c606880e706ba) (w 0xb0c163801f02cd 0x1fb4038848c803f 0x253a005c0030016 0xa038c43f05c6))) (q (q (w 0x14445ae4093859e 0x8340a185210a36 0xb4051cdfd0137 0x24c00080030016) (w 0x37f4085809a805b 0x2c0018001005a 0x960a180248017 0xc1a016c7270221)) (q (w 0x52c246892b08a2 0x37f43f6848d01a2 0x11ec1ce81668127 0x2c049409b8372) (w 0x164001c0010006 0x39c02c400b81ce 0x132c127825e80b3 0x24e16283dd0b0e)))) (q (q (q (w 0x2a605484c91a61 0x17c5e4833700ed 0x1a5c23089af027e 0x348c4e480a903ee) (w 0x18ac3f8852f0126 0x205a03bc0030002 0x2a622884750872 0x18ac40b8727087d)) (q (w 0x694264801d0186 0xf9c054804d04b2 0xbdc0fb872312aa 0xc03b852f0126) (w 0x10c0cc40778002 0x400180e5057a 0xf744bc80988087 0x10c0b0852f058a))) (q (q (w 0x144c2b289ce8127 0x2a4158838718a6 0x100405a81670e46 0x108474281f707ce) (w 0x10c049804912aa 0x1dc0b083630c56 0x164000800305ee 0x19a428c40438006)) (q (w 0x7041ec80498726 0x1d4024803680b3 0xd544e485a700b2 0x2fb4265803504be) (w 0x400182c50b0e 0xb7c69840378a5e 0x23d42388a8908a2 0x205c4a78c7f05c6))))) (q (q (q (q (w 0xc315892f0c56 0xdc0fb87230002 0x1c2024c1eb0086 0xfc449480d100be) (w 0x7dc39180ab003a 0x9ba00ec81703d6 0x18ac00e81a5125e 0x10c01b80030092)) (q (w 0x10c01b815c803b 0x18ac365401d803a 0xc00e82b7045a 0x10c01b84610efe) (w 0x192c0cb400b8016 0x56a00ec9c90c9a 0xde28c84fb07be 0x23d428a809702b5))) (q (q (w 0x4c40a3803709be 0x2c0008003003a 0xde3158002803b 0xb1402384fd0865) (w 0xdc400d89f2808f 0x33143268b328037 0xf3400d8d351386 0x4001801d0086)) (q (w 0x12ba00dc0370016 0x136421586530eba 0x11c5ff84631386 0x161c5f684cb08f2) (w 0xf34191801b058a 0x10c29780010006 0x2e00e800b02c2 0x24a402f812904dd)))) (q (q (q (w 0x1184001862b135e 0x39c021800b006a 0x388c001862b1232 0x13d46fe400b8006) (w 0x6b4005401b8286 0x47200ec0010006 0x94261899d01fa 0x2c00d801d006a)) (q (w 0xc71180010006 0x2e12e88248007 0xa0200ec4a11049 0x32d40b38177068e) (w 0xb1415782cb0526 0xd342378816806b 0x18e4134807d01ce 0x7a401a825f004a))) (q (q (w 0x209427f83b1055e 0x14bc31684cb07d2 0x400980e5032a 0x25d201ac2c50006) (w 0xf7412484ff0a5e 0xc00080130382 0x43c0044037858a 0x40098043821a)) (q (w 0x652009c0370006 0xc00980d30a5e 0x1ef2009c037006a 0xd626486910802) (w 0x323c1d582b902ca 0x11ec31c80011a46 0x3ac00384ff056e 0x18b40098003032a)))))))) (q (q (q (q (q (q (q (w 0x189c09e40378006 0x3ac0df80c700be 0x13fa023c1f70d2e 0x18e402382b70716) (w 0x19540f0829302ce 0xeac01b80130002 0xae40b2800301d6 0x65400980eb0756)) (q (w 0x11e001862d0006 0xdc02381ad0145 0x1bba01bc0130002 0xa4c00884011d0a) (w 0x7fc2ea40118d22 0x11ec00880670ebe 0x13fc31c82b71a46 0xc07580070756))) (q (q (w 0xa008c001079a 0x7fc2eb40478c72 0x6fc02380c717ce 0xf346cf800301d6) (w 0x105415b40498002 0xc9c2eb84e900b3 0xc0088049074e 0xa008c001079a)) (q (w 0xdc00880678c5a 0x107c5ad40118026 0x132424f804d06b6 0x6fc4aa80470002) (w 0xc04583aa806f 0x44296802f006e 0x10840ca402f8026 0xc0df802f000a)))) (q (q (q (w 0xbe0098011008e 0x91c408804b0841 0x11c0178249056e 0xbe00180130022) (w 0x4400180850329 0x12e0d2802f0026 0xadc11686390d95 0x9243d8894d005e)) (q (w 0xbe00980030096 0xba025c1e100b1 0x302017c0030c5a 0x654261899d006e) (w 0x69400980110006 0x59c1c38280806f 0x91c09581fd1d0a 0x11c4aa8421015e))) (q (q (w 0x6fc0dc8003032a 0x5dc0fe86d4809b 0x13406040598372 0x130c4ce81a5006e) (w 0x44001802f032a 0x2f1409340378026 0x13626382b3056e 0xcf423e84370029)) (q (w 0x207440f88151032 0x26740fb870d0d2e 0x12c02680158986 0x4c0088037074e) (w 0x40178195004a 0x46001862d0006 0x1a5c09e800d0045 0xb4412400d83ee))))) (q (q (q (q (w 0x43423d80eb0c72 0xc261889d0022 0x31b409e402d8026 0x11ec02f826d0206) (w 0x4c00180eb018e 0x3040df801101ce 0x1a5c4ce802d008e 0x4c0d281f70986)) (q (w 0x2792016c003032a 0x221c23d879d01d6 0xc000810d0992 0xbe00882a90026) (w 0x4bc01780490029 0x18e40ca80250026 0x560018001005a 0xbe0fb869700ad))) (q (q (w 0x43423d80eb01c6 0x164008802501ce 0x4c0168001002a 0xa0c09540378006) (w 0x124011802f017a 0xb40128015006e 0x4c00081b90556 0x5600880e70006)) (q (w 0xb612082a70c41 0x4641a3829f0501 0xabc149816702ee 0x440fb8697005a) (w 0xc0f08013002a 0xb600181950002 0x83c004808f13f5 0xbe00180eb067e)))) (q (q (q (w 0x4c016815702c9 0xbc0084037802a 0x91c20d8773002a 0x9d2017c003006e) (w 0x4400a80e704fe 0x1e3a023c003006e 0x41473e80e110f2 0x123403f809d0c2e)) (q (w 0x8b40178047041a 0x1cbc44e894d006e 0x40fb84c30f62 0xb4009801101ce) (w 0xaba016c003032a 0x1efa017c1e105a2 0xd941b383eb00c2 0x155440b805f0bca))) (q (q (w 0x3409e85fd0f4a 0x209441389e10c72 0x39c15c881d103e 0x106c3ca81f70d2e) (w 0x2534261899d113a 0x4415781950f62 0xb401283a7005e 0x40018013002a)) (q (w 0x91c219833e8003 0x5401680010482 0x603380110006 0x1efc40d83bb06dd) (w 0xe0bd8d770436 0xc0b3843102c9 0x18d440b81b9004e 0xac415c83dd0002)))))) (q (q (q (q (q (w 0x2fa001c8211c12 0x222006c05105c6 0x11c4449890f07e2 0x460fb8723102e) (w 0xd4009c3dd013d 0x431a88a709c6 0x9c006401587ba 0x1c8c0008635102e)) (q (w 0x28fc40c400d83ee 0xf7400640278fda 0x4a006c003002a 0xe001800d01e6) (w 0x152c19687ad0ad9 0x6041828081073e 0x14c4001847b001b 0x41ba83dd0002))) (q (q (w 0x1a5c007808c8007 0x108440b816503ee 0xae431a81bf0006 0x4e00083dd0562) (w 0x10c4007809b18d9 0xac415c801302ca 0x18d405d401387ba 0xca00ac0030002)) (q (w 0x205c01389550802 0x400786350fa6 0xf740fb8697037e 0xf7400182b902ca) (w 0xe1588013002a 0x22a007c00f1bf9 0xc158800f07ba 0xe15b800106ea)))) (q (q (q (w 0xc1168635007d 0x13f40b340038002 0xb941cf400f89e6 0x60418280810a96) (w 0x206c39c83428027 0x2cb435588270fa6 0x150c6bb805f104a 0x116c33f40159b4a)) (q (w 0xb6413881b1baa 0xbf40b383450029 0xbe0dc82c50a62 0x243c3fa84bd0cfd) (w 0xce3fe87ff0f9e 0x25242e78541073d 0x7f45e4834b0ebe 0xd6162800103fe))) (q (q (w 0x59c1a2802f0065 0x6e4162853105fa 0x1752017c8170572 0xbc1e688a70ebe) (w 0x4c23d8635006a 0x400182c50a62 0xfc40778548806b 0xb8c01688530fca)) (q (w 0xcc01781ff00a2 0x6e417e8167068a 0x14c431a88170572 0x111c3af402f858a) (w 0xf3466d85d50a82 0x1442a081ae806f 0xbc1e6803703fe 0x4c23d82b1006a))))) (q (q (q (q (w 0x417e81670862 0x6e400182c50a62 0x59c009847b0486 0x6e4001800105fa) (w 0x3732009c2c50a62 0x18d4210402f9d0a 0xd616281bf0002 0x211c034802d03d9)) (q (w 0xcc068801503fa 0xbc0b382c30572 0x5640b81b9058a 0x11443f689231451) (w 0x5456b89cf18a6 0xd42008405102e 0x44aa826307ce 0x4c0df81b90006))) (q (q (w 0x9840b34015858a 0xb60dc84310c6a 0x18d440b81530639 0xac415c80150586) (w 0x4c016802f02ce 0x400182c50a62 0x82440a40158372 0xbfa016c81f1032)) (q (w 0x3bc1b040338ac2 0xcc08487d31032 0x59c121847b0302 0x431a826101aa) (w 0xb1429881b90006 0x209a019c0150026 0xd431a8817005a 0xc01781670486)))) (q (q (q (w 0xcc00a81b90002 0x3822009c2c50026 0xc0098015804a 0x6ec2d1853e8027) (w 0x102427e81670866 0x9600980010006 0x13f421982d51b49 0xc204800f0566)) (q (w 0xdd401280130002 0x12cc2cb40038002 0x39c13c8000801f 0x3cc70440138006) (w 0x20640078826804b 0x43408180250fa6 0x39c000800d08f6 0x3624682c50a62))) (q (q (w 0xd840a183d31c11 0xd82007c20d01ce 0x4c106800d00fe 0x36162800301ce) (w 0xdd400680150025 0x126c6fe400d8002 0x34001800105d2 0x7c25d40258026)) (q (w 0x41c19f80f104a2 0xc6fe80010206 0x206200fc013001a 0x1f4c41380310086) (w 0x3c24680e70936 0x2172007c1f70e5e 0x17461d8bf70342 0x60419f81550042))))))) (q (q (q (q (q (q (w 0x9400f800f000a 0x50c00680030002 0xdd400980150026 0x18a400086370002) (w 0x1e436740018002 0x440e87ed0ea6 0x96c31d4003834a 0xf409e40058002)) (q (w 0x53440d400d812a 0x205c51f87d306ae 0x301452f862b1032 0x142b7800d00be) (w 0x1fb440e81f70d2e 0x30c145400f8002 0x245c3a885530122 0x5c43df800f103e))) (q (q (w 0x195440e87ed03f2 0x208400084c3113a 0x8bc1428276801f 0x22e4109821102be) (w 0x4e0b887b111be 0x4c0d281cf036d 0xcdc21b8d4b0d8a 0x58c1e28819142e)) (q (w 0x1efc02f8c0500d6 0x14bc40e81f9001a 0x1fb40fb86970ade 0x8bc38b82308027) (w 0x69c4b1868f0b7a 0xa2c05080cd01a2 0x22442a885530362 0x245c4f0817103ba)))) (q (q (q (w 0x227440e8827103e 0x1dfc4d787ed0986 0x3c410801308c2 0x352c6e7400f8002) (w 0x23e436788b90582 0xada009c1710986 0x8bc0098015834a 0x33d413e822d0472)) (q (w 0x1ec446f881d02e2 0x43f6848d01a2 0x46a009c00f1042 0x3344b1822f0bfe) (w 0x2244048828b0142 0x207c48b81710aae 0x227440e88250fda 0x7e3d8894d0986))) (q (q (w 0xfbc4bc8003029d 0x157469287548007 0x2440c4828b0362 0x5c402a896f02ce) (w 0x20743f6881f13c2 0x130c44e86550b6e 0x4002863d0006 0x32001c0130a5e)) (q (w 0x2002c1f70d2e 0xa440b400d84b6 0x5c43d888df001a 0x863f6881d0002) (w 0x96117828704ed 0x1494346816f02bd 0x28406681b10352 0x227404a86cf000a))))) (q (q (q (q (w 0x5c4012894d0986 0x3592012c7b111be 0x3340c881b10d1e 0x25445e86cf0142) (w 0x5c429c87b1129a 0x1d42014c4c3113a 0x19460287bf0dd2 0x20940b8802500be)) (q (w 0x2582012c001103a 0x135c14885930076 0x9f2016c6cf0c3a 0x1ec446f817101f6) (w 0x64c67a402f8002 0x14e42ae831705e6 0xdda018c17112de 0xce1d18c7b07a2))) (q (q (w 0xe7a01ac1211c6d 0x17c0008a5f0066 0xd41718c050067 0x1d6438080310bc6) (w 0x18f42db8d4b0d1e 0x7dc46c806b00de 0x15bc002807300ca 0x227407d802f0472)) (q (w 0x43d888df0986 0x20bc6b987c6806f 0x8d401dc07300ca 0xc000803702ce) (w 0x14bc0098021037a 0x142928028806f 0x1f2437480348053 0x1c0401885250bc6)))) (q (q (q (w 0x8e46a5868f0eb2 0x18f42db80fb005e 0x1ec446f84c3113a 0x1ac039806f00be) (w 0xb201ec00100ca 0x29412a818b12c6 0x104011827b04fa 0x14946db8891062e)) (q (w 0x1ac01e88311072 0x5c4014806f00e6 0x130c44e863d0b6e 0x4011c7b111be) (w 0x7a44eb82b2805b 0x59c1e882210baa 0x19401d882f0f8e 0x4016823500e6))) (q (q (w 0x4c0108003006e 0x74410b40038fda 0x8645e86cf031e 0x205200ac0150d9d) (w 0xd4171814b0d12 0x1d6438080310bc6 0x1cc0358d4b0d1e 0x18f400a805f00de)) (q (w 0x9f41168239059e 0x130c3d8889d11be 0x3442db800102e2 0x4c001848d0fda) (w 0x21c0104003903a 0x208200ac5b70296 0x860b588b90426 0x209a016c1711171)))))) (q (q (q (q (q (w 0x1c043ad80310bbe 0x8e415a868f0572 0x160c2c4802f045a 0x1e8c297802d034a) (w 0x237c261889d0836 0x1ac039806f0f62 0x18f4000856f000a 0x33cc57c8032805f)) (q (w 0xce0008c050f7e 0x3c2db802f041e 0x22740fb88d902e2 0x207400280650986) (w 0x34fa017c0010ade 0x20640e984bf086e 0x30142fe8a5f0cba 0x23e420d87a3104a))) (q (q (w 0x17c3d888df0986 0x209c002806b00de 0xcdc000802d0ade 0x6942c185870b12) (w 0xca01ac001005a 0x22740fb88d902e2 0xd410780650986 0xc129800f005e)) (q (w 0x15bc40e80050a5e 0x3240a240058002 0x694107802c805f 0x141498979008a) (w 0xc2978001103a 0xc2002c7ed001e 0x1a3c380875b0882 0x16dc017806f00e6)))) (q (q (q (w 0xc601c863d02e2 0x1400780230049 0x7a011c001103a 0x227401688bd0062) (w 0x19543d888df0986 0x1cc2e4812c804b 0x431e839b0052 0x9400f820f0b6e)) (q (w 0xc40e80230caa 0x1fb40008005001e 0x301403d8e08800b 0x237c67a801500be) (w 0x440e81710f62 0x50c3f6848d04a6 0xe0098003000a 0x1372002c7ed01ee))) (q (q (w 0x3e1ae86b50e6a 0xa2c15a8189092d 0x1b9413e822d034a 0x373c0fa401386ba) (w 0x352c12a80130042 0x1b94017827d04f6 0xf52009c35d0da2 0x5620d87730636)) (q (w 0x258411782850f65 0x5ac09c806f00d6 0xc541c4401f8002 0x1ecc21d8207082e) (w 0x7c05280a715ce 0x7cc00a858f0b1a 0x7dc391801303e2 0x208409c80e70002))))) (q (q (q (q (w 0x140078635102e 0x4e0008c05103e 0x4842d4845b11f9 0xb8c17d8301102e) (w 0x59c1cf82930c6a 0x1efc4128d7507a2 0x154032805f0caa 0x3c09c80010c52)) (q (w 0x140008013180a 0x25406884dc8027 0x1fb40028013002b 0x7e4b981508027) (w 0x2054010c20b0001 0x962f788168047 0x12014c6290009 0x1c8c12e402d8c6a))) (q (q (w 0x17bc02f801f03ee 0x4c41280d10002 0x205c0148023000a 0xb40124013805a) (w 0x4e00987ec803f 0x1431a805b102d 0x40398029106e 0x16c43d401f803e)) (q (w 0x8e31a88170c52 0x16643e983571035 0x1943df8819004e 0x9600081f70d2e) (w 0x940fb87230015 0xb440b800b86fe 0x3c073813914be 0x7c00a805f0a66)))) (q (q (q (w 0x64c2e14027800a 0x7cc0f7828b04f6 0x207c19b858b0af6 0x17c1bf80251792) (w 0x106c3b9835d0dca 0x960008461135e 0x230c2bd81f30515 0x1dcc40f88250b16)) (q (w 0xa623089af0836 0x9401483810015 0x4e4410800100be 0x18d4007881701ce) (w 0x8c2998015004e 0x2e0028013003e 0x224c18a828f05e9 0x3e40b804f0022))) (q (q (w 0xfc41e081590fa5 0x1ec19b88190f7e 0x7ec40d40118d4a 0x18d440b80d1104a) (w 0x2a2c27c40158c52 0xb8c4e18451083e 0x229c1cf89cf05c2 0x17c00a83cd15ae)) (q (w 0x18d440b80d1012a 0x3441bf800e802b 0x44037806b102e 0x25402f8065002a) (w 0x4c00586290a66 0x9c31a881701a2 0x1fb40008005003e 0x12005c637000b))))))))) (q (q (q (q (w 0x13dc40b400f8c72 0x40fb8697102a 0x4e31680048023 0xed2008c00f0021) (w 0x1c00484ff021a 0x195446340078002 0x5624081630056 0x47a00fc3550389)) (q (w 0x14bc05980150c72 0x1c08f401581d6 0x4c0058639002a 0x4407580050022) (w 0x366c0b34015800a 0x10a41e881831442 0x1a1c0048083021a 0x6f4000835101ae))) (q (q (w 0x18e408f801f002e 0x7dc34b852f002a 0x1400880130016 0x7e00b80628013) (w 0xf0c1dc88670565 0x794525848509be 0x336c2e882db1386 0x367c5f3830d17d2)) (q (w 0x5c003801f079a 0x540058009001e 0x4c00880050002 0x2092003c01b000b) (w 0x1fb4002848d00b6 0x1c70440098c52 0x30144814007800a 0x1424687ed01a2)))) (q (q (q (w 0x2400180e70002 0x37f400240038c6e 0xe8c0298e088013 0xbac00388190032) (w 0x4001881d102a 0x12001c005091a 0x72c5a2400b9c12 0x1c8c0a1851b08a2)) (q (w 0x52c24681f70e5e 0xc00580091032 0x654001c007000a 0x1e0018374800b) (w 0x343f88e090719 0x1b41ae40098002 0x72400e400b8186 0x843f6400d903a))) (q (q (w 0xdd4006400f902a 0xf6c41280010006 0x12346fe87ed0296 0x240078143041a) (w 0x5c41504005800a 0x1fb4410881d104a 0x1fb4005881c8013 0x1c00181950002)) (q (w 0x83c02f88fa8017 0x115c099807b0dc2 0x1c40e800902e2 0x1fb424681430002) (w 0x20940018005032a 0x58e0907c6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h32 h55 h59 h61 h76 h79 h95 h96 h97 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3925 u32 32) u76 76) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2536501 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4050 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1161,Z2097,Z2971⟩,⟨Z345,(R Z1388 u95 95),Z2276,(R u63 Z3270 63)⟩,⟨Z643,Z1789,Z2449,Z3651⟩,⟨Z962,Z1959,(R (R Z2747 u119 119) u125 125),Z3837⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4075 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1224,(R u98 Z2148 98),(R Z3015 u114 114)⟩,⟨(R u1 Z420 1),(R (R Z1471 u31 31) u61 61),(R Z2327 u125 125),Z3397⟩,⟨Z695,(R u34 Z1814 34),(R Z2487 u128 128),Z3721⟩,⟨(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),Z2782,Z3868⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4119,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1262,Z2198,(R Z3092 u59 59)⟩,⟨(R u15 (R u12 Z517 12) 15),Z1510,Z2354,Z3496⟩,⟨(R (R u15 Z750 15) u31 31),Z1868,(R u123 Z2628 123),Z3764⟩,⟨Z1064,Z2039,(R Z2880 u55 55),Z3906⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4140,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u82 Z1316 82),(R u12 Z2232 12),(R Z3201 u61 61)⟩,⟨(R u12 Z575 12),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2374,Z3577⟩,⟨(R u82 Z906 82),Z1905,Z2679,Z3805⟩,⟨(R u82 Z1109 82),Z2058,Z2922,Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4056,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1179 u95 95) u119 119),(R Z2114 u97 97),(R Z2989 u50 50)⟩,⟨Z377,Z1403,Z2294,Z3321⟩,⟨Z653,(R Z1794 u97 97),Z2457,Z3683⟩,⟨Z970,(R Z1979 u55 55),Z2753,Z3843⟩⟩,⟨⟨⟨Z139,Z4103,Z139,Z139⟩,(R Z1233 u96 96),(R u98 Z2158 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨(R u65 Z441 65),Z1481,Z2331,Z3458⟩,⟨Z717,(R u98 Z1829 98),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3735⟩,⟨Z1027,Z2016,Z2793,Z3879⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4123,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1274,(R u123 Z2210 123),(R u123 Z3099 123)⟩,⟨(R u15 Z524 15),Z1535,Z2358,Z3536⟩,⟨(R u15 Z781 15),(R Z1877 u33 33),(R u123 Z2640 123),Z3774⟩,⟨(R Z1071 u81 81),Z2043,Z2897,Z3913⟩⟩,⟨⟨⟨Z310,Z4156,Z310,Z310⟩,(R u82 Z1325 82),Z2240,Z3223⟩,⟨(R u15 Z619 15),Z1754,(R u63 Z2385 63),Z3593⟩,⟨Z917,(R u34 Z1916 34),Z2692,Z3810⟩,⟨(R u82 Z1120 82),Z2065,(R (R Z2935 u59 59) u61 61),(R (R Z4019 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1186,(R u34 Z2122 34),Z2997⟩,⟨Z396,Z1424,(R Z2302 u61 61),Z3328⟩,⟨(R Z665 u79 79),Z1799,Z2472,Z3690⟩,⟨(R u18 Z983 18),Z1985,Z2761,Z3849⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4109,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1242,Z2170,(R u127 (R u123 Z3056 123) 127)⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),Z2337,Z3464⟩,⟨Z722,(R u98 Z1840 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3741⟩,⟨Z1039,Z2021,(R Z2802 u114 114),Z3883⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4129,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1286 u81 81),Z2223,Z3112⟩,⟨(R u15 Z531 15),(R Z1547 u96 96),Z2363,Z3543⟩,⟨(R u12 Z788 12),Z1892,Z2653,Z3791⟩,⟨(R u18 Z1077 18),Z2047,(R (R Z2906 u119 119) u128 128),Z3945⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4161,(R u15 Z318 15),(R u15 Z318 15)⟩,(R u82 Z1332 82),Z2252,(R (R Z3227 u125 125) u128 128)⟩,⟨Z628,Z1766,(R u63 Z2394 63),Z3620⟩,⟨Z935,(R u98 Z1936 98),Z2706,Z3823⟩,⟨Z1135,Z2076,(R u123 Z2952 123),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z4069 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1212,(R u34 Z2134 34),Z3004⟩,⟨Z405,Z1455,Z2320,Z3339⟩,⟨(R Z670 u79 79),(R u34 Z1810 34),(R (R Z2482 u111 111) u128 128),Z3707⟩,⟨(R u82 Z999 82),(R (R Z2005 u111 111) u119 119),(R Z2776 u50 50),Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4113,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1251,(R Z2191 u59 59),(R u127 (R u123 Z3063 123) 127)⟩,⟨(R (R Z506 u66 66) u76 76),Z1500,Z2343,Z3489⟩,⟨(R u15 Z735 15),Z1854,(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨Z1051,Z2029,Z2870,Z3896⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4136,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1299 18),Z2228,Z3196⟩,⟨(R (R Z561 u76 76) u79 79),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2368,Z3561⟩,⟨Z818,(R Z1900 u97 97),Z2665,Z3799⟩,⟨(R u18 Z1089 18),Z2054,(R Z2911 u128 128),Z3951⟩⟩,⟨⟨⟨Z332,Z4165,Z332,Z332⟩,(R (R Z1364 u31 31) u59 59),Z2261,(R u63 Z3265 63)⟩,⟨(R u15 Z633 15),Z1777,(R u63 (R u15 Z2401 15) 63),Z3639⟩,⟨Z949,(R u98 Z1943 98),(R (R Z2722 u55 55) u61 61),Z3831⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2086 u33 33),(R Z2963 u125 125),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4053,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1167,Z2102,Z2972⟩,⟨(R Z347 u79 79),Z1394,Z2281,(R u63 Z3272 63)⟩,⟨Z650,Z1790,Z2450,Z3661⟩,⟨(R Z966 u81 81),Z1962,(R (R Z2748 u119 119) u125 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4076 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1227,(R u98 Z2151 98),(R Z3016 u114 114)⟩,⟨(R u1 Z421 1),(R (R Z1473 u31 31) u61 61),(R (R Z2328 u111 111) u125 125),Z3399⟩,⟨Z700,(R u98 Z1826 98),Z2488,Z3722⟩,⟨(R u82 Z1011 82),Z2011,Z2783,Z3873⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1267,(R u123 Z2199 123),(R Z3093 u59 59)⟩,⟨(R u15 (R u12 Z518 12) 15),Z1532,Z2355,Z3517⟩,⟨Z777,Z1872,(R u123 Z2629 123),Z3765⟩,⟨Z1065,Z2040,(R Z2881 u55 55),Z3908⟩⟩,⟨⟨⟨Z306,Z4153,Z306,Z306⟩,(R u82 Z1319 82),(R u12 Z2233 12),Z3220⟩,⟨(R u12 Z588 12),Z1746,Z2375,Z3578⟩,⟨(R u82 Z907 82),(R u34 Z1906 34),Z2680,Z3806⟩,⟨(R u82 Z1113 82),Z2059,Z2932,Z3958⟩⟩⟩,⟨⟨⟨⟨Z88,Z4059,Z88,Z88⟩,(R (R Z1180 u95 95) u119 119),(R Z2115 u97 97),(R Z2990 u50 50)⟩,⟨Z378,(R u12 Z1404 12),(R Z2297 u61 61),Z3323⟩,⟨Z654,(R Z1795 u97 97),Z2458,Z3684⟩,⟨(R u18 Z972 18),(R Z1982 u55 55),Z2755,Z3845⟩⟩,⟨⟨⟨Z173,Z4104,Z173,Z173⟩,(R Z1234 u96 96),(R u98 Z2160 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨(R u65 Z443 65),Z1490,Z2332,Z3460⟩,⟨Z718,(R u98 Z1836 98),Z2525,Z3737⟩,⟨Z1032,Z2018,Z2794,Z3880⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4124,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1280,(R u123 Z2212 123),(R u123 Z3100 123)⟩,⟨(R u15 Z525 15),Z1536,Z2359,Z3538⟩,⟨(R u15 (R u12 Z782 12) 15),Z1880,(R Z2643 u119 119),Z3786⟩,⟨(R Z1072 u81 81),Z2044,Z2898,Z3916⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4157,(R u15 Z314 15),(R u15 Z314 15)⟩,(R u82 Z1328 82),(R u12 Z2242 12),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z620 15),Z1763,(R u63 Z2388 63),Z3594⟩,⟨Z922,(R u34 Z1917 34),(R Z2697 u114 114),Z3813⟩,⟨(R u82 Z1121 82),Z2067,(R (R Z2938 u59 59) u61 61),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1189,(R u34 Z2125 34),Z2998⟩,⟨Z399,Z1447,Z2307,Z3333⟩,⟨(R Z666 u79 79),(R u34 Z1800 34),Z2474,Z3691⟩,⟨(R u18 Z985 18),Z1988,Z2762,Z3854⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4110,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1245,Z2172,(R u127 (R u123 Z3057 123) 127)⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),Z2339,Z3465⟩,⟨Z723,(R u98 Z1841 98),Z2594,Z3745⟩,⟨Z1043,Z2025,(R Z2804 u114 114),Z3884⟩⟩,⟨⟨⟨Z244,Z4131,Z244,Z244⟩,Z1288,Z2224,(R Z3123 u128 128)⟩,⟨Z532,(R Z1552 u96 96),Z2364,Z3547⟩,⟨(R u12 Z790 12),Z1893,Z2654,Z3792⟩,⟨(R u18 Z1081 18),Z2051,(R (R Z2907 u119 119) u128 128),(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4162,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1341,Z2254,(R Z3229 u128 128)⟩,⟨(R u15 Z630 15),(R Z1768 u33 33),(R u63 Z2396 63),Z3632⟩,⟨Z936,(R u98 Z1937 98),Z2707,Z3826⟩,⟨Z1141,Z2077,(R u123 Z2953 123),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4070 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1214,(R u34 Z2135 34),Z3007⟩,⟨Z406,Z1464,(R (R Z2323 u111 111) u125 125),Z3341⟩,⟨Z671,(R u34 Z1811 34),(R (R Z2484 u111 111) u128 128),Z3716⟩,⟨(R u82 Z1000 82),(R Z2006 u111 111),(R Z2778 u50 50),Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4114,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1254,(R Z2193 u59 59),(R u123 Z3068 123)⟩,⟨(R (R Z509 u66 66) u76 76),Z1506,Z2344,Z3491⟩,⟨(R (R u15 Z747 15) u31 31),Z1860,(R (R Z2619 u55 55) u59 59),Z3759⟩,⟨Z1053,Z2031,Z2871,Z3901⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4137,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1302 18),Z2229,(R Z3198 u61 61)⟩,⟨(R (R Z563 u76 76) u79 79),(R u98 Z1735 98),Z2369,Z3572⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),(R Z1901 u97 97),(R Z2670 u50 50),Z3800⟩,⟨(R u18 Z1094 18),Z2055,Z2912,Z3952⟩⟩,⟨⟨⟨Z333,Z4167,Z333,Z333⟩,(R (R Z1366 u31 31) u59 59),Z2266,(R u63 Z3266 63)⟩,⟨(R u15 Z634 15),Z1778,(R u63 (R u15 Z2402 15) 63),Z3641⟩,⟨Z950,(R u98 Z1948 98),(R (R Z2724 u55 55) u61 61),Z3832⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2089 u33 33),Z2965,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1177 u95 95) u119 119),Z2103,Z2977⟩,⟨(R Z348 u79 79),(R u12 Z1397 12),Z2283,Z3317⟩,⟨Z651,Z1791,Z2453,Z3670⟩,⟨(R Z967 u81 81),Z1965,(R (R Z2750 u119 119) u125 125),Z3841⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4077 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1229 u96 96),(R u98 Z2154 98),(R Z3017 u114 114)⟩,⟨(R u1 Z423 1),Z1478,Z2329,Z3439⟩,⟨Z701,(R u98 Z1827 98),Z2499,Z3724⟩,⟨Z1023,Z2013,Z2787,Z3874⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4121,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1268,(R u123 Z2204 123),(R Z3094 u59 59)⟩,⟨(R u15 (R u12 Z519 12) 15),Z1533,Z2356,Z3524⟩,⟨(R u15 (R u12 Z778 12) 15),(R Z1874 u33 33),Z2630,Z3771⟩,⟨Z1069,Z2041,(R Z2883 u55 55),Z3909⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4154,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u82 Z1322 82),Z2235,Z3221⟩,⟨(R u12 Z590 12),Z1751,Z2377,Z3579⟩,⟨(R u82 Z910 82),(R u34 Z1910 34),Z2690,Z3808⟩,⟨(R u82 Z1115 82),Z2060,(R (R Z2933 u59 59) u61 61),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),Z2117,(R Z2991 u50 50)⟩,⟨Z387,(R u12 Z1410 12),(R Z2299 u61 61),Z3325⟩,⟨Z663,(R Z1796 u97 97),Z2459,Z3686⟩,⟨(R u18 Z974 18),(R Z1983 u55 55),Z2756,Z3847⟩⟩,⟨⟨⟨Z174,Z4105,Z174,Z174⟩,Z1235,(R u98 Z2163 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨(R u65 Z446 65),(R Z1494 u95 95),Z2333,Z3462⟩,⟨Z719,(R u98 Z1837 98),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3738⟩,⟨Z1037,Z2019,Z2795,Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4127,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1282 u81 81),(R u123 Z2216 123),(R u123 Z3105 123)⟩,⟨(R u15 Z529 15),Z1545,Z2361,Z3539⟩,⟨(R u15 (R u12 Z784 12) 15),Z1881,Z2647,Z3787⟩,⟨(R Z1074 u81 81),Z2045,Z2901,Z3917⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4158,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u82 Z1329 82),(R u12 Z2243 12),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u15 Z621 15),Z1764,(R u63 Z2390 63),Z3596⟩,⟨Z924,(R u34 Z1922 34),(R Z2699 u114 114),Z3816⟩,⟨Z1129,Z2070,(R u123 Z2941 123),(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R (R Z4067 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1192,(R u34 Z2128 34),Z3001⟩,⟨Z401,Z1452,Z2309,Z3335⟩,⟨(R Z667 u79 79),(R u34 Z1801 34),Z2476,Z3704⟩,⟨(R u82 Z997 82),Z1991,Z2767,Z3858⟩⟩,⟨⟨⟨Z194,Z4111,Z194,Z194⟩,Z1247,Z2174,(R u127 (R u123 Z3061 123) 127)⟩,⟨(R u65 Z452 65),(R Z1498 u125 125),Z2341,Z3467⟩,⟨(R u15 Z725 15),Z1850,Z2597,Z3747⟩,⟨(R Z1044 u17 17),Z2026,(R Z2805 u114 114),Z3885⟩⟩,⟨⟨⟨Z262,Z4132,Z262,Z262⟩,(R u18 Z1290 18),Z2226,Z3177⟩,⟨Z558,(R u34 Z1719 34),Z2365,Z3559⟩,⟨Z792,Z1894,Z2655,Z3793⟩,⟨(R u18 Z1083 18),Z2052,(R (R Z2909 u119 119) u128 128),Z3949⟩⟩,⟨⟨⟨Z323,Z4163,Z323,Z323⟩,Z1344,Z2255,(R u63 Z3235 63)⟩,⟨(R u15 Z631 15),(R Z1769 u33 33),(R u63 (R u15 Z2398 15) 63),Z3633⟩,⟨Z937,(R u98 Z1938 98),Z2710,Z3829⟩,⟨(R (R Z1151 u31 31) u55 55),Z2080,(R u123 Z2954 123),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4073 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1215,Z2140,Z3010⟩,⟨(R u1 Z411 1),(R (R Z1469 u31 31) u61 61),(R (R Z2325 u111 111) u125 125),Z3380⟩,⟨Z680,(R u34 Z1812 34),(R (R Z2485 u111 111) u128 128),Z3718⟩,⟨(R u82 Z1007 82),(R (R Z2008 u111 111) u119 119),(R Z2779 u50 50),Z3864⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4115,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1256 u17 17),(R Z2195 u59 59),Z3071⟩,⟨Z512,Z1507,Z2345,Z3493⟩,⟨(R (R u15 Z748 15) u31 31),Z1866,(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨Z1058,Z2032,Z2872,Z3902⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4138,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1303 18),(R u12 Z2230 12),(R Z3199 u61 61)⟩,⟨(R u12 Z569 12),(R u98 Z1736 98),Z2370,Z3574⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),(R Z1903 u97 97),(R Z2673 u50 50),Z3801⟩,⟨(R u82 Z1103 82),Z2056,Z2920,Z3955⟩⟩,⟨⟨Z336,(R (R Z1367 u31 31) u59 59),Z2270,(R u63 Z3267 63)⟩,⟨Z637,Z1779,Z2435,Z3642⟩,⟨Z960,(R u98 Z1950 98),(R (R Z2726 u55 55) u61 61),Z3833⟩,⟨Z1156,Z2091,Z2966,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4055,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1178 u119 119),Z2109,Z2978⟩,⟨Z353,Z1398,Z2285,Z3318⟩,⟨Z652,(R Z1793 u97 97),Z2456,Z3682⟩,⟨(R Z969 u81 81),Z1971,(R (R Z2752 u119 119) u125 125),Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4078 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1232 u96 96),(R u98 Z2157 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨(R u1 Z424 1),Z1479,Z2330,Z3445⟩,⟨Z713,(R u98 Z1828 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨Z1025,Z2014,Z2788,Z3875⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4122,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1273,(R u123 Z2206 123),(R Z3096 u59 59)⟩,⟨(R u12 Z522 12),Z1534,Z2357,Z3525⟩,⟨(R u15 Z779 15),(R Z1875 u33 33),(R u123 Z2634 123),Z3773⟩,⟨(R Z1070 u81 81),Z2042,(R Z2884 u55 55),Z3912⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4155,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u82 Z1323 82),(R u12 Z2239 12),Z3222⟩,⟨Z618,Z1752,Z2380,Z3591⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1911 34),Z2691,Z3809⟩,⟨(R u82 Z1119 82),Z2064,(R (R Z2934 u59 59) u61 61),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R u34 Z2119 34),Z2992⟩,⟨Z395,(R u12 Z1414 12),(R Z2300 u61 61),Z3327⟩,⟨Z664,(R Z1798 u97 97),Z2460,Z3688⟩,⟨(R u18 Z981 18),(R Z1984 u55 55),Z2757,Z3848⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4108,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,Z1239,Z2166,(R u127 (R u123 Z3055 123) 127)⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),Z2335,Z3463⟩,⟨Z720,(R u98 Z1839 98),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3739⟩,⟨Z1038,Z2020,(R Z2800 u114 114),Z3882⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4128,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1285 u81 81),(R Z2218 u111 111),Z3111⟩,⟨(R u15 Z530 15),Z1546,Z2362,Z3540⟩,⟨(R u15 Z786 15),Z1886,Z2652,Z3789⟩,⟨Z1076,Z2046,Z2904,Z3944⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4160,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u82 Z1331 82),Z2250,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u15 Z622 15),Z1765,(R u63 (R u15 Z2392 15) 63),Z3613⟩,⟨Z926,(R u98 Z1932 98),Z2700,Z3817⟩,⟨Z1132,Z2074,(R u123 Z2942 123),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4068 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1208 u32 32),(R u34 Z2131 34),Z3003⟩,⟨Z402,Z1453,Z2311,Z3337⟩,⟨(R Z668 u79 79),(R u34 Z1802 34),Z2479,Z3706⟩,⟨(R u82 Z998 82),Z1997,Z2768,Z3859⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4112,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,Z2185,(R u127 (R u123 Z3062 123) 127)⟩,⟨Z455,(R (R Z1499 u95 95) u125 125),Z2342,Z3488⟩,⟨(R u15 Z729 15),Z1852,(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R Z1048 u17 17),Z2028,Z2859,Z3886⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4135,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1297 18),(R u12 Z2227 12),Z3194⟩,⟨(R (R Z560 u76 76) u79 79),(R u34 Z1723 34),Z2367,Z3560⟩,⟨(R u12 Z795 12),Z1898,Z2656,Z3794⟩,⟨(R u18 Z1087 18),Z2053,(R (R Z2910 u119 119) u128 128),Z3950⟩⟩,⟨⟨⟨Z330,Z4164,Z330,Z330⟩,(R (R Z1363 u31 31) u59 59),Z2257,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R u15 Z632 15),(R Z1770 u33 33),(R u63 Z2399 63),Z3635⟩,⟨Z948,(R u98 Z1942 98),(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨(R (R Z1153 u31 31) u55 55),Z2083,Z2958,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z4074 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1218,(R u98 Z2145 98),(R Z3013 u114 114)⟩,⟨(R u1 Z417 1),(R (R Z1470 u31 31) u61 61),(R (R Z2326 u111 111) u125 125),Z3385⟩,⟨Z694,(R u34 Z1813 34),(R (R Z2486 u111 111) u128 128),Z3719⟩,⟨(R u82 Z1008 82),(R (R Z2009 u111 111) u119 119),Z2781,Z3866⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4118,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1260 u17 17),(R Z2196 u59 59),Z3088⟩,⟨(R u15 (R u12 Z513 12) 15),Z1509,Z2351,Z3495⟩,⟨(R (R u15 Z749 15) u31 31),Z1867,Z2624,Z3763⟩,⟨Z1063,Z2033,Z2873,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨Z300,Z4139,Z300,Z300⟩,(R u18 Z1306 18),Z2231,(R Z3200 u61 61)⟩,⟨(R u12 Z574 12),(R u98 Z1739 98),Z2371,Z3575⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1904 u97 97),Z2678,Z3803⟩,⟨(R u82 Z1107 82),Z2057,Z2921,Z3956⟩⟩,⟨⟨Z342,(R u123 Z1382 123),(R Z2273 u76 76),(R u63 Z3269 63)⟩,⟨Z638,Z1782,Z2446,Z3644⟩,⟨Z961,Z1958,Z2736,Z3835⟩,⟨Z1158,Z2096,Z2969,Z4049⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
