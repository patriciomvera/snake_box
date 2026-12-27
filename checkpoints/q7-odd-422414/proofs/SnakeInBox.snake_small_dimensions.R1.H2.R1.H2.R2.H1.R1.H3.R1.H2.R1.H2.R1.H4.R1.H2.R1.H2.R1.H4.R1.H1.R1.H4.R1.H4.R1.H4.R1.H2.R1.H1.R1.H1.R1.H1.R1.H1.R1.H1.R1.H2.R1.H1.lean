import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2573160 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3449251) (lf 141838208024582) (lf 141838208024582)) (lf 1053944579064430763) (lf 1646665) (lf 130307900137643)) (node (node (lf 9961593089371192508422) (lf 1917034) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 7084346957107568115856) (lf 925769) (lf 68727329415221)) (node (node (lf 84122774184073) (lf 133056611369066) (lf 84122774184073) (lf 84122774184073)) (lf 100617260679318) (lf 1777753) (lf 1056881)) (node (lf 2214797329) (lf 35738221912093) (lf 778319) (lf 3227973))) (node (node (node (lf 11208351879) (lf 1179664) (lf 11208351879) (lf 11208351879)) (lf 12685025453) (lf 58829979623499) (lf 139104127639725)) (node (node (lf 792713258540826760) (lf 131953610063926) (lf 792713258540826760) (lf 792713258540826760)) (lf 11289920815357093109778) (lf 120410953392339) (lf 1135041812513849524)) (node (lf 1269787) (lf 94298575369917379513745432) (lf 136903762043033) (lf 3383707)) (node (lf 30239724216359) (lf 139101174472877) (lf 15705358563) (lf 3424599))) (node (node (node (lf 1138699) (lf 100065759117336) (lf 1138699) (lf 1138699)) (lf 97318524510375) (lf 1053955576194228362) (lf 1695919)) (node (node (lf 12013756563) (lf 128655746220096) (lf 12013756563) (lf 12013756563)) (lf 3825639475) (lf 7852433491) (lf 136905573990584)) (node (lf 981886983818403978) (lf 136901614182553) (lf 120410684874907) (lf 3309867)) (node (lf 3288670247) (lf 11806492703664302850080) (lf 1908841) (lf 3539297))) (node (node (node (lf 7453250302387237781643) (lf 117658213859356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 1062970472097464460) (lf 1666395641519685682)) (node (node (lf 47832446984211) (lf 131955757547606) (lf 47832446984211) (lf 47832446984211)) (lf 9002857885867424759956) (lf 48934106587159) (lf 139104127525053)) (node (lf 103914386137229) (lf 846779546229620890) (lf 6241755165) (lf 3359035)) (node (lf 32438747504683) (lf 56630687948871) (lf 132506789159081) (lf 3244397)))) (node (node (node (node (lf 9799024774) (lf 3375485) (lf 9799024774) (lf 9799024774)) (lf 1417261) (lf 860233) (lf 1941613)) (node (node (lf 113809185431687) (lf 2064508) (lf 113809185431687) (lf 113809185431687)) (lf 8855301943827497287824) (lf 1728595) (lf 13724936101522781667380)) (node (node (lf 119307817394327) (lf 136355548954736) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558569) (lf 5973401625) (lf 3187075)) (node (lf 106113677893785) (lf 106115557187765) (lf 778329) (lf 3162439))) (node (node (node (lf 13356032135) (lf 105562780467216) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 58829979607051) (lf 1135039063399416012)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 102816485367955) (lf 133605361377491) (lf 66528306077753)) (node (lf 50031738707979) (lf 106115288719529) (lf 977398781112287384) (lf 3244315)) (node (lf 56628540203047) (lf 7084401006900703232156) (lf 57731273482311) (lf 3359067))) (node (node (node (lf 2885902347) (lf 117657945423896) (lf 2885902347) (lf 2885902347)) (lf 11745452175) (lf 630859) (lf 62129722695729)) (node (node (lf 15944596496403) (lf 138551351017536) (lf 15944596496403) (lf 15944596496403)) (lf 3825639445) (lf 7852499029) (lf 2072701)) (node (lf 85837127663781805736280076) (lf 9150449853405299277976) (lf 120960977551514) (lf 3457327)) (node (lf 7046897705) (lf 106115490054320) (lf 66527500755017) (lf 3359079))) (node (node (node (lf 95118293049483) (lf 131951865233436) (lf 95118293049483) (lf 95118293049483)) (lf 106114751783081) (lf 5302181903) (lf 134706483585203)) (node (node (lf 118207768879251) (lf 126458467762266) (lf 118207768879251) (lf 118207768879251)) (lf 1396146674501828646) (lf 12617996333166656897046) (lf 139104060407996)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 139103053766861) (lf 3522875)) (node (lf 58827831894059) (lf 12027664488512367419398) (lf 1117024664621220008) (lf 3408241)))) (node (node (node (node (lf 4764852231) (lf 3383707) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 13490512009) (lf 68726792478765)) (node (node (lf 927837190414786698) (lf 131953073193006) (lf 927837190414786698) (lf 927837190414786698)) (lf 63225878454323) (lf 63227623530515) (lf 136905641320629)) (node (node (lf 119307280490633) (lf 138555109113976) (lf 119307280490633) (lf 119307280490633)) (lf 66524279136281) (lf 5973385241) (lf 3285391)) (node (lf 105563922071704) (lf 103916399665309) (lf 729121) (lf 3359055))) (node (node (node (lf 92919001325703) (lf 126453501706256) (lf 92919001325703) (lf 92919001325703)) (lf 26941189349415) (lf 113813212455051) (lf 1974503)) (node (node (lf 3422773267) (lf 131953878499386) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 1089990970954121427) (lf 13872528070710125199416)) (node (lf 102814874558603) (lf 136901614297257) (lf 51133398212635) (lf 3195173)) (node (lf 100617059377319) (lf 1581121) (lf 1612345848116068390) (lf 3539291))) (node (node (node (lf 11476770955) (lf 131951596797976) (lf 11476770955) (lf 11476770955)) (lf 62125695688749) (lf 893005) (lf 16175177905)) (node (node (lf 99516339658901) (lf 128656685744206) (lf 99516339658901) (lf 99516339658901)) (lf 12685058227) (lf 14295916693) (lf 68726792364093)) (node (lf 121506840682651) (lf 1414163272303001642) (lf 6241869901) (lf 3277107)) (node (lf 15637749927) (lf 178126521466952) (lf 13282160193960348811304) (lf 3211625))) (node (node (node (lf 112711552868493) (lf 1425454) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849681) (lf 13893165199) (lf 134156727763122)) (node (node (lf 118209782145171) (lf 136354072559706) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957927) (lf 119311441748119) (lf 25636634718)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 139103053652125) (lf 3408193)) (node (lf 10994736881380184383498) (lf 127008023060679) (lf 1630362445917470794) (lf 3391859)))) (node (node (node (node (lf 10134560903) (lf 3506559) (lf 10134560903) (lf 10134560903)) (lf 11879686315) (lf 1044953874296258696) (lf 13429788193594314162220)) (node (node (lf 3288473615) (lf 113261912113206) (lf 3288473615) (lf 3288473615)) (lf 63225610002451) (lf 63228026183699) (lf 139104933028021)) (node (lf 7969822190145161576596) (lf 35737953443865) (lf 136903762043093) (lf 3449251)) (node (lf 1482921) (lf 139100906021021) (lf 194620672491619) (lf 3162451))) (node (node (node (lf 110512261177481) (lf 136349106503696) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899417126) (lf 120410416439435) (lf 1925327)) (node (node (lf 12013707411) (lf 113262583201856) (lf 12013707411) (lf 12013707411)) (lf 1089971177462849682) (lf 1089990970954113170) (lf 136905641238713)) (node (lf 120409073868939) (lf 136901614280857) (lf 12765570287405265141786) (lf 3326245)) (node (lf 127005875364007) (lf 35737953509409) (lf 15504007367) (lf 3440993))) (node (node (node (lf 13624270987) (lf 1277980) (lf 13624270987) (lf 13624270987)) (lf 62126769446959) (lf 15906480331) (lf 64329148555347)) (node (node (lf 954862087519248530) (lf 138552290541646) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622741) (lf 16443482325) (lf 14020102025498287898684)) (node (lf 121508719730843) (lf 103916399648939) (lf 68725718605853) (lf 3424567)) (node (lf 12416524425) (lf 14228750536) (lf 136904835915977) (lf 3391851))) (node (node (node (lf 25839664226315) (lf 1687630) (lf 25839664226315) (lf 25839664226315)) (lf 106114751733905) (lf 925775) (lf 68727597867123)) (node (node (lf 963870386017198226) (lf 133056342933606) (lf 963870386017198226) (lf 963870386017198226)) (lf 101167352135846) (lf 118761685926038) (lf 8658067521)) (node (lf 2214830105) (lf 68723570860077) (lf 1135028616763637916) (lf 3522881)) (node (lf 129205167038635) (lf 127007486173319) (lf 15906726115) (lf 3342709))))) (node (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (lf 1053937981860438154) (lf 598087) (lf 15772442795)) (node (node (lf 96216999387275) (lf 1966192) (lf 96216999387275) (lf 96216999387275)) (lf 8855301943827497320616) (lf 598033) (lf 68727597867093)) (node (node (lf 101715094462613) (lf 136355146301546) (lf 101715094462613) (lf 101715094462613)) (lf 1515577) (lf 5973401685) (lf 8657969217)) (node (lf 4362346521) (lf 68723839311917) (lf 6376087639) (lf 3260741))) (node (node (node (lf 13355835527) (lf 95667175669776) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 58829979639883) (lf 139104396091597)) (node (node (lf 792721505079378060) (lf 136351656640566) (lf 792721505079378060) (lf 792721505079378060)) (lf 102816619602099) (lf 133605092925651) (lf 1135043461982617780)) (node (lf 50029725442067) (lf 106115288719541) (lf 136903762026649) (lf 3211535)) (node (lf 56628003282983) (lf 139101174472861) (lf 16242229475) (lf 3473751))) (node (node (node (lf 1812062219) (lf 102264782405656) (lf 1812062219) (lf 1812062219)) (lf 11879702699) (lf 1053962173263995018) (lf 1080992568866095278)) (node (node (lf 14161240211) (lf 131954281152576) (lf 14161240211) (lf 14161240211)) (lf 4094074931) (lf 6241853525) (lf 1121530463204868280)) (node (lf 981886983751221386) (lf 7084382990303170461848) (lf 120960977617098) (lf 3359023)) (node (lf 3825541159) (lf 106115557171377) (lf 66528037642343) (lf 3162467))) (node (node (node (lf 86321394720907) (lf 119857237147676) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446929) (lf 1695823) (lf 1666395090623021106)) (node (node (lf 47832446984199) (lf 133055269191766) (lf 47832446984199) (lf 47832446984199)) (lf 1499191) (lf 48934106488855) (lf 139104597410012)) (node (lf 121506572181645) (lf 103366643826858) (lf 8389369885) (lf 3391803)) (node (lf 58827026571307) (lf 47834057990151) (lf 136904835670185) (lf 3342701)))) (node (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 7047159881) (lf 68727060930667)) (node (node (lf 113811198713999) (lf 105564793733166) (lf 113811198713999) (lf 113811198713999)) (lf 1466419) (lf 50033618231379) (lf 13724936103172250435636)) (node (node (lf 101715094462601) (lf 138554572243056) (lf 101715094462601) (lf 101715094462601)) (lf 35737953558553) (lf 66526426882121) (lf 3195139)) (node (lf 106113677893777) (lf 106115557187757) (lf 761945) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 113259361976336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 12175256455500821782538) (lf 1135039063399415980)) (node (node (lf 1812127763) (lf 119859250413626) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 120410953375891) (lf 66528305946681)) (node (lf 10404224881745549475850) (lf 106115288719513) (lf 1117012018828214424) (lf 3391773)) (node (lf 56628003266567) (lf 9298023808194401697964) (lf 57731273482279) (lf 3391835))) (node (node (node (lf 5033385995) (lf 119856968712216) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 6241755211) (lf 7584194609)) (node (node (lf 46731190542357) (lf 117661569302606) (lf 46731190542357) (lf 46731190542357)) (lf 7852204085) (lf 14564368595) (lf 68727329366109)) (node (lf 88521223397525) (lf 1531963) (lf 120410617757850) (lf 3506479)) (node (lf 11879653543) (lf 106115490054304) (lf 66527500754985) (lf 3408231))) (node (node (node (lf 112710479093899) (lf 133051376877596) (lf 112710479093899) (lf 112710479093899)) (lf 97318524493969) (lf 43435743043599) (lf 133605898215603)) (node (node (lf 100615582834823) (lf 128657491050586) (lf 100615582834823) (lf 100615582834823)) (lf 1396146674501828630) (lf 12617996333166656798742) (lf 1139544861982818492)) (node (lf 8117288054694580748428) (lf 102816283967642) (lf 121510733389981) (lf 3277117)) (node (lf 58827026554891) (lf 12027736546106405347334) (lf 1925227) (lf 3441009)))) (node (node (node (node (lf 2617434119) (lf 3408255) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 15638143177) (lf 68727060930637)) (node (node (lf 927837190414786694) (lf 136351119769646) (lf 927837190414786694) (lf 927837190414786694)) (lf 63225475784723) (lf 63228026216531) (lf 139104664576213)) (node (lf 119309428072601) (lf 35737953542169) (lf 8120901705) (lf 3293443)) (node (lf 105563922071696) (lf 139100906021045) (lf 12987084340327049003040) (lf 3457359))) (node (node (node (lf 110511187370119) (lf 128652524994576) (lf 110511187370119) (lf 110511187370119)) (lf 26941189349391) (lf 120410282221707) (lf 1974479)) (node (node (lf 5570256915) (lf 133053390143546) (lf 5570256915) (lf 5570256915)) (lf 133602945163411) (lf 981902380739747986) (lf 13872528070710125068344)) (node (lf 120407060603019) (lf 136901614297241) (lf 12765570287955625001034) (lf 3227941)) (node (lf 100616656707719) (lf 35738222010417) (lf 1612345298024710182) (lf 3318163))) (node (node (node (lf 13624254603) (lf 133051108442136) (lf 13624254603) (lf 13624254603)) (lf 35737416622121) (lf 630797) (lf 132507057856689)) (node (node (lf 117108525703317) (lf 131955220676686) (lf 117108525703317) (lf 117108525703317)) (lf 12148170901) (lf 14832836821) (lf 14020102025498824900700)) (node (lf 103914386186389) (lf 1414163272303001626) (lf 8389369947) (lf 3309875)) (node (lf 12416589993) (lf 1679561) (lf 13282196222757367775272) (lf 3309929))) (node (node (node (lf 918828891648401546) (lf 1490998) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751766673) (lf 113813011087502) (lf 1099011914909499570)) (node (node (lf 118209782145159) (lf 138553095848026) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957911) (lf 119311441649815) (lf 8658067577)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 1135028616763703500) (lf 3440961)) (node (lf 102816082665643) (lf 118210990497927) (lf 1630362445917470762) (lf 3424627)))) (node (node (node (node (lf 11208302727) (lf 3539327) (lf 11208302727) (lf 11208302727)) (lf 12684992683) (lf 1663051) (lf 139104396091627)) (node (node (lf 97316510998665) (lf 119858981978166) (lf 97316510998665) (lf 97316510998665)) (lf 63225878437907) (lf 12470404365078758055954) (lf 1135043461982863572)) (node (lf 7969822186296669536392) (lf 66524816023593) (lf 119311441764505) (lf 3482023)) (node (lf 1482925) (lf 106115557138589) (lf 194621209362531) (lf 3293523))) (node (node (node (lf 110512261243017) (lf 138548129792016) (lf 110512261243017) (lf 110512261243017)) (lf 1360113478899417102) (lf 129206509461643) (lf 1925295)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 1089973376486105234) (lf 1744981) (lf 136905641107641)) (node (lf 837755303000948874) (lf 106115288604825) (lf 121510733439179) (lf 3162407)) (node (lf 127005875298439) (lf 11806492703664571351088) (lf 15504007335) (lf 3473761))) (node (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (lf 62125695688721) (lf 13758980237) (lf 63228563054643)) (node (node (lf 1237015) (lf 119861129461846) (lf 1237015) (lf 1237015)) (lf 16443187381) (lf 14832803989) (lf 139104664527069)) (node (lf 121506840682645) (lf 103916399648923) (lf 8389369941) (lf 3473719)) (node (lf 15637881001) (lf 1630279) (lf 136904835915945) (lf 3441003))) (node (node (node (lf 43433863553039) (lf 1753174) (lf 43433863553039) (lf 43433863553039)) (lf 132504104607913) (lf 647185) (lf 66528306159701)) (node (node (lf 963870386017198214) (lf 136354877866086) (lf 963870386017198214) (lf 963870386017198214)) (lf 101167352135830) (lf 972895731106496662) (lf 8658034801)) (node (lf 2214830097) (lf 68723570860061) (lf 1135028616360984732) (lf 3547567)) (node (lf 102816082649227) (lf 127008023044231) (lf 15906726091) (lf 3252619))))) (node (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 1053944578930204810) (lf 7047028807) (lf 15772246187)) (node (node (lf 113809185431691) (lf 1982578) (lf 113809185431691) (lf 113809185431691)) (lf 8855234388183685070992) (lf 925713) (lf 68727597867061)) (node (node (lf 119307280507029) (lf 138554169589866) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558581) (lf 5973401673) (lf 1056833)) (node (lf 4362346513) (lf 68723839311901) (lf 6376087631) (lf 3293509))) (node (node (node (lf 11208417415) (lf 100065222246416) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 50033081278475) (lf 139104396091565)) (node (node (lf 792721505079378056) (lf 105565599039546) (lf 792721505079378056) (lf 792721505079378056)) (lf 100617462112403) (lf 118211795902611) (lf 2039929)) (node (lf 50031738724379) (lf 101717107974297) (lf 136903761928345) (lf 3211543)) (node (lf 56628540153895) (lf 139100905971869) (lf 16242262243) (lf 3490135))) (node (node (node (lf 2885804043) (lf 105563317338136) (lf 2885804043) (lf 2885804043)) (lf 11879702695) (lf 1053962173398212746) (lf 1974385)) (node (node (lf 14161436819) (lf 133053792796736) (lf 14161436819) (lf 14161436819)) (lf 7852171315) (lf 7852466261) (lf 136904768684216)) (node (lf 1286173) (lf 9150449853405433594024) (lf 990912328639266970) (lf 3408175)) (node (lf 3825606697) (lf 106115288670369) (lf 62129454243913) (lf 3309923))) (node (node (node (lf 95117487743115) (lf 126454307012636) (lf 95117487743115) (lf 95117487743115)) (lf 106114751783085) (lf 5302214727) (lf 134706483716307)) (node (node (lf 10256632912558071889926) (lf 136353804124246) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 31339772796967) (lf 47834326425623) (lf 139104597409980)) (node (lf 121508719730837) (lf 103366643826842) (lf 139103053766869) (lf 3473723)) (node (lf 58827831877675) (lf 56630151012359) (lf 1080992019110232232) (lf 3285391)))) (node (node (node (node (lf 1543626759) (lf 3416479) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 14564270279) (lf 62129722712141)) (node (node (lf 113811198697611) (lf 113261375242286) (lf 113811198697611) (lf 113811198697611)) (lf 32439284441139) (lf 63227757764691) (lf 139104933028083)) (node (node (lf 119307280507017) (lf 136355683172466) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023607) (lf 66526426882073) (lf 3227907)) (node (lf 106113677861009) (lf 106115557187741) (lf 6241853473) (lf 3244363))) (node (node (node (lf 84122371432583) (lf 117657408552976) (lf 84122371432583) (lf 84122371432583)) (lf 8707709976289488486540) (lf 12175328513094859710474) (lf 1080994218401956012)) (node (node (lf 3422740499) (lf 126456320278586) (lf 3422740499) (lf 3422740499)) (lf 133602810945683) (lf 133605092909203) (lf 66527500640313)) (node (lf 102814874558611) (lf 136902151184567) (lf 1794139) (lf 3490077)) (node (lf 10847144907794660253702) (lf 9298010295745849426076) (lf 1612345848116297798) (lf 3473755))) (node (node (node (lf 9597722763) (lf 126454038577176) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 7315497035) (lf 7584161841)) (node (node (lf 86321931657363) (lf 119860592590926) (lf 86321931657363) (lf 86321931657363)) (lf 7852236853) (lf 14832804051) (lf 68727329366077)) (node (lf 88521223397517) (lf 33539064487979) (lf 1810525) (lf 3522863)) (node (lf 12416524455) (lf 106115489988768) (lf 66528037642313) (lf 3424615))) (node (node (node (lf 95118293082253) (lf 136349911810076) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783057) (lf 12322848423038629232654) (lf 134156727894226)) (node (node (lf 118207768879239) (lf 131956025983066) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501730326) (lf 12617996332616565440534) (lf 1139544861982818492)) (node (lf 8117414157133615939732) (lf 1548349) (lf 139103053766813) (lf 3350935)) (node (lf 58827831861259) (lf 118211393167559) (lf 59930565173323) (lf 3457393)))) (node (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 14564270217) (lf 68727060930605)) (node (node (lf 927837190347636870) (lf 102266795671606) (lf 927837190347636870) (lf 927837190347636870)) (lf 32439284424723) (lf 50033618214931) (lf 139104664576181)) (node (lf 6789122479188201341064) (lf 66524816023605) (lf 5973286937) (lf 3326211)) (node (lf 160532187676712) (lf 103916399599773) (lf 1859683) (lf 3490127))) (node (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 26941189316623) (lf 129206375243915) (lf 1974447)) (node (node (lf 5570453523) (lf 136351925076026) (lf 5570453523) (lf 5570453523)) (lf 133603213598867) (lf 1089988771796639890) (lf 13872528070709319761976)) (node (lf 120409073885339) (lf 106115288703129) (lf 12765570287955625000986) (lf 3260709)) (node (lf 127005875314855) (lf 35738222010401) (lf 15638257891) (lf 3375457))) (node (node (node (lf 10403045515) (lf 136349643374616) (lf 10403045515) (lf 10403045515)) (lf 62125695688745) (lf 7315628109) (lf 132506990739632)) (node (node (lf 954848893111279762) (lf 133054732320846) (lf 954848893111279762) (lf 954848893111279762)) (lf 16443154611) (lf 16443449557) (lf 14020102025498824900668)) (node (lf 103914386186381) (lf 1414163272302936090) (lf 6241869853) (lf 3326259)) (node (lf 11879653513) (lf 1745097) (lf 13282196226605859799080) (lf 3342697))) (node (node (node (lf 918828892453707914) (lf 1523770) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607917) (lf 647245) (lf 133605831098546)) (node (node (lf 819738705199775878) (lf 128658296356966) (lf 819738705199775878) (lf 819738705199775878)) (lf 100617327796375) (lf 118211661586583) (lf 8658067569)) (node (lf 1318945) (lf 68723839311931) (lf 995415378645057692) (lf 3473729)) (node (lf 96218878664843) (lf 127008023109831) (lf 1630362445917274154) (lf 3277173)))) (node (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 11611234445) (lf 50033081294923) (lf 132507057873101)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11289668611578937106450) (lf 12470512451469814947858) (lf 1135043461982863540)) (node (lf 7969822190145161576584) (lf 66524816023577) (lf 136903762043081) (lf 3514795)) (node (lf 12081004712) (lf 139101174472885) (lf 194621209395299) (lf 3359063))) (node (node (node (lf 900812294115631238) (lf 85772107743256) (lf 900812294115631238) (lf 900812294115631238)) (lf 1360113478899384334) (lf 129207314768011) (lf 1892559)) (node (node (lf 12013723795) (lf 119859653066816) (lf 12013723795) (lf 12013723795)) (lf 1089973376620322962) (lf 5973385299) (lf 136905574121688)) (node (lf 981870491076804746) (lf 136902151184553) (lf 121510733439131) (lf 3162411)) (node (lf 1035923583082487942) (lf 11806492703664571351072) (lf 127008828350631) (lf 3490145))) (node (node (node (lf 13624369291) (lf 105563585773596) (lf 13624369291) (lf 13624369291)) (lf 62126769446957) (lf 15906611405) (lf 1666395641519816786)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 12685058197) (lf 16443416725) (lf 139104664527037)) (node (lf 103914654638221) (lf 103916399583387) (lf 6241820701) (lf 3522871)) (node (lf 15637749897) (lf 56630151028807) (lf 136905372803273) (lf 3457387))) (node (node (node (lf 43433863536651) (lf 1785946) (lf 43433863536651) (lf 43433863536651)) (lf 132503030800529) (lf 7583948817) (lf 66528306159669)) (node (node (lf 963870385950048390) (lf 138553901154406) (lf 963870385950048390) (lf 963870385950048390)) (lf 828762948696850582) (lf 118761685827734) (lf 1056889)) (node (lf 4362346525) (lf 35738221977629) (lf 778331) (lf 3178821)) (node (lf 129205167055019) (lf 1035941177416278150) (lf 15906726059) (lf 3375481))))) (node (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (lf 1053944579064422538) (lf 729161) (lf 1062978719843958954)) (node (node (lf 96216999387271) (lf 2031736) (lf 96216999387271) (lf 96216999387271)) (lf 8855301943827497320592) (lf 12396716463577138528272) (lf 13724918087124272185396)) (node (node (lf 101715631349911) (lf 133057014022256) (lf 101715631349911) (lf 101715631349911)) (lf 66524279136309) (lf 8120901719) (lf 3162371)) (node (lf 88521223381137) (lf 95509714816837451367415836) (lf 6376054863) (lf 3342661))) (node (node (node (lf 13355901063) (lf 102264245534736) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 58829174300683) (lf 139104127393965)) (node (node (lf 792721505079361672) (lf 113262180548666) (lf 792721505079361672) (lf 792721505079361672)) (lf 133602945179827) (lf 133605361361107) (lf 66528306077785)) (node (lf 50031738707987) (lf 136901614297269) (lf 1117012018962530504) (lf 3277079)) (node (lf 30239724199943) (lf 139100905906333) (lf 1892455) (lf 3539287))) (node (node (node (lf 5033287691) (lf 113259898847256) (lf 5033287691) (lf 5033287691)) (lf 11745452199) (lf 1679437) (lf 7584194665)) (node (node (lf 7748434236364146507923) (lf 136352327729216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4094107701) (lf 5973385237) (lf 1121530463204868280)) (node (lf 85837127663781805736280084) (lf 9150418326558640242840) (lf 120960977617050) (lf 3440943)) (node (lf 7046832169) (lf 869298094524989600) (lf 62129454243881) (lf 3342691))) (node (node (node (lf 112709673787531) (lf 128653330300956) (lf 112709673787531) (lf 112709673787531)) (lf 97318524526737) (lf 5302214671) (lf 134706483716275)) (node (node (lf 100615582834835) (lf 138552827412566) (lf 100615582834835) (lf 100615582834835)) (lf 31339772796951) (lf 12617996333166656897094) (lf 139104597278908)) (node (lf 121508719730829) (lf 103366643761306) (lf 121510733455517) (lf 3506491)) (node (lf 32438747488267) (lf 56630687883271) (lf 1117020816129196200) (lf 3375473)))) (node (node (node (node (lf 2617368583) (lf 3359103) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 15638012103) (lf 68726792478797)) (node (node (lf 783705509597364358) (lf 119858445107246) (lf 783705509597364358) (lf 783705509597364358)) (lf 63225610018867) (lf 63228026200147) (lf 136905641320661)) (node (node (lf 119307817394325) (lf 138554706460786) (lf 119307817394325) (lf 119307817394325)) (lf 66524279136297) (lf 8120901717) (lf 3260675)) (node (lf 88521156264080) (lf 139101174472891) (lf 761889) (lf 3342667))) (node (node (node (lf 110510650499207) (lf 119856431841296) (lf 110510650499207) (lf 110510650499207)) (lf 1433647) (lf 120410416455883) (lf 1974507)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 102816619585683) (lf 133605361344659) (lf 13872528070710125199448)) (node (lf 120407060603027) (lf 101717107875993) (lf 51133398278219) (lf 3178789)) (node (lf 10847144912192706764806) (lf 9298023808193998979228) (lf 1612345848116297766) (lf 3490139))) (node (node (node (lf 10403029131) (lf 128653061865496) (lf 10403029131) (lf 10403029131)) (lf 35737416622125) (lf 761933) (lf 13577380161132188991536)) (node (node (lf 117108257235091) (lf 126457662455886) (lf 117108257235091) (lf 117108257235091)) (lf 12416622771) (lf 16443416787) (lf 68727329235005)) (node (lf 103914654638235) (lf 33539064422427) (lf 6241869909) (lf 3162419)) (node (lf 11342766217) (lf 106115221553312) (lf 66528037642281) (lf 3457383))) (node (node (node (lf 112710479126669) (lf 138548935098396) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607919) (lf 13893198023) (lf 134156727894194)) (node (node (lf 118209782161559) (lf 133055537627226) (lf 118209782161559) (lf 118209782161559)) (lf 1396146124410372118) (lf 119311441748167) (lf 1056863)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 139103053717661) (lf 3375425)) (node (lf 10994736874783114616842) (lf 113812943986823) (lf 58830516477995) (lf 3482023)))) (node (node (node (node (lf 9597689991) (lf 3473791) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 15638012041) (lf 13429788191944845393964)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 63225878470707) (lf 63227757748243) (lf 139104933028053)) (node (lf 7969714099905612644488) (lf 66524279119897) (lf 8120901657) (lf 3350935)) (node (lf 1417385) (lf 139100906021037) (lf 63229100089443) (lf 3211601))) (node (node (node (lf 110511187435657) (lf 133050571571216) (lf 110511187435657) (lf 110511187435657)) (lf 25841409253391) (lf 129207314800843) (lf 1925351)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 837769598330101906) (lf 1089990970819895442) (lf 136905641238745)) (node (lf 120409073868947) (lf 136902151184565) (lf 12765570287955624935450) (lf 3309861)) (node (lf 100617059360903) (lf 35738221944865) (lf 128108608643271) (lf 3408225))) (node (node (node (lf 11476787339) (lf 138548666662936) (lf 11476787339) (lf 11476787339)) (lf 35737416622097) (lf 14832738507) (lf 1990771)) (node (node (lf 954862087250813074) (lf 136353267253326) (lf 954862087250813074) (lf 954862087250813074)) (lf 12685090997) (lf 14564368533) (lf 14020102025498824769596)) (node (lf 121506572230797) (lf 1414162721943142426) (lf 68725718605909) (lf 3359031)) (node (lf 15637815465) (lf 1745101) (lf 136905372803303) (lf 3359083))) (node (node (node (lf 1171471) (lf 1572928) (lf 1171471) (lf 1171471)) (lf 132503030833297) (lf 647241) (lf 2007157)) (node (node (lf 963853893275631750) (lf 131956831289446) (lf 963853893275631750) (lf 963853893275631750)) (lf 828762948696850582) (lf 118761685926086) (lf 1056893)) (node (lf 35736342732825) (lf 68723570860085) (lf 1135028616763703452) (lf 3506497)) (node (lf 102815948431499) (lf 118211393151111) (lf 1630361895557480490) (lf 3309941)))) (node (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 15906218155) (lf 58829174317131) (lf 139104127639757)) (node (node (lf 720655664502898824) (lf 128655075131446) (lf 720655664502898824) (lf 720655664502898824)) (lf 11289920813158069854226) (lf 12470512453668838203410) (lf 1117027414004367540)) (node (lf 7969822190145161560200) (lf 66524279021593) (lf 119311441666201) (lf 3547567)) (node (lf 1368103) (lf 106115557073053) (lf 133606435250403) (lf 3408215))) (node (node (node (lf 900812294652502150) (lf 1245208) (lf 900812294652502150) (lf 900812294652502150)) (lf 1360112928808026126) (lf 1053962173398221003) (lf 1892527)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 6241820755) (lf 136905574121656)) (node (lf 981886983818403986) (lf 136902151184537) (lf 121510733373595) (lf 3244331)) (node (lf 1384489) (lf 11806492703664571285536) (lf 1044962122311188646) (lf 3514795))) (node (node (node (lf 13624500363) (lf 113260167282716) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 14832738445) (lf 1666395641519816754)) (node (node (lf 47832447000599) (lf 128657222615126) (lf 47832447000599) (lf 47832447000599)) (lf 16443220149) (lf 1761367) (lf 139104664395965)) (node (lf 121508719763613) (lf 102816351084699) (lf 8389369933) (lf 3277113)) (node (lf 1400875) (lf 56630687899719) (lf 136905372803241) (lf 3178861))) (node (node (node (lf 43433863536647) (lf 1884262) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607889) (lf 925773) (lf 68727329415253)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 101167352037526) (lf 118211594469526) (lf 8658034753)) (node (lf 35736342700049) (lf 68723839311925) (lf 778327) (lf 3195205)) (node (lf 129205167022219) (lf 1035945575462789254) (lf 130307900334251) (lf 3424633))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x222a489c4a909ed 0x20a248ac25b04c6 0x245648a882304b2 0x245e484847911ad) (w 0x21323e4c8110f91 0x246e2e189198a2e 0x214248ec8110edd 0x23a48fc9090a2e)) (q (w 0x1c7c3bc492180ae 0x246648c88fa8ef3 0x1dcc491c8010ffd 0x1ffc40087ea924b) (w 0x249e28f83d88fd7 0x1ee2494c8110e85 0x1aba3ffc7ff1002 0x203c378492b8b86))) (q (q (w 0x20443fe47218e42 0x24be408880e925b 0x1ff2498c6f10f6a 0x170c49585ad0f92) (w 0x1d8640887609267 0x23dc49ac4851061 0x24e62428820926f 0x1ecc39b493b9106)) (q (w 0xf4449ec1950f0a 0x250638d87ce927f 0x24bc3fe49438b66 0x24ac4a2c6f1125f) (w 0x1d0e48e8742928f 0x150a496c92d0ead 0xc0c17d4949886e 0x253623083d89297)))) (q (q (q (w 0x185c39987fb0fc1 0x253e0d482388c2f 0x8ec09081df06cd 0x254e242883892a3) (w 0xac41b149559212 0x256612c83c092af 0x256e476855510d1 0x20a24aec8190de1)) (q (w 0x3b427e495f890a 0x258e2be887c92c3 0x21d44b2c1e90475 0xad4004496790e2) (w 0x1d3e402874e92d3 0x25ae0ca829f0e5e 0xeea4b6c30d05d1 0xb6c351496f86ea))) (q (q (w 0x9542e7864e92e3 0x25d600d803e92e7 0x1b924bbc2cf056d 0x1b124bcc21b043e) (w 0x1a34338497b8a42 0x25fe19a819c92fb 0x2606405880d0f6d 0x4524c1c39906c9)) (q (w 0xe8c4444985865e 0x1efc3de498790ee 0x1e4a4c4c7770f7b 0x9ec1e747938fde) (w 0x263638288769317 0x1d2c3cac7bf0f29 0x1c6638c8758931f 0x1d66405880d0ee1))))) (q (q (q (q (w 0x264609781330011 0x4b44c9c1310011 0x1ea640887a8932b 0x1c743b349978f6a) (w 0x1d8e40687628e3b 0x22aa38ec71d0f5d 0x1bc23b3c9951322 0xcec4bf4815902a)) (q (w 0x15a4217854892ff 0x249e28d89269333 0x4fa4cdc71b0e91 0x222a09fc141000e) (w 0x1d5a0a0c8b90c82 0x24b417647579022 0x26763ab876e9117 0x1e824cfc28b06a5))) (q (q (w 0x20443ce47a19002 0x1d243f788168f3b 0x268611e87498de2 0xf323a6c71f0e99) (w 0x26961d089a384ca 0xf624d3c1b90601 0x203440549a98ad2 0x26b629086c09357)) (q (w 0xbea4d7c1d10339 0x9940ce49b18666 0xa8438887509367 0x1df41e847118e6a) (w 0x26d619d819c8ea3 0x1c5e0ca87170e71 0xb261e882c91279 0x26ca39cc68d0d81)))) (q (q (q (w 0x8641b1493d84d2 0x26ba4d9c38b0792 0x26be36086c50d22 0xefa4dbc38f06c9) (w 0x12ac27c49b99312 0x185e30b81949377 0x1e424dec68d0cdd 0x20343d547919022)) (q (w 0x231a3cfc79f0f57 0x1af24dfc6f90de6 0x1c0c46349c18d1a 0x1bf444349c38df6) (w 0x1c1437e88c6938b 0x272613a83cc938f 0x59406c49cb8742 0x21ea16ec2dd09b6))) (q (q (w 0xb4417c49cd89d6 0x274649e8245139f 0x273e0dc89cf1279 0x23a24e9c4390a85) (w 0x21ba4eac8f90926 0x203a4ebc37506e6 0x203e37883bf123a 0xdcc432491d870a)) (q (w 0x170c2d849d9915a 0x15fe2bf887a93b7 0x22144eec5971101 0x278616980d893bf) (w 0x13e24f1c56b02d5 0x20624f2c51b094a 0x1bf448448198f7e 0xa8c1b149e78e02)))))) (q (q (q (q (q (w 0xabc17d49e98712 0x1c6c3f649eb81ce 0x1f5e40887d693db 0x7a41aa48118ffa) (w 0x66c1a349ef86f6 0x95c1e049f1832e 0x1fce40087f293e7 0x2724fac135031d)) (q (w 0xa024fbc05100ae 0xfdc015428183a6 0x226c0d488e893f3 0x27f60ed841893f7) (w 0x23824ffc7fd0d69 0xb5c1b24a01890a 0x8640ce4a03859e 0x281e4028706940b))) (q (q (w 0x28260ca80010e5e 0x1aca505c1e303d6 0x145c3594a0d8cf6 0x284633c8886941f) (w 0x8fa3f8c80d0fe1 0xc344604a1383d2 0x28444444a159206 0x8ec3a183be9423)) (q (w 0x1c243838000942f 0x1c264d587e88e0f 0x1fa6176892d0d69 0x15ea496c80d0e89) (w 0xc3442a4a19899a 0x7a44494a1b8616 0x1c7c3b44a1d916a 0x1da633c86d68e3f)))) (q (q (q (w 0x16ca507c311141d 0x1d844044a1f8352 0x288e2b186d29443 0x20aa3adc71b0eb5) (w 0xc341e04a25890a 0x27fe2e189fe944f 0x1dd2514c5c30d69 0x160443c471b8e36)) (q (w 0x1dd64b184370b03 0x1fb2515c6770dc5 0x1b9a38dc3c10e36 0x28b633b87ed86da) (w 0x220a517c61b0dc5 0xc3443b4a31890a 0x20b6500882c9467 0x150c4d4c5651351))) (q (q (w 0x289651288d29403 0x28d609b84ab0a95 0xbaa51bc4d50d3d 0x1824515499d933a) (w 0x14f41b34a2b8cba 0x28ee33b86e69473 0x1fbc3ee4a3d8a9a 0x1f3a3b2c765147f)) (q (w 0xb7c34f475b8eb6 0xd4a3e7c6e90dc6 0x7a42fa4a41852e 0x17d43b283549487) (w 0x291e30486e2948b 0x17ca524c80d0fb1 0x12d23b2c3550eca 0xca41e44a4b899e))))) (q (q (q (q (w 0x293e2cb85f6949b 0xd42528c6090dd1 0x24b43ec4a538e3e 0x24b60d482e88fb3) (w 0x1e6252ac4d90dd1 0x295e3be8799900a 0x1e2a52cc5c10b59 0x10ac3be878b900a)) (q (w 0x19e446c4a5b87a2 0x297e1c786e694bb 0x224644882571069 0x2242530c22f04b2) (w 0x1bbc5144891922a 0x298e30586d89453 0x152a532c311118d 0x20043e64a678952))) (q (q (w 0x20061f683d88f9b 0x13fa534c37b10b9 0xf62535c0250052 0xa42394a6d89a6) (w 0x11f44144a6f8042 0x10541ec4a719186 0xfdc27f4a7389aa 0x29de145830094eb)) (q (w 0xf6253cc1970691 0xb6c3504a7b899a 0xa1a53ec6bd0d8a 0x2302143c289032e) (w 0x17c2144c8bf0b2e 0x1d6c1764a2b9456 0x29fe16783428eb7 0x1af436081db0bc9)))) (q (q (q (w 0x2a0e0eb86c49503 0x11ca542ca3f0be9 0x266c11d4a87803e 0x2a2e0e681bc9513) (w 0x2a3e1808a8d85f6 0xf32548c24d079d 0x1df2549c3cf05ae 0x281e1e88001140e)) (q (w 0x25dc15b82d10795 0x18fc31d85a0952b 0xa3414a8a08952f 0x1b7c16f86a29533) (w 0x1a41cf81689537 0x2a7654b866e80d3 0xf341e581d3068d 0x2a860f48764953f))) (q (q (w 0xc02551c5950cdd 0xac41b54aa58562 0x2aa61c58366954f 0x2aae1e782210795) (w 0x1ba2556c24d0ca9 0x13543714aaf86da 0x20ac12b888c9563 0xeba559c8910c66)) (q (w 0xf6255ac6df05be 0x1c1446440398072 0x26e42c94ab78dee 0x15dc1eb85789373) (w 0x15e625484f88aef 0x19b24b0c92712c1 0x129c2a38ab989b2 0x178c28e86bc9577))))))) (q (q (q (q (q (q (w 0x1af40ed86c0957b 0x1c463888194957f 0x22560c45f0141 0x151a561c0f101e6) (w 0x19d2562c54b08ae 0xa9417d4ac78562 0x1bc449786b2854b 0x164a564c679125f)) (q (w 0x1eac4094acb9262 0x2b3e3788533159b 0x2b462be86f70aa6 0x151c2a1805d0881) (w 0x1be41c283bc95a7 0xb54334869e95ab 0x2b6630585f095af 0x2b6e00e8411007d))) (q (q (w 0x281a56ec1890795 0x1eb256fc4950916 0x17dc29987dd0fde 0xb7c1b147ad8846) (w 0x5c01f47dd85aa 0x13fa00bc0a70146 0x154c29b47ef87ea 0x2b8e158866e95c3)) (q (w 0x2b2a572c36d06cd 0x18c0304ae78aaa 0x2bae0ff8aa695d3 0x2bb63c3847707a1) (w 0xf3a577c5170b25 0x18c04f4af184f2 0x2bd62a68aca95e7 0xf2a57bc1cb0379)))) (q (q (q (w 0x204c3784af98746 0x2bf6405880d15f7 0x206637888190f49 0x1b4a57fc5631595) (w 0xcbc17f4b0195fa 0x154c5654b038366 0x2c1e1c68adc960b 0x202e405880d1025)) (q (w 0x4523c3c78707a1 0xe8c56e4813805a 0x1e963df87a49613 0x202e378880b0db1) (w 0xd5c585c71f1035 0x1dec3ae4b0d8de2 0x1bc4175881b0ebb 0x13dc01384f88ef7))) (q (q (w 0x2c460c18aca961f 0xf3a589c303079d 0x9ec1e44b1583b6 0x2c3c1fe84f6962f) (w 0x6f258dc5011633 0x2c7617c82fb004a 0x16b240bc8170de1 0xb2c3444b1f8f9a)) (q (w 0x25164a286b49643 0xf443e188050ef9 0x1e143d987f68efb 0x11fc16583d10d12) (w 0x16b2165c6af0d6a 0x1e842744b238b86 0xca417c4b258f72 0x2ca640c84e6964f))))) (q (q (q (q (w 0x19ba595c0bf05f5 0xf42596c691054e 0xb7c1b247818f02 0x2cc61ac82b6965f) (w 0x1b8a599c5d70d79 0x7442f24b358d1a 0x1e163c283d0966f 0x1a8a59cc5950cd9)) (q (w 0x2cee336867505aa 0x1b0252bca5707a1 0x1efc3d74b3d8a46 0x2cfe09c854a8f5f) (w 0x2c2e1a98b0b0de1 0x2b363788acd0a69 0xf225a0c38d06c9 0xfd427b41db83b6))) (q (q (w 0x2d160cf85ae9687 0xf025a3ca8b0601 0x9417c4b498616 0xcb43604b4b85f6) (w 0x25d60e78974969b 0x22424f0c0b913c1 0x136454d48918762 0x24ae37d892a9537)) (q (w 0x283a4f2c0e913c9 0xec45594a0f8dfa 0x2c0e0758b029567 0x25ca570c57d15c1) (w 0x1bec49949738df6 0x273e1e189ce9267 0x2c124dcc7051371 0x1be448e4b058afa)))) (q (q (q (w 0x1c4e3898000923b 0x238ac7150001 0x1c34000470b8e16 0x638780008e1b) (w 0x652387c72f0329 0x1ccc0ca472f8e62 0x1cce39a81948e63 0xf420cac7370329)) (q (w 0x1e0c1e847358efe 0x1bc640d86f087a3 0x1cb2395c80d0e55 0x20143e1472d8f7e) (w 0x1dfe40287888e6f 0x1cf239dc8050e75 0x201c385473d900a 0x1cbe403872e8e17))) (q (q (w 0x1c3239ac8070e69 0x1fec398470d8ff6 0x1e063fd87808e63 0x1cca000c7e50001) (w 0x1f941e847338fca 0x1e0e3d9879a87a3 0x1e12389c7b30e25 0x1db43aa47858f66)) (q (w 0x1c563b687148eab 0x25ba3b6c4cf15ad 0xf0c4e847898df2 0x1e6e37b8b048787) (w 0x1ac23d9c2f312ed 0x1ff432786d50766 0x2bec39089ed1356 0x6c0de47bf902e)))))) (q (q (q (q (q (w 0x1f961b983bc8f87 0x2b3a3fdc7ab15f5 0x31433748058846 0x101c49f48078966) (w 0x17242e5893e901b 0x25be02d82029037 0x274600280bf151d 0xd94567c05b0279)) (q (w 0xd9410d820295af 0x30c5a7c36b160b 0x1c843b74b51800e 0x2d5613d819c96a7) (w 0x15223a9c7130ea5 0x9d45aa4b578866 0x2d6e3ae82ea96b3 0x19d255cc4cd1571))) (q (q (w 0x13da5aec66f099e 0x28fc40b4b5f8b72 0x1b9c114862c96c3 0x2d961c1871696c7) (w 0x2ce25b3c39f0799 0x2fc2594b398912 0x2dae2ca867496d3 0x80a5b6c7150f8d)) (q (w 0x1c2436a4b6f80ae 0x2dc65a983c08e13 0x24961e089250d69 0xa2c5b9c4890ce1) (w 0xa2c2448b6a96eb 0x2a8e1458aa296d7 0x1ba25bbc60b1015 0x11643744b79871e)))) (q (q (q (w 0x2df60e582f896f7 0x2c161588b05154d 0x1b5a5bfc4ad09fd 0xc0c1e54b8195fa) (w 0xcdc19e819c9707 0x2e1e5a983bc970b 0x14cc32e85ed0da5 0x133c3734b899356)) (q (w 0x2e361cc86e69717 0x19725c7c0df09d1 0x1e143e94b918cee 0x1cbc3e885d08fa7) (w 0x17c451f87a29727 0x108c1f0859709ce 0x204456c47a38926 0x204633c85971256))) (q (q (w 0x2c3c5cac0bb0011 0x1740044b9789f2 0x1854309893e9733 0xf2c11082848c27) (w 0xe2c1e64615879e 0x2d8c3714b9b84ea 0x1b8a5cec69716c7 0x122427c4b9f8d2e)) (q (w 0x274606289d09743 0xd925d1c2df0dd1 0xf325d2c1210516 0xf6c27f4ba7849a) (w 0x2eae01184fe9753 0x6725d6c17d1371 0x295c24e4baf8442 0x2ece21185329763))))) (q (q (q (q (w 0xf625dac1c90ba1 0x1f8a5dbc56f0ae2 0x134c5584bb98e2e 0x60c1de4ab18f9e) (w 0x2ef630586d29777 0x12da5dfc48909ed 0x2f0627e84f7017e 0xf325e1c4470f09)) (q (w 0x2f1e1d18bc584fe 0x166c24e87830f89 0x13ac006846c893b 0x2c8435a43e387c6) (w 0x1a4c251866c9643 0x2c8659086ae9793 0x19ba556caad077d 0x2bc24f4bcb8d2a))) (q (q (w 0x11025e6c4e709d6 0x2ed43594bcf88b2 0x62c1e64bb58d5e 0x2f4e13c819c97a3) (w 0x197c32e80b50935 0x2f561cd819c8937 0x62c5ebc27f079d 0x2f6e22d809e97b3)) (q (w 0x17c25eec3db09f9 0x1f52225c4550896 0xfc427b44558e2e 0x1b5c4c0859297bf) (w 0x26264c485929303 0x2ef25f0cab91675 0x278408d4bbd8cf2 0xdac1cb820297c7)))) (q (q (q (w 0x2f9e1c7836697cb 0xd92592cb250b25 0xdcc5d64be9826a 0x2fae1fd84fc975b) (w 0xd9c5f6c2d10571 0xa2c1754bef86d6 0x2fce098836697e3 0x1dbc1e04bf583fe)) (q (w 0x3b4074800897ef 0x2fee06680c697f3 0x2ff62a480c30969 0x151c3388121133d) (w 0x2ffe1ba880e933f 0x2cea600c5a11675 0x182432a4c038912 0x301e1f084e6980b))) (q (q (w 0x1b5a604c48909cd 0x3145a84c0b8d56 0xd9410c896e96a3 0xc6c13083ba981b) (w 0x1b5c34286830c26 0x7e41b34c0f8db2 0x12243304c118716 0x1f3a60ac28b1827)) (q (w 0x11042a447cf8c46 0x12d400380c3182f 0xac417c4c1995a6 0x30761cb819c9837) (w 0x28b64978a2d0779 0x307e2b5856707b1 0x7be398873f03dd 0x1b8a39fc32d0791)))))))) (q (q (q (q (q (q (q (w 0x106c5154c218c46 0x28ae2a385490912 0xc0417f82cf0575 0x309618183c09847) (w 0x309e28e851907b1 0xf62614c0f317d5 0xf3a291c5250a46 0x1a843604c2b867e)) (q (w 0x2ff65fe8542985b 0xefa617c3750779 0xc9c35f4c3186ea 0xe5c3744c338d32) (w 0xe4c3734c358c42 0x30415c4c378d32 0x168a61cc36306ce 0x1fcc32e45a38c6e))) (q (q (w 0x30f62cb8c3b902a 0x1a8261fc2af0601 0xcc43624c4185be 0x472622c5db1887) (w 0x1a640ce4c47806a 0x17940cc86a09893 0xe941d3819c9897 0x301e2498c06989b)) (q (w 0x7e41b14c4f9032 0x12bc33a4c518562 0x315613b865498a7 0x150a62bc2290dcd) (w 0x2cd262cc45d08b2 0x1df42cd4c5b8ad2 0x12a462c8c268efb 0x3176158836498b3)))) (q (q (q (w 0x19c2604cc090cd9 0x316a62fc6910556 0xba262ccc2718b2 0x1b404e4c5b8516) (w 0x1b941cc857498c3 0x1b92631c68d166a 0x188c59a4c658c4a 0x201c3364c6787b2)) (q (w 0x31a61c583c8900f 0x3d2635c2b11639 0x75c2f24c6d8006 0x31c6265894898df) (w 0x24fa639c42f17f9 0x1a5c5404c758382 0x2140044c7787aa 0x10b263dc08918f3))) (q (q (w 0x1b92216c7510f16 0x133c4a44c7d8c42 0x14245c7494989b2 0x2e765ce83d8971f) (w 0xf62639c3d718e5 0x15225cfc9a9173e 0xa3c32f4c7f983e 0x541f54c818d02)) (q (w 0x2f021f5c4e909ce 0x31c2641c3d507da 0x1db43754c7189a6 0x321e06780c6990b) (w 0x6723ffc7ff0b25 0x15d2644c3a1073a 0x98438b4c8b87aa 0x6942d74c8d84ba))))) (q (q (q (q (w 0xe3c1b141a58b96 0x3246160896a991f 0xf2a649c3db0b59 0x1fdc3434c95865a) (w 0x115c5364c978f0a 0xb342628c969933 0x12b407884f8992f 0x3276347866c9937)) (q (w 0x325e36c8c970da5 0x327e1e983d70a4d 0xdaa650c2d1056d 0x115c53d4ca3856a) (w 0x3296145866294f7 0x17da653c7850fed 0x132c25b41ed83da 0x30c05d87ee9953))) (q (q (w 0x1f3e1eb87ce8fdf 0x1b12655c6250339 0x1c5a656c5db0682 0xf5c3164caf862a) (w 0x1ad432683c09963 0x205439089230ede 0x32d624984e89967 0xd9265bc49309cd)) (q (w 0x1c844ff4cb992d2 0x1c7638e835493ff 0xbe265dc0df05d9 0x1d543c34cbd8516) (w 0x33061628cbf853a 0x1af2661c6990d81 0x1a543734cc58db6 0x332634a86e4998f)))) (q (q (q (w 0xbb2665c71f06a9 0x31425a4ccd8eba 0x334611286e4999f 0x1a82669c24d0791) (w 0x335e35f8cd589aa 0x33660cf85950b5d 0x17a620981d70bd1 0x336e34286830c25)) (q (w 0x2266ec1250a69 0x13f266fc025017e 0x1cf40f84ce187ee 0x11e444c4ce38e1e) (w 0x114c26382c899cb 0x5240a381c50426 0xb2623c88a08427 0x22263c31d1145))) (q (q (w 0x145c3cd4ce780b6 0x33ae1bd86d899d3 0x33b62e685cf0c25 0xef24b5c0b112d5) (w 0x1c3a677c31506fe 0x1862678c24f04a6 0x15545d64cf388a2 0xdbc18983bc975b)) (q (w 0x93c129819499eb 0xd9c168836a99ef 0x33ee09a836699f3 0x33f626a84cb0cd9) (w 0x132c2594cff8b3e 0x340e16886e69a03 0x14ca5b4c4cb16d1 0xd8a4cbc593132e)))))) (q (q (q (q (q (w 0x329c5904d058556 0x9e419d83ce9643 0x341e19a83ca994f 0x9cc5b34d098736) (w 0x343615a83649a17 0x343e1cc812d02d9 0x27c05181d515b5 0x34461cf8bd495b7)) (q (w 0x249612c85c31249 0x344e0b780b702e5 0x29c0ee8417002d 0xaac348866e9a2b) (w 0x2ce659c8ad89a2f 0xe2c68cc3890339 0xd9c06083629a37 0x347e37b8aca9a3b))) (q (q (w 0x5ac0b6822700e5 0x348e32088709a43 0x2044692c6331105 0x3492693c8871112) (w 0x17c43ed89231452 0x165c6938ab10c12 0x14fc20d85010cae 0x221c18887751102)) (q (w 0x10bc493883f184e 0x2ac62bf89630b02 0x29d440180db16b5 0x30433b8009141e) (w 0x221433a866d0516 0x1dd42d385a11562 0x221c18885410872 0x10bc493883f184e)))) (q (q (q (w 0x200e2bf89630b02 0x1604401863d10fd 0x2ac60bd88589007 0x165c50885891265) (w 0x2145ca4589910e 0x18e444049338a96 0x2e562a1896296b7 0x29d2550c37b1541)) (q (w 0x2a82543c3f7150e 0x30443a867513be 0x17ac0908963026e 0x27bc5108a629a4f) (w 0x2409c887506f6 0x17ac30585a11a4e 0x48443f89630dde 0x307c42c854b16b6))) (q (q (w 0x19044388b950a9a 0x18f44b18a011112 0x15fc2c08a871106 0x13fc49984728ddf) (w 0x15fc54386ef07da 0x2e42377c9630b02 0xdb43ed86e70fe6 0x2a843b285f31112)) (q (w 0x21d442c860903d2 0x14f409c813308c2 0x2c7a3b2c4890242 0x17cc53e87db0b82) (w 0x77c444860b0b12 0x19c3b280611332 0xf64438888113be 0xfb427786410c72))))) (q (q (q (q (w 0x21fc042847307b6 0x128444185810c7a 0x258c37784a9110a 0x22423945898afe) (w 0x18cc377476587ee 0x15fc2c089630956 0x2431985888ddf 0x16042bf87650dde)) (q (w 0x1bbe31985808b13 0x28a2499c9a90a8d 0x21fc43881a91116 0xc442c0863d0c82) (w 0x36c28086ef1106 0x13dc613888709fe 0x16042c4842f0afe 0x2b0c2bf488b92c6))) (q (q (w 0x27bc445887293df 0x13dc27f851f107e 0xfb44b185890872 0x28aa445c57f0b02) (w 0x221a510ca490fe2 0x17042e18419184e 0x2a864f78872950f 0x16bc0cf81a913f2)) (q (w 0x277c51087cb150e 0x18f4320887f10e2 0x244428089005e 0x12ac2a084a90a76) (w 0x10bc2bf83ed1116 0x22042c089630872 0x1bbc44185890eea 0x13fc4018aa08f97)))) (q (q (q (w 0x258c21c857f09ee 0x252c514488b8b02 0x170c2d687c90ffa 0x169c2d08bc913be) (w 0x15fc25084f90a02 0xfd443f47c992c6 0x200c44388730f92 0x2ec06084f90a32)) (q (w 0x222c1ed83f70012 0xf644d484a10a8e 0x10bc3ba857f0f96 0x16044b185890872) (w 0x160228cc6ef1106 0x22123e4c58908de 0x221c40887cb8cea 0x13fc2808c27017a))) (q (q (w 0x2cea401c4ab09ee 0x204444284a91576 0x204644488870a2e 0x6a43ed87cd0b5d) (w 0xf644398a8715b2 0x12844f7801913be 0x309c27b84fd1226 0x20fc32088711022)) (q (w 0x1684401800912c2 0x10bc20d857f0b4e 0x22042c089630872 0x1bbc44185890eea) (w 0x14663e485191112 0x222a2bfc63d0b01 0x15fc43f85190a82 0x14664b185890f92))))))) (q (q (q (q (q (q (w 0x15fe53e8c4b1501 0x28c22c0c6770d85 0x146628c88210dde 0x1e322c4c2d50571) (w 0x337c27e46ef8e62 0x1d3411d473189ee 0x1e3665484fc8eeb 0xada3e4c0bd0011)) (q (w 0x1f6e33a866d05aa 0x13e4401c40d07f9 0x12a433a481189fe 0x19b416a86749117) (w 0x83450449638952 0x258c15b867493df 0x132c27e49638952 0x17d2510c3f714ea))) (q (q (w 0xaec17d47d98fb2 0x308c0de8199039a 0x6ac0d18a089453 0x1b9422e8574950f) (w 0x165c32e4aa18dce 0x2c7e14b86609577 0x170433b87090c9d 0x1c3a384c6c50d82)) (q (w 0x1fc4330473d8e7a 0x2e563a682389723 0x2d22625c29705d1 0x1d0c11c4b4984b2) (w 0x337e13a8c688e87 0x349e209840f09f9 0x182620c6df1881 0x200a694c21f0456)))) (q (q (q (w 0x200e27f84f90046 0x1ac25eec50117b9 0x14ac27c4d2b8cf2 0x2f965f283649a5b) (w 0x2cfc25a84cd0a91 0x294652885f49a5f 0x8e41a8819f1979 0x12d265ec74d0e3e)) (q (w 0x129c4994d31899a 0x2e2c4994d3387b2 0x1afa5c5c3d50aca 0xddc1a84d3589aa) (w 0x67c53b428d851a 0x34de52c86bc94ef 0xffa69cc59711d5 0x182c36a4d3b881e))) (q (q (w 0x34fe20683fe9a7b 0x51a6a0c59711dd 0x197a064c1230192 0x1a3457141238b2e) (w 0xb4459886069a87 0x187c37186e508ae 0x14ec1ac86069663 0x28e26a2c6e30dca)) (q (w 0xd6c2a44a398dc2 0x17ec2fe8a390dce 0x201c35f89771a8a 0x2cc41ec8c270826) (w 0x1a34337866d018a 0xe5c3724a3999fa 0x25dc167819d0c42 0x31451c86c1157e))))) (q (q (q (q (w 0x28e6346866f0cda 0x20d2598c4791171 0x20826a2c8d308f6 0x21e26a3c87900f6) (w 0x1d2411f4d4988f2 0x26860d489a08e93 0x21a26a5c4791185 0x35246a6c90b15fe)) (q (w 0x2d263818b489a9f 0x29c6a2cd491a89 0x354e03780a69aa3 0x21c26aacb311185) (w 0x11e447b492d925a 0x356623c88829aaf 0x158c2c94d5b90f2 0x357e381890a9abb))) (q (q (w 0x23846b0c4791195 0x21dc0be88589ac7 0x359e52986f09acb 0x1c4c3a04d6986ea) (w 0x81610d82048e83 0x35ae453847b104d 0x12da6b6c479114d 0x1a7a6b7c53d099a)) (q (w 0x1ba46b8c6e509b2 0x19bc5ae89709ae7 0x35de23d88b89aeb 0x20a23ffc7ff0d65) (w 0xfe40154d7988f6 0x22fc1f088ba87f3 0x35e66bc88b89af7 0x30d26bec2d706c5)))) (q (q (q (w 0x35c61cb86211ae2 0x12ca6bfc3971871 0x295434f4d81899a 0x117431a862c94ab) (w 0x25e437386e50406 0x315e62b86e29b07 0x208a6c2c76d0a7a 0xb3c6be482388f6)) (q (w 0x74c0e6824a9afb 0x1a7652a869c9b0f 0x29564348485103d 0x36262a9855510dd) (w 0x362e4588485104d 0x3636466847911d9 0x363e43685171079 0x166a6c8c63f1021))) (q (q (w 0x20423e3c7170f8e 0x11e441a4d93895a 0x152c56284409b2b 0x365e0db83008883) (w 0x34b26ccc6b90ca9 0x34b61e983d7096e 0x23ca6cdc47b105d 0x218e6c488630ac6)) (q (w 0x23f252eca5d11a9 0x362633c867d1036 0x20da6cec6791201 0x16826cfc83b0cf2) (w 0x1b926d0c62f0c62 0x121440e4da38d1a 0x369e1c483ca9b4b 0x1076212841d15bd)))))) (q (q (q (q (q (w 0x7f4212c45d0c59 0x2dca6d4c6e70dca 0xcf41e74b738cee 0x36b630588809b57) (w 0x109637284250dcd 0x2c3c07a4daf85b6 0x20c0044db189f2 0x87c0ce4db3810e)) (q (w 0x36de2098b369b6b 0x1b126dcc6bf0d82 0x1a8426a83d5166e 0x113c4064b379b72) (w 0x1b4c10881c5058e 0x203637a864f0daa 0x10f46ddc1330a91 0x36fe2e1864e9b7b))) (q (q (w 0x9f40ce4dc184b2 0xdc08b4dc384ee 0x33ee1cc8cfa9b8b 0x1c3a6e3c38f0791) (w 0x2e8c5174dc98efe 0x177432a4ba38c36 0x373602e813a9b97 0x373e32a86310bcd)) (q (w 0x374634c83930dc9 0x17c4108844918e9 0x28fc1e083bd0b5e 0x205c28a87791282) (w 0x5f43828acb0de2 0xcdc19c8877107e 0x345c36089df0606 0x17044408519057e)))) (q (q (q (w 0x2ccc43f85a10d7a 0x14b42ba84bb09a6 0x280a63ac1450a9a 0x18d435f8d7d12de) (w 0x21f463a88589ba7 0x374c2ee89a9176e 0x182461b845d0d32 0x2c4263acdd10c36)) (q (w 0x374628c8b118e0a 0x1b6c6e9c1d30ca9 0x37562ef8abf0d8a 0x21ec0d4875d1975) (w 0x309c438887f0f82 0x188c31a86310b26 0x21cc32a87050306 0xcc40e98877107e))) (q (q (w 0x177c181833d0682 0x32ee28085190a9a 0x21e46ebc47b1041 0x19543198dc31bb3) (w 0x375465d86bf0db6 0xcf46e34cbb8bbe 0x376e3198ad29bab 0x164c244855510fa)) (q (w 0x1ddc3ce87bd171e 0x1c140c183bd0ede 0x20fc439885910f6 0xdb41cc8c2710ee) (w 0xc0c19e83410662 0x28bc35f86e70c46 0x146428085df0dc6 0x2e3e28c8b528f3b))))) (q (q (q (q (w 0x21640be8aad955a 0x3776374836d0732 0x21e460c87a310f9 0x1404318863310fe) (w 0x309c43d8881110a 0x182430d8c198c46 0x1c1428c8ddd1976 0x32ec3ce868d0d2e)) (q (w 0x9ec6e34ddd8bbe 0x1aec6ee88771bbf 0x21ea3ceccbb0f3a 0xf6c1f0848909ee) (w 0x277c0d485b30cba 0x21e443f89410fe2 0x18c440b8afb10e2 0x1c1444286350c66))) (q (q (w 0xcc443b88730a32 0x1b1433b868d067a 0x1e746eec62f157e 0x1e7663a819d0bbe) (w 0x1af263ac5df1bb9 0x14245d84ddd8d32 0xa5c22980cb080e 0x3240a481470b26)) (q (w 0x1cac3de835319ba 0x1dc43bb87610f52 0xdcc09283bd0ede 0x26a45db887d10b2) (w 0x1c140c186e70a9a 0x21dc41f88730a32 0xb5c19b8339064e 0x3262ee86990606)))) (q (q (q (w 0x1b02065c61b0dc9 0x67434c8ddd0192 0x3263ce887518ea 0x51e382817d1595) (w 0x79418c83df127d 0x25042f983bd0b5a 0x2b2c2278a490ede 0x1c1457d8721102e)) (q (w 0x277c42c887702ee 0x33f41b683a5073a 0x21ec41f84bb0dce 0x188c613852307b2) (w 0x170428086e30c12 0x16842ee8519057e 0x21fc35b8a2f1102 0x51c43b41498bae))) (q (q (w 0xf6431186e5073a 0x15345db84d310b2 0x1adc0ce85190292 0x1e7443a85df0bba) (w 0x1afa0a3c0c90a02 0x14046e8414985ae 0x20fc19b88770a9a 0x114e34c86bf0672)) (q (w 0x3242298cbb0339 0x60c5c34453828e 0xc0c19e88770e0a 0x148c41f85190d7e) (w 0x1b9c371836d0c46 0x19543048c188e57 0x21ca517c5190c5e 0xd44145829705f2))))))))) (q (q (q (q (q (q (q (q (w 0xdb411d87450ec6 0x370c0e586e91a8e 0x7a4517824d0ca2 0x220431a863310e2) (w 0x1aec34b88750c5e 0x674395868d110a 0x114c0a380c90f3a 0x1a640a486e68193)) (q (w 0x3260a384530192 0x21fa0a3c42310f9 0x108c29b414993be 0x1cae09a854688a7) (w 0x12dc5e0800507f9 0x28be6138d008f3b 0x1d8411d804306a9 0x17ca60cc1e91252))) (q (q (w 0x10f40044c7583d2 0x377602e81429977 0x140428386c5110d 0x378e1968c689bc3) (w 0x379637b86fd1221 0x1bb65db83a70dd9 0x17926f3c32d05f1 0x2dc26f4c6330c7a)) (q (w 0x37ae0c187050616 0x250e2cb8943102d 0x37b641f850d110d 0x21226f7c32d0d89) (w 0x145c41f4df18a2e 0x37d619483ce9be7 0x31415d4df784d2 0x23926fcc2d50cd2)))) (q (q (q (w 0xbe26f8cded1be2 0x103c58c4dfb85aa 0x11e44284dfd89ee 0x9941d083c89bff) (w 0xbe405e82ba9c03 0x91417c4e0385fe 0x381e0c689389c0b 0x1b12704c0ef10f5)) (q (w 0xf2a705c4f7081e 0x383e19f8e0d871a 0x1d2708c1851041 0x9cc5e94e1380a6) (w 0x385e068811e9c2b 0x31025b4c4f116d1 0x30c6b74c4189b2 0x386670888769adf))) (q (q (w 0x329a684c1891a11 0x6247074e1b831a 0x30c637c8c309c1f 0x298a3b4c6f30ed1) (w 0x160c65a4e1d8dea 0x365e0798d96996b 0x33ba603c585180d 0x66c6b84cef8de6)) (q (w 0x370637d8dc09ae3 0x382a5ddc7051775 0x16146274e0b8a3a 0x251e37d8946989f) (w 0x1eb2564c6f31591 0x161c1f147ad8b0a 0x362633d8d8887c7 0x1c223dfc6f30f7d))))) (q (q (q (q (w 0xc04947098dea 0x1407d40918122 0x160c65b409381f2 0x3ee28e8c8281f3) (w 0x2ef22c1c6411b21 0x15f45d64bbd8df6 0x20162c28804975b 0x35a25ffc6f917fd)) (q (w 0x161c3d14c838df2 0x249638189248f47 0x18b265bc373101d 0x27c4634462d843e) (w 0x17429f84429ad3 0x2d74351866e9b23 0x2eae00f8baa9c3f 0x4ee00180050275))) (q (q (w 0x24fa102c2050495 0x165c2d74e21842e 0x38964f883c89c47 0x389e191839d0791) (w 0x672714c3230791 0x38b61948e2b8646 0x6f2717c3e10b61 0x23f2718c2bb000a)) (q (w 0x13f2719c8d907c2 0x7c17f4e3587fa 0x1edc4d58e1c9c6f 0xbfc0dc8db89c73) (w 0x235c23e88388373 0x38f623c88ce9c77 0x38fe47e85c31221 0x2d5e69989a916ad)))) (q (q (q (w 0x174a49cc18b1271 0x16ec33745d388aa 0x23e42e1890c9a67 0x390e1d486e69c83) (w 0x22fc722c3231279 0x392621185389c8f 0x392e471867911cd 0xfa726c4230bed)) (q (w 0x4b41b24e4f882e 0x394e02a83669ca3 0xbda178c2f106c5 0x9d46f14e558362) (w 0x396605d83649caf 0x27a44b7c96f06c9 0x293272dc3890336 0x3bc17d4a4d84f6))) (q (q (w 0x397e704883e9cbb 0x1ba26bac2b11ae9 0x6d42d04e618c4a 0x398e1588c1b1c3e) (w 0x3192732c18b10b1 0x195234ec6250d3a 0x72c60d4e678b82 0xbc41254e6998d6)) (q (w 0x39ae151819c85e3 0x1a82736c26518d1 0x19e44834e6f899e 0x15644784e719216) (w 0x9041e44e7390da 0x1daa120c38913d2 0x17409e476b8e66 0x15fa73acd1d06ce)))))) (q (q (q (q (q (w 0x170c358457f89b2 0x39e606186749cef 0x2c3a73dc4a90cd9 0x4d42a44e7d8952) (w 0xe2c1c48bd29cff 0x672740c3cb079e 0x3a160528e83806a 0x5d40bd8e811041)) (q (w 0x392740c17d10ee 0x39aa392c70b0e4a 0x3a1e1b58367072a 0x39aa2d1c5a30c0d) (w 0x336a744c27304f2 0x4b41b04e8b8902 0x2ec1b54e8d871a 0x3a46194819c9d1f))) (q (q (w 0xbea749c02705fd 0x3a561588c1b004a 0x940d98e6b05f5 0x3a6664687869d2f) (w 0x19ba74dc0870011 0x66c6d74e9d85b6 0x1db46b786e69b5f 0x13fc2068a6c9d3f)) (q (w 0x255c6b84ea189f2 0x21626b8c38b03f2 0x14f42594ea3932a 0x35cc658869e9d4b) (w 0x14fc73a4cb1884a 0x1a5c26986c09d4f 0x5260a4865e9d53 0x11ca71bc0211c6d)))) (q (q (q (w 0xa8c3504eab87de 0x3bc41f4ead8562 0x32c41128d729d5f 0x3ace12d88209d63) (w 0x39aa75ac0f105f5 0x3ade17d82ff036a 0x1da275cc3590791 0x1b5a57ec6f315fa)) (q (w 0x1ebc404853516e6 0x16ba5b9c95d0e42 0x32d275dc9df0b86 0x37ba40cc87d1032) (w 0x3af62ef8cd799ae 0x5e4740833b107d 0xe240ce838d10b2 0xf8443c4e818716))) (q (q (w 0x3b062838aca9d7f 0x1e1444386850329 0x184433b84c5157e 0x11d428086d90dae) (w 0x1c845658809080e 0x18cc31788791102 0x6740df836d1d02 0x1bdc28c838b0712)) (q (w 0x21641c788890ac6 0x38745ad4e81871a 0x1c8423c880910f2 0x158c28c836d0dee) (w 0xe3442c838f1112 0x2202740ce811106 0x33543624ec38c6e 0x142c3574ec58d7e))))) (q (q (q (q (w 0x142e379861319da 0xc4428680df0fd1 0xc9c198819c8fd3 0x3b1e1c9836499db) (w 0x11b2597cb2f15c5 0x299a764c95d0f2a 0x1b02765c05b00be 0x7cc68e4ecd8686)) (q (w 0x233c0d488989d9f 0x1b9432986be9da3 0x7a43ec89649da7 0x312476983c88fb3) (w 0x2c5e1e48275162e 0x1b7432a4c499912 0x9ec58b85df0d7e 0x1a3435f4b179892))) (q (q (w 0x29160f48a449893 0x32aa3e9c7d30ba9 0x32ae58b833d066e 0x1b92769cb85162d) (w 0x36643724ed5871e 0x3b4c1d08275162e 0x7a444f4cab9956 0x145c5654d99912a)) (q (w 0x3b4e28c88530dfa 0x20760bd81791039 0x16ba76bc12510b1 0x1f3432f8c4b0d52) (w 0x1d143a387f10e32 0xa5c2cb81a90472 0x226c47888e903d2 0x1d1647588ef1156)))) (q (q (q (w 0x1bc23a3c39d0795 0x6a447d4b95972a 0x3a842a34ed99146 0x244a76dc4a9158a) (w 0x205a76ec40f0826 0x1144f74edf8dea 0xf1a4f7c23d0472 0x1c6c6e04ee18606)) (q (w 0x19dc551471b84b2 0x1f34358896d0b5e 0x2f2a551c9230e32 0x9641df4ee38556) (w 0x3b9e14a82ee9dcb 0x2c7a34dc4d50d35 0x1d543fc4b1f8926 0xa7e162829f0d0e))) (q (q (w 0x1d5653089151185 0x259444f81a911e9 0x74c1414915847a 0x1c0c37f89089dd3) (w 0x3bb63058c749dd7 0x28c04f81d50505 0x2dc61868b709ddf 0x255a778c26d0799)) (q (w 0x672779c38b03ee 0x19c277ac3390682 0x2f427c4ef78562 0x2a5c30182029df3) (w 0x3bf613983cc9df7 0x14da53cc19b14f1 0x894051471d8e3a 0x15340b74eff8456))))))) (q (q (q (q (q (q (w 0x3c0e2ad87849e03 0x1b5a5ddc31d1775 0xdfc5b24f058b1a 0x3c1e3418bb096cb) (w 0x206a784cc8d0ff1 0x1140f84f0b8abe 0x99c135819c9e1b 0x157c2ad878684cf)) (q (w 0x8e4786823c84d7 0x3c0e2af8f029e1b 0x380a787c0eb05fd 0x1a143e34f118cae) (w 0x17343c347c78cf2 0x174e0e485d29e27 0x8e411d800f035d 0x1df6240877c835f))) (q (q (w 0x1c5a009c0130359 0x6c40ce41ad86f2 0x156c23c8a5a9e2b 0x387424085530abe) (w 0x1dc61df87711356 0x5a252dc12d0011 0x1cec0d74f1780c6 0xe4c0ce41af8e1e)) (q (w 0xc6c3094f19872e 0xacc59586749e37 0x3c7651f85f29657 0x1c844048c0b1595) (w 0xef423b871704d6 0x302e390876f19de 0x3b7a78fc5d70d7d 0x1bc2790c60b1e3a)))) (q (q (q (w 0x206c2d74ccb9996 0x19d45ae84b29e47 0x3c9e1cf819c9e4b 0x6524dac39f1369) (w 0xcdc3604f299e06 0x37c44974f2b8d22 0x3cbe2aa8cdc9e5b 0x1c3a345c4c10d15)) (q (w 0x19dc609473b8e76 0x3cb628c8f2c9827 0x2c2a798c68d0dcd 0x178c3634f33852e) (w 0x3cd612c8bfe8d8f 0x16bc2d984050ba9 0x3ce668a86549e6f 0x3cee18781a105d1))) (q (q (w 0xf2a79ec60b0c9d 0x154c36b4f3f866e 0x359e0f48d669e83 0x1a2e32f868b0cc5) (w 0x1c5c39b87f90b32 0x167c51c45998e1e 0x3d160f082389e87 0x1b9a7a3c0c5056d)) (q (w 0x16942df4f498d26 0x3c0c67b4f4b8c6e 0x30643b885f49e9b 0x1dbc3eb81e90c16) (w 0x1c141ba8259077e 0x30660f483508ee3 0x32427a7c2a71639 0x32461aa83510162))))) (q (q (q (q (w 0x3c827a8c06d0145 0xb5459b4f538b2e 0xb5c3724f559b72 0x165c3314f5785b6) (w 0xd3467985f29eb3 0x33ce1b6880e869b 0x31ba7adc0e70011 0x31be39c8c490826)) (q (w 0x31247988413176d 0x104c3604f5d8e72 0x30ce61986990bca 0x66c34c82d10849) (w 0x2d4e5a989589ebf 0x1a227b0c2a71795 0x131635886b5098a 0x203a5dccbb90c31))) (q (q (w 0x106c2394f6384b2 0xa6c3fc868a9ecb 0x10927b3ca870e2e 0x29242fb4f698d32) (w 0x3cda7b5c59715f6 0xbe27b6c7170faa 0x290a7b7c2d105ae 0x6c47014a438846)) (q (w 0x1a5c2fd8bfc9ee3 0x3dd61928e169ee7 0xf2c1e782791911 0x21ac33c886e9eef) (w 0x21f42a9888890df 0x3dee3cd88889ef3 0x95c5134f7d90fa 0x2fce0fd8bf2944f)))) (q (q (q (w 0x22127bfc1311d0d 0x12144854f818ce2 0x33ce67983649f07 0xd941b5821b075d) (w 0x3e1e3898cf69f0b 0x97e184825f0781 0x23fa1c3c76b070d 0xf8450f476b88f2)) (q (w 0x3e2e01a811a9f13 0x28c27c6c5e30d89 0x8645544f8f96b2 0x11ec41b4f9198d2) (w 0xa8c7c74f9391aa 0x3e5626c8eac9f1f 0x3e5e390876f13e5 0x1afc26984130a51))) (q (q (w 0x154c5c04f998d82 0x3e6e23c88d89703 0x21026ffcdff108d 0x2112263ca1b098e) (w 0x20fa420ca1b14ca 0xce43604a6581be 0x1a344034f9d8d32 0x3e8657a86e89f3f)) (q (w 0x3e8e43e8ae710b1 0x3e963468abf0339 0x2edc1ec86230dd1 0x20d430d88329f4f) (w 0x3eae581819c9f53 0x672573c50715cd 0x250a7d6c32f064a 0xd8a7d7c1a907c2)))))) (q (q (q (q (q (w 0x1ec50b496f92de 0xe5c7304fb184ae 0x20e418688249f67 0x3ed61df83bd04ae) (w 0x2f3a7dbc4791211 0x22300c05f0c02 0x154c4174bcf81d6 0x13744f04fb99076)) (q (w 0x21a41c2890a9f77 0x3efe3c28cf69f7b 0x15762b0855d0f0d 0x2e1a2b0c37d0e2d) (w 0x3f064398887061a 0x14dc29980b30e0d 0x119e03f807d08ce 0x2c2a7e1c68d1109))) (q (q (w 0xe9c7304fc58516 0x2334092885e9cc3 0x3f260da8e029f8f 0x332a7e5c4031799) (w 0x18bc4684fcd83d2 0xef27e8c8d31f9f 0xbfa657c55d195e 0xf040cf8fd38606)) (q (w 0x290c7d44fd5847a 0x162c29a4fa98c12 0x3f662eb86c49faf 0x3d427edc1b51835) (w 0x112429b4f5184ee 0x3f762a88afb0f56 0x227efc6231ddd 0x1b404f4fe19d2a)))) (q (q (q (w 0x3f960fb8e869fc7 0xd9a7f3c1f71ddd 0x31140ce4fe983ee 0x2240dd83f8988b) (w 0x2c721fcc02d01d6 0x1b40b74feb9cd6 0x18c042809e9fdb 0xc002813c9fdf)) (q (w 0x3fce01a809e9fe3 0x3ef61de89591f79 0x3fd60ce8e6b1d8d 0x3fde09c81370011) (w 0x27a7fcc4631a89 0x2d941354ffb80ae 0xc00281429ffb 0x40061b6822c9fff))) (q (q (w 0x3fb2801c06f02d5 0x9340534fed874e 0xf642ee86c4a00b 0x4026291811ea00f) (w 0x159e2b380d302d5 0x380a805c0d10229 0x73c17f500d83a2 0x287650e8902a01f)) (q (w 0x25ea808c42b0be9 0xb0c4b650138bbe 0xe5c6285015870e 0x311e1978c46a02f) (w 0x406631083a71b45 0x406e19282a71cb9 0x2dc280ec47704d5 0x394280fc6ff04b2))))) (q (q (q (q (w 0x10545db4e51855e 0x3d8a810c119022a 0x3ab43604f638e06 0x20438587229d5b) (w 0x1c34394812a8103 0x1c2e21188668257 0x1c360be8185103d 0x22391c0eb1eb5)) (q (w 0x21fa394c5a10376 0x409617490238352 0x409e19c86910d81 0x1ad2717c1a91c5d) (w 0x40a6382830d0a0e 0x672815ca590d89 0x234a816c3950722 0x235a817c8d10c16))) (q (q (w 0x21a2818c899061a 0x176c35f503388f2 0xe940ce50358682 0x40e60698118a06f) (w 0x1ba281dc17d196d 0x5f442f503d8ada 0x40ee382903aa07f 0x1f0a820c03715e5)) (q (w 0x154c47547c3839e 0x89c0b55043920a 0x18c00450458756 0x25da824c09d208f) (w 0x412e336866f018a 0x272521ca431101 0x19e086852300ce 0x472826c1290e25)))) (q (q (q (w 0x49c826500fa01e 0x413e03b8472a09b 0x1c92348c6910d7d 0x1c9627584e7015e) (w 0x21d2828c55510b9 0x6a47114915922a 0xe3c5aa8cb0a0a7 0x4156380888296ab)) (q (w 0x415e0d48c4b10e9 0x67282cc3a10d39 0x1bdc444505b8716 0x417e0ef8c38a0bb) (w 0x371a830c18d1bad 0x141c497506392fe 0x419e5ac83cca0cb 0x23d447f8e771205))) (q (q (w 0x66c1ce8424a0d3 0x3ace7598882a0d7 0x19ba836c18d0799 0x26c230506f85be) (w 0x1c0437b890aa0e3 0x22c40f488fea0e7 0x41de1c48d06a0eb 0x341a83cc97f160d)) (q (w 0x67283dc19d073a 0x2f8c72e507d84e6 0x7a45294be381de 0x6345eb4a538f82) (w 0x2ac65588820a0ff 0xf2a840cd090339 0x634653907720b6 0x3bc6b14ca78656)))))))) (q (q (q (q (q (q (q (w 0x26d619a89b49ac7 0x2b7282dc38b1df9 0x9d41e450779a22 0x21440c188c2a107) (w 0x421e0c1883ea10b 0xf2c13982791c55 0x24e44414e2b879a 0x2162845c3cb2113)) (q (w 0x63a846c83f02f2 0x423e1e583c904fe 0x235a848c3e111ed 0x11e4849c8470a2e) (w 0x62c6a25095923e 0x426628b88b4a12f 0x207a661c3271985 0x207640e883d0302))) (q (q (w 0x207e42b85171221 0x210a41ec8631595 0x158c4365099a132 0x217c2b188d8a137) (w 0x242c2b18868a13b 0x428684e8479213f 0x428e1e984431d55 0x208284dd09b1221)) (q (w 0x33a44434f8f9f1e 0x9e40c58daa99d3 0x429e0c583cea14b 0x72c0eb8c1b19ad) (w 0x164a854c3290332 0x42ae4989095a12a 0x2084856c181107d 0x233403d882ea15f)))) (q (q (q (w 0x211c0bc885e905f 0x21440bc8868a163 0x380a859c47902f3 0x392c36b50b59ede) (w 0x35a85bc8e711ca 0x42e60b4816f09b6 0x42ee13982751a89 0x21640c58bd71105)) (q (w 0x21e423d84791042 0xe7c5e84bd78ac6 0x21640ce88212176 0x2f5c191887908f6) (w 0x1b448084bd18ac6 0x7a44b38cbd00f2 0x14b411786391102 0x29243a6887508c6))) (q (q (w 0x1d443c586f115f6 0xf24410824d0906 0x156c42c8d1117b2 0x1e62b18bd10abe) (w 0x1e442c8d112115 0x25cc79440798ac6 0x27b424086cb0d0a 0x18cc4418edf20ca)) (q (w 0xcb40ce88870412 0x2f4403c83030646 0x1aba241cacb00f3 0x20544918b010c8e) (w 0x38744b981ac8da3 0x1e1c31c88810c16 0x120436886830d0a 0x21e44f689ab08fe))))) (q (q (q (q (w 0x220c23c8edf15f6 0x21d464a8887178a 0x42348568d111042 0x3fc03c848302ea) (w 0x12147dc40799112 0x120e0c58bc4835b 0x312439c84131bd1 0x1e2e6ab88ce8da3)) (q (w 0x1ce467e85e30a51 0x180c58245e39892 0x274405d8ca3158e 0x2c824b3c0f7000e) (w 0x120422789230992 0x2b2c40a85c3128e 0x2f5e0cd905897a3 0x18c46358da11ae9))) (q (q (w 0x328e1c58c5098d7 0x32c26abc01f1549 0x3ee61c78e6b1cb6 0x2e8c1e58151211d) (w 0xd940ce83231cb6 0xe3c6558bd71cd6 0x6cc25780f69747 0xca459382fb0cea)) (q (w 0xd945c58ccea023 0x2e2e09a856d0e56 0xbfc27f80291021 0xf5426a8b18999f) (w 0x1b3c6b3505992e2 0x37c446f892f1596 0x422e47388a911ca 0x422c25490591cf5)))) (q (q (q (w 0x18bc2d08e1f0516 0xcb419183030c62 0x422e4a48970a0b3 0xf24847c279031d) (w 0x65c0cc83ad0796 0x1a8e4a486a2a177 0x13fa4a4c45700c1 0x429c85d45bd8b7a)) (q (w 0x2f541e550bb84f2 0x342e0c58d0aa17b 0x241a85fc3d70a55 0x4272860c90b1592) (w 0x38fa84ec59308f2 0x24bc35a886f0ac6 0x2412437c8151246 0x4302861c8b703d2))) (q (q (w 0x21be2c9909b10de 0x240c50e8f531211 0x3d4e488890d11f6 0x274461180291451) (w 0x3f260cc8fc8a18b 0x3fae1968e571fd5 0x18a272dc2a31cb5 0x430448446299a5a)) (q (w 0xf542098c2c9a5b 0x2c741518cd70bca 0x367c4954c2d865a 0x367e41c8937106a) (w 0x3af619481991d79 0x164a84ec9312139 0x240443585631c72 0xfd427e4e39921e)))))) (q (q (q (q (q (w 0x420e1d0908287eb 0x431e31282750ca9 0x43260a8853d1fe1 0x2e8e5d183291bbd) (w 0x10342dc8bc90a55 0x10926efc4f909fe 0x2da43364cd199a2 0x31f2865c68d0e72)) (q (w 0x10342954c7d8742 0x36e2206c4f909fe 0x1415d50cd8d1a 0x380c0e881bd163a) (w 0x7466f786c10d32 0x6744e883291fc1 0x328c3018f61158e 0xac41b2805b0c86))) (q (q (w 0x22651c38f12ae 0x3f865bc83cd2192 0x63c61a81511821 0x75c58e8e891cd6) (w 0xcb439f8c951bde 0x72c7354c11871e 0x30d66e382fb05fe 0x43264108bd910b1)) (q (w 0x2b2c867c47b0ac6 0x434643c8889065a 0x1e441083292175 0x24c42c98f7908f6) (w 0x4164864407981fe 0x2b2c43e847b0ac6 0x1e444480ff0f36 0xc0c867407990f2)))) (q (q (q (w 0x1e44428ac91596 0x21e444490d1110e 0x344203cc8791ab2 0x24c65ec8bc50652) (w 0x2f6664a90a51a21 0x41661e590bb1a21 0x42b441089311ab1 0x3fc03c8175211a)) (q (w 0x37e458c407990f2 0x177c2ee85d7163a 0x2f660c58bd89263 0x37bc36089311ab1) (w 0x21ec28b8887065a 0x8bc03c85010a12 0x2f64410407990f2 0x1e2498d08d215a))) (q (q (w 0x18f403c50c98c66 0xdec5298592a19f 0x2c7442c828b0ac6 0x8bc49d90bb17b2) (w 0xcb443a888901fe 0x1e45ad90cf2192 0x2d6e319893a94a7 0x37e47054bd980f2)) (q (w 0x2f6485d8b1d0bca 0x1b0443d86330c7a 0x294c28085091bde 0x3fc117832d1262) (w 0xde43e3407980f2 0x3bb44b98e1d0da6 0x1edc3eb89ed1356 0x182c2c987b50f76))))) (q (q (q (q (w 0x156c3be8f208f77 0x22040f487bb0abe 0x221c44486570c6e 0x6523bec5a71106) (w 0x3c0c30986d506f2 0xc5c240855b1012 0x2b245658721063e 0x221c28b88891422)) (q (w 0x3c0c1288194862f 0x12043f3831f1b7e 0x1c844a286850d96 0x21fc2e189471596) (w 0x222418b88850efa 0xc5e44188870a2e 0x184e82c8d0b1c59 0x1b2e58e82a70339))) (q (q (w 0x423485686131041 0x1e4864831702ea 0x356a03cc87501fe 0x18f403c832d162e) (w 0x432c62c85e2862f 0x11e443c86390b42 0x433420982ff0bca 0x2c5c4418c490e72)) (q (w 0x2abc65e4613865a 0x7a463a86090c96 0x21e431c888113be 0x2bec23c854d1492) (w 0x7442808acb0de2 0x220c18b887f0c26 0x8bc1968b171262 0x74603c887501fe)))) (q (q (q (w 0xc5e0ba8af92119 0x42348568d0b1041 0x1df631e88788c27 0x1f1e44187bb88f2) (w 0x222c80849318c62 0x359c76b828b10fa 0xf241b683a31996 0x1b2c440827b03d2)) (q (w 0x8bc841862f1b42 0x1b245e846cb90ea 0x1b2c44186570a2e 0x24c443f80ff00f2) (w 0x3fc18b81d1110e 0x18947d046cb80f2 0x2f444414a538742 0x195c28b86c914a6))) (q (q (w 0xca40ce8613033a 0x1e407f86cb0646 0x24c443f81d1110e 0x6741ce86e88c27) (w 0x403432a46cba106 0x1824365819904f6 0x18bc44089df18ea 0x36fa365c87f10ea)) (q (w 0x1e140ca8251148e 0x19dc33d867d063e 0x170c4a38481128a 0x153422786cb1106) (w 0x1f9c28b80791596 0x221457d8a490e42 0x221c498887f0c26 0x1e407f831703a2))))))) (q (q (q (q (q (q (w 0xe84632888284a3 0x24bc0ce85c30cee 0xc0c1918329128a 0x145c498887f04a2) (w 0x1e603c81d1110e 0xd8c17d80bb19cd 0xac474a8e8106ca 0x5d4706908c83a3)) (q (w 0xd940c58f8e84a3 0x3a0409a83cb0792 0x2b2c43e856310b2 0x3af47f543178f36) (w 0x75c740873e863f 0x221c6f7831f185a 0xc5a18fc5010a2e 0x744498831f04a2))) (q (q (w 0x222403c80ff045e 0x221463587c684a3 0xca4181822f1592 0x1e4444832d110e) (w 0x94419688870a2e 0x31442d08d74862f 0x145c18b8ac9110a 0xca40ce88870716)) (q (w 0x9441818323065a 0x1f1a128c0791112 0x1e412881d11746 0x2f4a18bc22f01fe) (w 0x2de461b8821044a 0x371c565854d090a 0x220c1c783cb02ea 0x352218fc1d11746)))) (q (q (q (w 0x9cc13c8fb90c72 0x371c18f84851042 0x9440e88ba31106 0xc7e11780ff00f2) (w 0x30ec6f484891c15 0x277c32181d70cee 0x221c6088def0d82 0x1404284851710f6)) (q (w 0x2e8c18b887f063e 0x8bc6e381d1110a 0x746128807901fe 0x86410f80c31fc1) (w 0x3bcc4ab8ac706ca 0x220a18bc38f0562 0x168418b8ba313fe 0x145c6b8893110fe))) (q (q (w 0xcb41948887033a 0x9440e883030646 0x1e611780ff00f2 0xf1a0e8c2250509) (w 0x426c5654251875a 0xa9607382a4850b 0x6f218bcb371c05 0x333c27f82ff07ee)) (q (w 0xa40de431f81de 0x128c0e78be28c27 0x1b2e07784f905fe 0xc843af848107a1) (w 0x24ac4a286830d0a 0x1c842e1847f0ffa 0x9e47a783ac8643 0xf461e583cf1556))))) (q (q (q (q (w 0x6640cb827904a1 0x2c747188e0284a3 0x209c6b388328ebf 0xc7c6fc86c0904f) (w 0x48a18fcb1d0a42 0x291e48388ff1ce2 0x34f2529c60b1b39 0x23f447c88f50cf2)) (q (w 0x9e449d4aaf91ee 0x2b741e78d1116b2 0x1e441f81891a12 0x18c45bb8882962f) (w 0x2c5c42c856306f6 0x21d444486371102 0x1484365831e96ef 0xa2c2ef8b1c863f))) (q (q (w 0x21ec5658d671bc2 0x220443a822f063e 0x20fc83f8ab10c5e 0x397443d431f80f2) (w 0x2b2c6b385070516 0x2204558831f110e 0x1e441f862f20fe 0xf44410431f90ea)) (q (w 0xc7c4418e07090a 0x2c5c42c856306f6 0x222403c883f045e 0x179218fcb7710ea) (w 0x5d4558907f04a2 0x1afc28085250b26 0x1b5c4438677169a 0x21642b1837b15fa)))) (q (q (q (w 0x1c843da8809162e 0x22245bb831f110a 0x94603c883f10ea 0x20fa18fc37b1f99) (w 0x94603c82510656 0x2e521e8c079107d 0x165c51546cb950e 0x41fc3198dd89457)) (q (w 0x3dda58bc3d10656 0x2c5c5184b77831a 0xcac5bb8a319042 0x2c02128c25107a2) (w 0x121484f43d18c16 0x1c843fe8acb1b3e 0x2c5c283882c962f 0x6241e3482d8d4a))) (q (q (w 0x42461a4b17871a 0xcac1c783cb1bde 0x20fc6538a3096ef 0x2203cc07904a2) (w 0x3e0c41d42518872 0x210c28488a89077 0x20ec57f8a549463 0x2e8e28b8da494ab)) (q (w 0x251a5e9ceff0c55 0xe7c4e44bd98cf2 0x304622b8d909393 0x1d52616c1dd1c9d) (w 0xb5c6d74755845e 0x31ae2be8f2e986b 0x39625ebccab17ad 0xa8c5974ca7817a)))))) (q (q (q (q (q (w 0x25663818958965f 0x36fa511c6f71445 0x32ac75e4ccf8df6 0x1a760cd869c99cf) (w 0x2e0238dc7030e35 0x161c7d74b818dee 0x335e1968cd68b0f 0xd9a5c5c3991715)) (q (w 0x6647314d3d9d4e 0x36462c28ec89ae3 0x303a233c58508cd 0x1bdc7a04c0f8e06) (w 0x114e2c284529b3b 0x9022c2c6ff144d 0x1bfc5b842418646 0x15f62be8b80944f))) (q (q (w 0x1952033c10900cd 0x11cc3214b7188ba 0x242452388f69703 0x367e2428d9e948f) (w 0x12d426683d7182d 0x182c4194c178882 0x1e326d2c4850c9e 0x24fa3c6cbab0046)) (q (w 0x9442a44daf8cf6 0x378610c82029b7f 0x1d1a6fac2791be9 0x1fc45c447478646) (w 0xca46e34b898f56 0x1234148881a9c17 0x30ec32f860f0c22 0x28fc33c859718ea)))) (q (q (q (w 0x123640a87f3102e 0x383643d850d107d 0x21e2716cebf10fd 0x18e46ad4e318c72) (w 0x87c5aa8e0a9c9f 0xe3c6b98be71b6a 0x150c1598dcc96ab 0x369a705c6750a8e)) (q (w 0x27b46674e598646 0x2aa468e89929cc7 0x3a361578e8c9327 0x3a9e4a28ac91c7d) (w 0x2f5275ec4890e55 0x42a40ce4ebf9a16 0x335a764c2210712 0xf3266bc19903ae))) (q (q (w 0x1d1c1c78957140a 0x219409288e89ddb 0x3bfe13488709de7 0x38dc07b818d1a89) (w 0xabc1ac86410496 0x6c470182f905fe 0x3bfc1e4819910e2 0x21c277fc32900f2)) (q (w 0x1fac4954f218c7e 0xabc00447eb999e 0x1ff46cf88829e5f 0x3d061368df10e42) (w 0x5d47a08add1059 0x1e443883c904da 0x21c41e4826d12aa 0x1ff46cf4add80f2))))) (q (q (q (q (w 0x37c418187212182 0x1c843da886e9e83 0xc0c0ba8f410316 0x367a437c32b1be2) (w 0x2b2c3fe909b0316 0x37c443789090e42 0x18fc0ba8add0656 0x22a2437c07910e2)) (q (w 0x3a9c72048a98a0e 0x19e44424add928a 0x18ec4384d9f9112 0x21fc6cf89469d4f) (w 0x284471c4d9f9106 0x2abc6f88d4d128e 0x1ac26a6c7211012 0x6344164e39901a))) (q (q (w 0xdb468881751a9a 0x244484d880a9a9b 0x2424481860b1a22 0x18ec1b68d4d1222) (w 0x3bfc03c88710c7e 0x18d4438480b90de 0x202c6a6c07910df 0x273c19183ca9017)) (q (w 0x273e1328269033a 0x273c558882d12a9 0x426c531482d84da 0x202456e89111206) (w 0xdb431d87211a5a 0xc0c195863f1be2 0x20b641683cd079e 0x9a44168e452179)))) (q (q (q (w 0xe7c74849cf84ca 0x273c54983cd079e 0x202c03c8871105a 0x20b603c88709017) (w 0x34b21e1c3c30795 0x2a4c0ce49cf95ba 0x1e4437880a94c7 0x387c1208c1a9017)) (q (w 0x2b7649e88709527 0x2b74696c2a71c09 0x2b7603c880b10e2 0x21c41e28d2d1279) (w 0x2192696c0791016 0x381657f89370316 0x25140ba85c31c7e 0x3c2c5654e459be2))) (q (q (w 0x67434286830412 0x24bc722890b11ee 0x39166f88175128a 0x121484d818b1071) (w 0x39144848e919596 0xcac19481751be2 0x34b41e48e290606 0x11e432088a69a5b)) (q (w 0x22dc57f885a9c8b 0x5d457f88589dff 0x37c40ba8bd11272 0x5d470288fc9273) (w 0x381449c8e909c0b 0x5d432b8df11106 0x141c47349399016 0x23842838a549d23)))))))))) (q (q (q (q (q (q (w 0x6240c681751c0e 0x240c84d8e1c94ab 0x202452a89111212 0xdb449c81890e42) (w 0x1e4438863b1a5a 0x24e603c88710c7e 0x295649c8add079d 0xc0c4ff8aff10c9)) (q (w 0x37c41428df114aa 0x9a41328bd4850b 0x65252ac3cf0796 0x2b2c781819d0412) (w 0x1ad434285cf0b9a 0xc0c19183291e5a 0x37c439087fd14aa 0x2f5632088d695bb))) (q (q (w 0xa1456e8d2d88f2 0xa1649c807910e2 0x244456ecbd111f9 0x37c44058657050a) (w 0x2d9c0ce42859106 0xca44ff8e471017 0xec452a83030646 0x37d475f4b679be2)) (q (w 0x2d9c24288391c56 0x24e403c8871211a 0x342c5314b67850a 0x5e441a826d1bea) (w 0xa145b388510302 0x5e649c807910e2 0xf3a0c0c39f1345 0x18fc0bc832b0786)))) (q (q (q (w 0x353403c88711272 0xa165a282f882f3 0x387a41acd1b0799 0x24e615885a11cb6) (w 0xbec17f82a31e29 0x18a411649a39cda 0xd8c0a6813505e6 0xf340c78e8d1552)) (q (w 0x3aec43f414d83e6 0x18a617c819f1106 0x20543e6893d0546 0x7ec041824a94c7) (w 0x3cc07881b10012 0x39b40c789a3033a 0xf241c68389079e 0x20b40bc888714c6))) (q (q (w 0x145c0458dfe9347 0xbc44e78179029a 0xca40ce838b03e6 0x268c191893d0606) (w 0x2a4a0a6c887105a 0x16840a68d750562 0x3c520a6c82d0c76 0xbfc151882d1cda)) (q (w 0x5341958e5d01de 0x3a041e4414d82f2 0x298e31d882c9347 0x3692549c9191c09) (w 0x1c843f38a930b86 0x2bec3f88a471112 0x18a4136824d0516 0xf0c40a87cd105a))))) (q (q (q (q (w 0x11f45ea43c3905a 0x9b41e189091072 0x2ea42d843c3905a 0xaec0cf82f5018a) (w 0x18a423ec2d11c06 0x18a640a87cd0b86 0xbe425f819f1e45 0x165c14582911876)) (q (w 0x2bf436a860f0c22 0x39c447f8a471162 0x1f345578629120e 0x2bec40a88090fe2) (w 0xa12314c36d0e42 0x165c40a87cd08fa 0x242c48288fd1c7e 0x171449f4285921e))) (q (q (w 0x42d40cf85af0b8e 0x1a0433f844b03ca 0x28fc36a86d90be6 0x182c2cb88091282) (w 0x22d448187211dbe 0x18a4486890911f6 0x5341e4836d050a 0x91417f428582f2)) (q (w 0xa1441683c301de 0x24f4416428582f2 0x68c49f43c38646 0x19e428b885288fb) (w 0x1c843fe86b1139e 0x18a4508890e8c53 0x1ff419585c30d62 0x247c14283030e42)))) (q (q (q (w 0xcac18189cf1232 0x1a0449f4629850a 0x33ac36a844b0992 0x342c4a9444b86f6) (w 0x1714225886d0cff 0x8242cb860b0b8e 0x3b7c51f87211012 0x16b42328bd48897)) (q (w 0x250451f85f10896 0x67476f860b0b2e 0x23ec45a89031ea6 0x18a448689111212) (w 0x53414283230652 0xdb44318e1c850b 0x112c0c581ac8897 0x19dc73d836d1c3a))) (q (q (w 0xf3c1e4836d0daa 0x5e43058ccf049a 0x112e2428832835b 0x202444481ad1101) (w 0xa142d087210fce 0x19dc73d41ad90fe 0x156436a88e90c53 0x24d2419c37b19d6)) (q (w 0x7a465e490d8316 0x63448c493590e2 0x19046a24953926e 0x6b60d68882955f) (w 0x53443a43c38786 0x2d9e0c58ba2968b 0x2d9c4318ceb1b1d 0x3c9c4314b678c16)))))) (q (q (q (q (q (w 0x2d9c1e6836d1c3a 0x202435886771cf6 0x2d1439089ff0ffa 0xc0c14285a102f2) (w 0x6b4194832b0646 0x222444085c30786 0x2194549880a968b 0x182c39088091066)) (q (w 0x2d1447e88ad11ea 0xa140a685a102f2 0x6b4194832b0646 0x39ca0d6c8830786) (w 0xdec67586d50c52 0x62c4aa43c390da 0xdb412689348c53 0x18a41e583cf14aa))) (q (q (w 0x672314c8b50de2 0x19fe19183290cfe 0x18a22d5c5ab1729 0x1c8440483c30cfe) (w 0x240c30588b502f2 0xa140d689111212 0x536531814d0b42 0x1ea41a98b7519b9)) (q (w 0x6647b841798ec2 0x53431f882c835b 0xa161948fc8829b 0xf621e1c4a90a85) (w 0x14045d0462997be 0x12a45f08e0a8cff 0x5366a6814c9017 0x27a2419c3290359)))) (q (q (q (w 0x90e1c78eb10486 0x220c443894710fd 0x234c3d188ec926b 0x38ea3d1c8e111fe) (w 0x1e8c48347eb8fd6 0x243447b47a38fd6 0x1ba430486410f46 0x37c40c78b8b02a2)) (q (w 0x334433b826d049a 0x27a40fd8bcf071e 0xf1412082f70176 0x9947358eb11d8e) (w 0x5341c7882d04d2 0x240438d448483 0xbc432080551d9e 0x35cc0ce8b551b6a))) (q (q (w 0x9046e38e290652 0x906416814d071e 0xbc41798e9f1005 0x35cc5aa8db5191e) (w 0x90c6e38e290652 0x90e31d838f0c82 0x9041e68e591d61 0x20b431d838f0486)) (q (w 0x2c9c0ce4241829a 0x16845e5824703e6 0x90431d82b112ae 0x5341c7882d0c6a) (w 0x90e5be8b1c8483 0x1092178cc7d0339 0xe741e482451bf6 0x38040d6819d05ef))))) (q (w 0x6b6120882d029a 0x220c44389ff10fd 0xc0c19588871c1a 0x6b6416863b035a) (w 0xca6484850711c1 0x251c1f086771811 0x1684443887f10f2 0x1e2c95d0f4a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(11,60452784991338113027678348),(28,954875282531164297),(51,616559730283776518244101374091),(52,58337054090517623562469515),(60,869295341987151919),(64,2877773149089082458118),(72,113261375783055),(73,117659959230615),(100,139104932995244),(101,1139544862318485692),(124,12618090910408166268998),(125,9187568539678377894089),(145,13651113095330943262770),(149,2139948428184489377798),(157,102265051635847),(159,119859250954395),(160,105558351282222),(163,119853948723275),(164,111834567592453638510764082),(166,9298276011972355948638),(188,68626344792006845190309010120823250970),(192,869290946961080477),(202,222104838832168),(210,13208413748962376736809),(214,5030636817228664032220061782507614),(215,6125540256393235927987932551790632),(220,75264635363083714307678358),(232,8855504605810728960144),(237,1049444828667314345),(246,13355924648406880313355),(247,32038452888361113923944458),(258,579413066993516285054074077322),(265,47189460052423139313180927008348282906),(288,74961887187678459927199838),(289,8486331036855090684078),(296,986402131471908998),(303,96718788228417418722279441),(307,98967926202513),(309,224308761436232),(320,7084382987553988771984),(322,8929264569304701395113),(323,1080969475564880016),(324,8634112159971199967296),(326,11585118260682304167978),(335,36272091640008663909163026),(338,828762948898070675),(356,131953609793590),(357,62476312257366017395477460533040021576),(366,121508719665298),(376,9335151508811681267880),(379,5132043911672011319221813660475564),(395,5111783787408652625982233968566452),(399,316950432936946910113449615386),(400,174245343505406000227800777544640661618712),(404,1117024663345430617),(422,60487216347533177735584826015986638892),(451,37478951172067865624117276),(481,1094495670428688586),(482,41210997074291538636751929130443538519),(488,38690238436166247341867100),(497,103375480398456633684475911),(501,6937391252185562137352696987500616),(506,1040450275608486038),(508,8523328107792261324935),(518,9150553451042148909206),(526,27506272503543844001349638),(530,9335151511563211866284),(534,32039633624114613744893962),(544,8634062630277010899082),(549,128652525052010),(553,12765628834750780792858),(554,198465338834984),(563,117580801518802893049028623),(574,255041038339229630809367740455),(577,1085473625686122641),(582,174245343505410953197289634620480342679599),(589,916177787583101432530488442964),(590,34458149440711615975153682),(610,7627107077052457967525339045756980),(611,1116992773347090489),(645,62476251402708055010567876863376916520),(652,95),(657,136903761952921),(686,224306613780509),(688,15089729419808250069021),(691,66196547657538609962229900),(699,138553297944732),(700,1094495120471548054),(702,68727262109756),(703,5111783788315420822729688700616904),(704,1121523865061097589),(705,968389380350853254),(706,96718529974000387191210001),(707,316947410622438421332469669935),(708,1103514961828012178),(716,61479310120983581885907971940762877992),(721,1090000867967975594),(725,316944388160297421617557266474),(734,8523418197380820164758),(745,36271648864101102483046444),(753,626472924476808980763803721880),(756,1117024664621359281),(768,130305953980587),(777,1035937327380496551),(778,72542670448848202592682128),(779,37480722275684918531293224),(788,8523368657785053659340),(790,1080994218401956011),(831,118207567044691),(837,921139219441970303187357696050),(840,1121529913448792245),(845,1135043461982863577),(846,9335169527061702738093),(849,76171477324293313964662964),(867,9187577545777181294761),(869,21269737253496275280920185842352406538),(872,9335174031208804188328),(886,9335151509361906786461),(887,181972664418344),(888,28992077918),(899,213856219643910),(900,616559428347343398083389521968),(901,8633778838071021232156),(902,85771571175457),(903,213308745809960),(904,34456525915544702910005266),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,3449143),(909,299615645646426766220542205984),(910,232760536037143348928926007322),(911,3547451),(912,27717009502),(913,100615582834826),(914,6936816843775835016753970621267974),(916,8634098644228005576842),(917,990912328639144093),(918,3514653),(919,216057524879400),(920,972895730300936330),(921,220455571390504),(922,216059672625224),(923,3187043),(924,1139547611231617208),(925,162181455118376),(926,164380478373928),(927,1121502422705299632),(928,164378196393990),(929,1445681871819456550),(930,41210976791881935428064609663491375151),(931,1139516820879220896),(932,4722789847075960176654),(934,3547439),(935,3186995),(936,213310893555784),(937,168776242905094),(938,1080969473349263407),(939,3383607),(940,3121473),(941,1616823056242884630),(942,3547447),(943,599232499111769452597506064552),(944,3383611),(945,3416379),(946,968387732895309959),(947,707150362641645626),(948,14020088512500852293692),(949,131957099675727),(950,136355885244595),(952,37783101309038718284587040),(954,1950085030084952078),(956,3547457),(957,4722789852024635015190),(958,1892430),(959,3187015),(960,218258695880776),(961,3318099),(962,222656742391880),(963,224306009833544),(964,11806479192865622130736),(965,131956832059494),(966,73148055835457595490033799),(968,3383631),(969,3481935),(970,3514703),(972,3187027),(973,68725584363552),(974,4908912642396202648349303235002568),(975,2842967),(976,3449175),(978,3514711),(980,3383643),(981,3416411),(982,32342381650910976496230442),(983,3514715),(985,837771247530205330),(989,1892465),(990,3514721),(991,309521584107542002496432750657),(993,126455515504777),(995,1966311),(996,98416425255046),(997,124258908258418),(998,3449191),(999,9335169527061703000269),(1001,36271907132035531643879464),(1003,3383659),(1004,32644945066125572801159182),(1005,8966135548799832473746),(1006,134702725243050),(1010,96718788228419618752167965),(1012,38690090808156164995727385),(1014,139104597278781),(1015,1040449725315375251),(1016,3416435),(1017,3449203),(1021,23287824478),(1023,316949224343168706955740381216),(1024,968390482010407111),(1026,4722848418613416312911),(1027,9003105606939157643476),(1029,5111781311830288951767624748294300),(1030,63145794036037720617211347521329856569),(1031,4722789856972772868128),(1032,8486470663288824971398),(1033,55616491349509745386070151),(1034,28186771550),(1035,28455207006),(1036,65891180053445799767105558),(1037,36573880323514957748928556),(1038,85772108693537),(1039,1135043455740772441),(1041,95667175940142),(1043,4746544404475157336646792887263248),(1046,869295345074438238),(1047,8043708236831480209423),(1049,8929093428670369226921),(1050,869297544232239264),(1053,138554572406908),(1054,76170370118769692293922848),(1056,1116998270905163831),(1073,138553096110173),(1079,1974318),(1093,1094498968963571890),(1096,1080959577744744497),(1108,963872582959571002),(1161,1094495120471548102),(1162,747786514375157185341655736334),(1163,136355549659256),(1164,1117019161626460249),(1165,8486186887577791701081),(1166,4612109392529710120989),(1167,1117024659184681049),(1168,783720353071489158),(1169,3449209),(1170,299615645461891771489036132384),(1171,119311441690777),(1172,3383599),(1173,13872496542763753201752),(1174,11437765008663691845682),(1175,4722911482202540408888),(1176,231),(1177,1139531116342476954),(1178,9150666050922129113176),(1179,131956831551590),(1180,5111781311830584149200305441398958),(1181,1966224),(1182,106114953126063),(1183,3099395317540793450536),(1184,3481959),(1185,38689869460746878073749542),(1186,4722911475605470642232),(1187,4464634545523806421080),(1188,66800715464475091397607563),(1189,100617260548153),(1190,8707854111270720045196),(1191,11142297321521979711530),(1192,91280836198875739233411086),(1193,74962256289196417389215833),(1195,1094478076094898346),(1196,11806425149669892284448),(1197,1080983767806247005),(1198,28723642462),(1199,105562780868672),(1200,968386083359498375),(1201,73450582456316567458594962),(1202,11142315338119512449038),(1203,4929195050789858443866263400931462),(1204,1094477525801844870),(1205,34456378341592113233592347),(1206,11437526296992653131814),(1207,8633923006042299809964),(1208,1135043461982617785),(1209,13577348635934796931113),(1210,109962371203209),(1211,837771247731761298),(1212,139104596893867),(1213,1121523864993988761),(1214,1139547611231568050),(1215,106115288629401),(1216,316950433268988321584915120160),(1217,1139513522008596634),(1218,55314591967526261657600136),(1219,103914385932352),(1220,11843386207757056802848),(1221,1085473625417785504),(1222,1572993),(1223,2744623),(1224,120407060603014),(1225,58337607614445821954859142),(1226,102814874558598),(1227,316941063208429079672444764192),(1228,1139531116141191322),(1229,3481903),(1230,1445686270402904086),(1231,777500098112323837167787278395),(1232,38689426680315922522431502),(1233,106115422945456),(1234,1139516820342284448),(1235,1040432131183337622),(1236,139103053766856),(1237,3416445),(1238,1121530462063755417),(1239,9187573042176412975271),(1240,1121496924475826326),(1241,869297544769192109),(1242,869298644347756697),(1243,1139516821147631770),(1244,28413151358205853526523936),(1245,986407080079573139),(1246,1139547611231699122),(1247,136352327803005),(1248,1139547611231748312),(1249,136352327802993),(1250,2031745),(1251,16644571265),(1252,1085473624679514269),(1253,1139543209829310624),(1254,12618536768420543250454),(1255,41875712504042078660114793304267882552),(1256,1035943925054292115),(1257,990912328639307915),(1258,8929260079443331440723),(1259,1134992872366907451),(1260,8486340029205837258813),(1261,13208413754460270542886),(1262,128650578813027),(1263,133056611278947),(1264,116560246309013),(1265,66196252509633430609363084),(1266,118211795427475),(1267,16644964481),(1269,842274297670213779),(1270,3481969),(1271,6125438744705404038538038238920710),(1272,1116994424628682904),(1273,96718788228417968880746513),(1274,8080516165936191045776),(1275,6494024117452704669832),(1276,64987400504012844940984455),(1277,8486484158686758821927),(1278,7969898772231695442056),(1279,38690090848697360352739384),(1280,1139531116342493384),(1281,102816753819802),(1282,98967926169768),(1283,3099395317538511470598),(1284,1918659564040838266886),(1285,32340684347767820887670790),(1286,113643749955256794804297784),(1287,1693419988129865753),(1288,138555109056627),(1289,11142315338119445266446),(1290,9150639008432972570679),(1291,316932297315451575566866841614),(1292,1135028616293875868),(1293,1116976274834137143),(1294,9150639005139001606187),(1295,13208332681418425950255),(1296,968391031765778567),(1297,1711436585663037469),(1298,131955220938830),(1299,4464535439940503601184),(1300,599232499111764944048062873734),(1301,7505387898412236316570225952514151),(1302,53174251825758666165099982740552876064),(1303,9187460452737296728210),(1304,963872585039945786),(1305,105561236906039),(1306,986406529451647123),(1307,1117027414004408500),(1308,9335174031210683580598),(1309,139102986403957),(1310,139100838338653),(1311,3481963),(1312,11585073225236054728730),(1313,109416420237789229218226223),(1314,32644945066126123295170586),(1315,7505115550093248009750285254524978),(1316,3416427),(1317,1103514963975757970),(1318,1085473625686335657),(1319,13355960682153647882282),(1320,109417121718520516639801386),(1321,73148645725928042867335277),(1323,186372858675272),(1324,1612416766616289350),(1325,842259452384067718),(1326,9298248997517256466510),(1327,1139544860908855483),(1328,1080943079768596527),(1330,83568722632727),(1331,1094495120404332698),(1332,7084252354570109820987),(1333,118211594215559),(1334,121510599164104),(1335,113813010833543),(1336,1080969473349509184),(1337,134704738697353),(1338,968389382498336903),(1339,100615380688935),(1340,1116998273120706712),(1341,121510196502728),(1342,9298280542513307254996),(1343,7084382990303103352984),(1344,9187577558973267247304),(1345,1121515066820534441),(1346,1914089222441615402),(1347,31131758528153741401669642),(1348,1914056233065988110),(1349,1035929630799093894),(1350,69519986937908557633470598),(1351,8486326530506415587462),(1352,106115221422129),(1354,7121280982050149761170),(1355,1859759),(1356,17833685210871661313736710),(1357,136355885326525),(1358,134156727500975),(1359,74960522106096258303393944),(1360,9335151499467107565724),(1361,69955552220664109067963232467118645286),(1362,1094477526070509718),(1363,1094477526070542490),(1364,869297544030929050),(1365,106115221528736),(1366,72846488539889685341110304),(1367,16107561104),(1368,10470162465),(1369,783705505234690097),(1370,9039899997201130422428),(1371,16913006721),(1372,133605831188693),(1373,13651113095330943262802),(1374,1121530462063894697),(1375,136905573990569),(1376,8154384215269987958920),(1377,118209782145162),(1378,120410617782426),(1379,1094498968359362743),(1380,4612231017210527285304),(1381,576512435524665376),(1382,4722789871818260496410),(1383,981878737481195666),(1384,68725584314442),(1385,8634067138824709456076),(1386,11806479192865420607517),(1387,65893393987040003142942866),(1388,13356005721448725102666),(1389,7342524800849396482188),(1390,41875347138383821102758372469165981728),(1391,27506272503542194532073478),(1392,1558314196654440474),(1393,1099011914909311159),(1394,102815746965565),(1395,38690090763122369892712477),(1396,61057026490673648194666635),(1397,8966176068551893532811),(1398,224306009858124),(1399,106390195037557475151970329),(1400,869295894494970001),(1401,5903665248452677296264),(1402,995365892702011424),(1403,1035925232752582790),(1404,1139516820946157725),(1405,27918336094),(1406,4612231017210527318076),(1407,4722929484506018873373),(1408,4722929496601989464156),(1409,100616656593031),(1410,73450877460088965743984778),(1411,869297544769020057),(1412,1139516820946133145),(1413,4722789854223926706202),(1414,4722789853673566847002),(1415,118761685926023),(1416,423388948413816857),(1417,106114684551225),(1418,1049444827861950624),(1419,7121285486749087408281),(1420,8486475169637500305608),(1421,8486470663288825380953),(1422,8486331036855090659496),(1423,111829918476942290041921591),(1424,62476312257366017395436919340032163912),(1425,13208413754460270772294),(1426,316941063208415568323806494742),(1428,4722789869618968805446),(1429,1094498966614499475),(1430,1121529913046130869),(1431,8966135536155247419546),(1432,113262583488576),(1433,1121530463808970968),(1434,1139547611231781084),(1435,623997044361407791257462669479),(1436,896342341883292443312474710090),(1437,9298276039463033012434),(1438,1121530461929537689),(1439,986403780672577675),(1440,869297544366366874),(1441,1040450275608510671),(1443,69520060747405050101547142),(1444,96718234826095207838384153),(1445,101167352135815),(1446,1121530462130938039),(1447,8633918497494601515146),(1448,1053958323832209555),(1449,38689795615202894808473632),(1451,9335146996416430424203),(1452,132504104632497),(1453,1695888),(1454,133605831123122),(1455,1040456322989613266),(1456,24361566302),(1457,9335151511563212128460),(1458,1842040971433844776),(1460,119861331779735),(1461,133597307232307),(1462,195164521971718),(1463,1053937981860438159),(1464,1085495068377850032),(1465,4929066279031579845472555744329754),(1466,134156726722611),(1467,626472924070831977511016300697),(1468,1139540462862344379),(1469,1139531665762771132),(1471,1094492920239800467),(1472,72544183289043224811126926),(1473,106115489857593),(1474,136902151184556),(1475,4722789856972772933664),(1476,69288605738238080202272175032671887442),(1477,9335142492817742848157),(1478,1139544860908806301),(1479,2629760),(1480,1878064824006098994),(1481,33853797224871843798024232),(1482,4722789847626051567654),(1483,972895731106144394),(1484,111610833289350),(1485,1085473625619144864),(1486,76473745650166570851860680),(1487,9335174027361318961352),(1490,103366642786331),(1491,106115489857585),(1493,118211594018951),(1494,3357703773920434716701),(1495,103915929870504),(1496,34457559077345613054541842),(1497,104576031423286146071412815),(1498,7627077366491404415415201427030088),(1499,139103053611165),(1500,37480832969660159670714408),(1501,1441218405574606873),(1502,114852565094406983399596124),(1503,118761685827667),(1504,8929206035155875692742),(1505,222664862629960),(1506,1085473625686147217),(1507,9335137974920840192145),(1508,1139544311555875029),(1510,6937420966373282454330931436748870),(1512,2596455474971368998528150510698528),(1513,76171182140358783877128334),(1515,1139543762806513837),(1516,37783396492999085888618584),(1517,7564079388915934544008),(1518,118207567044679),(1520,9298276039463033086162),(1521,534855084556336815274632355976),(1522,76473192009122789901680778),(1523,1139516821147566234),(1524,986391685037965469),(1525,1040450275608019079),(1526,1089975025887764626),(1527,8929066404872709161106),(1528,1396214294534086678),(1529,846779546028187787),(1530,1058449279075721355),(1531,15200693613226860347424),(1532,118207768879242),(1533,63475173277808086433841299),(1534,8929215044004330766538),(1535,4612109392530448449568),(1536,76171477315285565692346578),(1537,9298276039463033012307),(1538,132506721845357),(1539,103367400792108542938767439),(1541,21270183533369012603965207292280111136),(1542,70729097265498520244568235),(1543,7708107968796173888456230609363004),(1544,128657693171867),(1545,1666466566462398514),(1546,1666447872617250931),(1547,599233709255209296722970951818),(1548,11585037196439035723823),(1549,1094477526137757862),(1550,1139514622124392616),(1551,121510733349021),(1552,1139544862318362829),(1553,8929061901822569136274),(1554,11806749443478283223072),(1555,136903762043084),(1556,1040450275608289415),(1557,1121502421899804825),(1558,128103306305670),(1559,96718788498638895130804256),(1560,11806479192865622065184),(1561,626472924366146514227314466984),(1562,1139542662825058485),(1563,1139547609687875765),(1564,8929070911221921120426),(1565,4722888963654916227154),(1566,38689906390266022139248722),(1567,842273746773524627),(1568,134706416558269),(1569,1121523865061089449),(1570,9187518998980817485996),(1571,65288746528717261354746001),(1572,1139547611231748280),(1573,11437499272096421175334),(1574,139100905865373),(1575,38689869442725882091987023),(1576,8966176069101918019757),(1577,1094498968963268755),(1578,1085497268139040913),(1579,139104597278893),(1580,9335174031209609765079),(1581,1396214294534086694),(1582,1094478076094898330),(1583,1121529911972421813),(1584,53199119357155448965939336),(1585,626472924476854018960980017339),(1586,1139544862318100653),(1587,76473745663681218024734920),(1588,869297544769175725),(1589,1558295504352665629),(1590,819738705199775883),(1591,76473745663680668939780273),(1592,1058466323519676623),(1593,8929215044004330725581),(1594,13355929156955920621615),(1595,9335174029561080512725),(1596,932325396946477190),(1597,113809252556943),(1598,1139544861915488429),(1599,986399382491603098),(1600,13651153627726985224245),(1601,4612109392530448465962),(1602,76473708738656327737770163),(1603,64383048328715367900954771),(1604,139101174472872),(1605,995415378108162204),(1606,1842034374364004401),(1607,1139516821147631786),(1608,6368958884011645846577117779017768),(1609,1612398074985767010),(1610,1121502422705299616),(1611,63140926257734053179022696360545189960),(1612,121510599155912),(1613,1094493471136735379),(1614,1121529913046376658),(1615,136354006221005),(1616,851282596369686674),(1617,5132051341127000919071551087108270),(1618,1666430276136091730),(1619,103366643605651),(1620,1089990971155439762),(1621,139104932995265),(1622,1121523315305160857),(1623,435582699761135632539308260487453407969309),(1624,626472622208523650349258932396),(1625,316949224232488240312916312096),(1626,12618090910408166268950),(1627,38689094508320405579890717),(1628,8965964399367460831366),(1629,1058466322579603590),(1631,207996898847108949220239237138),(1632,289703359439220281805547921426),(1633,1139547609419407541),(1634,9335174027911947329752),(1635,1139544311153000629),(1636,1139544312226742453),(1637,4722789854223926640666),(1638,1950089428668301334),(1639,13577348635934797389872),(1640,9335151511563211866289),(1641,106115490054193),(1642,1135041812513890484),(1643,76171514204247570341306537),(1644,1612413472376422503),(1645,37783396502006285545832488),(1646,104575551798932480008347677),(1647,1085473625619234989),(1648,972895730904776839),(1649,32038674276311596202786826),(1650,113261912399926),(1651,9187568552321285021865),(1652,1116961433171787801),(1653,114852675792881974466011165),(1654,136901614297260),(1655,11806479223652350337056),(1656,1747432393037717551),(1657,463043377573878760946801180704),(1658,96718788228419618550841369),(1659,1819489987075645487),(1660,102816485294234),(1661,1139531114798727325),(1662,133605831155925),(1663,1094503917571219669),(1664,981904030141407378),(1665,1139544860908757171),(1666,1094478076094881962),(1667,869298094323531929),(1668,106115020071065),(1669,106114483200145),(1670,1094478076094660755),(1671,76472675500278829288685715),(1672,106115557032093),(1673,8117414157133615882380),(1674,8596975459854200217740),(1675,1121529913046163637),(1676,869298644482097320),(1678,103366643761299),(1679,563001636642553888),(1680,544755278406032920444406988938),(1681,1695790),(1682,1695856),(1683,128107534688406),(1684,8744666513181148037259),(1685,113643749973274493660758072),(1686,136351186878577),(1687,599229175598864247485581377675),(1688,1089992620221554834),(1689,1099011915244781735),(1690,1121523865128444088),(1691,108208048433055081740124230),(1692,8634058074443668545626),(1693,1049465171377447046),(1694,8154375214670621786268),(1695,1035947225669755014),(1696,8929205975224974860378),(1697,9335174031210079281335),(1698,16107815056),(1699,113259361722383),(1700,1687665),(1701,131954280882240),(1702,1085473625350340702),(1703,623994322949769726584899174432),(1704,8855364993671584907400),(1705,7563957791726800871560),(1706,131955221332032),(1707,8965959893569615552647),(1708,1966159),(1709,1966286),(1710,106390195055571873393016861),(1711,1135039056150757441),(1712,117661569523798),(1713,8855364997519405932630),(1714,12886179873),(1715,38689574254271261716135983),(1716,74960522101592658407694488),(1717,113262181089338),(1718,113262180835386),(1719,133055739748507),(1720,623996742166819330510323900585),(1721,9335169527061367193780),(1722,76171477315281164759933111),(1723,113262583087121),(1724,113262583742528),(1725,8486466149785069477952),(1726,102816753819818),(1727,76473487157030168680571050),(1728,995415378779332754),(1729,9335151508261589835914),(1730,76473708662090184122540187),(1731,833262149740863630),(1732,623991297499098549949783703596),(1733,131953878761530),(1734,131956026753114),(1735,1116978479696125980),(1736,4722776353871411855374),(1737,73450730012249808406995078),(1738,131951059656720),(1739,968374537145409671),(1740,8633913996085943459883),(1741,119856431841359),(1742,1711436585662898236),(1743,76171255940843675956527192),(1744,1974499),(1745,1139547611231781052),(1747,869297544769216672),(1748,626471413208682846405227020459),(1749,1121502421899878560),(1750,128651249983597),(1751,299616854830379204539733868584),(1752,7969961829223346929810),(1753,96217066512527),(1754,130304208887976),(1755,1080992019110371495),(1756,9187577558973266985127),(1757,990912328102027403),(1758,1058466873409249419),(1759,8117553794560386285702),(1760,111225640025577860217970735),(1761,132503232192657),(1762,65289410570967669760229521),(1763,1139516821147680944),(1764,179773641162792),(1765,1121528814205739184),(1766,914332989407846546),(1767,9150670557825929183400),(1768,50583440990233),(1769,1085497268139139241),(1770,9335174003719671251113),(1771,1179727),(1772,1687696),(1773,8892384606801786192076),(1774,981896331680506002),(1775,626472622245376595656147402902),(1776,1053939631262097546),(1777,9187347846252058771629),(1778,16913465473),(1779,1121502422369714342),(1780,128106997809320),(1781,423374102792110105),(1782,136349643120727),(1783,1121523865061171383),(1784,136353804386393),(1785,10201538649),(1787,869295345141883040),(1788,134704335896755),(1789,1103483076057931942),(1790,8597218685024632193230),(1791,131955221004312),(1792,1139516820946280621),(1793,8929061902373466046630),(1795,106113677860977),(1796,100615582834774),(1797,601707171519056836361146785948),(1799,1121502422637977753),(1800,9664208929),(1801,918845935957803149),(1802,106114953126033),(1803,65288783476248604570755208),(1804,12886081569),(1805,106114214731921),(1806,14020088508102268911676),(1807,9298276039463032750258),(1808,32946327979816186408239144),(1809,13208386729564038815782),(1810,74960522106096258035064984),(1811,1139516820879220912),(1814,126457662332999),(1815,108202698242195238399959087),(1816,1925198),(1817,9298194954321929101383),(1818,69521204589668203077222534),(1819,101167351849095),(1820,4237653433547751752397817062144158583019479124),(1822,126457662546022),(1824,9150675058121249792105),(1825,626471412470831097305934168220),(1826,102266326360122),(1828,104576031423285595711594522),(1829,9298249001915302977622),(1830,13355924648408021327914),(1831,1966315),(1832,846779546565058707),(1833,846779545692528779),(1834,6789226075725204103318),(1835,9187564022332975931565),(1837,8633945524040772264110),(1838,968375087236792473),(1839,100615448084504),(1840,1139543211641249949),(1841,15680277460337686274096),(1842,106113677795356),(1843,132506990280809),(1844,73450729886136926427553966),(1845,842273747646120104),(1846,869297544769167533),(1847,1135041812513841332),(1848,9298249016208954138736),(1850,8043694750228364476572),(1851,113643749955257346237980728),(1852,1094498966211616915),(1853,1099011914909573335),(1854,1094495120471548039),(1855,990912328102273181),(1856,12953559227),(1857,810742501195522185),(1858,54408155911279365730738318),(1859,6899906535768945041562),(1860,7121285486199533084817),(1861,4612231018311314153512),(1863,842270998262898835),(1864,1135024762164027481),(1865,896317493198766215),(1866,1094477526137757831),(1867,6899911046515666509959),(1868,34155253799430815851380785),(1869,788210208870621322),(1870,1094498966681591986),(1872,995413729243398294),(1873,102814740168732),(1874,8154424767462272884882),(1875,1925166),(1876,1139547609755197624),(1877,932356187030143111),(1878,623997043402050974995499638963),(1879,118209782145048),(1881,131951059410991),(1882,968375087236792467),(1883,8523238036351483216022),(1884,7121285486749288890539),(1886,990912327095394387),(1888,4722911470107778277408),(1889,1892458),(1890,9298280542513306992820),(1891,1139513522210095258),(1892,76171513983568989845381297),(1893,1094495120404078731),(1894,616567892008974100318041473176),(1895,846779546028318867),(1896,8486430115490425069607),(1897,8928908745346887942176),(1898,1139544861982597307),(1899,85768014356507),(1900,9150620988537844391975),(1901,1094495120403939478),(1902,1094502817254269129),(1903,233104854622302),(1904,869298093987987513),(1905,1139544311555645621),(1906,96718788444595699669393440),(1907,11437247068317056942099),(1908,8855301948225745174700),(1909,136355549028417),(1910,76473524077542662844252320),(1911,594269253716565678909459382412),(1912,869298093920878737),(1913,8486484144393913065499),(1914,136901614207129),(1915,1099011913835569335),(1916,972895731106341011),(1917,124806113878154),(1918,869298093786661009),(1919,623978000606404402238418534432),(1920,6936696433977169379421),(1921,222659493994568),(1922,114852675792886372311203873),(1923,2535600817311252333751843924017170),(1924,1679904787778666545),(1926,747805852612901954708832616486),(1927,828762947891437703),(1928,6863017558368784269427),(1929,15053088161831360036940),(1930,824257699600760999),(1931,56825417187140972093513867),(1932,139100906021032),(1933,2535600816102142037683230346780724),(1934,1914089222441812010),(1935,1121530463808970936),(1936,1892398),(1938,8966135553199758000274),(1940,4612104892778641981480),(1941,1121529912375124149),(1943,842273747645841542),(1944,1139547611231649980),(1945,38689869402176441069002778),(1946,37783101250491923128770592),(1947,891425031574052344718489354278),(1948,72846488287705704233574540),(1949,11437526291494759424041),(1950,111225898334040836727963696),(1951,1121502422705283232),(1953,9335174031210683621558),(1954,11142099159290017587238),(1955,950361788171845811),(1956,1139544311153205436),(1957,1089998668676251814),(1958,37782363281649782474809391),(1960,8892109854235006476430),(1962,623997044361407791257462661287),(1963,139104060121269),(1964,13651108587333000773682),(1965,824242854582894726),(1966,9335174031207529119901),(1967,9335174029561348661427),(1968,1139544311555612853),(1969,4169387534761486311456),(1970,113812742193227),(1971,33798608172834084745915700856586253414964740284426),(1972,76473745650166568704188588),(1973,38689869460746878073782314),(1974,7261399777570449922909246547361830),(1975,103916131229862),(1977,5132066197919072479645585781776598),(1978,65288746582760457151651976),(1980,16913219677),(1981,138544572727328),(1982,138553095553056),(1983,6899906535768945041547),(1984,134154512908402),(1986,76169411027718040785748122),(1987,19646963250823611354791942),(1988,108202661326189092844003375),(1989,65288783422201560281809041),(1990,1121515067961442473),(1992,869297544769151130),(1993,133054732566642),(1994,9298262516566905512115),(1995,38689094508318756245340177),(1996,9187577548526832779416),(1997,138552290541681),(1998,1139547609419391129),(1999,76473745663672971553325268),(2001,8043483048054287433760),(2002,9335174031209408135340),(2003,9335137985368885264541),(2004,60152698845724271204771448596434640912),(2005,824257699399278727),(2006,101717107900569),(2008,316936528740341710701602275345),(2009,1139543211641364653),(2010,6490985146439458115534816635379744),(2011,136355548954703),(2013,134702188167317),(2014,6490995067489639504846907622416416),(2015,25390246441301327309316143),(2016,74960116007462272821067808),(2017,139104933027954),(2018,6604510890821396422682),(2019,8043708243427744768027),(2021,6937420966373282454330931436748873),(2023,132504976441422),(2024,113257214722126),(2025,100616455241785),(2026,53175245572228331539964286925090848782),(2027,12765570287405734969370),(2028,1121528813870317752),(2029,8966158054153451397289),(2030,576512435457466394),(2031,42041642805387480893062433446441369740),(2033,6383294111765278867592),(2034,56524034354529996662587531),(2035,39880734559233546583228197735198982283),(2036,846779545893945483),(2038,76472675437228434505547921),(2039,7637672708777528352904),(2040,119857237680263),(2041,6235720156976579199116),(2042,9334894775044209442970),(2043,120409073868934),(2044,16107307087),(2045,6309507128873035325576),(2046,4612104892779514535976),(2047,119859250946183),(2048,8707655931444491026493),(2049,66498483964537087903039633),(2050,720655664368648241),(2051,9187564034979037544632),(2052,75263159371343042257780872),(2053,55617266144289887205113992),(2055,65288783485260751829147798),(2057,9187564034427402395801),(2058,421970740470230873575832562115997887414300),(2059,9335147005211651268781),(2060,9335174031210683146397),(2061,1094492919233421465),(2062,224308761436239),(2063,36574175430877293685628960),(2064,626464459819058608748285313172),(2065,126447528566823),(2066,11438017184404234190895),(2067,1121529912375025817),(2068,13872496536164938293303),(2069,108208048306936699987705926),(2070,103916399558813),(2071,8855491110951476633678),(2072,9150512902143969075257),(2073,131951864963100),(2074,1121530463137374361),(2075,1139514621117661341),(2076,65289853400915678606860438),(2077,423374103060545565),(2078,1139540462795194525),(2079,927827290380312609),(2080,60754426100887966954143883),(2081,1135035763588415581),(2082,41875144472763757057525538908229812372),(2083,707145415577936006),(2084,435803256654173686345998860422),(2085,9003105606937009922230),(2086,1824007880823758854),(2087,113813011087375),(2088,864776896603971648),(2089,108203104088588605979025455),(2090,1966209),(2091,93698613726899766747914287),(2093,869297544030847121),(2094,2064513),(2095,8929070911221921120299),(2096,106113677860943),(2097,9334921798841265389721),(2098,4722911482202540400696),(2099,1085473625686311072),(2100,7626800101776696917023053826572344),(2101,9335151511563211907253),(2102,869298093987930257),(2103,1094498966950027442),(2104,71334740848004539675189385),(2105,16913399937),(2106,8855491099955487432747),(2107,869295894427836569),(2108,869297543963713689),(2109,9334921790594391212185),(2110,869293696008650897),(2112,869289297358069913),(2113,1139543209829400749),(2114,1080969473886650401),(2115,10201079841),(2116,131954348662941),(2117,76171477324293313964662969),(2118,10470228001),(2119,7121240442505469853848),(2120,8855473044873370263623),(2121,1117005967486820430),(2122,7140022271288023457899419649409056),(2123,1080977173219909789),(2124,1116994972370542650),(2126,623984045235502485830055428128),(2128,1135039061318402141),(2129,70730204160227577399689351),(2130,1121502421430018193),(2131,869295894964707473),(2133,614090802635468669987196731424),(2135,10201727009),(2136,927827295346475041),(2137,1080949682677080097),(2139,7707939646129764596837884078243900),(2140,465519862336850895076083253388),(2143,1117012018358452376),(2145,9298212957725321977899),(2146,599232500034174211926862971030),(2147,1139543212446720173),(2149,76473745663672971553079447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573160,get4 s2573160 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573160 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf144728bd111b9 0x220c32b81750d92 0x1e8e45488b4878b 0x19041e28d490651) (w 0x20b40a681ad0c76 0xf1613483ce835b 0x26943f5cdf70339 0x5340d68747105a)) (q (w 0x26943a387ea835b 0x390433e8dae8e8f 0xc0c4a2892f0b9e 0x12040ce82091c02) (w 0xbda3f5cacb089e 0x34b43f583230336 0x20b40ba82411066 0x19f440d42f7829a))) (q (q (w 0x25144978a0d0fd7 0x200e1048e010606 0x674713826d155d 0x2b2c3fe844f1006) (w 0x242447b89070e42 0x18ec120883305ee 0xbde0ba814d105a 0x200e41686411a91)) (q (w 0x62c4ad84a91c15 0x200c565854d1a8a 0x9040ba82f70c82 0x20b40d6863b0b42) (w 0x9060a6882d0e8e 0xbde1ed819f13b5 0x3bc19584fd05fe 0x1f3428b8501107e)))) (q (q (q (w 0x6b41208953102a 0x198c53b85b29007 0x13e427e848907b6 0x200e40188869153) (w 0x250c0ce8f61120d 0xbfc1ed819f0362 0x3bc19584fd1c02 0x168447b88ff123e)) (q (w 0x200c3a3432b8a02 0x6b431d82410656 0x5366a6814d105a 0xe8477e41ad8f8e) (w 0x53431881ac8483 0x6b61578eb4829b 0x34aa195c5971151 0x247c3fe88530b86))) (q (q (w 0x1c8428b8919103e 0x1b40534747939e 0x19c426a840c9007 0x12b464d82b301e2) (w 0x20b607889ba89ab 0x21da472c31d1249 0x73c0de490da10e 0x23245ec88c4839f)) (q (w 0x25560e782fe92a7 0x576052815d0141 0x214442b8f351089 0x22fc4a988c292b7) (w 0x21345ec885292a7 0x254c18e885110ae 0x19e449549a5939e 0x214442b884d10a6))))) (q (q (q (q (w 0x1d1c390831d0ffa 0x5346f889531be2 0x306c12387dc92a7 0x2a5c54e8d751c3e) (w 0x2cbc70f42478562 0x273e1588aeb0b42 0x27a61588a8d1549 0x259e4a9824712ce)) (q (w 0x1d546c58bff12bd 0x22f241dc8711076 0x2b743cd88ab1e6a 0x10f421c8642941b) (w 0x295457a854894ab 0x37c40a68657141a 0x254c4b3888310e2 0x353c56d847294ab))) (q (q (w 0x20ec50681330322 0x15443886571be2 0x206a41dc05d009e 0x93c227855b0d0a) (w 0x2ffc588892f128a 0x23dc4588851063a 0x298e43888c31216 0x259c531883b14a9)) (q (w 0x20ee0a68df112a6 0x29562578af50a8d 0x1a8c17e81990379 0x2ec097909d2116) (w 0x19c433a85a114aa 0x20ec00482b3095e 0x195c4388a63141a 0x37c44a98967029a)))) (q (q (q (w 0x20ee1ba8bba8d47 0x50445388d9108e 0x254e23c822f0c82 0x1a8c4b387210ede) (w 0x20ec42846a3829a 0x20ee461890b1162 0x259c390876f0d46 0x1a8e0a6890d029a)) (q (w 0x259e15780f1151d 0x1d1c3df82c71e35 0x214c42286791ec6 0x144c40f891f1236) (w 0x21c44d285170a1e 0x182c406491b829a 0x143c40f891f109e 0x202435686ab0a2e))) (q (q (w 0x1c843a389a50fce 0x18ec486891a901b 0x3df248dc14d101a 0x37cc00489cf0272) (w 0x53448d890d09aa 0xdd4782491b8d46 0x2024355884512b6 0x1d1c28b9099103e)) (q (w 0x18ec4d288710e42 0x150a3a3c14d101a 0x12a426a85471732 0x298c5658a0d0a9a) (w 0x1a8c3a38657029a 0x534486891b10e2 0x1dbc4a9883a8d47 0x246c0a686a30e42)))))) (q (q (q (q (q (w 0x2ffc6778c8c8d47 0x11fc60787870b1a 0xdd4390876f1012 0x426440f891f108a) (w 0x1a8c28b850f0a26 0x30fa351c14d1236 0x1d1e07389eb1516 0x3c0c5b28cf7101d)) (q (w 0x2a3a406cacb04d6 0x20ee07784f9182a 0x232446288bb0cf2 0xc6c710864e9237) (w 0x2564163847f0d5a 0x246c12c891f9ec6 0x144c28785070a02 0x1c843f3876f10e2))) (q (q (w 0x246a4a9cafb0fe2 0x254a48dc5070a02 0xca24a9c14d0b22 0x254c73889071076) (w 0x14043518afb0fe2 0x182c71c483b9b3e 0x231446085c30cf2 0x333a4a9c8bf1192)) (q (w 0x294c23f88f91d32 0x256e289850f0cf2 0x170c3dfc60b0f7d 0x24024d2c8dd11be) (w 0x2ef23dfce410f7e 0xf048348c8d04d6 0x19841458e5d0606 0x3bc27c84890f7e)))) (q (q (q (w 0x1404677895b134a 0x1f9c3b785130a0e 0x1fc439088090ffa 0x3bc19547bf95f6) (w 0x243c74889050657 0x18ec4a987bf11fa 0x1f9c2878501029a 0x1fc439088090ffa)) (q (w 0x164440a87cd15f6 0x23fc2448c3c8f7f 0xca431d80ef09f2 0x1efc47b8e71120e) (w 0x1a8c6cf85011076 0x216409889ce8653 0x1efe43b817d0012 0x273c09881391079))) (q (q (w 0x18e46b185070012 0x273c09c8f250b42 0x1d1c07787bf0012 0xca4158824713d2) (w 0x247a123c6a3029a 0x143c39087e70ede 0x273241dc2590a26 0x22ca48fc0db01de)) (q (w 0x1aac33c83bd06ea 0xc040628c2292a7 0x269631c88c092b7 0x22e44f689730c16) (w 0x232423c8edf0642 0x3a2c6674973917e 0x222439087e7128e 0x21fc4e6c9ff0636))))) (q (q (q (q (w 0x53407f897304b2 0x25ce351887105c6 0x3b7c30581c51cc5 0x2324460832113fe) (w 0x33bc7944321917e 0x1dbc240826104ba 0x39143908acb17fe 0x27fc1dc89cc93db)) (q (w 0x27b456e49cd90fe 0x25cc31d8321139a 0xca432b80ff05c6 0xc860a686a3048e) (w 0x220a4b9c13318fd 0x49c38343218642 0x276c29a87510356 0x25744a087af08fe))) (q (q (w 0x22f476f80410aa6 0x22fc46488a50012 0x27342c8883a939b 0x326c289850f10e2) (w 0x12a427e83db0912 0x141c43d80ef09f2 0x91c19483210a02 0x50241dc14d0d46)) (q (w 0x22f44608553100a 0x30924e6c22f1192 0x67c3c382ff191a 0x27b667789db08fe) (w 0x23d41ba85531c39 0x27b2506c8ad11d2 0x20243e68a0d0b22 0x143c39088150ede)))) (q (q (q (w 0x140427e83db0a26 0x27b6283887b01de 0x27344f686411f35 0x12a4244883b0c76) (w 0x141c43d80ef09f2 0x91c19483210a02 0x11f241dc14d0d46 0x16c43c48215089a)) (q (w 0x1a9c35586850db2 0x15f43b788090f9a 0x21c45688721102a 0xdd447b85130a1e) (w 0x16b223ec5531162 0x1f3435386d90bda 0x1c8440a857d1012 0x11f431d88ff15a2))) (q (q (w 0x22c447683750aa6 0x20ec461890b11ee 0x13f424484a907b6 0x141c43d80ef09f2) (w 0x91c19483210a02 0x1522123c14d0d46 0x17c5718f250dbe 0x2bac1b2836b0b42)) (q (w 0xca63208b308643 0x3fd20a0c4790281 0x2223ec367072e 0x1a8e1cc8bf31ca2) (w 0x6740d88d871835 0xdac1c9839700aa 0x20ee15881fb12ae 0x11ca190c2b10641))))))) (q (q (q (q (q (q (w 0xcbc7c549cd89ea 0x11f40fb8ff493db 0x2fd40fb8cb088fb 0xabc15182b10012) (w 0x28361cc836706ca 0xc8252ac14d10ed 0x18243754321800e 0x15341b68a639b82)) (q (w 0x2b2c40787e70cee 0x29de12c8721128e 0x29dc426831d16a5 0x2a2e52a824710e2) (w 0x3d8a546c1d90149 0x26641ec4a9386da 0x37cc5454aaf87da 0x285a545c14d121a))) (q (q (w 0xdac1b281df06da 0x221440c887a95b7 0x7dc1518cb09033 0x2b761b3836503fe) (w 0x3bc54982470642 0x2c9e4388a551516 0x964407836d15b9 0x295459389e910e2)) (q (w 0xabc6794add848e 0x2c9e43882590012 0x2c9a597cf2f06c9 0x298a56eca5515ba) (w 0x2b2c3f386770a9a 0x2a4c4388721128e 0x2954123887110fe 0xcbc01d8be294c7)))) (q (q (q (w 0x64a01dc47d1352 0x64e197900f13da 0x18240de8fd30e35 0x1db426886eb0326) (w 0x13e41ad84b71ade 0x27a443f887b151e 0x1c09881391c12 0x21ea38dc871029a)) (q (w 0x2b7438d800912ce 0x91c53185010a0e 0x216238dca8b14aa 0x1c6c0be8247141a) (w 0x4c442c49ed94aa 0x5f475189ec941b 0x1c6e4418a550e36 0x2c923a1c743077d))) (q (q (w 0x152c2a484890a9a 0xc6c18a8e2093db 0x25646e0847f14c7 0x1c847b1876f0fce) (w 0x29de53b850f0a26 0xdc545cbb71fd9 0x21fa549c09f1dde 0x21c40a6887714ee)) (q (w 0x2145494a77848e 0x386442c8d4900c6 0x5d443b817d121a 0x2a4e123814d14ee) (w 0x21ec42280ef1375 0x26ee28085070a2e 0x2edc7f6903702d9 0x45256ec035006e))))) (q (q (q (q (w 0x2b72592c0cd030e 0x21640738b25019a 0xc0c004890d1c32 0x16442e18175128a) (w 0x295453b817d10fe 0x2a4e123814d1526 0x141c593c4f910f5 0x2edc3754b318a02)) (q (w 0x27c7778221006e 0x1f9c66786090146 0x73c05046eb8e42 0x19dc3754b4595ee) (w 0x386409f887f126a 0x5d44388259121a 0x91c38d887714ee 0x2a4c02a804f029a))) (q (q (w 0x1bac09988588dd7 0x21dc53b859102fa 0x10b2375c14d1526 0x10b629b85350982) (w 0x2442c812f10f9 0x332c0f381e9085a 0x11e423f84810f5e 0x27fc4ae83b50b1e)) (q (w 0x1bac43f8875126a 0x5f443881210b22 0x1c6c549887714ee 0x13a443d442d829a) (w 0x10b621688828dd7 0xbd412580831041 0xc0c78a82fe8e37 0x98c3b7871b077a)))) (q (q (q (w 0x7ec4078721049a 0xdb41c983970652 0x5340fd836706d6 0x203c10b8cce84c7) (w 0x13243c38c8d0e2e 0x27fc4a3831b062a 0x21fc38dc7210fce 0x24d6565847f0902)) (q (w 0xf041668f090989 0x195c18186b1077a 0x276c0cf8c2305fe 0xf6c43f8a778b86) (w 0x145c43d8eaf09fa 0x1c49a85010a0e 0x1f3439087fd0ede 0x53443b86c9102a))) (q (q (w 0x98e216824704c6 0x1dbc3fe87cd14ed 0x1c6a49ac721102a 0x1c6e565847f0902) (w 0x23aa53bc6411ac1 0x3f5c31d8aa51a82 0xf6c4ed8b23033e 0x29dc27c84fd0912)) (q (w 0x140428385171cbe 0x20543d787cd0e36 0x19044674a7792ba 0x50453b8a9388f2) (w 0x484117814d0272 0x13f41ed89348283 0x141c28b887b1cbe 0x21dc549871b0a02)))))) (q (q (q (q (q (w 0x91c364814d0282 0x5061318007085a 0xef40ce83031ca9 0x3d6c763836d072e) (w 0x2442482af165e 0xc0c0d6800884c7 0x98c597836d077a 0xca438d85070a2e)) (q (w 0x6b60a687210ede 0x1dbc12e8481195d 0x98e390880f1596 0x246446e832f1cb9) (w 0x21940df82630a0e 0xdb41cc8397033a 0x241578b2f1d8e 0x6b60a681ad117e))) (q (q (w 0x2cc427e82f712b5 0x21ec00480f11936 0xca438d85010a0e 0x5a2131c8150f9a) (w 0x98c43f42f7830e 0x91c0a681ad04c7 0x22f20d6c141085a 0x1c6c194cacb20a2)) (q (w 0x3b0446e471b9662 0x23a443285550b06 0x2ec09b812d0e36 0x10b40a080090186) (w 0x50413181ad029a 0x35920a0c14d085a 0x3c5c6b241ad8d46 0xaec16882d302ea)))) (q (q (q (w 0x160e283881884c7 0x1224351c56d0a8d 0xbec06d84e90b06 0x141c6b28e1904c6) (w 0x1304165471b90f6 0x36c48f84e907be 0xb2e32b85070b86 0x19b44038d012071)) (q (w 0x15b47f6819c87bf 0x16bc2ca83df1ec2 0xb2c17f819f0362 0x386448686c90e36) (w 0x1c843fe81751aca 0x20543e6895d0f4a 0x19dc4ff83030b86 0x1c6e43d8507128e))) (q (q (w 0xc0c2d88bdd13fd 0x98c61182fb033e 0x206640a87cd0b86 0x212628f8a8b0339) (w 0x6c42d883db09fa 0x359470c8175033e 0x27fa48fc90d01de 0xbfc18189358b22)) (q (w 0x3bc40c901b123e 0x170c40a87cd0e36 0x21fc70c890d035a 0xe6459741ad8012) (w 0xc0c56e8b248e37 0x33443d850713fe 0xa9448f82fe9033 0x256a152c90d01ce))))) (q (q (q (q (w 0x247c2808b311936 0xa94181832513fe 0x170c40a87cd1032 0x24340738d651c32) (w 0x1c6c43f814d02ea 0x5340d680071aca 0x6b60a0842d048e 0x160a152c1311ac9)) (q (w 0x243436480db0596 0x25743d287210ffa 0xb2e43d8507128e 0xb44169902102e5) (w 0x1c0ba82fb0576 0xf7a15dcd65121a 0xb2c15d82ff19b2 0x27fc4a383030cee))) (q (q (w 0x1c0ba887b0a0e 0x1f342e18d65121a 0x392445c42bb902a 0x21d2165c8c1117a) (w 0x122416583b51616 0xf6c27f86410c76 0xbfc145819f0b62 0x243407783031cba)) (q (w 0x1ebc3e682bb126a 0x21fc2e1895d102a 0x13c1528d650266 0x296c6b242bb8242) (w 0x21fc4a589fe8597 0x30405d80c31662 0x5340d682bb0012 0x5060a0842d048e)))) (q (q (q (w 0x33d44a283711035 0x1c843b7831d1776 0x91e01b809e835b 0x50644381411105) (w 0x14d215dc2b318a5 0x25743d78acb0cfe 0x10b619089ce87bf 0x2ec2c1c0c1151d)) (q (w 0x14426e81708cff 0xf8446a48198d3e 0x24d63198878923f 0x21ec4428507189e) (w 0x10b44adc87f10fa 0x132c71a442d8282 0x277a53bc4b707aa 0x20fc07788a90c5e))) (q (q (w 0x1f343f985010a2e 0x21fc0a088151596 0x66440c4a8b910a 0xe6423e83670dce) (w 0x15342aa8f7910b2 0x2066216887d1516 0x1dbc0778bbb107d 0x7ec1b6872113d2)) (q (w 0x2064158836b06ca 0x10b60a6842d10ee 0x206645d8ae710b9 0x197c24c8451197d) (w 0x392c1bf8b891602 0x1fcc57d90b71d22 0x238c3908809102a 0x2b9e0c380a29527)))))))) (q (q (q (q (q (q (q (w 0x246e28b891b1089 0x2a4a591c0350141 0x237446f8a938b2e 0x2b2c283850f0a26) (w 0x141c4714b5390c6 0x2f944318b531596 0xb8c40c8009055e 0x259c00448198696)) (q (w 0x232448d879a96ab 0x100c33e8cbe96cf 0x139c0548c3b0cc6 0x23f400485970926) (w 0x154482188e7121e 0x1e94565879b0a9e 0x2df640a87f312ba 0x238c46f85531525))) (q (q (w 0x143c2898e9111ba 0xb8c5b38b7d0a0e 0x2a4e40a87f3029a 0x2a4a5b3c4931eb1) (w 0x2d541a588190e36 0x504317842d029a 0x232240cc1410c6a 0xef2549c8c51592)) (q (w 0x243c6c483c10422 0x2514497876f0aa2 0x2a4c3908acb0f36 0x18d431782029527) (w 0xac41b2836b0436 0x10b621681411032 0x1abc18d85c91019 0x248c33c8ac919de)))) (q (q (q (w 0x2066390876f102a 0x23e2216c42d10f9 0x36c65a84eb123e 0x21e248fc6331452) (w 0x1c48f4b7d980e 0x21ec283895d0f4a 0x332a5c4c141085a 0x17dc5dc82170a62)) (q (w 0xc5418d859718ea 0x2a4c82188c911fa 0x292445b90c3121e 0x2b2c2a8879b15f6) (w 0x20fc0d688749527 0x15442a780ef10ee 0x21fc51481ad9596 0x28a25ccc007029a))) (q (q (w 0x2e6428b8ba19d5e 0x2e2621680071712 0x50253bca771021 0x18d40a04ba38c5e) (w 0x25925c4cb891753 0x22fc45688f504ae 0xf8c1f38011090e 0x14bc39a879715be)) (q (w 0x21ec27584e90806 0x2acc7d486e8890f 0x359c4b2836d04ae 0x11dc40d8b208a5f) (w 0x359c43c837106de 0x153c3cd88151246 0x22042838acb0aa2 0x18cc145887510ee))))) (q (q (q (q (w 0x168432b80071e4a 0x281a3cbc87110f6 0x11dc21183e3024e 0x18cc14588cf161a) (w 0x22b447a81e91e4a 0x168402080070f2e 0x153c4ae87a50f2a 0x21ec2838acb0aa2)) (q (w 0x14c4528479790e2 0x7a46b38b0d06da 0x5343cb45318a9a 0x203c18a8cf68f2f) (w 0x1b9c3c2836d170e 0x2044453876d08ee 0x22dc0d68633151e 0x1e6c4388141114a))) (q (q (w 0x2b2c2a8854f0a9a 0x14c44404923829a 0x6b4547828b0a63 0x1e6c56589231112) (w 0x10b44388afb1492 0x162c40241ad829a 0x248e4578633114e 0x7a443b8c831111)) (q (w 0x2202528c881029a 0x14c4590c879100a 0xa2c4918a510c66 0x3abc5988a8f0912) (w 0x5045c487970a2e 0x10b44388afb1492 0x14c40d6887e8a63 0x10b40a08b890f2e)))) (q (q (q (w 0x6b65d181410c6a 0x198c61d84031981 0x25743d2849301f2 0x2042298c8150fe6) (w 0x3c607889d10c66 0x153c2a8853110f6 0x1c843da82e30b26 0x22b445785970152)) (q (w 0x3abc45445318282 0x14c428085170f46 0x2440a87f30f9a 0x22cc45688af0b2e) (w 0x18cc5be88848a63 0x5044ae87a510f6 0x4a421385388f2f 0x1d443bf870707d6))) (q (q (w 0x32d407c80150806 0x23e44ea88f50152 0x1e9443d87970012 0x6b4298895d0f5e) (w 0x1ed42c985510a9e 0x2207cc42d0e42 0x5040d680f901e2 0x13f48628b3081e3)) (q (w 0x141c28b887b1d5e 0x3c621680f10a02 0x2415989d10ce9 0x2e8c0d680f10b42) (w 0x3e63cd88b681e3 0x3c643e8ba901e1 0x33bc57e85131e99 0x1dbc1ba881917fe)))))) (q (q (q (q (q (w 0x1e0c7e541298e42 0x33bc1298cf7101a 0x141c5658bff0ab6 0x25743d287210ede) (w 0x31d41d985aa835b 0x19dc30490650d5e 0x141c1b686e70dd2 0x2bec52487210ffa)) (q (w 0x93c4b543eb83d2 0x359c1aa83150636 0x7a41f58b87101e 0x6b4479862f11d6) (w 0x1bc4565871f0a9a 0x21bc28386571156 0x23a445e82e310f6 0x1c843b78a2c87d7))) (q (q (w 0x1aac78186d6885b 0x2ffc67783bd19ee 0x1c84404876f06ea 0x18bc46045318a26) (w 0x17c0038d2e8aa3 0x21742a68ebc8b57 0x165c57f8acb1876 0x53446288bf1182)) (q (w 0x19e407881410c5e 0x23023bfc14d118a 0x122431788bf187a 0x22ec42280ef09f2) (w 0x1dfc28085070a2e 0x53446288c90cf2 0x2064473477f8282 0x1e0e27488dd11c6)))) (q (q (q (w 0x20323cbcc0b14b9 0x1ff43cb86af0812 0xc544078253049e 0x1e5e390876f077a) (w 0x1e5c4738e3309cd 0x10e402f836706da 0x2d44004895d0f4a 0x15342a385490912)) (q (w 0x3c45d488711596 0x16ac1b347a38efe 0x18bc3d145ab965e 0x3d6448247a38282) (w 0xa2c3cb88fd121e 0x17c1b3836b06da 0x151c2a484890872 0x2b2c40a854d0fe6))) (q (q (w 0x1dfc0788b5510e2 0x18bc0a086350f46 0x3d3440747978282 0x392c677836d0dae) (w 0x144c2838e910b56 0x1e8e39088090ede 0x17c2a4854d1515 0x1dfc3cb87a306ce)) (q (w 0x302c46a480d81e2 0x17c1b5828b0cc2 0x151c2a4848904a2 0x1fcc40486d70a9a) (w 0x207a47cc721102a 0x23f448789050656 0x93c12986ab11f2 0x20341b6880f077a))))) (q (q (q (q (w 0x1fcc3d1896716aa 0x1c8440a876f0f9a 0x14043bf80f110e2 0x1fcc454432b8f2e) (w 0xcaa3bfc5970f9a 0x50431781410c6a 0x1e5e51588c08657 0x18bc2a687f31492)) (q (w 0x2314565881515f6 0x2bb47e847a3917e 0x221433185970e2e 0x17c1b5828b10fe) (w 0x122425a84bb0872 0x20dc5918852901b 0x207c6d78660903f 0x203425083d90802))) (q (q (w 0x203c126824f04ae 0xd9c1b5836d0516 0x11f402c805f00a6 0xc5418d831d0012) (w 0x1f3c216848916a2 0x113c3f985470a92 0x191456588150a9a 0x3c419588710f46)) (q (w 0x504317814d0282 0x3bc3bf8814901b 0x231445d88450aa2 0x237a3bfc501117e) (w 0x1e6424d85970c5e 0xef4355831519e2 0x1c8440a876f0fe6 0x2374471836d101e)))) (q (q (q (w 0x143c283852d0b56 0x213c07781928937 0x278473586630b2e 0x64e1b2869d0516) (w 0x165c1458e5d109d 0xc0c3558c3b0cc2 0x14040c9836d077a 0x20543f987210ede)) (q (w 0xcbc01b8be28327 0x3b4c7c9847d1352 0x246241bc56d0a9a 0x15b441b81930076) (w 0x152c2a48489099a 0x18bc28b8501029a 0x198440f403b8c66 0x64e2a3848908fa))) (q (q (w 0x14ec3708dfd0ca9 0x93412b86ab0326 0xdb4145880f077a 0x17c029836706d6) (w 0x1dbc3f9803b00b2 0x2d543198721102a 0x145c438877f0936 0x53440685010a0e)) (q (w 0x18d40a0832b01e2 0x12ac004403b8282 0x139c21e887b0327 0x30ec2cb85a91182) (w 0x15342a385490912 0x1ff433c8acb0d5e 0x246c4ae87a50e42 0x20543f988c51192))))))) (q (q (q (q (q (q (w 0x36c514432b917e 0x21c44ae87a50f06 0x1b3c444449b8912 0x2b2c18e8bbb125e) (w 0x214a2d4c7210ede 0x210c42b884d0252 0x126c51480ef0b52 0x21c4078832b000e)) (q (w 0x241224dc14d0076 0x16a640c90c31ed6 0x23f46188cef1e99 0x6b448746cf915a) (w 0x100c36785a91166 0x1dbc565887b09ce 0x64c390895d0f4a 0x1524244841b0936))) (q (q (w 0x14b4565854d0a8e 0x53401d832b10e2 0x206446a419381e2 0x38cc20186cf07c2) (w 0x1524244843709ce 0x1dbc3d2854d0a8e 0x21ec390895d1596 0x12ac65d443790e2)) (q (w 0x10dc57a85470a92 0x3c401d832b0326 0x2aec4574193829a 0x1b5c1ba88ad1166) (w 0x1a9c649443792a6 0x165c0778c3b09fa 0x23f4487890510ae 0x1524244854d086e)))) (q (q (q (w 0x20243b785010a96 0x20543f987cd0e42 0x165c09488ae8937 0x14c445941298cba) (w 0x14c409486ce8a63 0x1dbc2898953086e 0x20543f987211012 0x430c52789048253)) (q (w 0x426221bc8fd121e 0x15340778afd06ea 0x4a424485471662 0x126c20d84370a62) (w 0x21ec28b8afb1492 0x21c40c9862f0a0e 0x504078803b0656 0x64e0a08635029a))) (q (q (w 0x21344298a2b109d 0x36c07786ea8657 0x126e4e88a28886f 0x126a298c2d51a05) (w 0x122418e832b086e 0x2b2c2a68547085a 0x25743d280f10f46 0x2bec52488150fe6)) (q (w 0xec0a081930c5e 0x20b45d04193829a 0x3abc598432b8a02 0x10de283887b0a2e) (w 0x141c28b832b10f5 0xee078803b0326 0x64e45f87971189 0xee0a086350075))))) (q (q (q (q (w 0x35ea195c9cf0011 0x16a643d83e10d9e 0x38cc45c81ad114d 0x139c20185a904a2) (w 0x2574565876f0f4a 0x21ec283852d0e42 0x35ec45c41ad90e2 0xcac5d481ac84a3)) (q (w 0x152424484af0952 0xec32b814d0a8e 0x3abc27c41ad81e2 0x141c28b887b0952) (w 0xec195cacb0a02 0x6b60d6854d01e2 0x18bc5f28ecb0641 0x209a2d4c2b1154e))) (q (q (w 0x1b9c11e836d04ae 0x2d14145876d1a8e 0x21c417f82fb033e 0xc0c378874d0a8e) (w 0x14c21c8251085a 0x36c273854900b2 0x25743d2887b09d2 0x12240a685a90952)) (q (w 0x141c31780090a8e 0x151c25784a910f6 0x504078803b035a 0x6b42a6832a835b) (w 0x50431a80f10076 0x178401c84188077 0x218c21b8aca8073 0x4b441e40f18262)))) (q (q (q (w 0x2d4c47141ad8012 0x141c4ca88bb11b6 0x5341718b55035a 0x12e20d6c34b0076) (w 0x4c407888631516 0x3c601d81ad000e 0x23a4477881911e5 0x126a0d6ca93117a)) (q (w 0x145c21b887b1d5e 0x3c443881ad0a0e 0x18d40a08645029a 0x4e400440f18282) (w 0x23242b1885c835b 0x430c57f88668657 0xcac4eb8ccb03d2 0xcae4378eff1596))) (q (q (w 0xcaa24dc1210266 0x48424d8009025e 0xc7c42e432b9fee 0xc7e45288c91182) (w 0x22dc86189d71995 0x1224437831f0252 0x145c0908e5f1662 0x24099814d0a0e)) (q (w 0x1404283887b105a 0x5340788ff70656 0x3c65d1803b0282 0x397c094c63314ed) (w 0x240988fa2863f 0x252c216432b8076 0x5341948acb0a9a 0xcac06080bb025a)))))) (q (q (q (q (q (w 0x21ea194c0f10076 0x145c2838141063e 0x30c593432b8652 0x140401d832b0176) (w 0xec7fb83290a0e 0x21f431a891e8653 0x25743d2814110f6 0x18d45cc432b8652)) (q (w 0xca401d81430282 0xc7a195c32b10fa 0xcac283887b0a2e 0x18d4547431f8282) (w 0xc7c06080bb0657 0x2b4a18fc1410076 0x13a4004848913a6 0x28a225cc95d0f4a))) (q (q (w 0x12e406d85a98c6a 0x504565854d0f9e 0xca443d80f1063e 0x15343e78dda8973) (w 0xec25c80c31596 0x12e6078831f0282 0x397c43b831d0859 0x137c0a68a290d4f)) (q (w 0x2b2c2a6867f0c6a 0x12e431a83290076 0x28a2078c14101e2 0x21ec41686351cbe) (w 0x3c428085070a2e 0x18bc18f83290282 0xa0473440f18282 0xf642f080390caa)))) (q (q (q (w 0x6745b484f508c2 0x20ec1cb86dd0656 0x255c3ee8a9b1c3e 0x2402e804f00b6) (w 0x2b8c5ae80c30966 0x5040a682b1158e 0xa062d080f10076 0x351c6b5852f1101)) (q (w 0x191431982ff168a 0x21dc216830310e2 0x154145848701b6 0x247928041009e) (w 0x1e6c2d086451112 0x1d343d081211fba 0x1e4c57d8a490de2 0x2b2c2a7854d102e))) (q (q (w 0x141c438881507d6 0x252c832431f90f6 0x2ec06186730cee 0x21ec2d0831f0182) (w 0xec0a0814d0c6a 0x47a18fc28101e2 0xbfc41f8927039e 0xc743118153029e)) (q (w 0x10b437186e70606 0x2a3c40888770eda 0x153409f86330d4e 0x21f47bd81411596) (w 0x53401d828109be 0x1fb45854329863e 0xcac491828b0eda 0x5042a684370912))))) (q (q (q (q (w 0x3abc1ef85531112 0xec090831f0a2e 0x18d4194828110fa 0x30473c42818282) (w 0xa040d6803a863f 0x141c24d8008835b 0x1db46c28e428653 0x122427480db0656)) (q (w 0x2402e81330a86 0x205456587a10a9a 0xa041948f610a0e 0x3c40a681410076) (w 0x6b60d6887b0b42 0x42646c7903b1089 0x3bc1268acb0a2e 0x1b6c7508edd0caa))) (q (q (w 0x202c2a685691352 0x2402e81330a86 0x6b42548e7b158e 0xa0418f8141029a) (w 0x2e8c01d80f10b42 0x220422988788077 0x6b64ad814081e3 0x21d450883750af9)) (q (w 0x21f444288771112 0x243407781288503 0xc9419788488253 0x3bc56e8b25022e) (w 0x4a44b38281019a 0x243470c8d65035a 0xec0ba8141029a 0x359409882ca8253)))) (q (q (q (w 0x243407785a9035b 0x24344ad80ef0b06 0xec0a0814d0252 0x1d1c4c187be8253) (w 0xa066b2890d0562 0xedc1b8836f0d95 0xa2c5868d67024e 0x16844408f2503d2)) (q (w 0x21dc43a862f10fa 0xb2e020814d10fe 0x2012194c62f1101 0x204443c84890b1e) (w 0x18bc43e88810c66 0x50400482cb01de 0x53401d82cb921a 0xacc073832a87bf))) (q (q (w 0x21c4486828107be 0x4a401d8141029a 0xec0d682ca8503 0x73c08a42cb829a) (w 0x2ec05b8b4705fa 0x243443882cb0182 0x5d40a681290502 0x10cc63f41298076)) (q (w 0xa0628f8927039f 0xa046238fe50339 0xa060778a8f0546 0xe642a68afd1111) (w 0x12d42d5872b06da 0x18c2b38281110a 0x5d44868e190012 0x3bc54742819aca))))))))) (q (q (q (q (q (q (q (q (w 0xcae1f089348597 0x16cc1dc86590d65 0x1c9400681ab047a 0x141c19584eb09ce) (w 0xb2c43d43df8082 0x1e843e6874d07be 0x1c8440a86f10ffa 0xa041318a55110a)) (q (w 0x38640a082e30012 0x21c443f890d01fe 0x98e0a6803b0252 0x64a140c7471219) (w 0x2c920c9c56d0c5e 0x2324564830312aa 0x2bec3f98a490326 0x386446289bb102a))) (q (q (w 0x98c6b2890d01ce 0x5340a0803b0252 0x1abc24683288327 0x1c843fe8a111112) (w 0xb2e283887510e2 0x15b43178a2b1101 0x10bc2a24329910a 0x20b4493854d1022)) (q (w 0xdd443d8afd0956 0x292419488890596 0x21d440a8afb0fe6 0x39c1408193110a) (w 0x3594486814104c6 0x53401d812910fe 0x15b421e8c008327 0x2ca2131c5470a96)))) (q (q (q (w 0x12a443d85070656 0x18c2b382630912 0x359470c890d02ea 0x39c5fd426390fe) (w 0x98c00484af0566 0x359448681410326 0x26440a6803b0252 0xec0a681291aca)) (q (w 0x4a62cb8e4c8077 0xee0a086350075 0x1c3442e817b1051 0x64e6ba8e9482f7) (w 0x13f2131c54108e5 0x12dc53a42818052 0x1e32165c0051442 0x12b433a4329800a))) (q (q (w 0xea4212432b8566 0x1c09c8d2e87bf 0x10f6219854287d7 0x121e1eb845917f9) (w 0x2dfa207c40f07f9 0x12362d280091586 0xfaa21ec43d15a5 0x6a4691449b8872)) (q (w 0x14be532887a8973 0x2a022c1c53b08e5 0x18e4221457f8afe 0x6a44b645a988e6) (w 0xf5c2538ad28b57 0x19667e383548bc3 0x294339c22300e9 0xe1470e467f813e))))) (q (q (q (q (w 0x2afc53f866e8d4f 0x182c38446cb8d82 0x238435388e68d9f 0xf2a375c86111be) (w 0xb6406c4709970a 0x1c82392c117023a 0x210444b47478a32 0x1bec379890a8edb)) (q (w 0x10fe22b843e8eff 0x13f23c1c5191f81 0x24223c6c023003e 0x21f23cbc6f30dea) (w 0x1efe24487a39642 0x3cfa3f6c51912b9 0x14645ff480b8736 0x108c76b871c901b))) (q (q (w 0xd3c70e48198a32 0x1ebc40485f508a6 0x3b7c4ae8721147e 0x108c28c860b0dea) (w 0x207e23c9084869f 0x2dca413c5191595 0x2062416c5191f8a 0x15ca40cc88103d2)) (q (w 0x14ca41bc3d307aa 0x7a460c85f716d6 0x1f5c3d487610846 0x1224402483d8a32) (w 0x2126211871c9083 0x18c43dfc7bf1631 0x14640d4874890a7 0x11dc3078bb08e93)))) (q (q (q (w 0x20dc2a688528c1f 0x1a0c30786d890a7 0x20b42be89ab024e 0x220432b8afb0f46) (w 0x2ae4601457d8a32 0x18c4307c5a10f46 0x1bdc42948a98a9a 0x202c0ce48538c5e)) (q (w 0x19546158d149017 0x117c22e827f0316 0x22ee2b98d9b1167 0x222246dc5df1885) (w 0x1224314485390a6 0xdec092882c91bb 0xd3e1a78882905b 0xada46fc37510ed))) (q (q (w 0x257c46148e3895a 0x23fc83a884891df 0x182424c5190696 0x1be446148f98122) (w 0x117c68a49198dea 0x1af42db866c9237 0x248e6d68882923f 0x19b4337833711c5)) (q (w 0x36aa4a5cb4d0d82 0x356a4a9c33d1506 0x247c27b485390a6 0x1dfe3bf891092ab) (w 0x21dc44383750af9 0x137c43c887d156e 0x21e43178d588afb 0x15f62a6857d12b7)))))) (q (q (q (q (q (w 0x2b2a4afcbb31101 0x15f4290896b921a 0x214c280854d156e 0x1bdc454457d8a32) (w 0x11e41a788fe9153 0x153443c88a9069f 0x22cc6eb48a990fa 0x15dc2a68879069e)) (q (w 0x22a443e84d30ae6 0xd3e4ad857d10a6 0x6741e2c33b0789 0x214e2118ad88afb) (w 0x2222420c8411675 0x114c440434f869e 0x146457d87ab1dae 0x260e43c887d1153))) (q (q (w 0x260a4ddc2270dc9 0x3bac46149838a9a 0xfcc4b049c39386 0x240c577884e939f) (w 0x14644ae88050f7a 0x2756588884693a3 0x1eac22981252065 0x217a4f0c51915f6)) (q (w 0x1efa515c8cd18d6 0x16845e4857507a6 0x271c1a7854d0c62 0x21e44e388a8945b) (w 0x22a62a68a2d1b1a 0x13e43ed80bd0ce9 0x28b421b8886945b 0x18c42d087a30912)))) (q (q (q (w 0x271c1a5854d1596 0x3bc51644378a32 0x1e8c527c48909f2 0x153448686310b42) (w 0x10de21b89c70696 0x18a407785a11459 0x42543d1848909f2 0x14641a5895d0f7a)) (q (w 0x257e28c895e92bb 0x15bc2b8854d12b9 0x1fec4af495d869e 0x271c2a686290912) (w 0x1fee28c856f0ae2 0xd2c3d18a4f1219 0x257443c87fb0b42 0x22a44e3834f0a9a))) (q (q (w 0x10de21b8d8d086e 0x1fee06680e9022d 0x672454c3d31915 0x9641dd495d8d2a) (w 0x10de4ad843692bf 0x18fc48d88f90011 0x117c0c883431852 0x42c0838d5091f3)) (q (w 0x25dc4de85b709fa 0x8844bc88f90666 0x2a8422f82d70752 0x255425684cd0aea) (w 0x1ce421f8abf0bae 0x10dc09f868d0d7a 0x21e22ebc34b069e 0x18d4438887d1032))))) (q (q (q (q (w 0x2a045e48aa106da 0x1a342a685d70b42 0x175e1a784371152 0x37f433784ad0f65) (w 0x2edc2ec8d270b42 0x1af439c834b0bae 0x175e1a784370d1a 0x1a34454862f1501)) (q (w 0x1c1446147b38c6e 0x17746ad48198e02 0x1af42eb87b3176e 0x10de1a784370d1a) (w 0x5322ebc91f09f5 0x7a41ab47b3938a 0x14d43d8871f1102 0x21f41abc5191dae))) (q (q (w 0x19bc336828b0912 0x18d443886310b42 0x279c4c147b18a9a 0x238c33647b18f62) (w 0x238e31f85a1153a 0x19b4314c6290b41 0x1e8a47cc3d507a6 0x12242a6891b938a)) (q (w 0x1ec41a78bb711f2 0x23e637e88d68f63 0x76e6e781db0ca9 0x13dc58c85b91459) (w 0x246e244891a923f 0x22a41a5854d123e 0x247c3d98436923f 0x2784440491f8a32)))) (q (q (q (w 0x28b24bbc9e710f2 0x1bf450e46298c52 0x246c31449838696 0x15c4349834b0a9a) (w 0x1ecc3d8834f123e 0x18a64ad8519086e 0x1ec60ba8ef1215d 0x1ece13d827512b9)) (q (w 0x13da48fced706a5 0x17642db83d9099a 0x31f46d185a108ba 0x252c19b819d1912) (w 0x1a3439c86bd157e 0xd3c1a584370c52 0x18a681f88b8886f 0x271c2808d651595))) (q (q (w 0x252e28c854d086e 0x257645c8dd1108d 0x14042a6892712d5 0xd3c28c89c70ae2) (w 0x21a24a5c94b086e 0x18a423c88c302fa 0x2eb24b5c5191596 0x230443388ff04b2)) (q (w 0x11e44ea88b893c3 0x14045658927210a 0x131c1e049d58a32 0x2f1436f866c949f) (w 0x5d43d18ab10912 0x1684280854d1596 0xd3c21b894b0c62 0x1ecc0ed4a518a32))))))) (q (q (q (q (q (q (w 0x108c38e836d1542 0x23e44368903024a 0x18d452886fd1306 0x22a41a7894b0a9a) (w 0x10dc269857508ba 0x3b5c078471d8a32 0x153438e89768f67 0x23e65e290ae8e3b)) (q (w 0x14042a68acb02ea 0x10dc4e285190746 0x249c4a5834f0e3a 0x10dc38e834f0ae2) (w 0x1c7643e895b1ab6 0x122431a835710e1 0x16844de866d0516 0xd3c346854d0c62))) (q (q (w 0x20f432c43578e3a 0x7a43e087b50e3e 0x164c40f86288cb3 0x278240fc5191032) (w 0x2dd429a483d8cb2 0x1f0438f8ed7123e 0x247e28c87b50f52 0x3374299870b1455)) (q (w 0x18fc2d0866d0912 0x1ed43d4883d10e2 0x14842808357103e 0x1a342698aa106da) (w 0x15341a784370e3a 0x19642c943578a32 0x1c2e28c88d12162 0x1964433812502f1)))) (q (q (q (w 0x164a0bcc5190f6a 0x196628c870b2166 0x234c43481251091 0x5e60bc86590e02) (w 0xcb42d090cb0371 0x32ac83588e30c7e 0x32ac0bc88710d1a 0x14041a5854d06ae)) (q (w 0x134c550836d0a42 0x10dc38e834f0d1a 0x14741a78bb710fa 0x207a0bcc4370e3a) (w 0x1a34280862f123e 0x36aa0dcc36d0a42 0x32ac6ad435784f2 0x134c550887d0372))) (q (q (w 0x15341a781790d1a 0x14745db84370e3a 0x5e61a784370e3a 0x23220dcc519101d) (w 0xd3e4df89110dfe 0x21dc41f817710b1 0x292433b8b38886f 0x108c57d83d1100a)) (q (w 0x1c060bc88748cb3 0xa06552828113d1 0x1962385c1211599 0x2c5432a46598a32) (w 0x16e45f0471d9b9e 0x1e5c3bf480f89ee 0x220c32c88788eff 0x1d6477247979102))))) (q (q (q (q (w 0x20c40d488248eb3 0x209677c8db0903f 0x2572418cbf31971 0x25a45a7483da126) (w 0x18c03682029093 0x6ec0798aa491c7 0x317402d8a5a9223 0x3c095491f92ae)) (q (w 0xf6c176804108da 0x13dc06d80e90012 0x146448684f9161e 0x24bc2238f069297) (w 0x2cc4a58501124e 0x1e4c244845308ee 0x205c40287ab0e32 0x108c1868afb102a))) (q (q (w 0x2224440888710e6 0x2ce28c890d09be 0x1534318834f0c1d 0x2b2c28087be8c1f) (w 0x20dc2a68ab70a32 0x14843df494b8c62 0x20dc2a6894b121a 0x183e318860f156e)) (q (w 0x18c42d08ab91081 0x22bc45b88b50de6 0x1efe0bc854d114e 0x1eac4cd89510a69) (w 0x21c46a38afb102e 0x11740ed824d04fe 0x122441b8de50ae6 0x18c42d08ab91676)))) (q (q (q (w 0x18d42a687bf071a 0x1efe28c85770c1e 0x2ae42b988b31bb1 0x15dc3df86310b42) (w 0x20bc4d047bf8c1e 0x11740ed824d04fe 0x24e444d88370ae6 0x23a455c8635111e)) (q (w 0x23c437986310b42 0x1efc455838d11e6 0x14642bb860f02f2 0x168455c88ba905f) (w 0x1efc466882f0c62 0x22c2307c5770c1e 0x20c23dfc8a708f2 0x5a417cbf314b6))) (q (q (w 0x2fe46ec81970432 0xd8c09881511df6 0x3bbc6ec401786ca 0xe540af836b16de) (w 0x15cc22f801702b2 0x16e4266866b09fa 0x1efc41b863f101e 0x5e0bc85770c1e)) (q (w 0x232446086591185 0x2cc565480f869e 0x5c2808879101e 0xd3c0a286570a9a) (w 0x14640bc85770c1e 0x351c50b8d78802f 0x27dc43887551c32 0x67477481d903be)))))) (q (q (q (q (q (w 0x57c2468c1b154e 0xdb40ac8391072a 0x244448f85b90b76 0x1efc31f834f002e) (w 0x5e0bc85770c1e 0xd3c43c88050ed5 0x5c55c8b3b0912 0x1daa00bc60f0a9a)) (q (w 0xd408f40b38846 0x40bc2f9434f8682 0x1daa407c8d911a2 0x4c44b4476b8f5a) (w 0x2d22418c36306ce 0x226442381831312 0x60e28c88b911a6 0x227c47f8b49109d))) (q (q (w 0x1de43eb8e4d1182 0x5d42c987c10f6a 0x4c41b390b903be 0x14042ca8ab70012) (w 0x4b468648418a32 0x2cc23648419082 0x263c11d40b38a32 0x21040c1488f8166)) (q (w 0x2adc2a6891f10e2 0x117c290850118be 0x27c6eb4841984e 0x214c441489b82a2) (w 0x1ed43eb88891102 0x226c85c81750b26 0x13fc00c88710306 0x141fd89111756)))) (q (q (q (w 0x1484613845f1082 0x2adc62f8b5f0a02 0x5c31f85950f7e 0x15340bc860f0aee) (w 0x26541b248418a32 0x21e444d836490a7 0x22ce5f5878d0032 0x1ea43da890d0b25)) (q (w 0x146455b81210a6a 0xda40ef876a8f53 0x140429081830f52 0x214c48888711166) (w 0x1334335857308be 0x1efc55b88410912 0x15dc00b863f0b2a 0x1dae2a681790c1e))) (q (q (w 0x36c44128007169d 0x1d546a38a168f53 0x15c3d68eef1182 0x19ac004836b03be) (w 0x2adc3d48489095a 0x243443881790f7e 0x35e23d6c54d0b2a 0x1d5470c8d4715b6)) (q (w 0x1b0c08f8667006a 0x2adc43887ad0682 0x5e43df88790bb6 0x33b40da82f88f5b) (w 0x1efc3d681b58562 0x260448247ad82f2 0x19c40ef86771c9a 0x164c3da87d706d6))))) (q (q (q (q (w 0xf6c05947d78a32 0x3d403084ff00ee 0x1f5c15a896906b2 0x164c3da879106da) (w 0x3b9447f40b38a32 0x12244cb84231182 0x164c3e087790166 0x14641b68595121a)) (q (w 0x2324772890a8167 0x148405981828f23 0x2adc21f87ad0a02 0x5940b3815906da) (w 0x6740da887102be 0x1efc3b583950722 0x15340bc860f0aee 0x375a059c63f002e))) (q (q (w 0x2d3c3358bab1dde 0x57c059800310f2 0x1dac0ac8167072a 0x15dc30781790f7e) (w 0x1d6470e40b38c7e 0x1d66488891e82cf 0x36c43b5c6690d95 0x7dc0ce8cad0f5b)) (q (w 0x34341b2836712d2 0x1f5e3df8d17132a 0x6444d876b06c9 0x2c3c5f5878d01da) (w 0x1efc43c845f0fae 0x36523acc7bf0eb2 0x77c02b8fb11dde 0x1eb41a780908ed7)))) (q (q (q (w 0x246003836b00c2 0x3bbc5388e190ed5 0x21240ce809100ae 0xdb44388d17156e) (w 0xe5468b8c45072a 0x1cc42ed85be8123 0x24400183fb033a 0x5640b2839502be)) (q (w 0x345c22f88790eb2 0x265442440918f7e 0x21c46ac818282cb 0x148448f8501069f) (w 0x24441a74731956e 0x140455b854d0e62 0x3874460434f8a42 0x26ac3c888831dca))) (q (q (w 0x164c3e087b70ef2 0x140455b8871121a 0xd3c1b685190a42 0x2ae42b987bf0122) (w 0x153400b863f0166 0x183c21f857702f2 0x1964458401790fa 0x1dfc45388af116e)) (q (w 0x280c0fb819c8123 0x74c4ca884906ce 0x2ce1c683cd0796 0x14643bf8b61101d) (w 0x9e46a3888e869f 0xcec1ed8b17049a 0xd9c0ef87a909ee 0x223a21fc871071a)))))))) (q (q (q (q (q (w 0x9e427f8d4707b6 0x5a458b8105049a 0x134c29581890676 0x1654335834f087e) (w 0xe341b381df06ca 0x6244e8434f90e2 0x122443c80b302ea 0x15341a78ab91676)) (q (w 0x5941b380510efe 0x6741c6891f132a 0xaac0b2836703ee 0x2441c6899506ca) (w 0x5e430788370c7e 0x2ce2bb80170a9a 0x13fc26980ed0a55 0x1dfc3854165961e))) (q (q (w 0xfec0b284890a9a 0xd1a0b2c519106e 0xf347c8834f8312 0x80c15581970432) (w 0xe340b2836706ca 0x5e404889110006 0x5c2bb863f0a9a 0x183c6c680b30c1e)) (q (w 0x62c82d87088123 0x375a059c38d144a 0xf341e583371c2a 0x2ce1c680b3212e) (w 0x5e400b80910f7e 0x1e8a00bc60f0aee 0x2cec244877f0a9a 0x183c00b85a11572)))) (q (q (q (w 0x24646af88c8802f 0x59607a88108123 0x2443cb84791215 0x2462a6860f10f2) (w 0x2421fdc1510799 0x15dc0bc87bf0166 0x363200bc0170c1e 0x2a8a00bc0170c1e)) (q (w 0x134c58c4091861a 0x1c6481240b3899a 0x133426c8ef6887f 0x23dc0d488a08ae7) (w 0x5e4ad80168aef 0x136462f8abf1d99 0x146440a460f899a 0x1d7406d8bf08cb3))) (q (q (w 0x12243788ea10cea 0x19ae28c854d100a 0x19d2384c519144d 0x18c46ad470b904a) (w 0x93473380908e63 0x3b443148a27102a 0x22e446b8899119e 0x2c6a3acc519138e)) (q (w 0x14644028acb0912 0x2b42878a068ed7 0x17242c9807f00fa 0x1ef411e896d05da) (w 0x1ddc49487570122 0x6a41e0876f0ee6 0x22023abc519061a 0x1d646b2887d0ed6))))) (q (q (q (q (w 0x22a44e3863510e2 0x2f242ba845d0a9a 0x356c00b87310b42 0x256404887728eb3) (w 0x233c2e188991da2 0x24646b903111a6 0x11dc1be850f127d 0x1dcc3dc83bd0b26)) (q (w 0x1e34560476b8a32 0x7627e83fd003a 0x36c00e850112d5 0x93c3b5871905da) (w 0x1d5c126875504a6 0x21a447b830d0352 0x244223854d1212 0x2444548479138e))) (q (q (w 0x18bc04882c9138e 0x2cc31d857510e2 0x22a44e387590c6e 0x18bc6a5401d9aca) (w 0x763ac801d1172 0x235c80f863111a5 0x27545df47578a32 0x11e447688ff100a)) (q (w 0x15c42a687570c62 0x745db83f1138e 0x1d5e31f8871002e 0x1d5c44c86310591) (w 0x1d7480a83bc8593 0x1bc4129824f0ede 0x40c47688a270e42 0x21f2390c51911ae)))) (w 0xc343abc8810cd6 0x168400b89c70ae2 0xeb3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(9,10847144907794660253719),(11,9298253509369731408078),(14,5030639287365902242464101029036188),(28,596752388752150814567853006993),(29,74961887142613322904313950),(51,616559730283776518244101374091),(52,58337054090517623562469515),(60,869295341987151919),(64,2877773149089082458118),(72,337600488154290742136174141885434380541984),(73,117659959230615),(89,8486497687635838484680),(100,139104932995244),(101,1139544862318485692),(120,12766200854575686836250),(124,9297996732713990045728),(125,9187568539678377894089),(145,13651113095330943262770),(148,109412029908202684592807978),(149,2139948428184489377798),(157,102265051635847),(159,119859250954395),(160,74962256289190918019350622),(163,119853948723275),(164,111834567592453638510764082),(166,1116998822741934174),(174,6973661979718022447240),(178,569517405582639565318747472006),(179,2596457948433337581045924848066592),(188,8966113035201688485947),(189,105563586428961),(192,869290946961080477),(193,39881018525349815249986745874336301103),(201,76171477315281164759916679),(202,222104838832168),(210,13208413748962376736809),(214,864793943195303969),(215,6125540256393235927987932551790632),(218,75264598429064819509657769),(220,576496490458251296),(231,8080597252170094690443),(232,8855504605810728960144),(237,74962293209710013011427504),(246,13355924648406880313355),(247,32038452888361113923944458),(258,579413066993516285054074077322),(265,47189460052423139313180927008348282906),(288,1139516820207960209),(289,8486331036855090684078),(291,7416311777693990502540),(296,8486466157489234174016),(303,96718788228417418722279441),(305,8080624277618901082254),(307,98967926202513),(309,224308761436232),(320,601708380297284471357550477462),(322,8929264569304701395113),(323,1080969475564880016),(324,8634112159971199967296),(326,11585118260682304167978),(335,36272091640008663909163026),(338,864793943195344929),(349,1094498968963309715),(356,2765623197963049082299540038565986412800778272),(357,8929206034605582499975),(366,121508719665298),(376,9335151508811681267880),(379,56825306493165181198278796),(395,5111783787408652625982233968566452),(399,133605830647955),(400,626471110608410154864590667915),(404,8929206034601757237383),(405,1094498968694874259),(422,60487216347533177735584826015986638892),(423,614076596982460083579682824349),(427,1121502421430042769),(451,37478951172067865624117276),(481,1094495670428688586),(482,869290946692645017),(488,38690238436166247341867100),(495,5132053817007227000730447018033308),(497,103375480398456633684475911),(501,8929210537655118815371),(506,1040450275608486038),(508,8523328107792261324935),(509,8154330178673609777307),(518,9150553451042148909206),(519,1049465170840576134),(526,27506272503543844001349638),(530,9335151511563211866284),(534,5131994362031248947700329339093024),(539,105563586494497),(542,8634067138824709456011),(543,15533194368767754649647),(544,8634062630277010899082),(549,128652525052010),(553,12765628834750780792858),(554,198465338834984),(563,117580801518802893049028623),(574,9334894775043940892811),(577,1085473625686122641),(579,8929291605748087439565),(582,70730536237648054674604166),(589,8929210537655454359691),(590,34458149440711615975153682),(604,113806366138407),(610,7627107077052457967525339045756980),(611,1116992773347090489),(618,9150679553479170785427),(645,62476251402708055010567876863376916520),(652,95),(657,136903761952921),(663,117657945169943),(664,139102986346675),(680,132504036917312),(686,224306613780509),(688,15089729419808250069021),(691,66196547657538609962229900),(697,1094496219781619895),(699,8855473083357954695207),(700,1094495120471548054),(702,7121253956603625078937),(703,623997044361407791259945992392),(704,1121523865061097589),(705,8154447284910385840270),(706,96718529974000387191210001),(707,316947410622438421332469669935),(708,1103514961828012178),(716,61479310120983581885907971940762877992),(721,1090000867967975594),(724,8043712773423704948874),(725,93696215596106098189680687),(734,8523418197380820164758),(745,36271648864101102483046444),(747,616567893005273939377871536278),(752,8966171583096624423118),(753,626472924476808980763803721880),(756,1117024664621359281),(768,130305953980587),(775,5050921696969480116896857270435992),(777,1035937327380496551),(778,72542670448848202592682128),(779,37480722275684918531293224),(788,927847086824210465),(790,1080994218401956011),(812,3440768),(821,330792015820978008643661176947831543889975),(825,918831641232777354),(831,61661120461090940959932552),(837,921139219441970303187357696050),(840,1121529913448792245),(845,1135043461982863577),(846,9335169527061702738093),(849,1139531116342124698),(851,114852565058373786924490781),(867,9187577545777181294761),(869,616567893005251421378190950552),(871,616559428347343398083322413104),(872,9335174031208804188328),(885,7707939643711617809718839538794561),(886,9335151509361906786461),(887,181972664418344),(888,28992077918),(896,8966113035201688486074),(899,213856219643910),(900,544971292731113504),(901,73450582442805770187096216),(902,85771571175457),(903,213308745809960),(904,34456525915544702910005266),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,3449143),(909,76471457997153916479946886),(910,74962293209710013011329184),(911,3547451),(912,22655840244749739130031254218241388527930933772316),(913,100615582834826),(914,534854175943384603354314457224),(916,8634098644228005576842),(917,990912328639144093),(918,3514653),(919,216057524879400),(920,1892558),(921,220455571390504),(922,216059672625224),(923,3187043),(924,1139547611231617208),(925,162181455118376),(926,164380478373928),(927,1121502422705299632),(928,164378196393990),(929,316932297315451575566866890784),(930,41210976791881935428064609663491375151),(931,3383424),(932,4722830383870988599310),(934,3547439),(935,3186995),(936,213310893555784),(937,168776242905094),(938,1080969473349263407),(939,330793345150400701092714396427459263660087),(940,185597831067345976759896955956825683591506359872921655),(941,1616823056242884630),(942,3547447),(943,599232499111769452597506064552),(944,3383611),(945,3416379),(946,968387732895309959),(947,707150362641645626),(948,14020088512500852293692),(950,9150449851754151936057),(952,37783101309038718284587040),(954,1950085030084952078),(956,3547457),(957,4722789852024635015190),(958,1892430),(960,218258695880776),(961,9150404786065225777184),(962,222656742391880),(963,224306009833544),(964,11806479192865622130736),(965,131956832059494),(966,118761685377159),(969,3481935),(970,3514703),(972,3187027),(973,68725584363552),(974,4908912642396202648349303235002568),(975,2842967),(976,3449175),(977,8634058124473125273682),(978,3514711),(981,3416411),(983,3514715),(984,869298093920813089),(985,104580717400719211002290235),(989,1892465),(990,3514721),(993,126455515504777),(995,1966311),(996,98416425255046),(997,124258908258418),(998,3449191),(999,9335169527061703000269),(1001,36271907132035531643879464),(1004,32644945066125572801159182),(1005,8966135548799832473746),(1006,134702725243050),(1010,96718788228419618752167965),(1012,38690090808156164995727385),(1013,299616854830509825973505589292),(1014,3506304),(1015,1040449725315375251),(1016,3416435),(1017,3449203),(1021,65289927079803932852248712),(1023,316949224343168706955740381216),(1024,968390482010407111),(1025,6494033124652764766344),(1026,4722848418613416312911),(1027,9003105606939157643476),(1029,9187347838004714799261),(1030,562985691509030944),(1032,8486470663288824971398),(1033,55616491349509745386070151),(1035,28455207006),(1036,16107700353),(1037,36573880323514957748928556),(1038,85772108693537),(1039,8486322008206566809616),(1041,95667175940142),(1042,7969961829223347151000),(1043,70374918914080),(1046,73446966471072129072193565),(1047,8965964399368870273158),(1048,8965964399368534728838),(1049,8929093428670369226921),(1050,869297544232239264),(1053,9335146978823103701131),(1054,9150512907646493491278),(1073,138553096110173),(1079,1974318),(1093,1094498968963571890),(1096,1080959577744744497),(1108,121510666248348),(1133,1121528812863414441),(1134,8523368657785053610067),(1135,105561505374267),(1137,8633859946850014077069),(1138,299615645461891771488432029721),(1143,131954281414720),(1148,8892199941620918059041),(1158,12886147105),(1160,8966158069546815512711),(1161,1094495120471548102),(1162,747786514375157185341655736334),(1163,136355549659256),(1165,9150639022733671383132),(1166,4612109392529710120989),(1167,8965964399369407144070),(1168,783720353071489158),(1169,131957099831405),(1170,299615645461891771489036132384),(1171,119311441690777),(1173,13872496542763753201752),(1174,11437765008663691845682),(1175,4722911482202540408888),(1176,231),(1177,1139531116342476954),(1178,1974350),(1179,131956831551590),(1181,1966224),(1182,106114953126063),(1183,3099395317540793450536),(1184,3481959),(1185,38689869460746878073749542),(1186,4722911475605470642232),(1187,4464634545523806421080),(1188,66800715464475091397607563),(1190,8707854111270720045196),(1191,11142297321521979711530),(1193,1121515067424448672),(1194,75264635376620353927962834),(1195,1094478076094898346),(1196,11806425149669892284448),(1197,1925326),(1198,7600923333065848848462),(1199,96718788444595699669467183),(1200,968386083359498375),(1201,73450582456316567458594962),(1202,11142315338119512449038),(1203,69521167570066619963170950),(1204,1094477525801844870),(1206,11437526296992653131814),(1207,8633923006042299809964),(1208,1135043461982617785),(1209,986399382491603083),(1210,109962371203209),(1212,139104596893867),(1213,1121523864993988761),(1214,1139547611231568050),(1215,106115288629401),(1218,55314591967526261657600136),(1219,103914385932352),(1221,1085473625417785504),(1222,1572993),(1224,120407060603014),(1225,58337607614445821954859142),(1226,102814874558598),(1228,1139531116141191322),(1229,3481903),(1230,1445686270402904086),(1231,777500098112323837167787278395),(1232,38689426680315922522431502),(1233,106115422945456),(1234,113812339245120),(1235,1040432131183337622),(1236,139103053766856),(1237,3416445),(1238,1121530462063755417),(1239,9187573042176412975271),(1240,1121496924475826326),(1241,869297544769192109),(1242,869298644347756697),(1243,1139516821147631770),(1244,28413151358205853526523936),(1245,1139544861982433421),(1246,1139547611231699122),(1248,1139547611231748312),(1249,136355549544577),(1250,2031745),(1251,16644571265),(1252,1085473624679514269),(1253,1139543209829310624),(1254,7933050325029493072014),(1255,968386083560824967),(1257,990912328639307915),(1259,1134992872366907451),(1260,8486340029205837258813),(1261,13208413754460270542886),(1262,128650578813027),(1263,133056611278947),(1265,66196252509633430609363084),(1266,118211795427475),(1267,16644964481),(1268,73450729886136376067539078),(1269,842274297670213779),(1270,4442347877523953961508349472407574),(1271,6125438744705404038538038238920710),(1272,1116994424628682904),(1273,96718788228417968880746513),(1274,8080516165936191045776),(1275,6494024117452704669832),(1276,64987400504012844940984455),(1277,8486484158686758821927),(1278,7969898772231695442056),(1279,38690090848697360352739384),(1280,1139531116342493384),(1281,102816753819802),(1282,98967926169768),(1283,3099395317538511470598),(1284,1918659564040838266886),(1285,32340684347767820887670790),(1286,102814740209692),(1287,1693419988129865753),(1288,138555109056627),(1289,11142315338119445266446),(1290,9150639008432972570679),(1291,316932297315451575566866841614),(1292,1135028616293875868),(1293,1116976274834137143),(1294,9150639005139001606187),(1295,13208332681418425950255),(1296,968391031765778567),(1297,1711436585663037469),(1300,599232499111764944048062873734),(1302,73450582442805770187129014),(1303,9187460452737296728210),(1304,963872585039945786),(1305,105561236906039),(1306,986406529451647123),(1307,1117027414004408500),(1308,9335174031210683580598),(1309,139102986403957),(1310,139100838338653),(1311,3481963),(1312,11585073225236054728730),(1313,109416420237789229218226223),(1314,32644945066126123295170586),(1315,7505115550093248009750285254524978),(1316,3416427),(1317,1103514963975757970),(1318,1085473625686335657),(1319,792356585258758943291015036960),(1321,73148645725928042867335277),(1323,186372858675272),(1324,1612416766616289350),(1327,1139544860908855483),(1328,1080943079768596527),(1329,299614435835041842712264810553),(1331,1094495120404332698),(1332,7084252354570109820987),(1333,118211594215559),(1334,121510599164104),(1335,113813010833543),(1337,134704738697353),(1338,968389382498336903),(1339,599232500292500697545736077446),(1340,1116998273120706712),(1341,121510196502728),(1342,9298280542513307254996),(1344,9187577558973267247304),(1346,1914089222441615402),(1347,31131758528153741401669642),(1348,1914056233065988110),(1350,6826088033726422458510),(1351,8486326530506415587462),(1352,106115221422129),(1354,7121280982050149761170),(1355,1859759),(1356,17833685210871661313736710),(1357,136355885326525),(1358,134156727500975),(1359,74960522106096258303393944),(1360,9335151499467107565724),(1362,1094477526070509718),(1363,1094477526070542490),(1364,869297544030929050),(1365,106115221528736),(1366,72846488539889685341110304),(1367,76472638732920062094139546),(1368,10470162465),(1369,783705505234690097),(1370,9039899997201130422428),(1372,133605831188693),(1374,1121530462063894697),(1375,136905573990569),(1378,120410617782426),(1379,1094498968359362743),(1380,4612231017210527285304),(1381,576512435524665376),(1382,4722789871818260496410),(1383,981878737481195666),(1384,68725584314442),(1385,8634067138824709456076),(1386,11806479192865420607517),(1387,65893393987040003142942866),(1388,13356005721448725102666),(1391,27506272503542194532073478),(1392,1558314196654440474),(1393,1099011914909311159),(1394,102815746965565),(1395,6493961063209630810252),(1396,61057026490673648194666635),(1397,8966176068551893532811),(1400,869295894494970001),(1401,5903665248452677296264),(1403,1035925232752582790),(1404,1139516820946157725),(1405,27918336094),(1406,4612231017210527318076),(1407,4722929484506018873373),(1408,4722929496601989464156),(1409,100616656593031),(1410,73450877460088965743984778),(1411,869297544769020057),(1412,1139516820946133145),(1413,4722789854223926706202),(1414,4722789853673566847002),(1415,118761685926023),(1417,106114684551225),(1420,8486475169637500305608),(1422,8486331036855090659496),(1423,111829918476942290041921591),(1426,55616380669045303061651592),(1429,1094498966614499475),(1430,1121529913046130869),(1433,1121530463808970968),(1434,1139547611231781084),(1435,623997044361407791257462669479),(1438,1121530461929537689),(1439,986403780672577675),(1440,869297544366366874),(1441,1040450275608510671),(1444,96718234826095207838384153),(1445,101167352135815),(1447,8633918497494601515146),(1448,1053958323832209555),(1451,9335146996416430424203),(1452,132504104632497),(1453,1695888),(1454,133605831123122),(1457,9335151511563212128460),(1458,1842040971433844776),(1459,111829881547431942942285874),(1460,119861331779735),(1462,195164521971718),(1464,1085495068377850032),(1467,626472924070831977511016300697),(1468,1139540462862344379),(1469,1139531665762771132),(1472,72544183289043224811126926),(1473,106115489857593),(1474,136902151184556),(1477,9335142492817742848157),(1478,1139544860908806301),(1479,2629760),(1480,1878064824006098994),(1481,33853797224871843798024232),(1482,4722789847626051567654),(1483,972895731106144394),(1485,1085473625619144864),(1486,76473745650166570851860680),(1487,9335174027361318961352),(1490,103366642786331),(1491,106115489857585),(1493,118211594018951),(1495,103915929870504),(1496,34457559077345613054541842),(1498,7627077366491404415415201427030088),(1499,139103053611165),(1500,37480832969660159670714408),(1501,1441218405574606873),(1502,114852565094406983399596124),(1504,8929206035155875692742),(1505,222664862629960),(1506,1085473625686147217),(1507,9335137974920840192145),(1508,1139544311555875029),(1510,6937420966373282454330931436748870),(1512,2596455474971368998528150510698528),(1513,76171182140358783877128334),(1515,1139543762806513837),(1517,7564079388915934544008),(1518,118207567044679),(1523,1139516821147566234),(1524,986391685037965469),(1526,1089975025887764626),(1527,8929066404872709161106),(1529,846779546028187787),(1531,15200693613226860347424),(1533,63475173277808086433841299),(1538,132506721845357),(1542,70729097265498520244568235),(1544,128657693171867),(1545,1666466566462398514),(1547,599233709255209296722970951818),(1548,11585037196439035723823),(1549,1094477526137757862),(1550,1139514622124392616),(1551,121510733349021),(1552,1139544862318362829),(1555,136903762043084),(1557,1121502421899804825),(1558,128103306305670),(1559,96718788498638895130804256),(1560,11806479192865622065184),(1561,626472924366146514227314466984),(1562,1139542662825058485),(1563,1139547609687875765),(1564,8929070911221921120426),(1565,4722888963654916227154),(1568,134706416558269),(1571,65288746528717261354746001),(1572,1139547611231748280),(1573,11437499272096421175334),(1574,139100905865373),(1575,38689869442725882091987023),(1576,8966176069101918019757),(1578,1085497268139040913),(1579,139104597278893),(1580,9335174031209609765079),(1581,1396214294534086694),(1582,1094478076094898330),(1584,53199119357155448965939336),(1585,626472924476854018960980017339),(1586,1139544862318100653),(1587,76473745663681218024734920),(1588,869297544769175725),(1590,819738705199775883),(1591,76473745663680668939780273),(1592,1058466323519676623),(1593,8929215044004330725581),(1594,13355929156955920621615),(1595,9335174029561080512725),(1596,932325396946477190),(1597,113809252556943),(1598,1139544861915488429),(1600,13651153627726985224245),(1601,4612109392530448465962),(1602,76473708738656327737770163),(1603,64383048328715367900954771),(1606,1842034374364004401),(1607,1139516821147631786),(1608,6368958884011645846577117779017768),(1610,1121502422705299616),(1611,63140926257734053179022696360545189960),(1612,121510599155912),(1614,1121529913046376658),(1615,136354006221005),(1616,851282596369686674),(1617,5132051341127000919071551087108270),(1618,1666430276136091730),(1619,103366643605651),(1620,1089990971155439762),(1621,139104932995265),(1624,626472622208523650349258932396),(1625,316949224232488240312916312096),(1626,12618090910408166268950),(1627,38689094508320405579890717),(1633,1139547609419407541),(1634,9335174027911947329752),(1635,1139544311153000629),(1636,1139544312226742453),(1637,4722789854223926640666),(1638,1950089428668301334),(1640,9335151511563211866289),(1641,106115490054193),(1642,1135041812513890484),(1643,76171514204247570341306537),(1645,37783396502006285545832488),(1646,104575551798932480008347677),(1647,1085473625619234989),(1648,972895730904776839),(1649,32038674276311596202786826),(1650,113261912399926),(1651,9187568552321285021865),(1652,1116961433171787801),(1653,114852675792881974466011165),(1654,136901614297260),(1655,11806479223652350337056),(1656,1747432393037717551),(1659,1819489987075645487),(1660,102816485294234),(1661,1139531114798727325),(1662,133605831155925),(1663,1094503917571219669),(1664,981904030141407378),(1666,1094478076094881962),(1667,869298094323531929),(1668,106115020071065),(1669,106114483200145),(1670,1094478076094660755),(1671,76472675500278829288685715),(1672,106115557032093),(1673,8117414157133615882380),(1674,8596975459854200217740),(1675,1121529913046163637),(1676,869298644482097320),(1678,103366643761299),(1679,563001636642553888),(1680,544755278406032920444406988938),(1681,1695790),(1682,1695856),(1683,128107534688406),(1684,8744666513181148037259),(1688,1089992620221554834),(1689,1099011915244781735),(1690,1121523865128444088),(1691,108208048433055081740124230),(1692,8634058074443668545626),(1693,1049465171377447046),(1694,8154375214670621786268),(1695,1035947225669755014),(1697,9335174031210079281335),(1698,16107815056),(1699,113259361722383),(1700,1687665),(1701,131954280882240),(1704,8855364993671584907400),(1705,7563957791726800871560),(1706,131955221332032),(1707,8965959893569615552647),(1708,1966159),(1709,1966286),(1710,106390195055571873393016861),(1714,12886179873),(1715,38689574254271261716135983),(1716,74960522101592658407694488),(1718,113262180835386),(1720,623996742166819330510323900585),(1721,9335169527061367193780),(1722,76171477315281164759933111),(1723,113262583087121),(1726,102816753819818),(1727,76473487157030168680571050),(1728,995415378779332754),(1729,9335151508261589835914),(1736,4722776353871411855374),(1737,73450730012249808406995078),(1739,968374537145409671),(1740,8633913996085943459883),(1742,1711436585662898236),(1744,1974499),(1745,1139547611231781052),(1747,869297544769216672),(1748,626471413208682846405227020459),(1752,7969961829223346929810),(1753,96217066512527),(1754,130304208887976),(1755,1080992019110371495),(1756,9187577558973266985127),(1757,990912328102027403),(1758,1058466873409249419),(1759,8117553794560386285702),(1760,111225640025577860217970735),(1761,132503232192657),(1762,65289410570967669760229521),(1763,1139516821147680944),(1764,179773641162792),(1765,1121528814205739184),(1766,914332989407846546),(1767,9150670557825929183400),(1768,50583440990233),(1769,1085497268139139241),(1770,9335174003719671251113),(1771,1179727),(1772,1687696),(1774,981896331680506002),(1775,626472622245376595656147402902),(1776,1053939631262097546),(1777,9187347846252058771629),(1779,1121502422369714342),(1780,128106997809320),(1781,423374102792110105),(1782,136349643120727),(1783,1121523865061171383),(1784,136353804386393),(1785,10201538649),(1788,134704335896755),(1789,1103483076057931942),(1790,8597218685024632193230),(1791,131955221004312),(1792,1139516820946280621),(1793,8929061902373466046630),(1795,106113677860977),(1799,1121502422637977753),(1800,9664208929),(1801,918845935957803149),(1803,65288783476248604570755208),(1804,12886081569),(1805,106114214731921),(1806,14020088508102268911676),(1807,9298276039463032750258),(1809,13208386729564038815782),(1810,74960522106096258035064984),(1811,1139516820879220912),(1814,126457662332999),(1815,108202698242195238399959087),(1816,1925198),(1819,101167351849095),(1822,126457662546022),(1830,13355924648408021327914),(1831,1966315),(1833,846779545692528779),(1835,9187564022332975931565),(1837,8633945524040772264110),(1838,968375087236792473),(1840,1139543211641249949),(1842,106113677795356),(1845,842273747646120104),(1846,869297544769167533),(1847,1135041812513841332),(1850,8043694750228364476572),(1851,113643749955257346237980728),(1853,1099011914909573335),(1854,1094495120471548039),(1855,990912328102273181),(1856,12953559227),(1857,810742501195522185),(1858,54408155911279365730738318),(1859,6899906535768945041562),(1860,7121285486199533084817),(1863,842270998262898835),(1865,896317493198766215),(1866,1094477526137757831),(1867,6899911046515666509959),(1869,788210208870621322),(1870,1094498966681591986),(1872,995413729243398294),(1874,8154424767462272884882),(1875,1925166),(1876,1139547609755197624),(1877,932356187030143111),(1878,623997043402050974995499638963),(1879,118209782145048),(1881,131951059410991),(1883,8523238036351483216022),(1884,7121285486749288890539),(1889,1892458),(1890,9298280542513306992820),(1891,1139513522210095258),(1892,76171513983568989845381297),(1893,1094495120404078731),(1895,846779546028318867),(1896,8486430115490425069607),(1898,1139544861982597307),(1900,9150620988537844391975),(1901,1094495120403939478),(1902,1094502817254269129),(1904,869298093987987513),(1905,1139544311555645621),(1906,96718788444595699669393440),(1907,11437247068317056942099),(1908,8855301948225745174700),(1910,76473524077542662844252320),(1911,594269253716565678909459382412),(1912,869298093920878737),(1913,8486484144393913065499),(1914,136901614207129),(1915,1099011913835569335),(1917,124806113878154),(1920,6936696433977169379421),(1921,222659493994568),(1926,747805852612901954708832616486),(1927,828762947891437703),(1928,6863017558368784269427),(1929,15053088161831360036940),(1932,139100906021032),(1934,1914089222441812010),(1935,1121530463808970936),(1936,1892398),(1938,8966135553199758000274),(1941,1121529912375124149),(1943,842273747645841542),(1944,1139547611231649980),(1945,38689869402176441069002778),(1946,37783101250491923128770592),(1947,891425031574052344718489354278),(1948,72846488287705704233574540),(1949,11437526291494759424041),(1950,111225898334040836727963696),(1951,1121502422705283232),(1953,9335174031210683621558),(1954,11142099159290017587238),(1955,950361788171845811),(1956,1139544311153205436),(1957,1089998668676251814),(1960,8892109854235006476430),(1962,623997044361407791257462661287),(1963,139104060121269),(1966,9335174031207529119901),(1967,9335174029561348661427),(1969,4169387534761486311456),(1970,113812742193227),(1971,33798608172834084745915700856586253414964740284426),(1972,76473745650166568704188588),(1973,38689869460746878073782314),(1974,7261399777570449922909246547361830),(1975,103916131229862),(1977,5132066197919072479645585781776598),(1978,65288746582760457151651976),(1980,16913219677),(1983,6899906535768945041547),(1984,134154512908402),(1986,76169411027718040785748122),(1987,19646963250823611354791942),(1988,108202661326189092844003375),(1990,1121515067961442473),(1994,9298262516566905512115),(1995,38689094508318756245340177),(1996,9187577548526832779416),(1998,1139547609419391129),(1999,76473745663672971553325268),(2002,9335174031209408135340),(2003,9335137985368885264541),(2005,824257699399278727),(2006,101717107900569),(2008,316936528740341710701602275345),(2009,1139543211641364653),(2010,6490985146439458115534816635379744),(2011,136355548954703),(2013,134702188167317),(2014,6490995067489639504846907622416416),(2015,25390246441301327309316143),(2017,139104933027954),(2023,132504976441422),(2026,53175245572228331539964286925090848782),(2028,1121528813870317752),(2029,8966158054153451397289),(2031,42041642805387480893062433446441369740),(2033,6383294111765278867592),(2035,39880734559233546583228197735198982283),(2036,846779545893945483),(2038,76472675437228434505547921),(2039,7637672708777528352904),(2040,119857237680263),(2041,6235720156976579199116),(2044,16107307087),(2045,6309507128873035325576),(2046,4612104892779514535976),(2047,119859250946183),(2048,8707655931444491026493),(2049,66498483964537087903039633),(2050,720655664368648241),(2051,9187564034979037544632),(2052,75263159371343042257780872),(2053,55617266144289887205113992),(2057,9187564034427402395801),(2059,9335147005211651268781),(2060,9335174031210683146397),(2061,1094492919233421465),(2062,224308761436239),(2063,36574175430877293685628960),(2065,126447528566823),(2067,1121529912375025817),(2068,13872496536164938293303),(2069,108208048306936699987705926),(2070,103916399558813),(2074,1121530463137374361),(2077,423374103060545565),(2078,1139540462795194525),(2080,60754426100887966954143883),(2081,1135035763588415581),(2082,41875144472763757057525538908229812372),(2083,707145415577936006),(2084,435803256654173686345998860422),(2085,9003105606937009922230),(2086,1824007880823758854),(2087,113813011087375),(2089,108203104088588605979025455),(2090,1966209),(2091,93698613726899766747914287),(2093,869297544030847121),(2094,2064513),(2095,8929070911221921120299),(2096,106113677860943),(2097,9334921798841265389721),(2099,1085473625686311072),(2101,9335151511563211907253),(2102,869298093987930257),(2103,1094498966950027442),(2104,71334740848004539675189385),(2105,16913399937),(2106,8855491099955487432747),(2107,869295894427836569),(2108,869297543963713689),(2109,9334921790594391212185),(2110,869293696008650897),(2112,869289297358069913),(2113,1139543209829400749),(2115,10201079841),(2116,131954348662941),(2118,10470228001),(2119,7121240442505469853848),(2120,8855473044873370263623),(2123,1080977173219909789),(2128,1135039061318402141),(2129,70730204160227577399689351),(2130,1121502421430018193),(2131,869295894964707473),(2133,614090802635468669987196731424),(2135,10201727009),(2140,465519862336850895076083253388),(2143,1117012018358452376),(2145,9298212957725321977899),(2147,1139543212446720173),(2149,76473745663672971553079447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573160 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37f436d8dc30ca9 0x122428088390cda 0x240c4028acb08f6 0x21c4390875911e2) (w 0x1b240bc854d0c6a 0x3b8c00e89c7028a 0x1c0400b82c90b42 0x273c41741798a32)) (q (w 0x271c048883d111a 0x23b433588fe8e43 0x3edc2d0830d08f2 0x15c42a681790e42) (w 0x1c041cc8bb7138e 0x21cc1648017003a 0x18dc6ac809082f3 0x5e4317863b10e2))) (q (q (w 0x147c46e4091938e 0x15c42a6890d0f46 0x2445db89c70ade 0x1d5a048c017003a) (w 0x271c2b880910b42 0x221c439830d10f2 0x21dc4ad8017003a 0x24628c90aa803b)) (q (w 0x220bcc7bd0b25 0x323c1b281fb1fe2 0xb261c784ad0cd2 0x24f46e381130799) (w 0x2a841648b190a56 0x18fc54b80b31dc6 0x5c380801d071e 0x10946688d688227)))) (q (q (q (w 0x2d640ed42c9871e 0x190c771857508ba 0x5c1c785a10166 0x74089873103b7) (w 0x2b5c64741138e02 0x22a4089466b871e 0x323c3338ed48227 0x2b32301c6030bf2)) (q (w 0x19a433547218a32 0x5e43a5466b895a 0x9e40ba8d470476 0x25fc6e383cb049a) (w 0x19ac58c85010a56 0x181c0ef81f9033a 0x15d4550845d08ae 0x3b8c5e488a913ce))) (q (q (w 0x18ec31788710c06 0xe3c2a681130c6e 0x146400b801d0e02 0x104c53585be8227) (w 0x19a46ef882501ea 0x54468683650cce 0xe3c1648695153e 0x20c20bcc63107e2)) (q (w 0x273c1e6897f0432 0x15c40bc8189160e 0x1c2a0bcc38f176e 0x592333c5a11236) (w 0x431c10180031236 0x2edc31a86670826 0x2a7c0a88be71a1a 0x5e41c785a11dc6))))) (q (q (q (q (w 0x5c00e87010226 0x279c04841658a9a 0x2a7c0ba81650123 0x1684771838f0a9a) (w 0x5c00e811302f2 0x8644c941658e02 0x2c1c4e783cd12fe 0x2a7a0bcc38f0312)) (q (w 0x18bc3018ee3212e 0x15c45db817902ca 0x1c0400e838f0226 0x51c440401d802e) (w 0x51e0e98c6e8227 0x31220b2cdd712b9 0x5940538d1503b2 0x14840ce8191028e))) (q (q (w 0x2a041cb845f0a02 0x2f2468b8aa10aea 0x153431a863f0b42 0x74454868d0e02) (w 0x134c3074165802e 0x60e40c818282f3 0x6742ef8dd31891 0x60c0538dd68c07)) (q (w 0x31242808ee903b2 0x21c434685db157e 0x180c78c86430322 0x1b841c9839708be) (w 0x15340bc8aa10aea 0x5c00e868d0e02 0x3074550416582ca 0x1a3438080b302f3)))) (q (q (q (w 0x180e4548017003a 0x180c4aa84cd02f1 0x148439c8abf0672 0x74346870102ca) (w 0x26e46a54165802e 0x14040c18755103a 0x21da0bccd150a32 0x76405387551372)) (q (w 0x18bc0a381791892 0x14042908d650322 0xe5c22f819d157e 0x2a842ba836d0726) (w 0x18ec43888a90166 0x18dc34687010a9a 0x146400b801d02ca 0x175c7f880f482cb))) (q (q (w 0x22a45508a81099a 0xcfc6da8be71a3a 0x309c39c8abf066e 0x32ac1c78ed508ba) (w 0x74346870102ca 0x4c40b44165802e 0x273c08181070012 0x26f436582b51a4e)) (q (w 0x3d7421285a10456 0x309c35e85d90bba 0x35120bcc68d0732 0xda40a881571a2a) (w 0x2a5c15583391dd2 0x28e431085ff033a 0x17747ae8abd02f2 0x1a342b88c270d7a)))))) (q (q (q (q (q (w 0x2f9a0bcc399176e 0xbc46da8cd107f6 0x1af42ee8179066e 0x2edc6138f5d157a) (w 0x15c42b7839918c6 0x1c0400e868d02ca 0x2b3c4ab401d802e 0xcac5718a9b18ba)) (q (w 0x16c4ab41659b42 0x6446a8405b98ba 0x306c0e981d9065e 0xe4c1cb8d33033a) (w 0x2444004805b0dbe 0x15d422f82b1002e 0x7438081650ae6 0x2a6c02d800882f3))) (q (q (w 0x16843218ae31b2e 0x1c040b282b102f2 0x16e44084165803a 0x12b4073832b091a) (w 0x594002800709aa 0x273c53c4165803a 0x365c74a83d90406 0xe6448f895700b6)) (q (w 0xac42b981650ae2 0x59600e80170e02 0x14ac14080f30281 0x6720bcc5191386) (w 0x5e480d8e5d065e 0xac445486370c76 0x5c31790170ae6 0x5e600e870102ca)))) (q (q (q (w 0x6c010809d1275 0x3cc74a8aa51dd2 0x317448f815102ae 0x18bc0bc83990c76) (w 0x740b28701202e 0x22a40ed4157802e 0x5344f386310c6a 0x14640ab801d0e02)) (q (w 0x5940a88eec82cb 0xd940a689e7149a 0x1c041c7801d0562 0x59628c801702ae) (w 0x7f431786371945 0x1c040b282b1191e 0x55e00e801702ae 0xe4c1cb81b50339))) (q (q (w 0x12b4488800900b6 0xbea0b2c68d1dee 0x405c676873916d2 0xac477b81650b42) (w 0x55c380868d1a86 0x1e7200bc017003a 0x7600b8b190166 0x139a0abc5190ffd)) (q (w 0x14642c941658a32 0x60e28c853682f3 0x14ca0dac5190a69 0x146427541db8a32) (w 0xa0628c84ec8457 0x14e2178c51909d1 0x1464236432b8a32 0xfee28c891c8673))))) (q (q (q (q (w 0x1dea22fc5191591 0x1464497446d8a32 0x135628c86f0891b 0x205a273c51915f5) (w 0x146458644e98a32 0x13b628c8bcc89d7 0x3372295c5191905 0x14644a145338a32)) (q (w 0x14de28c8c3a8a6b 0x32da29cc5191bd5 0x14644a345738a32 0x16e628c8b008b27) (w 0x2c2a2ebc51915f9 0x14646b346038a32 0x188628c8f348c1f 0x347a333c5191ed5))) (q (q (w 0x14645ca466b8a32 0x1bc628c89a08dc3 0x40ea380c5191995 0x146480f470b8a32) (w 0x1d5e28c8f628e97 0x2f423acc5191e65 0x146403c476b8a32 0x1dce28c89fe80f3)) (q (w 0x35721e8c51907a1 0x14644a2477b8a32 0x1e4628c8afe8eff 0xea0a6c5190299) (w 0x14647cb403b8a32 0x50628c81408f2f 0x27b23d4c5191965 0x146421647ad8a32)))) (q (q (q (w 0x14663d2822a885b 0x3a4a297c52f10e5 0x108c3ec47b78052 0x1efe16b8fa48f73) (w 0x2174452837b1831 0x329a3e0c8c91182 0x3a5c07b819d0712 0x339c73582fb1bce)) (q (w 0x30e23ebc32d1cae 0x1f666e3838f066e 0x3cda3ffcb851b8d 0x7cc3ff480f833e) (w 0x7c19447d98fb2 0x1ffe031816a8653 0x144628885150f0d 0x14561938dfb0d81))) (q (q (w 0x179240ac0f319c1 0x1c07b48179a4e 0x70c11c48198006 0x1d347ea41af835e) (w 0xdbc1dd481d8ef2 0x79c3898195060a 0x8ec0d081a703c2 0x20c63bc874d047a)) (q (w 0x1b6441bc7471011 0x5ac08880a6907b 0x35a424c06f1083 0x5bc26b82d3021e) (w 0xd9c1b2805102e2 0xfa087c131000e 0x7a4275403f882a 0x10b637f842c90a7))))))) (q (q (q (q (q (q (w 0x29a37fc51702f1 0xabc7474869844e 0xabc1af8c16911f 0x4dc05f84409137) (w 0xbec0db8f2e9167 0x57c2a448bb85fe 0x16841908f25075e 0x3042190cc5d0562)) (q (w 0x1ce246cc4730c72 0x1c8246ed0cb18b2 0x88443448e98926 0x23ce064888690d3) (w 0x3d92484cd7d1871 0xa5c458491180ee 0x80c02f83ea9233 0x131e263876c87d7))) (q (q (w 0xbba2dac5b50b41 0x37f435e476d852e 0x12c248ecb331237 0x1e7634b84b18f3a) (w 0x802494ccc50ca9 0x1d1c5fb43eb87d6 0x6d624981b4925f 0x152a49cc19b0191)) (q (w 0x5fc3cb49438872 0x25165c783bc8f2f 0x217c0bb8c6506da 0xc0c19986ed108e) (w 0x189435e86c10bba 0x5de46d8cc3033a 0x2ee412981a30dc1 0x7a463a85f7089a)))) (q (q (q (w 0x2232376c4e71492 0x1bb6376885f8c6a 0x23442cb865f0522 0x1b2432c87f30c5e) (w 0x2c724a3c2090c8a 0x197c494828b0d72 0x196441587f304ee 0x18bc46885970f2e)) (q (w 0x18d444686250dd2 0x23544a388a7072e 0x233c0bb86770d1a 0x1e5e46d8cc3033a) (w 0x1ba42a685111ba1 0xc4c18c87170c4a 0x236c661819d0412 0x177434b83d9088e))) (q (q (w 0x5dc3cb83030d8a 0x18cc4c686311172 0xe5c37688a69057 0x18bc46885971056) (w 0x191436487970626 0x1a3446a8209119e 0x6744c688b902ee 0x18c431988db1986)) (q (w 0x197c3f986588ddb 0x18d458e828b0f2f 0xccc31788d10b2e 0x236c46786ed108e) (w 0x5dc34688d50cee 0x18cc4c686311172 0x139427d88ca82ef 0x16b423683db01b6))))) (q (q (q (q (w 0x1af436085c10606 0x19dc24486590f9a 0x233c14b865f0cc6 0x5dc44c86590fe6) (w 0x13ee4c686330c62 0x182436e905f0be5 0x18a42ef8aac8ddb 0xdb41cb8399033a)) (q (w 0x139c52486ed0dd2 0x263434c84fb114e 0x18cc46a88b902ee 0x440238f868ddb) (w 0x1d242fb82390a6a 0x30e444681df1da2 0xa3c37686df0c6a 0x19dc34c865f0532))) (q (q (w 0x292432c87f3119e 0x2634274899b09ce 0x18c40bb88b91132 0x18cc46a84fb114e) (w 0x16bc768885e89f7 0x233c27d86bd0b82 0x18c40bb86590f9a 0xada27dc98d0c66)) (q (w 0x3bd40628c65072e 0x1b2c336866f1f3a 0x5de0bb87390d1a 0x5dc46a859709f5) (w 0x18cc46785eb0b42 0x5de3198fcf0c62 0xa0215bc5591059 0x20dc36a44fb8f4a)))) (q (q (q (w 0x1af64c687ec8ab3 0x139a365c259125d 0xb405246ed9722 0x2a14274482b810e) (w 0xc40758984905b 0x20de2a981788063 0x4202423c01f022d 0x74c053485f9a16)) (q (w 0x226631a8094911b 0x672123c24707b1 0x66c14148db9406 0xcdc34849298332) (w 0x251e19b83c88d23 0x15624a5ca3f09d1 0x1ce22acc60b0dea 0x31c436049518a46))) (q (q (w 0xf5c1ea8697173a 0x31415c46978aca 0x1b2e38186ca92ab 0x25764bf818d20b5) (w 0x8641128da31211 0x25de056871092d7 0x60a4c0c2c30e21 0x158c37549838aaa)) (q (w 0x1cca375c86111ce 0x19dc3fa84250412 0x2186364865f0d16 0x1b92473c19b1ed1) (w 0x2e4a3eec3930fba 0xb9479b4985838e 0x263e188848c9313 0x264e78f8cd51fb1)))))) (q (q (q (q (q (w 0x20b24cbc02d0055 0xc7c752482d8846 0x12ca4d0c3650cea 0x26e6266853d0186) (w 0x18bc6d0906f12dd 0x10aa4dfc2ab0336 0x14143c349c38892 0x74c50245058a06)) (q (w 0x260a4e3c3cd0796 0x14643f64983824a 0xdd441e451987c2 0x16e633c85b8907b) (w 0x6ae2ce81ab0b65 0x150e2a18dcd0a8d 0x40aa4e8cc351961 0x196428c87cd0a02))) (q (q (w 0x139a4eac3e10b2e 0x252c2fb49e1931a 0x22d418688a49297 0x27fe3b184e693db) (w 0xf3a512c2590471 0x289e1968c951d92 0x127a515c4130bc9 0x127e1158281097a)) (q (w 0x20f436a84c90d0d 0x1a1e3a3880906ea 0x1102026c04d00e9 0x2936003813716a2) (w 0x37841018de30571 0x46a528c36706ca 0x61c6e24a558066 0x29761cc903c94b7)))) (q (q (q (w 0x45408c841514d9 0x29960968168882b 0x152a535c18d014d 0x28250cc5491432) (w 0x177c6ad4a6d985a 0x394c0474a719d8a 0x39b41c582191d12 0x7c151819d18d2)) (q (w 0x1545f3438b85e6 0x37547448921011e 0x23c66b89a2811f 0xac400f838b05e6) (w 0x371c3208a70811f 0xac41c5808f04d2 0x21da047c2f30546 0x104c756438b8372))) (q (q (w 0xac476285e507aa 0x165c3cb45e58546 0x248682a80788f2f 0x1fc40a449a390e2) (w 0x2754440414993c2 0x2634442887b10fe 0x233c5b388ca93ab 0x232e46688d511a2)) (q (w 0x294464a8e8913e9 0xabc158838f1b8e 0x3a241e748cd8546 0x233e0ba90af121a) (w 0x1b0246acf951f31 0x27d673784b50996 0x222442c85090f21 0x233c839883f10f6))))) (q (q (q (q (w 0xabc15189f50e56 0x3ac07988d50562 0x21e246ac2f31e5e 0x18bc3eb89f593aa) (w 0x2354528c6330c62 0x3ac07980db0562 0x1b8a46ac2f31e5e 0x151c2a48a4b0bf6)) (q (w 0xd9c302854a8bf7 0x3aa47cc86df096a 0x14fc2d145fb8bf6 0x1b9a29fcf990db6) (w 0xd7c29f86e91ee6 0x1ba229fc5fb06b6 0x26a41ad8b9d090e 0x16fc31e85d9182e))) (q (q (w 0xc6443044878b4a 0x1fcc1b6837d125e 0x277c32c875704b2 0x21fc441887710b2) (w 0x26342438885107e 0x2e2c528853f119a 0xa2c35288cf11aa 0xbd406d82af0562)) (q (w 0x9c07980eb05e6 0x92a243cf2f045e 0x18ec49e86411136 0xbd443882a30562) (w 0x3cbc07982f31c6e 0x18fc4fa453f890e 0x3cc06d82b10c82 0x121c29f88710c76)))) (q (q (q (w 0x2212243c2f31e5e 0x1b0433b853f8292 0xf4c1eb85290b4b 0x275446584730886) (w 0x17ee4c686590fe6 0x17ec36fc62f1c9d 0x9c24380eb1262 0xbcc7978e3701e6)) (q (w 0x121e14582b101b6 0x17ee49e8eb90495 0x3cc15887d71345 0x38dc24385fb01d6) (w 0xa8c17982f51e5e 0x1f5e22d8e12890f 0x2186050821d0405 0x65244dc2591105))) (q (q (w 0x13dc61383dd1786 0x130434084890346 0x16bc4fa887907fa 0x18cc32f86630b5a) (w 0x1fc44a0862f13be 0x263443889e109d2 0x6741048cdf0c6a 0x17042ee85df10fe)) (q (w 0xa2c76289931112 0x121c00180db0546 0xf76158888505e6 0x17433b85a30291) (w 0x7dc23e86310dca 0x3240cb8625072e 0xa2c44283dd1956 0x3da0a4c4870562)))))))) (q (q (q (q (q (q (q (w 0x219a1eecc270a46 0x5246ad41238246 0x16b626784b68983 0x42e40828f8d176d) (w 0x43a465c16902de 0x964464410f8ae2 0x16b436048cd9216 0x10d42d148cf9952)) (q (w 0x23563ab88828b47 0x359470c81310ffd 0x75c04e499382ea 0x4c4743806303ba) (w 0x27560ba8d651c32 0x27d60ba809d1c31 0xe2e04287550715 0x3b140ee81d713e9))) (q (q (w 0x67402880570562 0xa8c179848703ee 0x7744658d6483bb 0xd7c0fb8051033a) (w 0xf2c24382a3055e 0xd9a028c2f302ea 0x121c1e58051054a 0x2752028c17505e6)) (q (w 0xac47628e19010a 0x130424382f30546 0x35920eec05106b2 0x77602881dd0732) (w 0xd6c0ee8be7144d 0x1460ba805106b2 0xf240eb863d0bc9 0x5241588ec51d02)))) (q (q (q (w 0x77615182f30982 0x4244548de90d89 0x74409c818f0dd2 0x371c23e8a051efe) (w 0x63a152c38f0796 0x37bc5bb83dd021e 0xc152819703ae 0x3a241c783cb1b8e)) (q (w 0x23c2fd81dd1b8e 0x121c17a82a3055e 0x23e17984c10292 0x43e00181391b7d) (w 0x18f431c828b0b49 0x130415882f3011e 0x11cc27983fe83bb 0x7741ee83d30862))) (q (q (w 0x121c26080030c7a 0xdb41c541dd855e 0x15c046836710e2 0x52424381dd00aa) (w 0x23c4c680510982 0x215c12c8f3c80a3 0x3b12047c851109e 0x3d520a4c3310bbe)) (q (w 0xcc40a482ff1d6e 0x14415182b1033a 0x77628488268293 0x22152c07910e1) (w 0x1bf40ab42af994e 0x72c0a38e0282af 0xd6613983ce85eb 0x220a1c5c3311fb5))))) (q (q (q (q (w 0x174a23ec77912b2 0x73446d44878812 0x142406f822a8983 0x1696320887889e7) (w 0xa922e9c68d19a1 0x9cc39f45df8b4a 0x41542ef45e58742 0x18f4368875e8bbf)) (q (w 0x67434c906a8bf7 0x1b4631d832d1c02 0x3cac3488db71bcd 0x18cc2ef4691854e) (w 0x18dc12145df90f2 0x389c15183231cb6 0x14602882fe8487 0x2a92191c32d1bce))) (q (q (w 0x355a014c029004e 0x86c653475f8042 0x86c26048cb911e 0x3bec56344c1954e) (w 0x1c44780bf1196 0xc042608c5c911f 0x27a2260c2b105f6 0x130418f8a970b76)) (q (w 0xac4002888f0602 0x232e71885a0911f 0x16ee15883010b76 0x150446dc6071701) (w 0x64c35d84fd1e4a 0x223c1ae83970452 0x1d7c0148ac70982 0x19bc16d819d0376)))) (q (q (q (w 0xac418082fb039a 0x2b1c1318f248327 0x1d7c01482b113ab 0x1ba42b88ff0944f) (w 0x1aec1a48e1f12c2 0x190c51388150952 0x64c4ab8c511b6a 0x223c01481bb033a)) (q (w 0x2b1c18081cd0982 0xac417d866f05b6 0x64c3be89e88327 0x16942dd89350bbe) (w 0x1d7c1318ff08327 0x7362d08ac70052 0x3dc02e80551399 0x35d419981cd0012))) (q (q (w 0x18f42d08b1d158e 0x223c43c86410c72 0xac41ca8f85032e 0xc062ef819b072e) (w 0x3dbc54e8d330379 0x2920dec19905be 0x223c00445bb80ee 0x4e44658f2493d3)) (q (w 0x27a6158888f13d2 0x13d436e883b11b5 0xebc4658ac70cde 0x177c098805d00aa) (w 0xac40de89350602 0x240c989e906ba 0x273407b435d911e 0x15ac1ee811e81ef)))))) (q (q (q (q (q (w 0x1f0c54d8ab505ba 0xc847928c1b021e 0x67407b80ef065e 0x16843218ac70cde) (w 0x15c02f8aeb03f6 0x177c1ae8aa70012 0x24d40c98301111e 0x3de3be82b1037a)) (q (w 0x18f42d089d51609 0x223c15888790c72 0x16943af80290006 0x3de0c980f701e6) (w 0x17f45ae89a10dd1 0xcc44b78efb1c3e 0x16c1588199032e 0x3bec74e410f92ae))) (q (q (w 0x3c920deca790692 0x18f40e685a1026a 0x21e4079888f0562 0x6f4193819d18a2) (w 0x3ac07985a5021e 0x16c4ab82af1d2a 0xac40c980f718ba 0x2d9c44040f78bbe)) (q (w 0x1354843847c821f 0xccc43b8633131a 0x23120c9c5df0606 0x263446088bf0f2e) (w 0xccc2918a54837b 0x7ee2b48c72839b 0x24aa180c19b1afd 0x10bc23943218a0e)))) (q (q (q (w 0xd7628381788693 0x23fa028c05105f1 0x24ca1d7c2590caa 0x1421eec3d50942) (w 0x642250c1b30662 0x1b7605180a1005a 0x222c25485bd0b41 0x1df612c90748b7b)) (q (w 0xf1a3cbc6a31ac9 0x2fa241dc2790676 0x1a34336488f8732 0x5de6558176918b) (w 0x20ea465c635137d 0x1bdc3bd483b831a 0x236e00289668ef7 0x30ba3e7c5690f9d))) (q (q (w 0x1c0c77249678df2 0x20de37b88368e07 0xea157c05b055d 0x274c21e403b8dfa) (w 0x26861e989ce887b 0x2ca459c0071165 0x1bd40b340b387aa 0x26fe06284f882cf)) (q (w 0xf424b5c22112d5 0x1bdc3c843d18dea 0xe61ea80388deb 0x1ea23c8c1871091) (w 0x9341d747058e0a 0x1e7635b879c875f 0xefe1d8898d077d 0x1dca01dc6a50075))))) (q (q (q (q (w 0x2f44df46fb8df6 0x16e637985b88ee7 0x30ca379c6f91079 0x3ac0e646f9864e) (w 0x1e76346879c839b 0xf623d4c5211cf9 0x170c3f4483d87de 0x26e433847e98352)) (q (w 0x21261c7836514be 0x3620abc50702ad 0x28cc43940d98296 0x261612789848297) (w 0x26fe6848189138d 0x5324e6c9f11365 0x373a0a6c8870dfa 0xe7466346fd9152))) (q (q (w 0x89c1148f38939f 0x76c0908f0093a7 0x3fe42ef49d58656 0x53419682f493d3) (w 0x312414242f58332 0xa160a6832d0bb6 0x237429442f585ea 0x33f417f81090826)) (q (w 0x6c42d087391892 0x18ec0ce82851066 0xa160a6832d1c02 0x5346f18d190e7d) (w 0x371c14289a28bb7 0x53419683cf1c4e 0xbd4368814c850b 0xbd682a82a5050a)))) (q (q (q (w 0x17942ef89211045 0x72c1228243033a 0x534142832d00a2 0x18ec4d1424385ea) (w 0x145451586be848b 0xcb418b883305aa 0x379c4d1863f0486 0x1cfa142c14d0646)) (q (w 0x38dc122893d040a 0xa143488323065a 0x240a689a30c7e 0xcb46f382ff017a) (w 0xcb45954205829a 0x8140db8009029a 0x6de4d1863f0b42 0xb7c1e4826d1ff1))) (q (q (w 0x177c12181b7166e 0x53431f832d1b72 0x268c31d89a3040a 0x8166fc8db8836f) (w 0x268c0d8826d0bb5 0x27a40a6832d00a2 0x37bc01f80a0848b 0xb7c0ce806514da)) (q (w 0x20c0018db90362 0xf3c0c6873f036e 0x27a40a6832d04da 0x92c0fa83ac807f) (w 0xf3c0c5803f1ede 0xcb413680830e7e 0x27a40db8243029a 0xfe82a82a5048a))))))) (q (q (q (q (q (q (w 0xfe01f863f1345 0x53401f8cab1111 0x19437b807880cb 0x59201fc03f10de) (w 0x1bfc44340659c5a 0xfc4394079938a 0x6c6298819c829b 0x20fc43e8ce91111)) (q (w 0x4fc0278172836f 0x41140b6404f8286 0x4640c6803c827f 0xe64417403d8236) (w 0x90e04f828683eb 0x91625682b50ce9 0x50a125c4191299 0x120449f428580aa))) (q (q (w 0x5d40b78d64850f 0xbd60a58886854b 0x221a18bc9ed1129 0x3ef2191c87f1cee) (w 0x8a459a432d8ef2 0xc344b343ad9e62 0x14c60748b248a2b 0x31a2edc9270ff5)) (q (w 0xe1445b40c781d2 0x5b22efc9d710b6 0xf840b2404f809e 0x1524698854a8bcb) (w 0x1a466848ab08ceb 0x10e44b946d1a15e 0x1bfe84888d28def 0xccc01980d90239)))) (q (q (q (w 0x6e206cc1cd01d6 0x40740bc473f9122 0x12410581ee9047 0x221a0f7c35306a2) (w 0x3974105c83f063a 0x101c109482f8606 0x16c10189568427 0xe3c1cc84369067)) (q (w 0x10dc778890c886f 0x22c3d1443782ea 0x21f4052887b0926 0x15342b68571124e) (w 0x7d46878117110a 0x18ec00280cd194e 0x20ac00441f58732 0x35941cc8bf303ea))) (q (q (w 0x10dc01a8267131a 0x99c21b906302ea 0x3c4c3bf41f5832e 0xeec2af858d191a) (w 0x1a0c4d5876f1c3a 0x15644f087470d0a 0x220c43b898d1102 0xd0444386350c76)) (q (w 0x21fa21bc8890606 0x21ec28085190c7e 0x2c94298811f01b6 0x3344c68035086e) (w 0x21e40ba83c51aca 0x5d401a80a50116 0x22c6d980a48117 0x99c01a81f506da))))) (q (q (q (q (w 0x9241b3408b82ea 0x5d41e28087035a 0x99c01a808b014a 0xf34486408b82ea) (w 0x24341c6908c83eb 0x14bc28685188493 0x5d40fa443790f6 0x9b448641f58492)) (q (w 0xf1441a41f583ea 0x7d46b2824984da 0x66404543c582ea 0x163c70e408b83ea) (w 0x45406d82eb076a 0x196401689ab0e32 0xb3c439800909ce 0x5d414582a30552))) (q (q (w 0x157e0688877131a 0x21f4440882d0b49 0xd8c1b281df026a 0x263444189230abe) (w 0x220444481750492 0x22c8168bf30c76 0x157e31a81f5078a 0x3b3c31a8e9b17a5)) (q (w 0x6740f9806d045a 0x5d45f9855f04ce 0xf14045902d0c76 0x157e0668a64845b) (w 0x12322d2c67707a1 0x19dc28080eb05ea 0x2634170811f022a 0x3b1c4ca802d110e)))) (q (q (q (w 0x239c06882d505b6 0x66c21282490c76 0x92681686350c76 0x21c416c02d18c1) (w 0x99c0ce8ecf0012 0x40b41168bf30492 0x5d40fa808b078a 0x7d621b883e8117)) (q (w 0x8b644285a11f3d 0x9264f381f5110d 0x45a1e2cda31109 0x29221bc11d05b2) (w 0x1a3455f404d809a 0x23760f48700906b 0x248601f83a3153d 0xf4c1ea869f16c5))) (q (q (w 0x24f63c984e88d3f 0x23da49fc9e7131d 0x241c47688ff16ce 0x2e9437648e191c2) (w 0x90a476c49311d2 0x1e7c29942438446 0x364a299c493196a 0xaac4e3479f800a)) (q (w 0x369a4a6c36506ce 0x3d143874973866e 0x268e182830919e2 0x275e0f3807d0e91) (w 0x17c24f4c0e11dcd 0x16ba224c44908a2 0x1ce24f6c1c90386 0xc7a3dfcf310f7e)))))) (q (q (q (q (q (w 0x146c27c459f8b3e 0x15bc7a444a38946 0x1dbc1728788944f 0x7a43a3860f0dc2) (w 0x412c3604a2b86ea 0x22bc2cb88ac9467 0x220c283876a94a3 0x279c43d8937110e)) (q (w 0x253a49bc2b90cae 0x1e5419c4a5583d2 0x17bc3e68f8894cb 0x24f419c87490cb2) (w 0x12a45d5493d87c2 0x1efe1d687be94db 0x393402483e5140d 0x11242018499091e))) (q (q (w 0x20142cb84530672 0x13a451f87930846 0x3412201c7ed0f5e 0x51c6ea44498712) (w 0x3e620a3c449033a 0x3c3a229c68d12a2 0xfc43b448f8666 0x281e01f890c92a3)) (q (w 0x113410b86ef0855 0x6bc1c088648857 0x70c21585f30b2e 0x1d3411d86e1008e) (w 0xb1c2748a3f09aa 0x1c543c789c28387 0xd8c1458663092e 0x70c0ef85ef03d6)))) (q (q (q (w 0xdb449784e70fe2 0x70e38688850372 0x282c1b184971949 0x165c33389ed03be) (w 0x139c3f884e91282 0x24bc163887f0703 0x21ec44281b906da 0x4d443d870d0386)) (q (w 0xe0444241c38a5a 0x80c104887b035e 0xb1c1b6836703be 0x21c4171892f0372) (w 0xfc4c684d50e9a 0x70c33a841b1c32 0x18f4005898d05c6 0xfc4a8864110e2))) (q (q (w 0x1904559846301ee 0x18e4440846312a2 0x370c56c8882835f 0x13a4151841b147e) (w 0x22245a78675014a 0xb4045888113be 0x3594843887f026a 0x2240ba803f131a)) (q (w 0x118c07b86390c7a 0xcb2045c951035e 0xbfc26a88710606 0x25d400c86410c66) (w 0xfc4c6802d005e 0xcb66f088608387 0x28a215ca6f05fd 0xdb41b38de111c6))))) (q (q (q (q (w 0x2d3c1458a470eae 0x1fc4044864110e2 0xfc4c6863d09ce 0x28a24bc46301ee) (w 0x524743806d1bc2 0x125c2508641169e 0x25d402844978112 0x3a1c1968193005e)) (q (w 0x118c250864110e2 0x6417f41938112 0xd9c196802f12ea 0x25643ab830306da) (w 0x21c45a7828b148e 0x13543bc80890c82 0x263431e84e70fe2 0x2b943ab402f807e))) (q (q (w 0xba2f7c871065a 0x254424b81870326 0x4d4319846301ee 0xbe04581af0c72) (w 0x64e47e838510c9 0x24141908a531b81 0x1f9c37583811206 0xc863a388090ffa)) (q (w 0x21ac48785630d4d 0x9c21543819202 0xc840c9449788e6 0xc0c3db4193858e) (w 0x640c8867e8643 0xc01f82ff01d6 0x137451b811a8ccf 0x137634f8b6307b2)))) (q (q (q (w 0x64426e8c1d1a79 0x2c74196867f0546 0x199c0d980250036 0x118c07b8003007e) (w 0x190424b842f0c7a 0x46a26ec0890c66 0x3eec1ec81910a4a 0x6c6dc86970cfe)) (q (w 0x12840288b1d004a 0x3dc01f8b8b09ba 0x10bc31e863908c6 0xc0c24b86330c82) (w 0xc00281af0112 0xe041ad8192804b 0xa2c52385ef0eae 0x3ac01582fb1eaa))) (q (q (w 0xbc0e1867f0322 0x20243f880250116 0x18cc3a384e710e2 0x106c21783210c82) (w 0xfc4c68303092e 0x118c07b86390016 0x6bc04489510c7a 0x348a012c003000a)) (q (w 0x18cc26a87791f7a 0xfc4c6808b005e 0x140018951004a 0x190423e8870805f) (w 0x13544a880251aca 0x2972012c03f131a 0x18e40128cfb0c5a 0x118c07b802f03f6))))))))) (q (q (q (q (q (q (q (q (w 0xc85140258c66 0x22e01f8e18805f 0xfc4c68755125e 0x46e691830312a2) (w 0x64624b801f0855 0x21ec43f810f10f9 0xfc4c684e70fe2 0x3dc44280250c7a)) (q (w 0xa2c5a5410f88c6 0x18cc31c811b021e 0x46e23180f6821f 0x241c10884c90fd5) (w 0x23945dd892f0d66 0x13543bc831d0d6a 0x209c22787470ffa 0xfc4c68951110e))) (q (q (w 0x1c142408a628327 0x21442a787571b82 0x113c0c9884b10aa 0x1d1c3f38951104e) (w 0x281c012803f131a 0xc7438241939be2 0x64c47d88f7109a 0x21c44a88a071be2)) (q (w 0x16e208dc6330236 0x135c41e41938aa6 0xc4623802b193e 0x29412182830396) (w 0xfc044802d01d6 0x70e31c832c835f 0x6e41b681871cea 0x9341e083030322)))) (q (q (q (w 0x13543bc800312a2 0x6bc0ba898d004a 0x43c044802d0c66 0x6420e5c11b007e) (w 0xd9a0fdc7d71f5a 0x2840fd8227043a 0x6bc0c38ff10396 0x2240168633004a)) (q (w 0x190431e811b021e 0xb404481c28237 0x3ac19980031176 0x4f40c38fe2835f) (w 0x18cc7aa839706ce 0xbec15181af033a 0xb41998e9500a2 0xc00283f901d6))) (q (q (w 0x12840878089004a 0x23645bd413d8236 0x281c23985ef0886 0x3d543f8839711c2) (w 0x263431c863309ce 0x2240018951007e 0x943db813d021e 0x14474b801b1d2a)) (q (w 0x46c2508b1d0516 0x263444d892e804b 0x18cc4a8810f807e 0x281c43880250606) (w 0x96320863d027a 0x22aa08dc80d1111 0x1b7207cc11b01f2 0x93453080890f22))))) (q (q (q (q (w 0x6be86184ea827b 0x105c0e6815b0239 0xccc07583d90af6 0x224407c415b8a46) (w 0x3e20e1c02512a2 0x2f6c0c3813b027a 0x944a8803f0386 0x116c217845710e2)) (q (w 0x27c04540f98a02 0x37a436280f902ea 0x6c01083d308b6 0x36e416a85fb0322) (w 0x3ac17d81bb0c66 0x1904012848f0366 0x56c2a340f98666 0xf6422186c501b2))) (q (q (w 0x1a3c0c880f90a46 0x37e416a85fb166e 0x18e431982fb1b72 0xccc24781bb0366) (w 0x94001800501d6 0xdd40d740d98c82 0x1b3a07cc12110ea 0xd4c45888af04b2)) (q (w 0x6bc45b413b93fe 0x4ee09080f90276 0x1f9c04785091ba1 0x4ec2a3854d0e8e) (w 0x37e416a802f0bf6 0x1b1436085c11bd2 0x21ec4a8803f131a 0x18cc31c8871004a)))) (q (q (q (w 0x2c741458e3701b2 0x22c2017c63d0c82 0x48407c87570c06 0x1afc2218df90a8e) (w 0xa2c00184131d56 0x14a46f48d34811f 0x15341e9808e81f3 0x1afc16a85fb104e)) (q (w 0xbc28080f90826 0xfc4c68e37163a 0x1904438802512a2 0x281c319863d0c72) (w 0x259c458402f81b2 0x24bc3bc8259119a 0x21c2047c98d09aa 0x25440178303021e))) (q (q (w 0x36450386330c82 0x3e612c811a805f 0x3e483a852b1215 0x156c1c18286821f) (w 0x1d5c23f83131ba2 0x22c442188b71462 0xa2c2f1808f021e 0x6cc19882f91c06)) (q (w 0x16840178199037e 0x18e431e8633140e 0x21c40128951007e 0xf62017c0d90c82) (w 0x2884165851d0692 0x22440a80f307ee 0x4002047c02f16b6 0x43e1e083bd049a)))))) (q (q (q (q (q (w 0x30644558837116d 0x410c7ff817106da 0x1d843de817910c6 0xeb4087876f0eee) (w 0x19bc53d84590516 0x67461380710eca 0x35c31c85a1040e 0x140428e86bb0952)) (q (w 0x3cc53a8a2101ee 0xcc4047802f102a 0x118c1818333064e 0xfc4c680050006) (w 0x1c65ad822f0c7a 0x29d417f820505f5 0xbc319863d01e6 0xe5c2b486e8805f))) (q (q (w 0x3a5c7aa8c270c4e 0x2c7440a80f30596 0x942508e9500a2 0x1c401786330c7a) (w 0x25443208871045e 0x3642908814805f 0x1d92017c02f140e 0x2241fb896117b6)) (q (w 0x402a038c175005a 0xfbc293408f864a 0x311c01580d301af 0x3f8c0ce81b30062) (w 0xb40388d65011e 0xfc0ba808b0112 0x1062018c0eb005e 0x281a019c3ef0066)))) (q (q (q (w 0x315c1d440318062 0x184c27e40718dce 0x203432586f28117 0xdb402d85de81b3) (w 0x123426186d28237 0xeec5b287870d06 0x17343a388090ede 0x4ee3a387e70c9e)) (q (w 0x19c209ec6470b71 0x2b9a0adcca11536 0x35120c8c27700da 0x1fe434341af84da) (w 0x122c40241b3991a 0x7541e741bf8aae 0x72e283877a8387 0x7361c689bf06c1))) (q (q (w 0x120a0eacf3f138d 0x15b473f41fb871a 0x195435c8c64840b 0xc6449742078c4a) (w 0x61c420421d84a6 0xf84283822a844f 0x251439682128487 0x84e2b187ed0dea)) (q (w 0x72420586ad0fa5 0xa1e28b87048507 0xbb2165c4510c2d 0x153421642f98622) (w 0xc74286842c8633 0xc86366865e863b 0x198a192c12510b9 0x1c1c3c082930922))))) (q (q (q (q (w 0x18645dc87df0fc2 0x4410a81c70c92 0x8fc3708405008e 0x250426a874d1c46) (w 0x113427387f109d2 0xb22149c5971296 0x12a44cf42c9807e 0xdec2eb4327910a)) (q (w 0xcc633c8558865b 0x60a1b0c03f0a5d 0x6ac20e43818b1e 0x1cdc23383390846) (w 0x11dc23a858f0ea2 0x1af427487af1282 0x6ae1f0848b0926 0xd4219cca391109))) (q (q (w 0xea614b8c4b0462 0x117a1f7c88b1109 0x342c40543f98b22 0x92443c440ba14a) (w 0x1a344bf803f10fe 0x18ec1c783c9084a 0x92631f86350c82 0x105e79889b91189)) (q (w 0x10764dc866914bd 0x105c4f8895d126d 0x7cc7678aa906c6 0x18d454b8ee30492) (w 0xf24364803f0c7e 0x9261c783cd02ea 0x67422486951b51 0x924137826904ca)))) (q (q (q (w 0x9bc0d74249871e 0x18d44e841af8c82 0xf243ec890903fa 0x9241c7803f035e) (w 0x6bc0f98300835f 0x20fa0d7c03f0492 0x2f5c43d905503ba 0x2de42a689c702ea)) (q (w 0x66c10f8d73067e 0xfc18082190792 0x1a3471241dd871e 0xe3c01f89790432) (w 0x221c49f887283e7 0x25ac54f41fd907e 0xe3c01f83cb079a 0x744712421f8336))) (q (q (w 0xe3c01f8b791e62 0x55c44341d1832e 0x2e6c82d893a8493 0x15347d9893a84df) (w 0x6340ba887b0492 0x92619f830304de 0x92433b8c651275 0x926137818d071e)) (q (w 0x63412490831275 0x279c413424984de 0x7446d1854d1be2 0x371c8418273044a) (w 0x92410f8175035e 0x16820e8c38f03ba 0x1a3463e826f8f8e 0xd1c655841d118a))))))) (q (q (q (q (q (q (w 0x74455481970336 0x77412481f306c6 0x51a0e8c03f071e 0x10947a18a390bfe) (w 0xe3c01f868d1b46 0x209a0a3ccab03a2 0x32ac362850120aa 0x37540eb81d30a9a)) (q (w 0x271c0ba81d1033a 0xe3c0a3803f1872 0x3e620f9c69903bb 0x7760f981dd059e) (w 0x2de26d80b701a9 0x375206ac33705c1 0x2dc06a819d211e 0xd941b181d502a2))) (q (q (w 0x7441c781f303ba 0x6bc2fe896e816f 0x51c01f8c3916f2 0x74405b8c37071e) (w 0x1cc0b8818e81ab 0x1c05c82030c3e 0x9e406a858906be 0x67461c89c71baa)) (q (w 0x2dc52f8b79186e 0x6bc1c7803f028e 0x1fa443f40b783a2 0x21cc441888713ce) (w 0x6bc43d8871107e 0x212206ac03f016e 0x3520a3c6950556 0x23ca0a8c8790c66)))) (q (q (q (w 0x1e9c3ae82ed0622 0x21fc0d483e10456 0x35443881d102a2 0x6bc43d80b71be2) (w 0x3560a6883f06c2 0x37c40fe41518c62 0x7441c784250cee 0x18dc01f8151016e)) (q (w 0x63449d40b781aa 0xe3c0e8897f0796 0xd7c3ee40d5816e 0x18bc328819d12de) (w 0x371c06a838f04f6 0x2dc0d781d112fe 0x3f4269803c81ab 0xfac00185751152))) (q (q (w 0x3b5406586231bc2 0x51c16a82a905a6 0x24ec13d8b590362 0x63406a8be7136e) (w 0x41e44bf8dc70796 0xe3c0d781d1016e 0x18cc00b403d807e 0x18c443f40b79226)) (q (w 0x420c1a789ca8197 0x32ac01f819b032e 0x51e1c7896e81ab 0x21f20a8cbd712dd) (w 0x303464741718f66 0x6c62e98884835f 0x1f2a0e8caf10339 0x75624485950cb6))))) (q (q (q (q (w 0x22144de85b51891 0x7ce34a906a83bb 0x22120fec2cf0791 0x32ac82e422b92fa) (w 0x9264e29055131a 0x221213dce1f1109 0x28cc44242ab8cde 0xb563cf8884859f)) (q (w 0x42ba19bd0871089 0x1bca1a3d08d0816 0xd3e44489230b1e 0x20fa1b0c24912bd) (w 0x7ba0bfc82102fe 0x7be0e28297060a 0x3b421f5c08315d1 0x209a03dc81f00f6))) (q (q (w 0x92428b898f147a 0x10766f98886882f 0x2212215c4a91109 0xab444242a7854e) (w 0x10b63368884855b 0x2212221c6570d41 0x1994442444992d2 0xf0612483c088a3)) (q (w 0xae21ddc2490775 0x195c25b42b98cae 0x5e6124817888b3 0x1aca22dc6931109) (w 0x92435744678492 0x120e12486b088fb 0x12d2247c4a71109 0x12bc44244918cae)))) (q (q (q (w 0x129e2568884892f 0x1b62254c6691109 0x92432744ad8492 0x12d612486d4895f) (w 0xaf225bc2490dad 0xac444242bd8cae 0x130e34788848563 0x221215ac2b51109)) (q (w 0x9241de42b38566 0x135e4d78884877b 0x292a26eca671109 0x195c51b450d8cae) (w 0x147632b8a7c8a2f 0x2212292c249104d 0x924236452795d6 0x14a659a888488db))) (q (q (w 0x2f022a7caa51109 0x2f2444245578cae 0x164612487468ab3 0x2ed2246c2490919) (w 0x92426a45b58492 0x16e6124865889ab 0x1fb2273c24909cd 0x92427445cd8492)) (q (w 0x174e124880489d3 0x2212275c24909d5 0x92464b45e39572 0x17ee48988848bdf) (w 0x22122ffcc591109 0x9246274603900e 0x185e67e88848c27 0x221207dc65701f5)))))) (q (q (q (q (q (w 0x92450b461999fe 0x18b64b188848c4f 0x221231dc6571451 0x195c620464f9a2e) (w 0x14d612485348cb3 0x221229bc2490a6d 0x9242b9465b937a 0x199673e88848ae7)) (q (w 0x2212333ce7b1109 0x195c34e466996ae 0x19be74a88848cdb 0x2212338c9571109) (w 0x35c4442467f9836 0x1a3632b8d728d0f 0x2212347c6570e89 0x1f6c44246939892))) (q (q (w 0x1a5e76588848d2b 0x364234ccedb1109 0x3b74442469d8492 0x183e124860e8d3f) (w 0x22120dcc2490371 0x1ce444246a19e62 0x1ab67ae88848d4f 0x2212357cb2d1109)) (q (w 0x92426246b19e4a 0x1ace12486e0898b 0x1e0a35ad01b1109 0x9244f946b98492) (w 0x1b3e12486f08d7f 0x97a369c2490e01 0x9247d8425f8492 0x161e12485868dab)))) (q (q (q (w 0x1d6236bc6571871 0x9243b546d98492 0x1b8632b8bd68dbb 0x33aa375c2490efd) (w 0x9240a046ef8492 0xaee15d88848283 0x1eb2378c2490e85 0x195c3e746f38492)) (q (w 0xca632b83288e03 0x126a386c65714ed 0xc7c442449b8cae 0x5e00b8884863f) (w 0x293a396c2490e91 0x28b444247398492 0x17862f088848e87 0x22121e1c3c31109))) (q (q (w 0x247c442405b80b6 0x1d1e80c88848e8b 0x1c823a4c65717d9 0x9243d147218492) (w 0x221412482b68ea3 0x15fe32b857e856f 0x3d2a3acc24911d1 0x2a9c44247658cae)) (q (w 0x1dde32b89088ed7 0x20723bdc249125d 0x924418477f8492 0x12c632b84b08f03) (w 0x22123c1cf9f1109 0x2704442478f918a 0x1e8e63388848f3f 0x1f922c4c6570b11))))) (q (q (q (q (w 0x9247da47a78492 0x146612485188f5b 0x22123d9c2491295 0x9241ae47b79196) (w 0x3de07b888486bb 0x1a6a1c5c38b1109 0x195c467469b8cae 0x6f632b81bc8f9f)) (q (w 0x2212260c4c11109 0x195c2d142af855e 0x1f4e32b8bee8b47 0x22123ebc6571951) (w 0x1ea444245bd8b7a 0x14fe32b853e8f53 0x2212376c2490dd9 0x195c2d6475f8ebe))) (q (q (w 0xa601488848b5b 0x2212180c6570601 0x195c33a47d9993a 0xeb61d688848ceb) (w 0x22123edc9cf1109 0x20cc44247df929a 0x1cfe124873e8fc3 0x7d23f2c2491289)) (q (w 0x92442941f58492 0xc8e12483228fd3 0x22123f5c249131d 0x92441147ed906a) (w 0x9161228884900b 0x275a403c24911d9 0x46c442480b8492 0x207651388848237)))) (q (q (q (w 0x221210ec2490439 0x92446e445388a6 0x167e2cf88849047 0x100a0adc15b1109) (w 0x92449e44038492 0x1efe3df8884904f 0x22122bcc5791109 0x92409d44a38946)) (q (w 0x43e124810e8277 0x28aa418c65712a9 0x9240d948338492 0x84e12482128367) (w 0x22120dfc249037d 0x924149483594da 0x6ae12481aa8527 0x221205bc0b71109))) (q (q (w 0x195c0a842499992 0x7ce0f9888482a3 0x278a32bd0271109 0x1c642dc4837830e) (w 0x21062158440907b 0x1472421c30b0fc9 0x11b228ec4f9094a 0x165c78e4845852e)) (q (w 0x16443b7484989d2 0x22bc29a88ac9097 0x22044ee8c74909b 0x170c711485390fe) (w 0x121e24384ae90ab 0x22520ccc1990df1 0x1be645788ad20a6 0x6f644b82970379)))))))) (q (q (q (q (q (q (q (w 0x1a2a430d053112d 0x66478848638fea 0x22fc43088c08333 0x21ae14b87e890c3) (w 0xcb2442c3d3217d 0x5f4292432d8ac6 0x225e3d085b89117 0x44404f489b996a)) (q (w 0x231600f80089177 0xeaa465c0c11f01 0xb5c1a243ab8442 0x10564bf8414919b) (w 0x3e02467c97f078d 0xe343ef48d98516 0x97c2b047df8316 0x231c41c8505077e))) (q (q (w 0x14943b7850710da 0x14922b0c17b0b22 0x9d40bd88870a0e 0x23762b6854d04ee) (w 0x38bc470c94109d1 0x235c472c6550b82 0x18cc43d889311f6 0x224e31286310c6a)) (q (w 0x1b94181867702ad 0x272c1d0908302ea 0x21c20abc87b0c4a 0x2396312863511ca) (w 0x18a628386290a49 0x2394432888b117d 0x224c0ab85070c52 0x21ec46e86330c62)))) (q (q (q (w 0x1ce20abc56d0a9a 0x244d08a1b133a 0xd9c0bd813910ee 0x1a541268277140a) (w 0x431c32a8a9b0516 0x199c1f780db017a 0x55c2158ea10d3e 0x66c17189a91b42)) (q (w 0x15a42b68625032e 0x1a5418f854682af 0xc3412881648c53 0x16e43d0887b091a) (w 0x1c1a0b2c87b0a0e 0x5f41de89a300fe 0x22d4509880b13d2 0x235c47d8ed9118e))) (q (q (w 0x1de4171886d1206 0x59426a875d0e9a 0x10ac31a887110f6 0x18bc6d086290912) (w 0xe841b68e610c66 0xb8c7d98c570cee 0x18c431281570dd2 0x8846e58b9e82af)) (q (w 0x55c1d683c50ad2 0xc0c08741578c4a 0x281411186c51052 0x66c23d865504ee) (w 0x13543bc85dd032e 0x18944d48177021f 0x5e20b2c1570dc2 0x1ed42a681650a02))))) (q (q (q (q (w 0x177462a817b0b22 0x1b842b686251352 0x1224499416582ae 0xa5c36c86610242) (w 0x177431a88710df2 0x1f3433b82e30b82 0x18c431785b90fe6 0x1894374836d18ae)) (q (w 0x19540ab81651f66 0x18940b286e90442 0xc5c0be87e482cb 0x23d20bcc8a510b6) (w 0x183c50e88c10b56 0x1c7c0bc829706a2 0x18bc43884d50eba 0xdb437082e30c6a))) (q (q (w 0x59433683a7072e 0x19b20abc63102ae 0xe5c3464165874e 0x141c24641798336) (w 0x94603b86ce82fb 0x221c33b817d10f5 0x373a0bec6250dca 0x65c4e98869006e)) (q (w 0xe9c1d0817b0442 0x5d4312817d02f7 0x5d4312817a82fb 0x1ba4319801682f7) (w 0x5f40bd86250cda 0x166c3d9417b82ae 0x272c17a817a82fb 0x35920bdc2e302ea)))) (q (q (q (w 0x31522b4c17b1956 0x2edc73045ab8bba 0x3864314c6250b56 0x15a60bd8cab0ad2) (w 0x5dc6558625021d 0x43e7308569176e 0x153408785010a49 0x594087c5691cc2)) (q (w 0x5c1f680b682cb 0x14941ae850110f6 0x16443da881d1f4e 0x18940b286e90a9a) (w 0x2de0ab8569074e 0x5c2e08e2f10f5 0x5de3198c5511ae 0x97c1828a55070d))) (q (q (w 0x1eb441c86bf04ae 0x1de43a687cd02ee 0x240c47d84d50b72 0x18d443880b7118e) (w 0x55c10482e30d92 0x1ba408781450ad2 0x18c41d3862502ca 0x1ba205bc0d50c5e)) (q (w 0x32ac31281970dfa 0x2dc0ab83a104ea 0x43e1b986d881ab 0x1fd43ea89890d15) (w 0xc1418487330e2e 0x3934119840282cb 0x18cc31a88a710e2 0x1f941b686e90a9a)))))) (q (q (q (q (q (w 0x22bc45581650ef6 0x189410486c90c8a 0x16e43f987cd0ad2 0x5de0ab84e9147e) (w 0x6a412fc2531ed9 0x19143bd863510e2 0x5942dc87cd0412 0x1b9433b865f051e)) (q (w 0x1b243228177072e 0x1f342b486250412 0x23420bbc5b90fe6 0x1e746fe42758c66) (w 0x1acc1d785dd0d6e 0xc0440381df10f6 0x21c40d4827508c6 0x1b9431a854d0cee))) (q (q (w 0x294447583970dd2 0x189417181770b2e 0x5de0ab862f0d4a 0x230472681df0dad) (w 0x9d431988b884eb 0x229446083970b2e 0xb8c3178177117a 0x3542748a3f0336)) (q (w 0x1f94452417782ae 0x19b40bc831706da 0x5dc43f41798c4a 0x3542b482e302f2) (w 0x219408788be82ef 0x34e40b2410f9de6 0x290418681250c5e 0x1b2432283730f4e)))) (q (q (q (w 0x1c7c3bc85690412 0x16e43f987cd09aa 0x2dc06a8177021e 0x19dc0de417982ae) (w 0x1b641b6862f0dca 0xb8c0bc88bd024a 0x5dc0ab80d50c4a 0x6f62cb886682f3)) (q (w 0x1b9433b862f0245 0x6f40b241238c4a 0xdb43f2862f061a 0x43c0bc885d0246) (w 0xa5c2dc87cd0fe6 0x824364864502ee 0x55c06a80b70ad2 0x48e19288bc821f))) (q (q (w 0x43a092c12511e1 0x494436410f8c62 0x149428082ce824b 0x15347e181659b42) (w 0xc343f24177875a 0xb8c0918177024a 0x35405b856902ae 0x1f92091c34b021e)) (q (w 0x18bc4118551142a 0x3542b4863510e2 0xd2c0b241238246 0x48c1d6854d1f86) (w 0x48e087856905c6 0x1ba441482770df9 0x65c4528d77072e 0x6e2092c6330c4a))))) (q (q (q (q (w 0x179c2ba8b71049a 0x1f920b2c8a90bc6 0x4940b28fb3062e 0x65c17186311b42) (w 0x35405b856902ae 0x5da091c123021e 0xb8c09183c5072e 0x48e08785690c4a)) (q (w 0x18cc00b856110f5 0x111c6e7824d04ee 0x153426c88a90aea 0xdb437486e5078a) (w 0x2dc06a810f0246 0x65c104862502ae 0xbac00982e8816f 0x3563688e188027))) (q (q (w 0x21ec28080db1135 0x9242988e17164a 0xe9401b81751eae 0x124c1568f80821f) (w 0x186c36d87510912 0x15b443e854d021e 0x2edc01b85db10f6 0x15c448681751c32)) (q (w 0x9dc401410f8c66 0x9f444c80a48247 0x18cc0878123033a 0x38644868bb7006e) (w 0x43e003800502ea 0x3340b480bb0829 0x5ec5e390af00e6 0xfc65583a310e6)))) (q (q (q (w 0x1c0ba8571021e 0xf6401b8a6a80e7 0x188c38e40bb84fe 0x43e13f8cab07a6) (w 0x21d428385331f01 0x1f24074887b007a 0x159420a887d01b6 0x2ec06784cd09b2)) (q (w 0x1d44798859211a 0x32ac439817b021e 0x1cc6b28ab1007e 0x15340ba8005000e) (w 0x25fc016811e80e7 0x47c1ce8e82819f 0x134c26d897f078e 0x2ec01b804c824b))) (q (q (w 0x9fc846812507b2 0x5ec0ba8ab1021e 0x359401f88731956 0x1341d188f8809b) (w 0xfc481140bb82ea 0x9c3ae80fd05da 0x36c329841909aa 0x1a242da410f9eae)) (q (w 0x1cd43c287d10fee 0x11d4249848b0356 0x1e5443c87510ffa 0xafc35e86330b22) (w 0x1b241388dc310e2 0x3864200887d0c8a 0x147c43d862f0a02 0x184c3014125921a))))))) (q (q (q (q (w 0x168443f86db10f2 0x49431886550c66 0x18bc28f841310f6 0x15b443e854d0a02) (w 0x243401b812311e6 0x38642b7857107b2 0x252092c175009a 0x18c63d8db3108e)) (q (w 0x55e05380a502c6 0x385c43982f5021d 0x370c4388f75086e 0x324092815704e2) (w 0x386448680370246 0x15c41ec807302ea 0x2d62039c04d0ade 0x21cc0bd88cf1a12))) (q (q (w 0xfc65583a30176 0x136026817500e6 0x36c43d84891d41 0x19dc2368b1f0dda) (w 0xf341e58cd10606 0x21f41d1857102ea 0x21cc2dc87f3052e 0x1ce2b6804d007e)) (q (w 0x5d40c0857d0f61 0x674685893a8177 0x6c4490410f8676 0x7cc57c83cd021e) (w 0xe8c0ba887500e6 0x12a45cb4073809a 0x6bc180851f0262 0x2ec4e3821f1552)))) (w 0x33440e982db033a 0x1cc01e83cd0796 0xe8c01f804d02ea 0x1ce2b7857107b2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(9,767611684168065468537604784168),(11,995415378846400626),(14,69521389070625237620080840),(18,963884132261617799),(20,896319142465953906),(23,136903090692231),(24,113811735502881),(25,8560262141533687586951),(28,72845750544066088493457553),(29,126456119214201),(30,139102583791803),(31,1581239),(38,139104395960353),(39,544759510679549847462585991314),(40,1121499123901980838),(45,846779546564911218),(50,12618608887587232473170),(51,616559730283776518244101374091),(52,58337054090517623562469515),(56,76473561092630749182853276),(57,9335106465118825979937),(60,1585403414450536473),(61,69520835506133846053937167),(64,2877773149089082458118),(69,69521204589650608743833750),(71,55315034689386229911437448),(72,9150666037730405482528),(73,117659959230615),(89,1035949424760234190),(91,139104395567159),(93,7121289988149624414241),(99,64987511238522682488291475),(100,139104932995244),(101,1974374),(103,534848433988481306033139097735),(106,12147884065),(107,74961407666921881160179847),(108,4612194975767178207264),(120,12766200854575686836250),(123,102816619053134),(124,9297667955645594591264),(125,9187460451637516640371),(137,128657490829387),(141,76169078846690581281251389),(145,8892109854235006476424),(148,109412029908202684592807978),(149,2139948428184489377798),(157,2535600816102105108162437013962792),(158,4612231017211802493020),(159,5111711971772808855189187672096916),(160,1117024664419754118),(163,76473192036149335736828076),(164,9298280512273448853676),(165,105565331071033),(166,1581110),(168,5132046387552089907998960790126707),(173,614085060385566118166249226354),(174,6973661979718022447240),(179,309519165923766780676683456544),(184,104580717454789898616406075),(190,13060808273374600577066),(191,83572547919905),(193,1558296054712582170),(200,8892109852585470599310),(201,563016481593196635),(202,222104838832168),(204,5132066196407472253557909258289267),(210,13208413748962376736809),(214,864793943195303969),(217,2535598340524442603861469882122289),(218,12765664863547799822362),(219,1135043460170186784),(220,35738154827808),(223,4612167953621134778447),(225,869295894494969993),(229,12987070844371237863453),(230,7121285483449277431961),(231,8080597252170094690443),(232,7121271973750913630353),(234,97863179329587),(237,1558296054712647754),(238,9335174026259458310258),(246,13355924648406880313355),(247,52174531574125303540517569615538561070),(249,9335133493863415980146),(250,7896026202250874249295),(253,1085473625619013777),(254,869298094323687600),(258,1139531115805499549),(259,76473745654644879362752685),(261,136349642924089),(265,37781330209929661776109594),(270,292759817054060569),(275,544759208005242478348265988236),(277,1139547609016713330),(278,626472924144785604036578148466),(288,1139516820207960209),(289,12618117938602933084182),(290,1017931725836279922),(291,64080595431817482507239564),(293,4787223137138912663617736597930120),(296,644071375254192175),(303,487304290122605574295806762269036482232358),(305,8080624277618901082254),(307,98967926202513),(309,224308761436232),(311,16108044515),(317,9298276030114096889970),(320,1540278906820018198),(321,4132543599405718667321),(322,981886983751221391),(323,4464621008333490618393),(324,8634112159971199967296),(326,11585118260682304167978),(329,2515303550009019421672902249234470),(335,36272091640008663909163026),(338,8117432186925086769185),(339,100617462112370),(341,134155586650226),(343,6936818045460558168178),(344,102816619585650),(345,100617327632498),(346,102816350888050),(347,563012631691485213),(348,819754100241612915),(349,1017933924591100018),(350,837769598262722675),(356,626472622282310626644432740504),(357,4575283480916958478376),(362,8486470661086043594866),(366,121508719665298),(376,1540279456911474710),(378,136352328237113),(379,56825306493165181198278796),(380,11437526291493953937430),(384,9334894774494520754291),(396,76469022621574281231269920),(398,76472675203001115532853273),(399,124255217016946),(400,111830250518345513156714546),(401,13873068562588793446456),(403,777500097263769103972054827067),(404,981902925864427635),(405,1558295504352788506),(406,563016481592795165),(408,4612231017211802509372),(411,105563317084184),(412,9335174026812032729202),(419,1121502420825997345),(420,986402131606552718),(422,60487216347533177735584826015986638892),(423,9298240005707405942817),(427,1121502421430042769),(428,869295894763405457),(430,1585333595462623264),(432,11806425149670160793647),(448,1558295503815581722),(451,37478951172067865624117276),(453,9187518983037898793074),(468,6369444173129812637842476311650351),(469,9298023808194401697969),(470,1139547609687761010),(477,1441187618913452080),(478,1441187618913452064),(479,1441187618913386528),(480,1441187618644951072),(481,990912328974811250),(482,1139547610761625714),(488,563013732679901276),(494,1139531116678127770),(495,5132053817007227000730447018033308),(497,103375480398456633684475911),(501,61057211016662830317445259),(503,1017933926738837618),(506,1040450275608486038),(508,563016481592770593),(509,562985690770702365),(513,34760565381073707878440974),(517,1121502420826038417),(518,9150553451042148909206),(519,1049465170840576134),(523,9334899244551123501081),(526,16644243545),(530,9335151511563211866284),(533,120410953375858),(534,134155586912370),(539,7969808679346279465096),(542,1053963273782313099),(543,15533194368767754649647),(544,8634062630277010899082),(545,1135041810500321395),(548,842271545871089778),(549,128652525052010),(552,134705409843314),(553,76473745564587181741637746),(554,198465338834984),(556,981901281160478835),(557,139104664330354),(559,563016481593032760),(563,1693419988130136120),(566,30790016974870),(574,1693419988130267224),(577,1693419988130267192),(579,7464223873909382567510261274902572),(582,66528238829624),(583,120410819158130),(584,963886882650996851),(587,120410684416114),(589,8080637788417044865139),(590,34458149440711615975153682),(591,846853145309220564801958363154),(592,1121499123834757255),(593,968391028141899890),(595,118211661160562),(596,134704335839346),(598,1711436585126035516),(599,1657386792527921200),(600,569518312498392242719450267763),(602,1711436585663037500),(603,1711436585662906428),(604,113806366138407),(608,842273745968218226),(609,136905641074802),(610,931043344219167655751412285492),(611,1116998272919207993),(618,432),(619,9187451427393482580082),(622,986406529451376754),(627,416),(628,424),(629,32438948806682),(630,846853145309220565352855535686),(633,1540278906014588953),(637,1932092074401251350),(642,224306345467980),(645,62476251402708055010567876863376916520),(646,1103499570611110003),(648,224306345377817),(650,96718677800160054364004384),(651,1117027412326383731),(652,463919145969901590),(654,623997043992364815143595565171),(657,136903761952921),(658,6174736416),(659,8670811988389457387634),(660,1139547610761887858),(661,562985691509047338),(663,117659959230487),(664,64986551913254707258335368),(666,517972787932479526),(667,63779392733266),(668,35737819283481),(671,8634112159971267207218),(673,8117553796211801292946),(679,842273746773524594),(683,8043753311868605218931),(684,1139534964968824946),(686,224306613780509),(687,56826413324833400894414988),(691,66196547657538609962229900),(697,292766414593589277),(699,8855473083357954695207),(700,986407080079573106),(703,623997044287575774020696080499),(704,1121523865061097589),(705,8154447284910385840270),(706,96718529974000387191210001),(707,34760565381070958293868591),(708,1103481976277581939),(712,413),(713,544999334170386520),(716,61479310120983581885907971940762877992),(719,1058472916428152946),(721,8707921661414691922035),(722,1103450635766685788),(724,8043712773423704948874),(725,9187564045973415370897),(726,1103501769634365555),(732,420),(733,792721505079328783),(734,70730241089731879131857010),(742,428),(745,481935743771099215),(747,563016481593065532),(749,64987289796530653948436616),(751,1135009371148263485),(752,8634067138824910782578),(754,12618036865563303231567),(756,1117024664621359281),(759,7707625170669437038695704552898632),(765,986407080079966322),(767,9335174018015335997554),(768,130305953980587),(775,481918149437308975),(777,4243215057748501389391),(778,72542670448848202592682128),(779,124259378307186),(780,1058472920589443186),(784,4612194960923368480800),(787,19647258394225192691040270),(788,9335174030107010637969),(790,68312389450507019835555954),(797,569508639874179046496250413171),(807,1121520564580032626),(811,1121515066619011186),(812,134705007009907),(813,1139547610090455154),(818,986407080079450226),(819,1099002568590942322),(820,9335038899576925937778),(821,68725651472416),(822,9335169526508390031475),(823,842274297670066290),(824,846779546565165170),(825,918831641232777354),(826,8080637785666051260531),(831,842274297670320242),(835,623996741834566266351730892914),(837,921139219441970303187357696050),(838,9335169523759611019379),(839,41210814522697957942349660049203658799),(840,869294244153655329),(841,1139547610493157490),(842,8338874179505261527154),(843,986406527370879090),(844,986406526230118514),(845,1135043461982658675),(846,409871001766641678),(848,1139547609687883890),(849,1139531116342124698),(851,1139547609419415666),(854,9335174000970690699378),(855,1121520564311597170),(856,8338910223695174844530),(857,26391433527334),(858,968374537346556018),(860,1116992767508578336),(862,3506368),(867,9187577545777181294761),(869,508942495779250208),(871,463901001410535438),(873,32989308600346),(874,23878683284360327426474001),(875,6936818044912748806259),(876,517946946456313882),(878,37481165033591828967522336),(879,235),(880,1139543209829310579),(885,66527433523256),(886,63779392602162),(887,14020088505352482938909),(888,19647258394225192691089440),(889,66196141802109452939427862),(890,68725382578205),(891,986402131270672523),(892,7261682063565781206096727329161263),(893,544997684231733304),(895,8855473096552094556231),(896,9335169526510470668403),(897,11806425149670160719904),(898,4464621020978478514208),(899,213856219643910),(900,544971292731113504),(901,35738087718941),(902,569518312461471699435135221875),(903,213308745809960),(904,34456525915544702910005266),(905,222652312666118),(906,224851335921670),(907,224853617901608),(908,3449143),(909,76471457997153916479946886),(911,3547451),(912,50583642456090),(913,100615582834826),(914,534854175943384603354314457224),(916,8634098644228005576842),(917,990912328639144093),(918,463901001343385614),(919,216057524879400),(920,1892558),(921,220455571390504),(923,3187043),(925,162181455118376),(926,164380478373928),(927,8855220860884947009568),(928,164378196393990),(929,68312278770055771986509938),(930,6936818045460960821362),(931,9335174026808475754610),(932,851280397144834163),(933,4464621008333423632416),(934,3547439),(935,3186995),(936,1053962173397303378),(937,168776242905094),(938,1080969473349263407),(939,508942496047685664),(940,517964540790104090),(941,1616823056242884630),(942,3547447),(943,842273745229897842),(944,3383611),(945,3416379),(946,1044962120431878259),(947,707150362641645626),(948,14020088512500852293692),(949,842273747041992818),(950,11437499272096353927190),(952,37783101309038718284587040),(953,118761685672083),(954,1950085030084952078),(955,6936818046562150465651),(956,3547457),(957,35737886392352),(958,72544183090809514660061227),(959,1072111387911702669827462397966),(960,1072075721242671580855396352014),(961,76473745587107379573063794),(962,222656742391880),(963,224306009833544),(964,11806479192865622130736),(965,131956832059494),(966,118761685377159),(967,1139547610090717298),(968,544759209075239204665674637457),(969,3481935),(971,9335038905077034336289),(972,3187027),(973,68725584363552),(975,1139547610493419634),(976,3449175),(977,76473745654662473360932978),(978,3514711),(979,11806208973589243494429),(980,9187464955233519591538),(981,3416411),(983,3514715),(985,58830449360938),(987,132503701987442),(988,267427390608980068933149515790),(989,1892465),(990,3514721),(991,1139547609688113266),(992,6369300608055669179713394143805487),(993,126455515504777),(995,1966311),(997,124258908258418),(998,3449191),(999,9187460449436949430387),(1001,6899902032168378056819),(1003,981904029939548275),(1004,1121520566325100658),(1005,1139531664957284466),(1006,1139540460647653546),(1007,7121285471904203939954),(1008,70729097265501268822294642),(1010,35738154893344),(1012,481917599077490714),(1013,544999332492271641),(1014,1139547609419292786),(1015,1040449725315375251),(1016,3416435),(1017,3449203),(1021,65289927079803932852248712),(1023,66496823744058005491163275),(1024,968390482010407111),(1026,15054128499941211496480),(1029,3800385095994014294027),(1030,562985691509030944),(1031,891425033308082321392344514600),(1032,8486470663288824971398),(1033,55616491349509745386070151),(1034,972895730905047175),(1035,8855486620552029077654),(1036,117657945956491),(1037,36573880323514957748928556),(1038,1139527816330846322),(1039,8486322008206566809616),(1041,481918149437284378),(1042,7969961829223347151000),(1043,32342566095827116572925966),(1045,6494042131851751071879),(1046,435807185773817442327222927495),(1047,9150553435097082110009),(1048,950359589014364275),(1049,37782879758955350617096239),(1050,986406525491798130),(1051,542279700448223087761007190156),(1053,869298093518168209),(1054,311),(1056,70730241089747271422132338),(1057,292766964819165209),(1058,517946396499173398),(1060,517973337956999210),(1061,321),(1062,70730646787462470421659686),(1065,109416420787241579843117103),(1066,108203325485551235583762470),(1071,869287097596584081),(1072,7261682063566002567025611843829807),(1073,990463861641951598581708652594),(1077,4243233054552609906714),(1079,1974318),(1090,136354006147224),(1094,6826056503580221866120),(1095,1139531114798792861),(1096,1080959577744744497),(1099,343),(1113,8634062628076712550547),(1117,65590129361329886120231052),(1122,83022926962826),(1125,1098993768202395762),(1126,9150449855604658192552),(1130,1080899648723738656),(1132,134154512384051),(1133,8486470650642897944723),(1135,105561505374267),(1136,359),(1137,8633859946850014077069),(1139,9335174029561348718773),(1143,131954281414720),(1145,139104395559032),(1158,12886147105),(1160,113812741644303),(1162,747786514375157185341655736334),(1163,136355549659256),(1164,8855274888140710928435),(1165,75264635318065312367788238),(1166,75264635367604908268863694),(1169,131957099831405),(1170,299615645461891771489036132384),(1171,119311441690777),(1172,1080969475833340078),(1173,13872496542763753201752),(1174,11437765008663691845682),(1176,231),(1178,1974350),(1180,139104932995253),(1181,1966224),(1184,3481959),(1185,986403781007851659),(1187,1121502422705283248),(1188,66800715464475091397607563),(1191,11142297321521979711530),(1192,1499200),(1193,1121515067424448672),(1196,11806425149669892284448),(1197,1925326),(1202,11142315338119512449038),(1203,11806479192865622130720),(1206,11437526296992653131814),(1207,8633923006042299809964),(1208,1135043461982617785),(1209,1121502422638174368),(1211,34456525915544702910005271),(1212,139104596893867),(1213,1121523864993988761),(1215,106115288629401),(1216,34456636623030742931537938),(1217,1558295503815794717),(1218,277330306866150151540777033775),(1219,103914385932352),(1221,1085473625417785504),(1224,120407060603014),(1225,8117432186374928293921),(1226,102814874558598),(1227,59847953079089831810809991),(1228,1139531116141191322),(1229,3481903),(1232,118210990121095),(1233,960732746783178471124440047654),(1234,113812339245120),(1235,1040432131183337622),(1236,139103053766856),(1237,3416445),(1238,1121530462063755417),(1240,1121496924475826326),(1241,869297544769192109),(1242,869298644347756697),(1243,1139516821147631770),(1245,1139544861982433421),(1251,869298094256513184),(1252,1085473624679514269),(1254,74960522101592658541912216),(1258,856711332602670283501880361034),(1260,8486340029205837258813),(1261,13208413754460270542886),(1262,128650578813027),(1264,3408064),(1266,118211795427475),(1268,11437373171306787553299),(1269,842274297670213779),(1270,1612345298024603689),(1271,6125438744705404038538038238920710),(1274,7084342435913606955041),(1275,6494024117452704669832),(1276,64987400504012844940984455),(1277,8486484158686758821927),(1278,7969898772231695442056),(1280,1139531116342493384),(1281,102816753819802),(1284,1918659564040838266886),(1285,32340684347767820887670790),(1286,102814740209692),(1287,1693419988129865753),(1288,138555109056627),(1289,11142315338119445266446),(1292,9298145413631751454874),(1295,13208332681418425950255),(1297,1711436585663037469),(1298,11142342363015744405542),(1303,9187460452737296728210),(1306,986406529451647123),(1309,139102986403957),(1311,3481963),(1313,109416420237789229218226223),(1314,32644945066126123295170586),(1316,3416427),(1318,8634062628076712738963),(1320,8634112156672665083962),(1322,91277847448039477437923375),(1323,186372858675272),(1324,1612416766616289350),(1325,65289410557456870878118033),(1327,1139544860908855483),(1330,1932087675817869326),(1332,7084252354570109820987),(1333,7121235930108675588232),(1337,134704738697353),(1344,9187577558973267247304),(1347,31131758528153741401669642),(1348,1914056233065988110),(1350,6826088033726422458510),(1351,8486326530506415587462),(1352,106115221422129),(1354,7121280982050149761170),(1355,1859759),(1356,17833685210871661313736710),(1359,74960522106096258303393944),(1360,9335151499467107565724),(1365,106115221528736),(1367,76472638732920062094139546),(1368,10470162465),(1369,783705505234690097),(1375,136905573990569),(1378,120410617782426),(1384,68725584314442),(1385,8634067138824709456076),(1386,11806479192865420607517),(1388,13356005721448725102666),(1391,27506272503542194532073478),(1392,1558314196654440474),(1401,5903665248452677296264),(1403,1035925232752582790),(1409,100616656593031),(1411,869297544769020057),(1412,1139516820946133145),(1415,118761685926023),(1417,106114684551225),(1420,8486475169637500305608),(1422,8486331036855090659496),(1438,1121530461929537689),(1439,986403780672577675),(1440,869297544366366874),(1441,1040450275608510671),(1444,96718234826095207838384153),(1447,8633918497494601515146),(1452,132504104632497),(1453,1695888),(1457,9335151511563212128460),(1458,1842040971433844776),(1462,195164521971718),(1468,1139540462862344379),(1473,106115489857593),(1474,136902151184556),(1478,1139544860908806301),(1485,1085473625619144864),(1491,106115489857585),(1493,118211594018951),(1495,103915929870504),(1496,34457559077345613054541842),(1499,139103053611165),(1500,37480832969660159670714408),(1502,114852565094406983399596124),(1506,1085473625686147217),(1517,7564079388915934544008),(1518,118207567044679),(1523,1139516821147566234),(1533,63475173277808086433841299),(1538,132506721845357),(1545,1666466566462398514),(1548,11585037196439035723823),(1551,121510733349021),(1552,1139544862318362829),(1555,136903762043084),(1557,1121502421899804825),(1560,11806479192865622065184),(1571,65288746528717261354746001),(1573,11437499272096421175334),(1574,139100905865373),(1581,1396214294534086694),(1586,1139544862318100653),(1590,819738705199775883),(1594,13355929156955920621615),(1595,9335174029561080512725),(1596,932325396946477190),(1597,113809252556943),(1600,13651153627726985224245),(1602,76473708738656327737770163),(1603,64383048328715367900954771),(1607,1139516821147631786),(1608,6368958884011645846577117779017768),(1612,121510599155912),(1616,851282596369686674),(1621,139104932995265),(1626,12618090910408166268950),(1638,1950089428668301334),(1641,106115490054193),(1645,37783396502006285545832488),(1649,32038674276311596202786826),(1650,113261912399926),(1655,11806479223652350337056),(1656,1747432393037717551),(1659,1819489987075645487),(1660,102816485294234),(1661,1139531114798727325),(1664,981904030141407378),(1667,869298094323531929),(1668,106115020071065),(1672,106115557032093),(1673,8117414157133615882380),(1678,103366643761299),(1680,544755278406032920444406988938),(1681,1695790),(1682,1695856),(1684,8744666513181148037259),(1691,108208048433055081740124230),(1693,1049465171377447046),(1695,1035947225669755014),(1698,16107815056),(1699,113259361722383),(1700,1687665),(1705,7563957791726800871560),(1706,131955221332032),(1708,1966159),(1709,1966286),(1714,12886179873),(1718,113262180835386),(1728,995415378779332754),(1729,9335151508261589835914),(1740,8633913996085943459883),(1742,1711436585662898236),(1744,1974499),(1747,869297544769216672),(1752,7969961829223346929810),(1753,96217066512527),(1756,9187577558973266985127),(1757,990912328102027403),(1758,1058466873409249419),(1761,132503232192657),(1763,1139516821147680944),(1764,179773641162792),(1768,50583440990233),(1772,1687696),(1774,981896331680506002),(1776,1053939631262097546),(1780,128106997809320),(1782,136349643120727),(1788,134704335896755),(1790,8597218685024632193230),(1791,131955221004312),(1795,106113677860977),(1799,1121502422637977753),(1800,9664208929),(1804,12886081569),(1805,106114214731921),(1806,14020088508102268911676),(1809,13208386729564038815782),(1814,126457662332999),(1815,108202698242195238399959087),(1816,1925198),(1819,101167351849095),(1822,126457662546022),(1831,1966315),(1838,968375087236792473),(1842,106113677795356),(1856,12953559227),(1858,54408155911279365730738318),(1872,995413729243398294),(1875,1925166),(1879,118209782145048),(1881,131951059410991),(1889,1892458),(1898,1139544861982597307),(1904,869298093987987513),(1908,8855301948225745174700),(1911,594269253716565678909459382412),(1912,869298093920878737),(1921,222659493994568),(1926,747805852612901954708832616486),(1936,1892398),(1943,842273747645841542),(1947,891425031574052344718489354278),(1949,11437526291494759424041),(1955,950361788171845811),(1960,8892109854235006476430),(1963,139104060121269),(1967,9335174029561348661427),(1971,33798608172834084745915700856586253414964740284426),(1974,7261399777570449922909246547361830),(1980,16913219677),(1984,134154512908402),(1988,108202661326189092844003375),(2003,9335137985368885264541),(2005,824257699399278727),(2009,1139543211641364653),(2015,25390246441301327309316143),(2017,139104933027954),(2031,42041642805387480893062433446441369740),(2035,39880734559233546583228197735198982283),(2036,846779545893945483),(2038,76472675437228434505547921),(2039,7637672708777528352904),(2041,6235720156976579199116),(2045,6309507128873035325576),(2046,4612104892779514535976),(2049,66498483964537087903039633),(2050,720655664368648241),(2051,9187564034979037544632),(2052,75263159371343042257780872),(2057,9187564034427402395801),(2068,13872496536164938293303),(2070,103916399558813),(2074,1121530463137374361),(2078,1139540462795194525),(2080,60754426100887966954143883),(2083,707145415577936006),(2084,435803256654173686345998860422),(2086,1824007880823758854),(2087,113813011087375),(2089,108203104088588605979025455),(2091,93698613726899766747914287),(2093,869297544030847121),(2096,106113677860943),(2099,1085473625686311072),(2102,869298093987930257),(2104,71334740848004539675189385),(2106,8855491099955487432747),(2107,869295894427836569),(2109,9334921790594391212185),(2110,869293696008650897),(2116,131954348662941),(2118,10470228001),(2128,1135039061318402141),(2131,869295894964707473),(2135,10201727009),(2145,9298212957725321977899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573160 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bea087c639002d 0x1d1c5c241258a0e 0x43c43d8125110e 0x15b40ba83cb0606) (w 0x220c31b887f0746 0x3bc406a80ba821f 0x2ee1d1817510e2 0x1d740d48b831895)) (q (w 0x21fa0abc17509aa 0x21d444181570f76 0x271c2fe8f5682af 0x2ec0ab83cb0eee) (w 0x1340ba8073021e 0x1ce1d1803f10e6 0xf2c0e982d90339 0x1cc48640bb879a))) (q (q (w 0x2f434c4073a11a 0x43e31683ef063e 0x28a0abc67711b1 0x145a0b1c82b208e) (w 0x2e415c41658d76 0x2e61b2816d05a6 0xef20bbc31108bd 0x13ec2e64179861a)) (q (w 0x60642583ba82f7 0x6ae2ef8a691191 0x38740d7c9ab09cd 0x6f630588488363) (w 0x386210fc20f03e1 0xbc6f6424998f2 0x12ca13ac0090e46 0x10e436087cf0986)))) (q (q (q (w 0x14041ed808508e6 0x16e43d082f10502 0xccc5ad887b0912 0x3ac06d803b110e) (w 0xbc2156c0bf0e46 0x206413a82cf912e 0x2fc24480db055a 0x141c167427590f6)) (q (w 0x18f413a42ad910e 0xb4e31e8a8084eb 0xb4c443820b050d 0x243475788771106) (w 0xf5426780ef007e 0xa1e319827509e2 0x222435382f30cb5 0x168432088710ee2))) (q (q (w 0xfc43b863d0282 0x22043198883102a 0x17422c876b10ea 0x243421c843b00be) (w 0x2414380ef007e 0x9d405f84f1102a 0xb4e0428472850f 0x13d4004828716b6)) (q (w 0x2fc13a84f1102a 0x22c436588a484eb 0x14c02e816a850f 0xb660c387fe80bb) (w 0x6ae0d585df1149 0x160c2a4842f1a41 0xe8c4a9827a85d7 0x2c1c1e58615152a))))) (q (q (q (q (w 0x34c08181050922 0x98c17542f3817e 0x386455880d505e6 0x18cc32080030126) (w 0x7c01386390b42 0x9d431e80bf01fa 0x33c774426382ea 0x132c26880cf823e)) (q (w 0xb3e28082ce85d7 0x21ec24480db019e 0x3f4049801902ea 0x75c01942f3817e) (w 0x3440828033833a 0x88c17583d905e6 0x27c052842f0ce6 0x24c0ba826308e6))) (q (q (w 0x7c01380190006 0x190431980bf01fa 0x344019426384ea 0x10bc339822307b2) (w 0x414239809f014a 0x64013800309a2 0x88c0674033803e 0xcc167809f014a)) (q (w 0x24c43d848901b6 0x2fc07e801f0032 0x6613a86330c82 0xce43d84890559) (w 0x162c46083d11191 0x2d3c0d588830eae 0x19dc28684a903ba 0x1e9417880330d82)))) (q (q (q (w 0x122423985410b9a 0x18cc31c800310f6 0x41c0c3864110e2 0x36c00c818d0212) (w 0x3f400f80270126 0x2d6c1318275017e 0x7c1eb85a88033 0x9c00c80030966)) (q (w 0x6613a80bf01fa 0x231200fc18902d5 0x6427a8473017e 0x9c169893a804f) (w 0x9e00c84f50c66 0xa5c0ef87d310e9 0x1fcc52486630bee 0x21fc2dc84e713ba))) (q (q (w 0x150431e88731102 0x122421580270836 0x18e400c8275017e 0x3de41e88888804f) (w 0x1b0435386770067 0xc0c18888870f9e 0x20fc43881a905da 0x36c00480ed0c82)) (q (w 0x1d7444084f1017e 0x9d4439887f09aa 0x24e31c8019004e 0x76c2aa8b0910b1) (w 0x52c18184730836 0x122432d88870646 0x16443fe85a110fa 0x220c01985cd0f5e)))))) (q (q (q (q (q (w 0x12e417740339102 0x36c01980a58516 0x21fc26a875d09ea 0x3d431c802710e6) (w 0x9d444180930006 0xaaa019c019017e 0x19dc43980db014a 0x13543ae85a10066)) (q (w 0xce31c827510fe 0x31ec4388eb30d9d 0x221a052c077011a 0x21542e083030d86) (w 0x21c40d4905305da 0x29401985ad0c82 0x2fc06d88830126 0x13543ae888109e2))) (q (q (w 0x21cc43f85b90f9a 0x18e400c802704ea 0x359200cc63d0c66 0x23ba013c17500ba) (w 0x14c12340338e7e 0x14e04282d30862 0x220c43b82f50d95 0x24e29d8d8080bb)) (q (w 0x18205fc2570ae5 0x18c0c387df1fce 0x1ae443b40cf8262 0x36c4067893a820f) (w 0x1d0c58787cb0892 0x12142bb40cf8b42 0x76e3598109903e 0x2d0c31c8641019d)))) (q (q (q (w 0x6427b847108de 0x1f4c0ef81da819f 0x645a180cf0262 0x76e32088710eaa) (w 0x213411c876d1b31 0x1d540ed81090447 0x1d342dc871901b6 0xf6c067800909aa)) (q (w 0x2c3c320887109ee 0x42600c8b430c72 0x484347854d0e41 0x86417b86d702e6) (w 0x217c77789290442 0xd41268de912f6 0x3fbc05181010216 0x24ec0318db1030e))) (q (q (w 0x33c00483ed08e2 0x2c3c320887109ee 0x76e00c8b430c72 0x1a3c00784990101) (w 0x86436b89150446 0x25ec77789290442 0xd41268de910be 0x61c7f780a30216)) (q (w 0x36c04b80631b62 0x16e438c83ed08e2 0x2402084d50e9a 0x21c427b83db019e) (w 0x2d0c31c8b0f0c82 0x76e0ed84630032 0x6a411141098212 0x1c64759887f10e6))))) (q (q (q (q (w 0x88e26a874d0b72 0xae411181310399 0x76c0848db11a12 0x21c41ed80cf0012) (w 0x190431c84f7161e 0x33e00c8b4301b6 0x42621c81330a95 0x21cc43a81a90ed9)) (q (w 0x76e2dc871910fe 0x64084803f019d 0xfc00180fd0c66 0x18f40ed815a819f) (w 0xfc0b4801f071a 0x7e03588710312 0x18e40ed85a10d29 0x249c00f81310c7a))) (q (q (w 0x21c406781050a42 0x3f406d80190c82 0x7e01f800301ea 0x351402a806b013d) (w 0x29aa02ac9270312 0x6746a280cf84f2 0x1540b4839b073e 0x414086892700d6)) (q (w 0xc07a818901fa 0x70a02ac01f007e 0xc07a810b0312 0x116400b40fd807e) (w 0x42c07e9076820b 0x3f601f800301ea 0x3f408f806912fd 0xfc00180f50312)))) (q (q (q (w 0x624555406980aa 0x1ac4a4816e81fb 0x42641d8d4480d7 0x40c00f80fd033a) (w 0xc07a806901a2 0x7c6a240fd807e 0x34440b080cf0207 0x3d4034810101fa)) (q (w 0x47a034c03f0006 0x34440a9897f0386 0x40a067c189073e 0x1a4067810910be) (w 0xc07a801f00aa 0xcec4c5401f807e 0x25fa034c18900ab 0x1a603490771392))) (q (q (w 0xc07a8189003e 0x15ac082401f807e 0x1ec3ba40cf87ae 0xbe203dc6b309aa) (w 0x122411540fd81be 0x11b43d2828b05e2 0xef206fc0df0b9a 0x84c1fd410396ca)) (q (w 0x10e42188a2e820b 0x47e2778d3e8213 0x56e5a1801907e9 0x62660f812f02d9) (w 0xdd44b381ef1861 0x76e1068ce28387 0x3f0c3df8c21184d 0x84e2bd8ad283df))))))) (q (q (q (q (q (q (w 0x1f920f7c01703dd 0x76404e895102fe 0x674181832f03a6 0xe544ca875f0cde) (w 0xdb40a781550722 0xc44443409d8ce2 0x13fc1f682d4829f 0x12946434155894e)) (q (w 0x1e603c883e82ff 0x76627c84d30819 0x4ea111c47f0bdd 0x94c5dc413b88fe) (w 0x1c1a11cc21504b2 0x324203fc07f00fa 0x1c7c1df83bd038a 0x1f542e841c58ef2))) (q (q (w 0x98e0748ea084af 0x1c6a07ec1a901f9 0xaae0038005025a 0x31a156c0e909f1) (w 0x333426a42cf894e 0x27604e876a85d7 0x55e246815708d9 0x7a0b2c2db02c9)) (q (w 0xfc54f401f800e 0xbc601f89cc85b7 0x1d5a0a8c38f02a1 0xa9c03887c10356) (w 0x18e4547828b1bf2 0x220c27387630c7a 0x9d423180f70006 0xfc0998d650a7a)))) (q (q (q (w 0x1c6319864110e2 0x208443a80bf10b1 0x2fe4388d6510ee 0x384448682492081) (w 0xc0ba8d650dee 0x86410042f3800e 0x104403086410142 0x21431c82d300c6)) (q (w 0x36e417f42018872 0x37e43bd83030282 0x18f43208ab3151e 0xbcc31982750006) (w 0x152c100803f12a2 0x80623180f70872 0x3dc01f808d017d 0x26ec030408d88c6))) (q (q (w 0xa9c1ef89791a52 0x18f43208a8f1bf2 0x3dc01f80030c72 0x10e42a5827508c6) (w 0x21404640bf8c66 0xf4c100857b017e 0x10e42a4854b091e 0x430c0b3844a811b)) (q (w 0x214448862720ea 0x10e42a4854d00ee 0x18f41ff40bf90e2 0x6ac31c80bf08e6) (w 0x23433486f70c82 0x137423180f70006 0x10e44a882f30c66 0x2354438408d807e))))) (q (q (q (q (w 0x50205fc6330c82 0x18f42d0857b0f1e 0xf4c1ea86390c66 0x1c09985430006) (w 0x118c07b808d00e2 0x22dc0b388ae8403 0x242a0b3c8a51162 0x202425b88c90e06)) (q (w 0x59c1a987610ede 0x10b43e586770516 0x19042d0863310e2 0x15346b281210c72) (w 0x28040d580070a86 0xfc03884390402 0x234099846301ee 0x6ac05f40718c7a))) (q (q (w 0x208c4d2408d807e 0x21c404688a5007e 0x48401f81ab0c82 0x18ea046c03f1aca) (w 0x1c001854b0032 0x18f405fc0710872 0x236320808d02cf 0x190431e8133017d)) (q (w 0x3864019408d811a 0x7dc0a481408067 0xc019836d06ce 0x15fc0a04033807e) (w 0xcc16983ed023e 0x18f400c8003151e 0x10e42a48b3f0c66 0x1c4046849b0272)))) (q (q (q (w 0x309c0a040338c82 0x2abc31e863309fa 0x2cfc4cc83dd0032 0x10e4001849b0272) (w 0x59c019c03300e2 0x216412c870a80e3 0x18cc441887710ea 0xfc43880710266)) (q (w 0x1bca019c6410066 0x1c94038c52f1bda 0x34fc69d84110f3e 0x15242b6854b099a) (w 0x240a046c67510f6 0x227c46088af0a2a 0x34fc23940bf920a 0x59e297817a8293))) (q (q (w 0x47c2bf8bbd110d 0xb4c44488831102 0xc2a689a90c7a 0x164440489430872) (w 0x152431c8b5b0c66 0xfb433a41ab8872 0x10e400381ab05a6 0x3fbc50c41ab96b6)) (q (w 0xc1ff841107a6 0x6ac169863d09ba 0x59a100c43916b6 0x8042bd887b030e) (w 0xf6c2a480330912 0x137400183ff07a6 0x152c24782d30c7a 0x59e21c8b5b0356)))))) (q (q (q (q (q (w 0x23402e818d00e1 0x23626e83ff10f6 0x2340ba87252119 0x10440b3856d0f3e) (w 0x52416983ff1a76 0x152431e8019091e 0x18cc0d584dd0a96 0x10e4003800316b6)) (q (w 0x23632088710066 0x18cc43980a510fd 0x23431e8033000e 0xf9c006849e811b) (w 0x21ec3878a990f32 0xa5410887a504aa 0x1cb4359810f0586 0x21ac27588230b9a))) (q (q (w 0x21d444181e90352 0x14b4439888110fe 0x10431c86330b42 0x48432088710066) (w 0xce31e808d0272 0x2f6a020c42b0a8d 0x2f744ed408d805a 0x1d6c4ed40a58df6)) (q (w 0x17ec2bc83db01b6 0x59e4708e228293 0xac433782af05f5 0xe0c18d870e8357) (w 0x1dbc67781b90ef6 0x109c0f642018b22 0xd44024835283db 0x1e7c3f688168093)))) (q (q (q (w 0x95660284ac8433 0x58a13ac3412011 0x36cc6b2890d02ea 0xa4c42441639c32) (w 0xabe2c68758854f 0x1732082c3850209 0x2282161c3e114ca 0x3bc10542f39232)) (q (w 0xbe64bd883e85ef 0xbee076802d086d 0x58a18bc5d7110d 0x28ec3f5416384e2) (w 0x117c444898700e6 0x21cc188908d0762 0x18642f04073807e 0x24b420681d910fe))) (q (q (w 0x55c145882501b6 0x1d74439842b1f02 0x2f146ad415789aa 0x55a0ecd0af02ea) (w 0x9520abc03f0c6a 0x19dc2e081571ef2 0x1fac3758d5b1012 0x261c68882790b22)) (q (w 0x1cc0ec836d0746 0x4234443841d0622 0xfc43983b1215e 0x55e37d8d2480e7) (w 0xc4420e863d10fe 0xfc4398073110e 0x1ce41f8175068e 0xe6c03180bb02d1))))) (q (q (q (q (w 0x3b400f80088177 0xb740b0822683b3 0x76408a8153023a 0x20ec01a833b0a62) (w 0x4560ba807304f2 0x454688906d00e5 0x586076881282a7 0x58400481310175)) (q (w 0x5d483e833501a2 0x1cc0a98273022a 0x67415481cc8177 0x45403980bb025a) (w 0xc7a05dc15304e6 0x5c31e86390b42 0x15c406082e10d36 0x249c0c48d1302d2))) (q (q (w 0x46401b809b0a42 0x26e06880e90a62 0x18e42d0811f0d29 0x146c00b863d00a6) (w 0xaf434d82e08313 0x147c0998bb70312 0x4640b481730a42 0x26c004801f00c6)) (q (w 0xfc19a80d102c2 0x5d403980bb033a 0x34440a98273022a 0x14040a4401f822a) (w 0x6a415b86fb10fa 0xdec0d88ec310fe 0xbb204dc56307f2 0x2960d480a501b6)))) (q (q (q (w 0x3684438809b1105 0xadc43e810f152e 0xcb442c887510e6 0x90482d888910ea) (w 0xcec19f819d110e 0x1cc01f81750606 0x1a6204dc01f10b2 0x3e0465080c101d2)) (q (w 0x21f425b842b0cee 0xdb42c882b71012 0x26c0ba83588177 0x4540ba81d0822b) (w 0xcb405d409b8136 0x216443a88870ac6 0x26b44448073007e 0x26c19a839d05be))) (q (q (w 0xcd41e5801f00e6 0x369c0ba80730136 0x1cc0ba809b066a 0x26e0398691003f) (w 0xf3c1e689b51561 0x2d6400f807302ea 0x7c49d40738136 0x129c465401f80e6)) (q (w 0x3864046892680e7 0x7c0ba83c3121a 0x2432046c8350cca 0x19940468c1f0a3e) (w 0x307a046c01f1aca 0x7c4868d651342 0x2454047819c8137 0x11e4441862f04fa)))))))) (q (q (q (q (q (q (q (w 0x8c01080ed0eca 0x2eac2a08461044a 0x22443c84d50e9a 0x21c4388135011a) (w 0x26c04f8077049a 0x3594493806f014e 0x3864486802d02ea 0x194c2f4408d803e)) (q (w 0x2eac2a08461011a 0x27c05385210136 0x5d46b2892700de 0x7c70c890d005a) (w 0x67413e8d58811b 0x20dc0b780d10442 0x29c0448879011a 0x5d4493806f013e))) (q (q (w 0x38640168d650136 0x2eba046c01f121a 0x26e053816f03a6 0xf640ce83f313f9) (w 0x27a05dc06f00da 0x34c05d81158f1a 0x23417d8117023a 0x359470c80ed005a)) (q (w 0x23600f8175121a 0x38640ba802d0229 0x45600f890d003e 0x2ea0a4c01f1219) (w 0xbec08e811701a6 0x5240768e19005a 0x359400f8175022a 0x23340b940bb803e)))) (q (q (q (w 0x674068808f02c2 0x1484076812304fa 0x1bc0ba802d014e 0x2ec70c8d65124e) (w 0x26c71b40ed803e 0x14001875f0286 0x27c04380a71252 0x38646b2806f02ea)) (q (w 0x25945c688748137 0x11843a682250c56 0x220422284d508a2 0x94443f86370b7e) (w 0x3b42f4809b10e6 0xc5d58329019e 0x1dc290808d000a 0x29c12680230042))) (q (q (w 0x27c044808710e2 0x249c0378175005a 0x2ec00f8e191aca 0xcc2011c01f121a) (w 0x4cc440816f06da 0x35940ba80631b7a 0x4bc2a240879c32 0x36ec00440898956)) (q (w 0x7c6b280230112 0x2594761887e8113 0x21c403b824d0d9e 0x5d40b1809f014e) (w 0x3594011800900c6 0x7c70c890d006e 0x21d426a874d1ab2 0x48c0a0408d90f2))))) (q (q (q (q (w 0x4740ce83f10666 0x3bc0478c4709fa 0x249c0ba808d10e6 0x243460f80370ad6) (w 0x2404480331c32 0x23600f8d650046 0x33460f892714b5 0x2242b5808d01d2)) (q (w 0x7c70c8d65121a 0x4bc3cb88888113 0x23600f8d650956 0x16421980d3048d) (w 0x242b68063004e 0x8c0ba808d1112 0x7c70c8d65121a 0x3441d5408d8112))) (q (q (w 0x26e03182d902de 0x1642198567048d 0x3594486817500c6 0x176a05dc01f1c32) (w 0x33e2b58c1f006e 0x33c0b682d1027d 0x2406684ab018e 0x243401181750176)) (q (w 0x1b2400f8e191aca 0x3594044808d1322 0x8f2044c023003e 0x23626a874d200a) (w 0x386205dc5210f7d 0x1dcc54740c7803e 0x33c0528872819f 0x46418186331106)))) (q (q (q (w 0x5d412480e9019a 0x13543ae8d650046 0x21fc44385b90f9a 0x13e2076c871003e) (w 0x6a46258115894e 0x33c08c88730606 0x8c0ba80e9019a 0xec43940cf90e2)) (q (w 0x28c440824d14aa 0x33c00480630c72 0x1d74320887101da 0x8c0ba84d50e9a) (w 0x221c43a8d65018e 0xbfa067c01f10fe 0x2154439819f01de 0xc0c33b842d20a6))) (q (q (w 0x1f342e186fb1256 0x168443888830ffa 0x18cc2c885b91102 0x140443f86390c82) (w 0x2842076c0cf110e 0x165c0b58537176e 0x220406684a70186 0x47c02986390012)) (q (w 0xf6403780ed0912 0x146c28f8d6510fe 0x8c00f8175019e 0x31e00f890d018e) (w 0x21ba067c8831a92 0x18bc440812903d2 0x21fc4f08a4910fa 0x7c43a80cf10f2)))))) (q (q (q (q (q (w 0xb52067c0c70112 0x18746ac40ed81d2 0x60208bc43508c2 0xec3c882f5049a) (w 0xcac43b836d0242 0x45c440842313aa 0x1ebc0118175124e 0x386403188870b9a)) (q (w 0x3fb404d4117803e 0x10dc0e98285033a 0x104408e80a7013e 0x122408b84fd07fa) (w 0x21f400b81751022 0x2403188790112 0x8c063814901da 0x7c70c80cf1aca))) (q (q (w 0x1dc3678870822f 0x29c04f824d04ce 0x4fe03180d10202 0x21f42448f790e41) (w 0x50c0868b188287 0x27c01a8037189a 0x5ac0b98121050a 0x45c0778873027e)) (q (w 0x386443f800900c6 0x7c6b2802302ea 0x33c0768089002e 0x220a063c0c70292) (w 0x3d444448a810b4a 0xd401b819d176e 0x21431c8fef1102 0x38646b2890d02ea)))) (q (q (q (w 0x3a408a40858a9a 0x5c32b80850012 0x7c48685210046 0x2edc319857e810b) (w 0x24342908d6501f6 0x21ca067c085003e 0x36c0778303108a 0x176c207870d0d8a)) (q (w 0x2cc1e980370aae 0x8c04280cf003a 0x24342908e191aca 0x25ea00ec01f02ea) (w 0x211418187cf1bfa 0x1c3406d80ef10e6 0x12c2042c5210046 0x3344f2881114b6))) (q (q (w 0x3594011808501d2 0x7c48685211c32 0xf640619002810b 0x3a406689e509f2) (w 0x16b41ed8d368167 0xeaa067c4f909fa 0x26b402782df189a 0x1f34067810b0202)) (q (w 0x220401a85970b72 0x18c31c8fef0146 0x3ec05980090492 0x38646b28023010a) (w 0x74486852110fe 0x31c00f817510ea 0x41c41ec40858112 0x5cc6ee822501a6))))) (q (q (q (q (w 0xdc1d5809b033a 0x18c7f780a3006a 0x24340ba80090492 0x2ca067ce191aca) (w 0x28a076c0e902aa 0x13c16c83ab050a 0x4fc439404f80c6 0x26a07dc17501de)) (q (w 0x1044053809f050a 0x13c07d84fd07fa 0x3b400480cf00c6 0x7404287bf0cae) (w 0x38646b280890046 0x2434290887f10ea 0x76063801f02ea 0x220430385b70a39))) (q (q (w 0x2544d383450ba6 0x6741d5821b0146 0x30c062816905ae 0x13f408c80350912) (w 0x8c0ba87fb09f2 0x3340748007003a 0x7c43c808910fa 0x21646f85d6809f)) (q (w 0x5c0278521110e 0x1bc22e84570c7a 0x2edc1ec88751112 0x744f28089003e) (w 0x147c52d404f8a9a 0x17c425f849c8187 0x1ebc52481830656 0x118430485cd13c2)))) (q (q (q (w 0x167c44084450846 0x48405480070b4e 0x2222054c87910fa 0x269c0c980951fbe) (w 0x182411486d910e6 0x7c1b6802302ea 0x17343d78380818b 0x2a406284610836)) (q (w 0x1fbc43a887d110e 0x5cc29081210182 0x13c03780b302d6 0x5d426f80c307b2) (w 0x3a40038089003e 0x3864066801d13ca 0x13e00f8d65003e 0x2a600e815b0e61))) (q (q (w 0x2ce522827110e1 0xd405381d30239 0x5cc14288ba8187 0x38646b28175054a) (w 0x22240428016818b 0x3142a68bb70c7a 0x22443a851f003a 0x240318521110e)) (q (w 0x38646b28023009e 0x2222042c01f0152 0x35942a68bb70ed2 0x182430f8a42818b) (w 0x31423087910136 0x5d44f08a491356 0x38646b2806310ea 0x182412687b88137))))))) (q (q (q (q (q (q (w 0x18dc23087911102 0x21e4438809b002e 0x92402c8083050a 0x21f443a801d00ee) (w 0x146c28f83d90112 0x240318521110e 0x38646b28023009e 0x2141b6801f0152)) (q (w 0x1824059862a8107 0x220409084610846 0x5c31b82d9004e 0x38646b2806310fa) (w 0x64a059c01f10f2 0x9c23040c58c12 0x9e70c8d6500c6 0x56431f809b10e1))) (q (q (w 0x2cc06280271932 0x4441108c4d1112 0x27c0518879006a 0x2141b680830c7a) (w 0x241ec888700c6 0x359470c887510fa 0x2a428d851f0a42 0x8c00f8175009e)) (q (w 0x7c486801d0112 0xdc02c8af2803b 0x2b141318c1f0012 0x4d4215804109ba) (w 0x3594486802302ea 0x9e00e801f1c32 0x18e4031801702dd 0x13e00e81750262)))) (q (q (q (w 0x112409680cd059d 0x243400e80230012 0x30a041c01f1aca 0x232042c87f027e) (w 0x21c403b887f0352 0x5d41f580610c6e 0x22670c8d6500c6 0xd40448059013d)) (q (w 0x13c1ca8391033a 0x18c013890d02ea 0x149c43981ff1c32 0x7c6b280830262) (w 0xfc443f404f803a 0x249c1ec86cf0496 0x29c230824d03ae 0x21c404e887302ea))) (q (q (w 0x264c069807707d6 0xe541c8819d006a 0x1841248017054a 0x4c401380070046) (w 0x746b2808300c6 0x18ac00f8e19121a 0xa941cc8395009e 0x8c0308249002e)) (q (w 0x18c0988027000e 0x359400e8e190106 0x9f4053404f803e 0xe440ce8035009e) (w 0x92400b82a5072a 0x2434011817500c2 0x740988007004e 0x38646b2808300c6))))) (q (q (q (q (w 0xe440b4404f803e 0x3fcc0ce406181a2 0x18c03081f700ae 0x359404181311c32) (w 0x5d400e801f121a 0x34c40080528113 0x5bc0b4806b002e 0x1647f9819d072a)) (q (w 0x18c0308089009e 0x5d401380830262 0x38646b2890d003a 0x4c47f44027803e) (w 0x1b41ca855f0012 0x243400e802302ea 0x13e00f8e191aca 0x354a029c3670039))) (q (q (w 0x31443e405984fa 0xcc444081cf0b46 0x249c44380591106 0x9c0ba851f0a42) (w 0x13c0ce80350262 0x22241b68e19121a 0x7c6b2801d0732 0x18240d784b480d7)) (q (w 0x19e419888810b46 0x1b455f888680db 0xd402c8883004e 0x3864027819d121a) (w 0x16600f81751aca 0x162036c0ef188d 0x9c44483d70886 0x110c069899280b3)))) (q (q (q (w 0x35941cc890d0cb2 0x9d42a683168107 0x243401a81751326 0xfc404240899c32) (w 0x22406983d910e6 0x1ac02c888900da 0x674029836d0732 0x18470c8027009e)) (q (w 0x744868d650262 0x21f2036c01f02ea 0x9c04385d70aa6 0x1b1a042c01f1106) (w 0xe404288870682 0x34c16e83d900da 0x1ac02c80830112 0x14c1b683991112))) (q (q (w 0x67400380271c32 0x24346b2813100c2 0x13c0ba801d003e 0x1840ce80351ff6) (w 0x243400e81750262 0x13c00f8e191aca 0xd44468530804f 0x240968061033a)) (q (w 0x740118175004e 0x7c70c8d65121a 0xaa40bf4027809e 0x296c01a83d9033a) (w 0x176c09680e9019a 0x18c0378009124e 0x359470c804f004e 0x8c00f8175121a)))))) (q (q (q (q (q (w 0xc2c175401d803a 0xc0c4bd8dfe803f 0x9e30f85288047 0x6542c782110959) (w 0x11fc66d8785095e 0xc1c23e84810d06 0x26ac3f387fd061e 0x141c27385910dd6)) (q (w 0x7841728350806b 0x1e0403f870f1346 0xee41848305076a 0x4429a40398e9a) (w 0x17644d4400f801e 0x2962008c7bf0f3e 0x484078404f8b2a 0xbbc14581d480a7))) (q (q (w 0x149202cc1a91f12 0x123c3ec40618632 0x21e4309887c80c7 0x13b2035c87b10fe) (w 0x113c2ad847714ae 0x1b62dc85250f42 0x2b62041c54d0a49 0x1c14441408588d6)) (q (w 0x21e43b888705ea 0x2267bc80d91111 0x26e44382f50249 0x70a04fccf10401) (w 0x139c3b185910ede 0x3de41ba81b08147 0x2fea053c8771112 0x125c15980e7025e)))) (q (q (q (w 0x1cec00940a98012 0x2ce12781c48027 0x8f2061cb6d0b39 0x1e1a062c23f0efa) (w 0x15342eb40c78a1e 0x1354059880c819f 0x141c0ad887a8167 0x144440240d18a02)) (q (w 0x11d4189871701a7 0xdbc130801281b3 0x2a1a009c17906e2 0x37241f440e78536) (w 0xc343a5801281d3 0x23dc44e82970e12 0x16e438c85910ede 0x79430885f28027))) (q (q (w 0x1fe41a6868a81db 0xdbc1b887170fc6 0x59a07dc5b90fe6 0x1dec07d81c70382) (w 0xb2a080c5970fca 0x3cc01d410d842e 0x1c5c3fc84c481e7 0x45621e80088223)) (q (w 0xf0208bc3830371 0x5c05d411984c2 0x46618481188177 0x9e0138c270f7d) (w 0x73a008c5ff0021 0x17fc48e412d8266 0x246a097c42b1f86 0x4c62158fc30bfe))))) (q (q (q (q (w 0x2cf2099c52b11f9 0x3540ce413f8986 0xf3c134826d04ca 0x3b8417640d582ea) (w 0x50e52a81a9049a 0x52614883770c1d 0x1c820a9c1bd054d 0x154c240842115be)) (q (w 0x5562e687af15c2 0xa3c0a983e71415 0xbbc42685c70532 0x225445681a90df2) (w 0x16e43e68719115e 0x56658982ec82a7 0x2ac0adc00d0101 0x1cb412681590086))) (q (q (w 0x21c40f481a914aa 0x118c04b88750c82 0x1d34055c87f1102 0x18f431c84d50eba) (w 0x221c283815682b3 0x21ec29783c7067e 0x50c087824d05ce 0xfc43f85a114aa)) (q (w 0x21d426a875d0e9a 0x21fc5d38a5482af 0x21d4411836d0c7a 0x348c44084d50e9a) (w 0xc820acc63902b2 0x58643f88530b2e 0x26652a80990e59 0xa4c50f416390fe)))) (q (q (q (w 0x21fc42985970352 0x139c52485b90f9a 0x7a40b1416783d2 0x1d3449d863110ea) (w 0x2620b1c82109aa 0x348c49d80cb03d2 0x21d441086391102 0x21cc0ac84d50e9a)) (q (w 0x32e6ad8099807e 0x283c42c8069107d 0x1ff44438a11065a 0x32a034c8890b22) (w 0x12ac15641598c5e 0x1b240b3886e82d3 0x1a6440887500d2 0x18d443881611831))) (q (q (w 0x32ac43a8889052e 0x1c7c3f98a4900d2 0x220426a85b909ce 0x1a606581590c62) (w 0xa5c307816102cd 0x139c52485b90fe6 0x5ea0b5c63102c3 0x27a406180e300b2)) (q (w 0x6a41f08f891016 0x1f3426a875d0bd6 0x15483d40c38b72 0x21e4443887f03ea) (w 0x43c0b7ccab007e 0x18c42d080b7007e 0x1f6c1d1906682e7 0x5bc4c1801710b2))))))))) (q (q (q (q (q (q (q (q (w 0x21d443c887d0226 0x5cc2e687af0c62 0x195c5ac4173816e 0x141c41f88871856) (w 0x38b403684f30a02 0x18c42d0810f10f6 0x1e9443c803f0a5a 0xd74443417f8b9a)) (q (w 0x49c4108bb10816 0x3c4203847b097a 0x3de43cd81710ea2 0x1ef423a817f10fa) (w 0x21e444485cd0f5e 0x564065817310ea 0x5f2034c0690132 0x3c0c23283e10f8a))) (q (q (w 0x11dc283835d00da 0x1b204cc5cd0f7a 0x1a40a6406d8f36 0x32e844885880d3) (w 0x2204691863d02cd 0x49e31c86c910ea 0x32c0a6c5630ddd 0x202409388891246)) (q (w 0x18e403488750b22 0x49e305814c8197 0x348a065c0cb1ab5 0x10740c68d5b02c6) (w 0x32c03486c90dba 0x221c72788831102 0x49c732414d90fe 0x534093c8891276)))) (q (q (q (w 0x21d444185911012 0x1f1c727888100d2 0x21d40938882829b 0x196c7a3878e824f) (w 0xfc0f9826f02b3 0x32e065814d1c9e 0x49a087c10f10f5 0x1a406585911012)) (q (w 0x18bc065ce4f1102 0x221c20e8176824f 0x18cc065414d907e 0x21e4830806882c7) (w 0x5ac193417382c6 0x1554438836d10fa 0x62c42c8635082e 0x11ec2a686771042))) (q (q (w 0x20fc03c81f5141e 0x2dc65588f302e6 0x22040658069007e 0x1ef443c887f10ea) (w 0x1ff426a871f0b9a 0x5ae09381630b22 0x5c20b9c16110dd 0x1bd42b18509021e)) (q (w 0x11ec410818b10b2 0x2224830883f02e6 0x21e42e687af02d6 0x32c034803f10ea) (w 0x49c0b185a11102 0x287a034c0cb0c62 0x170c42840cb8dfe 0x8bc101410f81fa))))) (q (q (q (q (w 0x2561178094824f 0x2c720b1c22f0c85 0x8bc46d416b845e 0x5de1178af682e7) (w 0x2d3a0bec22f0f85 0x8bc471417f845e 0x626117896e8307 0x37820c9c22f1499)) (q (w 0x8bc3f041af845e 0x22e117808a8383 0x51a0a8c22f02a1 0x3544384147845e) (w 0x70e00e887a81ab 0x29520e2c0c31c61 0xc0c06ac0d51522 0x21fc0ba8883024a))) (q (q (w 0x70c26a874d1102 0x221c43a86df00d2 0x2dc319816e839b 0x1a40e6801d02ea) (w 0x73e31981cc82df 0x8541bc826b0959 0x17242e58a090e2a 0x2954717880b051a)) (q (w 0x2bc071886f03d2 0x73c43c80650486 0x220443f816f1112 0x1c7c3a685911012) (w 0x16e43e687a109aa 0x221c28388750dbe 0x1960e680690386 0x1fa41aa836d02ad)))) (q (q (q (w 0x1c7c3ae874d0156 0x21d40b081e909aa 0x7cc0ac40ab9102 0x56c0a14157807e) (w 0x38742fa836d008e 0x55c4448f790c16 0x27a4759825b0156 0x7a452a81611426)) (q (w 0x5d42318d230352 0x20242d0888110fe 0x13543ae874d0b22 0x21d436f84e71492) (w 0x220c03280690386 0x2ae31988831a92 0x13cc41f833f01a9 0x1e8403280ab1c5a))) (q (q (w 0x220426a85b90e9a 0x5d443a887f0dbe 0x21cc49880690386 0xb340ca4065807e) (w 0x5e423f878504ba 0x144c1e081190906 0x1dbc3fe81c30a1e 0x21dc2c881250df6)) (q (w 0xbd444185c300ca 0x194443887f05c6 0x3552055c62f00d3 0xdbc08840d580ca) (w 0x1f943fe826104ba 0x44618685910e12 0x37f2092c9e90071 0x50e36286c11826)))))) (q (q (q (q (q (w 0x9e0138131002d 0x27ba098c1210a91 0x6a417789e901c6 0x253c02281da82af) (w 0x16620b0c8ad0d9e 0x58414b837102ae 0x1d5c08c86cb058e 0x1d342c8876f04b2)) (q (w 0x16e43f984d50eba 0xc0c3568aa082af 0x3f0c3ab86cb06da 0xc0c22986a082df) (w 0x5e63ab86cb06da 0x8c2e0810d095d 0x9642c887e70d92 0x55c43d4023858e))) (q (q (w 0x1d5c08c86cb0046 0x1dbc36486a51692 0x50a011c0d50b22 0x38c383410d8a42) (w 0x43443d89e90287 0x202c181830b10a2 0xbcc62582ef1346 0x23dc458857711a6)) (q (w 0x1d3417180d50046 0x16e43f984d50eba 0x22fc06188b88047 0xf12061c065114a) (w 0x1d5c0bc836d0c3e 0x32e06588f6821b 0x9c43d80c3021a 0x18e401183390b2a)))) (q (q (q (w 0x16e43e685eb05c6 0x21fa011c0ab1d4e 0x2b43a040c3a0ae 0x114006820d03e2) (w 0x253c62582e905da 0x1662086c1a90d9e 0xdc4625836f0342 0xd8408688ad052e)) (q (w 0x7842cc41cd84b2 0x37c19b41cf86a2 0x1a4c28085230606 0xd8206fc1c30f3e) (w 0x1c3a086c259021a 0x27a40f082ef0286 0xc241828d6d052e 0x1b3c4a78045021a))) (q (q (w 0x50e12c85eb0352 0xed41848305039d 0x50c4568297039a 0x1b2405586a50bd6) (w 0x49462541438386 0x50c458857711a6 0x16443b782e301aa 0x135438f875d0e9a)) (q (w 0x70c75385b90fe6 0x21e2092c6390046 0x70c2dc87cd1f12 0xb8c19c85951c7a) (w 0xce42ca80cb0156 0x8c0e18639024a 0xb8c75385b90f9a 0xc140b040238156))))) (q (q (q (q (w 0xa1c12c87570232 0x1dbc03288a51162 0x2ae26a874d0b22 0x27a4177800d0e0d) (w 0x166438781a90d9e 0xc14024835103c2 0x9640e683b50612 0x1602006c2970386)) (q (w 0x12242d886ed0b82 0x36c27e84f907b6 0x1f3426a875d05de 0x19443b40cb8b72) (w 0x4940518888824b 0x28e43a80230bd6 0x49407cc0f91105 0x17ac05180ab0046))) (q (q (w 0x21ec29080ca8147 0x55c42b81a90157 0x18845a4830311fa 0x16443b786a50d96) (w 0xe406a40cb852e 0x6a431c89e910f2 0x70c43f88750186 0x135438f875d0146)) (q (w 0x12438340399d4e 0x268c17789e901c6 0x21d407c88768093 0x8e01180651d4e) (w 0x21d2051c64b0365 0x70c01c887f038a 0xbb2011cea70046 0x4fc8034039815a)))) (q (q (q (w 0x18bc01140c38a46 0xea43c440238c6e 0xdd43bc875d0e3e 0x50e12c84ae81ab) (w 0x356a0b0c52102d1 0xa6443141699a46 0x3c0d9ca0b0e66 0xc140628a25041a)) (q (w 0x6a42e185c70e06 0x22bc45288b1050e 0x1944568a510df2 0x1d342c8876f05c6) (w 0x16e43f987cd09aa 0x31d20e2c1690046 0xa244308a550c92 0xb8c45f88c31182))) (q (q (w 0x6a418180aa839f 0x23d40e6884f02ae 0x1d742c8876f11fe 0x7140e787f3052e) (w 0x1f342738a4902d2 0x8c26a874d0b72 0x2d2448186a500ca 0x16443b788ff0e96)) (q (w 0x29240b481c5039e 0x1d342dc87cd09ce 0x2ae032802309aa 0x6a452a83b31895) (w 0x27ea0abc2970c1e 0x69c304904d207a 0x4645128487032a 0x4c4ec82590d96))))))) (q (q (q (q (q (q (w 0xdbc1b8815711ee 0x7a4435860f06da 0x71414b81cf0156 0x1f9c3b782e300ca) (w 0x13543ae874d0b22 0x139c52485b90f9a 0x4e36481690046 0x1d3403281cf1149)) (q (w 0x29242dc87cd09aa 0x2ae0b4802309ce 0x282c33182c50a6d 0x38c0708a2509ca) (w 0x54c0d48a1f0b8e 0x294437c88af1162 0x13543a682e3115a 0x8c2dc87f30f9a))) (q (q (w 0x43208cc0ab02d2 0x23fc47a800d061a 0x1d743a685910ede 0x16e43f984d50e3e) (w 0x1b2405581690046 0x3600981c30232 0x464006815710fd 0x1d743a680130386)) (q (w 0x36055816909aa 0x11ac03b8473114d 0x2b6406283db0836 0x22c445b81a9143e) (w 0x1d344568a51115e 0x29242dc87cd09aa 0x2ac0b4802309ce 0x32c05f4013801a)))) (q (q (q (w 0x1dbc171806511fe 0x2ac0b480230b22 0x4ca05fc013001a 0x31614b81e902ae) (w 0xdd40d480490385 0x241447a80bf01aa 0x340098297018a 0x1d7438f81690156)) (q (w 0x18f401184d50e9a 0x21d2006c8831a92 0x334248401381f2 0x15b4351816d09a2) (w 0x196c7af81588093 0x2ae006802305c6 0x20247fe85ef0cd5 0x1644240847f0612))) (q (q (w 0x182c3a586cb0eae 0xe1c1048424817f 0x37a062c36d0d92 0x1a845db85710bb2) (w 0x32e7e19035189a 0x21fc44385c30221 0x34364887510ee 0x206a066c88300ca)) (q (w 0x26c43f40d58992 0x33403282e30386 0x3446ad409b9106 0x26c0328087110e) (w 0x3c8404d408785c6 0x166c3238c74819b 0xdbc1b8870f0e6e 0xbd481483610b9e))))) (q (q (q (q (w 0x70c1718877110e 0x29242c887fd0ede 0x19443a80cd09ce 0x2204006809b0b4e) (w 0x21e4418023010e 0x21c055863d0b41 0x1a2043cd5b0046 0x2222034cd5b0c7a)) (q (w 0x1a94051409b810e 0x1f941828883101a 0x26c006806906ea 0xd3a006c875024a) (w 0x4940118875010e 0x1a6437800d801a 0x21d4364863102cd 0x1a4011800d1102))) (q (q (w 0x1cb40c385ba810f 0x3e9c43f841d006e 0x21c40e863100c2 0x208442c836d049a) (w 0x16143d387e50ef6 0x221c17182f5024a 0x16443b7887503d2 0x19400680691102)) (q (w 0x4c408940378046 0x17d441188790836 0x1b9c304836d0c66 0x141c24686770dc6) (w 0xbd401b81c3009a 0x21d40f4888705c6 0x1a444089e11492 0xde0118065001a)))) (q (q (q (w 0x284a043c50700c1 0x33c414a82e500fe 0x13543a681b90c1e 0x11542ea409b860a) (w 0x78c127894e8147 0x33609781ee8157 0x34068c0b70191 0x2dc4794037806e)) (q (w 0xdfc129897681bf 0xef43bd82e905da 0x13543ae85910ede 0x44601b888881f3) (w 0x18cc440809b10f1 0x259c1ba800d00d2 0x8c2c8876f0222 0x56a04dc12510ea))) (q (q (w 0x33c402182ed00fe 0x1cb441183b9052a 0x20cc295828d0352 0x222443f809706ea) (w 0x135438f875d1c32 0x49443a806903d2 0x8c01b80651102 0x71c35940238136)) (q (w 0xde18781a10dd6 0x32021cb6504ad 0x21d2006c0230c62 0x19444188770112) (w 0x1a600c82188047 0x21ca03fc0310075 0x12ec06b4089801a 0x61c3c3802b023a)))))) (q (q (q (q (q (w 0x120401680eb13f2 0x183403b81411276 0x216438b819f12ca 0x1acc3f3874d0286) (w 0xdc4181820b0636 0x13542e1857306de 0x1d5c36581e90b22 0x220443b887f04b2)) (q (w 0x194441888710ea 0xae04486391a46 0x224015807f110d 0x2162015c63d0c66) (w 0x214c1b98609207a 0x1d5c524836d10ea 0x348c31c806513c2 0x49400981251106))) (q (q (w 0x10a47b340139a46 0xb1c1b881a30fe2 0x6e435989e10f66 0x220412c81e90ef6) (w 0x220c43f89dd10fa 0x194364812510ea 0x348c31c802b0d4a 0x4c011407f8026)) (q (w 0x185c63b401380fe 0x47c08482d28047 0xbc3c780190432 0x2401987831276) (w 0x222432d80230566 0x21dc44188810ee2 0x1942d0801310ea 0x18e40158089005e)))) (q (q (q (w 0x1efa009c63d1a46 0x8aa03fcd011b02 0xcc00482b3092e 0x6f44414097805e) (w 0x18e443a888103d2 0x1e0a04dc8891a46 0x2a2011c0970046 0x26a04bc90d0066)) (q (w 0x2434199887f0332 0x7a4359819f0112 0xac00988751102 0x21dc44182590c72) (w 0x26e31e8d2300ca 0x742d08023014d 0x359404b88811106 0x22404d863d005e))) (q (q (w 0x18e403280130056 0x2ca009c63310ea 0x4c6ad402386ea 0xbe29a88808057) (w 0x2260be817713e9 0x5f404480770119 0x1f2a044c175033e 0x140424486c5009e)) (q (w 0xbf406d851902f6 0x13e274894107c2 0x3eaa046c0651c31 0xb4075808f0246) (w 0x21cc443802b0076 0x18c4015402d801a 0x352016c02d011f 0x1bac127836f08ea))))) (q (q (q (q (w 0x1dec3f28525091a 0x107404bc86f110e 0x21e443a802b10fe 0x21dc016820b0026) (w 0xb6015863100ca 0x21d4015809710fd 0x21dc105801310f2 0xb40c38065083a)) (q (w 0xaa016c02b0c62 0x4c6ec409790de 0x11d4063402d805a 0x1c5c23b855d0a4a) (w 0x6e418a831b049e 0x21dc1b988870fca 0x4c032887910ea 0xb604b802d10b2))) (q (q (w 0xb0c1db804b0da5 0x40f3807d0476 0x179405780e50e4e 0x135428c87a50e9a) (w 0x70c00680650d7a 0x221c01d85070016 0x21dc43a800d10e6 0xb40e1801310f2)) (q (w 0x3fc032887f012e 0x18c4032802d121a 0x22c17f40018056 0xb619985212026) (w 0x107c30782c11771 0x4044f685f701f6 0x22044ee885303d2 0x1b24064862f0412)))) (q (q (q (w 0x21d4352802b0c8a 0x292443f887910ee 0x13a44a0806513c2 0x3abc016404b8026) (w 0x93c06c402d907e 0x332045c80d12ce 0x1dbc04588890096 0x1af42c8821d0f7a)) (q (w 0x21e4032887710ea 0x21cc04b802d0026 0xb60158001001a 0x14d4045c1ed01cd) (w 0x22044ee81490c1e 0xdd4406824f0c5e 0x21d4015804b1112 0x1944f08a4910ee))) (q (q (w 0x21e40008e2d012e 0xb443d887f0026 0x18bc4d481708097 0x1894314854d0b56) (w 0xac00980c9075a 0x16c204dc8750002 0x11d411885030506 0x2034011806d12ce)) (q (w 0x2084025809b1112 0x1914006809708f6 0x21e443b88750056 0x1dbc43d8e2d10fe) (w 0x1944f087ab0b22 0x4c01684e91282 0xb623a80d28047 0xaa011c08f0045)))))))) (q (q (q (q (q (w 0x18a4064404b8c5e 0x3b4045860e811f 0x22044ee85350292 0x23c44483750096) (w 0x21d40158d651c32 0x38b443f887910ee 0x19400989e11492 0x25c00080230386)) (q (w 0x1e8a045c02b0c62 0x840ae408f809a 0xa940048dc30036 0x15ac15d86af009e) (w 0x243419981c3025a 0x1bc1e9800d10e6 0x21e4046802b1aca 0xa7a00dc0650026))) (q (q (w 0x6c43e8d9d037e 0x183c090828b0162 0x12c44085a11046 0x21dc2c883751012) (w 0x2224318887f10de 0x30c09f83d3011e 0x21e448688750666 0x8c0e188730116)) (q (w 0x3403280010d4a 0x8e2000c02b0026 0x1fc3c7400d862a 0x6e1a580008027) (w 0x3212010c5890849 0x223c2b686a30c02 0x409a8399040a 0xae0de88888047)))) (q (q (q (w 0x2025c2a30001 0xe4c000404f8712 0x1be0fc800080cb 0x2045c4490001) (w 0x4dc000408d8272 0x25e09a8000811f 0x204dc35f0001 0xd8c00040a786b6)) (q (w 0x2c61b380008153 0x2059c3690001 0xe6400040c786ca 0x35e1b5800081ab) (w 0xa72072c01b0541 0xac400040e78036 0x3b61c7800081d7 0x207dc2b50001))) (q (q (w 0xe5400040ff872e 0x42600d87668203 0x2088c9eb0001 0x280c00041199366) (w 0x47e2a78000823b 0x2091cb9b0001 0x2de400041259a3a 0x4be59f8000825b)) (q (w 0x2098c64f0001 0x371c000413397ce 0x4de3958000826b 0x209cccfb0001) (w 0x19fc000413f9c1e 0x52634380008287 0x20a9c01b1e19 0x3a0400041579daa))))) (q (q (q (w 0x56e647800082b3 0x2095c01b0255 0x416c000415da05a 0x5b60b9800082cf) (w 0x20b8ca0d0001 0xb240004173835a 0x61e4ca800082f7 0x202dc05b0001)) (q (w 0x5fc00041998e8a 0x68e3b5800082ff 0x20d3c6d70001 0x22cc00041ad94be) (w 0x6fe3ee8000837b 0x20e2cb410001 0x64c00041898312 0x7363db80008327))) (q (w 0x207bc0f70001 0xe2c00041cf85e2 0x74e250800083a3 0x2028c0510001) (w 0x6c38841d58982 0x7663af800083af 0x14c0290001 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,186),(6,307045703770550168085833588783),(7,517972787932028935),(8,9335174024612539981938),(9,76473745587107379572523122),(11,995415378846400626),(12,14161666199),(13,59),(14,1761313),(15,292764214899187734),(16,5132043911671826842771677682745459),(17,9335169514414970069149),(18,963884132261617799),(19,76473745627646373356224626),(20,109413688991858),(21,9297676989236350083114),(22,15054128499940607131673),(23,1053905541636079654),(24,113811735502881),(25,14698537099),(26,37783396483986937757491233),(27,4464508412844644319273),(28,11437233557519047376915),(29,126456119214201),(30,139102583791803),(31,1581239),(32,990912328974418034),(33,309518863618569940569451634728),(36,5131991912145547659635698408038515),(37,12282405043),(38,139104395960353),(39,12953559221),(40,136901547188390),(41,12766200854579914702939),(42,1085473624411078809),(44,7261870192064704909931283600498710),(45,103366375071858),(46,9150666030035836985376),(48,9334597485234819104800),(49,1121520566727778418),(50,16980091061),(51,616559730283776518244101374091),(52,5132066196407472388682942389018738),(53,8486484176286730051672),(54,37783138116970568753922080),(55,15772000427),(56,5030579864127805915427568419004448),(57,1098996516981465202),(60,1585403418477559840),(61,69520835506133846121111594),(63,76473745551076383328977010),(64,2877773149089082458118),(65,14831779872),(66,896306371543924375888534757391),(67,9334597484685063290912),(68,569510452672482048193748918305),(69,98415552807026),(70,14698111115),(71,14698111123),(72,9150666037730405482528),(73,995413179554685074),(74,927820147581829167),(75,14698127515),(76,2535600816404299732640437843083296),(77,12013887643),(78,842273747042017394),(79,117270416733608749864181792),(81,36271907132028932963270696),(82,7261870225915882372859095769604143),(83,12685041819),(84,12617924778),(85,91277847448042775972798509),(88,12617859226),(89,103366039781530),(91,139104395567159),(92,544750443698991235197847158899),(93,76473745551076932749303922),(95,309519468376650167212566765600),(97,9187564028380088311922),(98,5132053817007226410688518497304604),(99,12617924762),(100,139104932995244),(101,5132066193685987076253955433881633),(102,9335174030109829611634),(103,995364245246730300),(104,139104932995127),(105,123323420671513456575512601),(106,16980091037),(107,11946770586),(108,7139717689373892605146036376436761),(111,139104395132983),(114,1378164161628233746),(115,1378131176279400466),(116,212949263467218823329530314758),(117,12282388594),(118,16980123837),(120,12766200854575686836250),(121,1035946124077359225),(123,12281856078),(124,20771499789783863402317223239897890848),(125,12013690994),(126,93696215596118192817561625),(127,16980091053),(128,12684992669),(129,123624471534788698534379552),(130,562985689696935962),(131,1116998272918454304),(132,86322065752154),(134,435612943369210359391100203294945976967215),(135,6288141234294520544311937390272559),(136,101167351931027),(137,128657490829387),(138,8634067138824708964486),(139,562985690770808864),(140,106115221569709),(141,76169078846690581281251389),(142,12416622746),(143,100616455241842),(145,132504104575136),(146,12617859219),(147,1053936882281431087),(148,109412029908202684592807978),(149,126115634181390342),(150,139104060408001),(151,120410617757835),(152,136904365744242),(153,139101174317210),(154,139101174431920),(155,120960977617053),(156,139102919147677),(157,309521583996838996413316988968),(158,4612231017211802493020),(159,136902150955161),(160,1117024664419754118),(161,101167352037490),(163,76473192036149335736811567),(164,76171477274725678100848754),(165,105565331071033),(166,1116976278861144119),(167,136343267500057),(168,626470506292979724547169083439),(169,91284894117780385517895718),(170,309519165923762289169401987078),(171,139104597409985),(172,1581245),(173,139101174382762),(174,12684951709),(176,1121516718168154259),(177,1080992568866095151),(178,134704738541683),(179,106114483224721),(180,1966126),(181,8486331036855090610223),(182,1035946124077326383),(183,5132066189757715838592581500264480),(184,10403012636),(185,105563519238177),(187,1035925232282550319),(188,5132066188548494871072772972732448),(189,76473708774696121416556696),(190,126455045496879),(191,1053940179675463727),(192,35738154893360),(193,8633846428353745231919),(195,10537361542),(196,1053945678844493871),(200,8892109852585470599310),(201,1053962723153567791),(202,222104838832168),(204,846777345796784242),(209,100616723710066),(210,13208413748962376736809),(211,846776797584769139),(213,846779546632380530),(214,139104597278913),(215,1053939631060500527),(216,563012083009683516),(217,33798608172834084827045338062267115496124772057094),(218,12765664863547799822362),(219,1135043460170186784),(220,35738154827808),(222,1053962723153600659),(223,139104060088490),(224,70729097265501268687601711),(225,704545),(226,106114818744474),(229,12987070844371237863453),(230,16174719090),(231,1116998822406758552),(232,1121523313090568306),(233,136901479964807),(234,100615649935474),(235,4206091864026900660242),(236,100614911615090),(238,9335174026259458310258),(253,1085473625619013777),(254,869298094323687600),(259,76473745654644879362752685),(265,623992510040907897224212086940),(268,626472924366146531821647741042),(270,292759817054060569),(271,10994750418568285085706),(273,7707625170669437061222498984206408),(278,626472924144785604036578148466),(290,1017931725836279922),(292,7637816817918155997217),(303,487304290122605574295806762269036482232358),(314,75263159303789047847223432),(317,9298276030114096889970),(320,1540278906820018198),(338,8117432186925086769185),(339,307043890308155370335036063782),(341,1139513522344140947),(343,4243161013453393764378),(348,819754100241612915),(353,463918595677175822),(365,9150454358654194024600),(366,121508719665298),(378,136352328237113),(379,9150553435095270170681),(380,1121523864993988632),(384,9334894774494520754291),(398,76472675203001115532853273),(420,986402131606552718),(427,1121502421430042769),(432,11806425149670160793647),(478,1441187618913452064),(482,1139547610761625714),(497,103375480398456633684475911),(503,1017933926738837618),(513,34760565381073707878440974),(517,1121502420826038417),(518,9150553451042148909206),(526,16644243545),(533,120410953375858),(543,15533194368767754649647),(544,8634062630277010899082),(553,76473745564587181741637746),(557,139104664330354),(559,563016481593032760),(563,1693419988130136120),(582,66528238829624),(593,968391028141899890),(596,134704335839346),(598,1711436585126035516),(611,1116998272919207993),(618,432),(619,9187451427393482580082),(627,416),(628,424),(642,224306345467980),(645,62476251402708055010567876863376916520),(658,6174736416),(663,117659959230487),(666,517972787932479526),(667,63779392733266),(668,35737819283481),(671,8634112159971267207218),(684,1139534964968824946),(707,34760565381070958293868591),(712,413),(713,544999334170386520),(732,420),(734,70730241089731879131857010),(742,428),(754,12618036865563303231567),(759,7707625170669437038695704552898632),(765,986407080079966322),(813,1139547610090455154),(819,1099002568590942322),(822,9335169526508390031475),(823,842274297670066290),(838,9335169523759611019379),(843,986406527370879090),(844,986406526230118514),(846,409871001766641678),(848,1139547609687883890),(856,8338910223695174844530),(857,26391433527334),(858,968374537346556018),(869,508942495779250208),(871,463901001410535438),(874,23878683284360327426474001),(879,235),(880,1139543209829310579),(885,66527433523256),(888,19647258394225192691089440),(889,66196141802109452939427862),(896,9335169526510470668403),(900,544971292731113504),(905,222652312666118),(907,224853617901608),(908,3449143),(913,100615582834826),(916,8634098644228005576842),(918,463901001343385614),(919,216057524879400),(920,1892558),(926,164380478373928),(932,851280397144834163),(934,3547439),(935,3186995),(936,1053962173397303378),(937,168776242905094),(939,508942496047685664),(942,3547447),(956,3547457),(957,35737886392352),(959,1072111387911702669827462397966),(962,222656742391880),(965,131956832059494),(967,1139547610090717298),(969,3481935),(973,68725584363552),(976,3449175),(978,3514711),(980,9187464955233519591538),(981,3416411),(983,3514715),(985,58830449360938),(990,3514721),(995,1966311),(998,3449191),(1003,981904029939548275),(1010,35738154893344),(1014,1139547609419292786),(1017,3449203),(1031,891425033308082321392344514600),(1032,8486470663288824971398),(1038,1139527816330846322),(1042,7969961829223347151000),(1043,32342566095827116572925966),(1046,435807185773817442327222927495),(1047,9150553435097082110009),(1048,950359589014364275),(1050,986406525491798130),(1054,311),(1056,70730241089747271422132338),(1057,292766964819165209),(1060,517973337956999210),(1066,108203325485551235583762470),(1079,1974318),(1090,136354006147224),(1139,9335174029561348718773),(1145,139104395559032),(1158,12886147105),(1160,113812741644303),(1163,136355549659256),(1169,131957099831405),(1170,299615645461891771489036132384),(1173,13872496542763753201752),(1176,231),(1178,1974350),(1180,139104932995253),(1181,1966224),(1184,3481959),(1187,1121502422705283248),(1191,11142297321521979711530),(1196,11806425149669892284448),(1197,1925326),(1206,11437526296992653131814),(1208,1135043461982617785),(1209,1121502422638174368),(1216,34456636623030742931537938),(1218,277330306866150151540777033775),(1227,59847953079089831810809991),(1228,1139531116141191322),(1229,3481903),(1237,3416445),(1240,1121496924475826326),(1243,1139516821147631770),(1262,128650578813027),(1264,3408064),(1270,1612345298024603689),(1275,6494024117452704669832),(1284,1918659564040838266886),(1285,32340684347767820887670790),(1287,1693419988129865753),(1288,138555109056627),(1295,13208332681418425950255),(1297,1711436585663037469),(1298,11142342363015744405542),(1303,9187460452737296728210),(1306,986406529451647123),(1311,3481963),(1316,3416427),(1337,134704738697353),(1348,1914056233065988110),(1350,6826088033726422458510),(1368,10470162465),(1378,120410617782426),(1384,68725584314442),(1385,8634067138824709456076),(1386,11806479192865420607517),(1388,13356005721448725102666),(1409,100616656593031),(1452,132504104632497),(1457,9335151511563212128460),(1458,1842040971433844776),(1478,1139544860908806301),(1555,136903762043084),(1581,1396214294534086694),(1586,1139544862318100653),(1590,819738705199775883),(1600,13651153627726985224245),(1621,139104932995265),(1626,12618090910408166268950),(1641,106115490054193),(1650,113261912399926),(1655,11806479223652350337056),(1656,1747432393037717551),(1659,1819489987075645487),(1660,102816485294234),(1667,869298094323531929),(1699,113259361722383),(1709,1966286),(1714,12886179873),(1729,9335151508261589835914),(1752,7969961829223346929810),(1756,9187577558973266985127),(1761,132503232192657),(1768,50583440990233),(1772,1687696),(1782,136349643120727),(1795,106113677860977),(1804,12886081569),(1805,106114214731921),(1809,13208386729564038815782),(1814,126457662332999),(1822,126457662546022),(1838,968375087236792473),(1858,54408155911279365730738318),(1881,131951059410991),(1943,842273747645841542),(1947,891425031574052344718489354278),(1949,11437526291494759424041),(1974,7261399777570449922909246547361830),(1980,16913219677),(2009,1139543211641364653),(2015,25390246441301327309316143),(2017,139104933027954),(2084,435803256654173686345998860422),(2087,113813011087375),(2089,108203104088588605979025455),(2118,10470228001),(2128,1135039061318402141),(2131,869295894964707473),(2135,10201727009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573160 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x20edc3010001 0x91400041c18382 0x7965c6800083c3 0x20f3c1fb0001) (w 0x3ecc00041e9936e 0x96012800083db 0x201ec03d0001 0x25cc000415182a2)) (q (w 0x7c667c800083df 0x20f9c66f0001 0x2e40004147828e 0x7d600d821e8173) (w 0x20fbcf2f0001 0x28d4000409d813a 0x7ee155800083f3 0x2602000c1ab0001))) (q (q (w 0x6c06241ab8036 0x6e00d80f8818b 0x29e053853d0d41 0x17ec0ce841104e9) (w 0x309c1ec810102be 0xc07a82dd0426 0x210434c8041158a 0x5a2001c42b0162)) (q (w 0x4a443e404190de 0x3d6440887910fe 0x3e6439870910ed 0x8609280210151) (w 0x3cc27e87d709fd 0x21fc01588808153 0x4741e4402b9106 0x7f415c40f3809e)))) (q (q (q (w 0x29c3c741018e92 0x77c05840a78cb6 0x496508853e8163 0x4d203dceb300f5) (w 0x18e40d78d8302ca 0x1400384f91022 0x3b415c8831017a 0x2f602081e9007a)) (q (w 0x429a048d0a10121 0x1c04a818b151a 0x1bc0ce8279000a 0x242002c1df00f6) (w 0x386c15c81c5211a 0x77c05e863900f6 0x246037819d0082 0x6dc0fc807110f5))) (q (q (w 0x386c0488005211a 0x18e4302819d00f6 0x2f40ef804100de 0x1605e81df0056) (w 0x1ec13c81590791 0x1bc0ce833d0c72 0xac00281df0082 0x69a002c1df017a)) (q (w 0x16e2002c00502b2 0x253c43f402b887e 0x266c439888304b2 0x1be020887709d2) (w 0x21da038c28b0165 0x1cf40a9407b800a 0x2c44a74091841a 0x9641b6887f10e6))))) (q (q (q (q (w 0x13a44cd807b0eae 0x1cf40fa407b8082 0x1ec4414095841e 0xa3c18282e880f7) (w 0x21dc0588a24817b 0x354274899b1106 0x21cc43f81a91aca 0x2542c784ac8163)) (q (w 0x8f41da8309008a 0x43412c80bd144a 0x21fc44488770352 0x26ac44188730bd6) (w 0x266c2c8876f13c2 0x1042dc871909d2 0xf6c4888e2c812b 0x14d412c8ad9047a))) (q (q (w 0x222443b89dd0352 0x2c404a887f1102 0x27842748a491336 0x220c43981c30082) (w 0x122002c00500f6 0x1c093404981aa 0x7a437082b90c5e 0x18bc00240078266)) (q (w 0x6e400683bc80f7 0x1824226868d06da 0x1dbc36488490f66 0x77c038400d8b22) (w 0x6a400682e906da 0x22040a5810713ba 0x21dc43f8873110e 0x1c03d85b90e32)))) (q (q (q (w 0x21ca003c041000a 0x1400386a501be 0xa3c18382e8800f 0x18440238a0880e3) (w 0x1cb442487b3001e 0x282c1f28934808f 0x197c0388299008e 0x27740d481a5143e)) (q (w 0x284444388811112 0x1c64274894110fe 0x11e02085b90fe6 0x1c002807b10e6) (w 0x71c0f180a2812b 0x21e2051c6cf0e5a 0x3204051863308d2 0x27748298a1f080a))) (q (q (w 0x1fcc43f88811112 0x1ec27485b91282 0x1a9400386450082 0x1e4398005012a) (w 0x138c505845f054d 0x6940a582ed01c2 0x1c64274894100e2 0x6a429a83e70b72)) (q (w 0x22042c3893480e3 0x70c439887f0c5e 0x160028041000e 0x77c43f8cd3129d) (w 0x1402781f1023a 0x1e02084e91336 0x289203dc1df03e1 0x1d5c4ac83090122)))))) (q (q (q (q (q (w 0x220c43b81a904b2 0x1415f800710fe 0x13a44cd85910ede 0x1e43985eb0082) (w 0x251c126807b129d 0x2bc3314091809e 0x3c505829905de 0x21dc12c8a250d9e)) (q (w 0x21542e388870122 0x22044ee81a920a6 0x266c15f887f1106 0x1fcc38c84e91282) (w 0x10400388730b72 0x6a43594007800a 0x25654484e88123 0x242057c62f000d))) (q (q (w 0x13c4a3407b80f6 0xbe206fc27f0163 0x21dc3bd83030616 0x351c71680df10f6) (w 0x414c29a85c10c66 0x250400286cf1102 0x10443f81a909d2 0x37e00380af008e)) (q (w 0x21dc129824f1ed9 0x37c12680b113ba 0x1415f80470d4a 0x13a44a080070c8a) (w 0x10443f81a9015e 0xba449c82f4808f 0x77c09980b30516 0x6a42dc87190122)))) (q (q (q (w 0x5450540b180ca 0x25b417682a70532 0x220447982f50a6a 0x3cc49c887704a6) (w 0x11c36480b1049a 0xafc0cd887f0352 0x16e438c8007000a 0x1e4398041015e)) (q (w 0x11e027811d0795 0x21cc020807b10fd 0x5d4023407b800a 0x2ac038825e815f) (w 0x22044ee88770352 0x266c4a080af10fe 0x10403d862f09d2 0x21cc0e18005057e))) (q (q (w 0x1ba038c645000e 0x140f881df008e 0x16038800702ea 0xa02003c1670339) (w 0xa64505404780b2 0x28c33c81a50cbe 0x16e43f98c810e5a 0x414c0d48535080a)) (q (w 0x1b3a02cc4e91282 0x220482988830c9a 0x21fc36f84e91282 0x106c827806f8082) (w 0x28fc319888315b2 0xf6c44489dd09d2 0x6a436f88810a6a 0x162038c04110fe))))) (q (q (q (q (w 0x14d41f2864508d2 0x1ba02cc0410352 0x21e402c8883010a 0x27742748a3f00e2) (w 0x1b7c44085351112 0x166020887f0352 0xae40808651037d 0x1be0a880c10136)) (q (w 0x6ca038c2a70a69 0x8cc384877b0392 0x1f3482987f3001e 0x2f403881e30b72) (w 0x1ee26a875d0352 0xbb414c80150e25 0x33dc051830d12da 0x2f403d823d04b2))) (q (q (w 0x7ac26a875d0e9a 0x1f34829840500e2 0x560d485350b72 0x1bc07681db0041) (w 0x1c40ef801510ee 0x21fc44089dd0352 0x10400280590d92 0x1f1c00ac8730dbe)) (q (w 0x8431880148043 0x216404b80b8802b 0x5640a68a231c0e 0x8e01181388043) (w 0xef202ccb6501a5 0x239a037c31506fa 0x1643f2406580ca 0x17343de847501b2)))) (q (q (q (w 0x94c06c810280b3 0x1dbc3da802d049e 0x1443e8880e805b 0xdfc18189ed0e5e) (w 0x1a940dc877b0706 0x3efa03dc5b90f9a 0x1c2042c67d0cf6 0x81a038c233046a)) (q (w 0xa2c410816b04ee 0x319433b853f08f6 0xfc064819701fe 0x17c06b409b8c5e) (w 0x5aa02fc4410a96 0x21640e98ad50606 0x17c04680970012 0x28e01f88770326))) (q (q (w 0x28c43e8f790805 0x14fc29b828b0912 0x222426a87791102 0x1cc443f89dd0136) (w 0x1046ad862f10f2 0x1f92057c015007e 0x14442483030d9a 0x1f4479b819f0462)) (q (w 0x1f3435286810e5e 0x1ec129824f0b72 0x8cc05180f48163 0x14dc057828b0912) (w 0x222403d80b10a7e 0x139c3bc8a490136 0x18bc44089dd09aa 0xfc43b8d5b0c8a))))))) (q (q (q (q (q (q (w 0x21fc0208879002a 0x1c8c3bf407b8e62 0x15343a7807919e2 0x17c56980e7011a) (w 0x14dc1458489016a 0x1ef44ee82e30a7e 0x2164037887f0b9a 0x221c26a87790046)) (q (w 0x21202fc03f10ee 0xfc43b847708ea 0x1c0402f8879110e 0x1cc403d895b1ab6) (w 0x1b9a037c041002a 0x1dec1b686ab0106 0x17c33b806f0372 0x5401f88770e02))) (q (q (w 0x1ec44387310082 0x2a202fcd5b12b6 0xb0c1ed887b02da 0x17c43e81130d3a) (w 0x256c03d8887002a 0x1cc443f804110f2 0x1aa411b8e2280bf 0xa2c025853f001a)) (q (w 0x1dec1b6866d0312 0x222402f80710372 0x5401f88771ab6 0x2774440807b110e) (w 0x1044ad85b90f9a 0x27a006c73110fe 0x14dc05a80e70e9e 0x1b2433c8cef024a)))) (q (q (q (w 0x13544ee8779001a 0x21fc03d888712b6 0xb8c02088770e62 0x18e4006c015007e) (w 0x17e6dc80508097 0x5fa037c63d0019 0x1c6020803303ee 0xcc038808f0011)) (q (w 0x78c00780e880e3 0x16cc512823d0b8a 0xbfa007c2590b5e 0x3c0cf805105ee) (w 0xc0c01f887709be 0x17c0a0400f93da 0x21f4249865d0cee 0x3c43d802500e2))) (q (q (w 0x1b2c3ab8303058e 0xfc43b84631106 0x1f3426a874d13ba 0x1bc43f85b90fe6) (w 0x34020804b1102 0x360068633002a 0x359448680970091 0x3e006801d02ea)) (q (w 0x1e0ba80071561 0x1aa00ac33300a1 0x48404b887d055e 0x32d2012c1c3003a) (w 0x6d4040858d01c2 0x5cc022887d0016 0x1b3c0488121012e 0x6146b28873000a))))) (q (q (q (q (w 0x1ebc3d2887704b2 0x70c02088830b9a 0x118c3e3887f001a 0x92482440459ab6) (w 0x54088817d02ee 0x359470c81750666 0xc40a08031121a 0x1043e38d5b008a)) (q (w 0x1340f24031801a 0x119c4448677008b 0x18c4018404988be 0x18bc0cf802e8097) (w 0x33c09b402f802a 0xed400784891112 0x141c024806b0bca 0x94002802f110e))) (q (q (w 0x21dc00e88791c5a 0x1e94018890d1aca 0x21fc2c887fd0b9a 0x18cc00681c30096) (w 0xd5c00340058062 0x1e0ba81ef1562 0x1c205813f215d 0x142c010400782ea)) (q (w 0xc1c2a68f790ab6 0xd422f813d0b9e 0x21cc2c887fd1012 0xf45088889007e) (w 0x1c4438507003a 0x13c1e5400f8386 0x117c02a8303033a 0x220c0918887029a)))) (q (q (q (w 0x1c4438507001e 0xfc43981c302ea 0x1400e803d1112 0xf840234005801a) (w 0x21fc4928886801b 0x131c43b8ded1106 0x8618181f2801f 0x963bd824f0035)) (q (w 0x42017c1df0139 0x6f46364011800a 0x20fa018c6991082 0x93c0d5401f803e) (w 0x87442185390056 0x21fc0d4801f01ba 0x243402080050e62 0x20fc43b88730616))) (q (q (w 0x140668d5a803f 0x221c20e8060808f 0x140758047105e 0x11e00f890d10ee) (w 0x15340f6831d11e5 0x21ec2848dd11ab6 0x243443b883f008e 0xb408b8058808f)) (q (w 0x21dc10e80471112 0x3dc0208591107e 0x7e486801f000a 0x6a016c30b0d95) (w 0x60200dc3830352 0x18e400f40438086 0x12631e801e808f 0x3f0c333816f10ed)))))) (q (q (q (q (q (w 0x16842ac88830082 0x12e00280470092 0x12c26386cb10ed 0x118c07b80411106) (w 0x7a025c005003e 0x12e025804d8c66 0xd0c3f685010de5 0x26645b184530126)) (q (w 0x1e3c07d807f014e 0x21ec0328fc30cb6 0x12402385a10a5e 0x1400f846301ee) (w 0x104024800f0096 0x118c07b804b10f6 0x24340268005003e 0x21cc0168882801f))) (q (q (w 0x118c07b8877107e 0x18c40208005003e 0xfdc41a8348805b 0xfbc6d8808b184e) (w 0x118c07b842b03c2 0x210a023c033000a 0x21fc444830b0036 0x21cc0028041107e)) (q (w 0x118c07b802d10ee 0x3e0078005003e 0x3a00dc83d01f9 0x17e4333400f921a) (w 0x20fa00fc03d02ae 0x36c176802d829e 0x38f422d81a9081a 0x1042158873003e)))) (q (q (q (w 0x13543ae862f1106 0xfc31b803d004e 0x245a00fc00f000a 0x2094280878b1256) (w 0x17f433b815b0952 0x7c00b812d035a 0x220c01385910ffa 0xf401f862f0c6e)) (q (w 0x5a00fc00f000a 0x4600286a10022 0x1ff44438a0f107d 0x5ec33b8ce50b22) (w 0xfc31888830022 0x7c007803d01da 0x1d441a80a08023 0x370c045888514e6))) (q (q (w 0x2340c78db1016e 0x10ac439866707de 0x78401f80310046 0x3b465582db007a) (w 0x8e002800f039a 0x140401584671145 0xa2c25488250606 0x194433b8147026a)) (q (w 0x4b40d681ed0ffa 0x32ac01180170b22 0x10400881630b42 0x3c002803d007e) (w 0x340204011803e 0x21f47bc8052801b 0xa2c29783ef018e 0xf24181802b05da))))) (q (q (q (q (w 0x6a42d0800502b2 0x139c3d585b90e32 0x3c01f887310fe 0x58c0e68b590082) (w 0x4400780050e62 0x18f4008c04112b6 0x645178218803f 0xf14023878f08ba)) (q (w 0x78431980ed0d42 0x3c01e86390b42 0x73c0a34019800a 0xaa011c00f0082) (w 0x8c1458041005a 0x4431c801f0032 0x22742c988a2804f 0x12a46d88501004e))) (q (q (w 0x640bd86770046 0x18cc44185a103c2 0xfc002803d0c72 0x6600f8011001e) (w 0xa2c18181190311 0x8e02082ef05da 0x11c7bc82230a49 0x248c24080230a5e)) (q (w 0x222444181590352 0x16e4404871910fe 0x6401f80410b22 0x18e42d086330d4a) (w 0x7c0078011000a 0x66007803f10e6 0x21ec31980a51105 0x6c18887190f9a)))) (q (q (q (w 0x20fc43f88870b72 0x7c00c80110082 0x66007803f10e6 0x215c428810f0069) (w 0x21fc2dc801b0e32 0x7401e80410c7a 0x79c01f88730386 0x1c443908d215e)) (q (w 0x1e0088019001e 0x3e0d481ab12d9 0x15ea008c723000d 0x22c08a812f08ae) (w 0x1ea4215816107de 0x660028063000e 0x22c01986970005 0x5841f780190212))) (q (q (w 0x4c429680070f52 0xe00285a100c6 0x6606a856d0d41 0x4c29080690175) (w 0x1432d878f01f6 0x26640bc4013800e 0x356c0098667014e 0x1b7c2d088771f86)) (q (w 0x4e4418041000a 0x220c00980bf1111 0x220443b80050082 0x1b443c40138dbe) (w 0x21ec31985051c5a 0x34444480050006 0x12f4568400390e6 0x101c2f787850bda)))))))) (q (q (q (q (q (q (w 0xc43e8f790f36 0x1c5c22387d51e6e 0xc1405580c3032a 0x1f344cd83030612) (w 0x16e427480251356 0x1914068888913c2 0x24c443f81a90026 0x1a9443b88731102)) (q (w 0x1b7c00380050082 0x1400780408007 0xe44b6400f8e32 0x18c443f81a9001e) (w 0x16e412782530e32 0x221c02e80f9020e 0xc43b887305ea 0xccc0ee40038082))) (q (q (w 0x3e00280eb000e 0x1c07785bd023d 0x22009c00501d6 0x61c03983bd0236) (w 0xc0c4b885a10376 0x9ec08f81d50946 0x1c35a80ef1cba 0x135a004c00501d6)) (q (w 0x1bc4410824d00ce 0x77c02b821b0daa 0x67c0208007000a 0x4140b8401b86da) (w 0x222400d81a30242 0x5400787230002 0x3ac00389b10666 0x21dc00280f70dbe)))) (q (q (q (w 0x21c010803a8003 0xbc42c400f8c62 0x3c44481cb0132 0x21ec2c88d5b0f6a) (w 0x3dc231852d0026 0x4e4438881000a 0xcbc44181ed0339 0x1ad472e801708f2)) (q (w 0x3dc23180eb000e 0x3c6ad4015800a 0x3dc231801510f6 0x21ea007c887000a) (w 0x1e6c3b785070012 0x222443e88870b22 0x21dc0008013001e 0x8b2000c6df0006))) (q (q (w 0x6406a881d0196 0x146b2801d000e 0x2ca001c6df0002 0x6c41b683b518b6) (w 0x104512858f03be 0x1dc0c88e848013 0x18cc6e18879104e 0x4c40d480091106)) (q (w 0x25c49885a110fe 0x146b28175000e 0x222443b8e191102 0x13a44cd85b90e32) (w 0x40e188730006 0x552007c6df0082 0x4840b981eb0016 0x1c644408009144a))))) (q (q (q (q (w 0x70c274899b0b72 0x1040d486df0002 0xf8c03e812a8013 0x34413849509c2) (w 0x21e43a880f10846 0x1eac6b281451102 0x1f343d0871913c2 0x70c27487930b72)) (q (w 0x443e86df0082 0x220c31980031ef2 0x21f4498887f0012 0x21dc0018889001e) (w 0x60c09c400390e6 0x10406a856d054a 0x359404b8e190dbe 0xb3406240098002))) (q (q (w 0x51444183610b9e 0x16443b788771aca 0xbd4375848d0cee 0x221c28386df0082) (w 0x11400081c30006 0xbd46b2848d0cee 0x70c00188870a0e 0x173c09d400b8002)) (q (w 0x21dc441892304b2 0x360e185070dd6 0x3940f580e30ea5 0x3cec01b82ed015a) (w 0x1c6400280410342 0x2614021400f8b72 0x191437588770812 0x1234342800f001a)))) (q (q (q (w 0xbd4283800b1112 0x1044398003110e 0x40e186df1102 0xbb405681d6801b) (w 0x340d480ab12da 0x1c644cd8685001e 0x22242dc84e9091a 0x21dc17a85070016)) (q (w 0x144398003110e 0x10400088810386 0xa44cb40038dbe 0x1ac4394801103b2) (w 0x7ec004805b0332 0x7436f800701aa 0x359400180eb1c32 0x42004c0050002))) (q (q (w 0x47c0a1810b13ee 0x8fc04a819f049a 0x77c00380050082 0x522005c4e91336) (w 0x1c00281d1065e 0x6640d7882c801b 0x1c020805b0382 0x50a007c005013a)) (q (w 0x2c0c197800d0112 0xc04e8183000e 0x146b286df0082 0x2600480011c32) (w 0x2c03b815d001d 0x3864001809d0012 0x1400081751aca 0x13c68340018dbe)))))) (w 0x63470d8167033a 0x3764000c0070002 0x18cc000893a8007 0x6)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h31 h40 h55 h59 h61 h79 h95 h112 h119 h123 h125 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2573160 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3861,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1071 u81 81),Z1799,Z2736⟩,⟨⟨(R Z322 u15 15),(R (R Z3976 u15 15) u79 79),(R Z322 u15 15),(R Z322 u15 15)⟩,Z1229,(R u48 (R u40 Z2028 40) 48),Z2972⟩,⟨⟨Z593,Z4159,Z593,Z593⟩,(R (R Z1393 u95 95) u123 123),Z2223,(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u48 Z795 48),Z1514,(R u63 (R u48 Z2390 48) 63),Z3635⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3897 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1113 82),Z1860,Z2788⟩,⟨⟨(R Z402 u104 104),Z4046,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1260 u17 17),Z2091,(R Z3016 u114 114)⟩,⟨Z618,Z1415,Z2259,Z3341⟩,⟨Z922,Z1541,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3719⟩⟩,⟨⟨⟨Z194,Z3923,Z194,Z194⟩,Z1156,(R Z1901 u97 97),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨(R u65 Z449 65),Z4074,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1290 18),(R u34 Z2125 34),(R (R Z3120 u123 123) u128 128)⟩,⟨(R Z668 u79 79),Z1440,Z2320,Z3524⟩,⟨(R u18 Z971 18),(R Z1631 u31 31),Z2647,Z3764⟩⟩,⟨⟨⟨Z244,Z3950,Z244,Z244⟩,Z1200,(R Z1955 u104 104),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z528,Z4120,Z528,Z528⟩,Z1337,Z2174,Z3223⟩,⟨Z714,(R Z1494 u95 95),(R u48 Z2344 48),Z3589⟩,⟨Z1025,Z1763,Z2692,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3873,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1076,(R u40 (R u34 Z1811 34) 40),Z2753⟩,⟨⟨Z333,(R (R Z3980 u15 15) u79 79),Z333,Z333⟩,Z1233,Z2064,(R Z2990 u50 50)⟩,⟨⟨Z598,Z4163,Z598,Z598⟩,Z1399,(R u48 Z2230 48),Z3318⟩,⟨Z815,Z1527,(R u48 (R u40 Z2440 40) 48),Z3642⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3903,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),Z1872,(R Z2800 u114 114)⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,Z1267,Z2102,Z3086⟩,⟨Z638,Z1425,(R Z2271 u112 112),Z3445⟩,⟨Z935,Z1547,Z2597,Z3733⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3929,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u119 Z1171 119),(R u40 (R u34 Z1906 34) 40),Z2872⟩,⟨⟨Z460,Z4078,Z460,Z460⟩,(R u18 Z1302 18),(R u34 Z2134 34),Z3177⟩,⟨Z695,Z1446,(R (R Z2326 u111 111) u125 125),Z3540⟩,⟨(R u18 Z985 18),(R (R Z1654 u95 95) u128 128),Z2655,Z3784⟩⟩,⟨⟨⟨Z281,Z3957,Z281,Z281⟩,Z1213,(R u40 Z1965 40),Z2948⟩,⟨⟨Z542,Z4127,Z542,Z542⟩,(R (R Z1363 u31 31) u59 59),(R Z2193 u59 59),(R (R Z3227 u125 125) u128 128)⟩,⟨Z718,(R Z1498 u125 125),Z2363,Z3596⟩,⟨Z1038,(R Z1768 u33 33),(R Z2699 u114 114),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3881,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),(R u98 Z1829 98),Z2762⟩,⟨⟨(R Z350 u79 79),Z4030,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1242,Z2074,Z2995⟩,⟨⟨Z606,Z4167,Z606,Z606⟩,Z1404,(R u48 Z2236 48),Z3324⟩,⟨(R (R Z826 u79 79) u112 112),Z1532,(R u48 (R u40 Z2453 40) 48),Z3680⟩⟩,⟨⟨⟨Z175,Z3912,Z175,Z175⟩,Z1130,Z1882,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨(R u1 Z423 1),Z4061,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,(R Z2111 u97 97),(R Z3093 u59 59)⟩,⟨Z652,Z1429,Z2285,Z3489⟩,⟨Z948,Z1606,(R (R Z2619 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3936,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1186,(R u40 (R u34 Z1917 34) 40),(R u119 Z2889 119)⟩,⟨⟨Z497,Z4109,Z497,Z497⟩,(R u82 Z1319 82),(R u98 Z2152 98),Z3197⟩,⟨Z701,(R (R Z1469 u31 31) u61 61),(R u48 Z2331 48),Z3559⟩,⟨(R u82 Z1000 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2670 u50 50),Z3794⟩⟩,⟨⟨⟨Z289,(R (R Z3963 u15 15) u79 79),Z289,Z289⟩,Z1218,(R u119 Z2003 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z554,Z4131,Z554,Z554⟩,Z1369,Z2200,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z722,Z1502,Z2375,Z3615⟩,⟨(R Z1048 u17 17),Z1780,(R (R Z2721 u55 55) u61 61),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3885,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1103 82),(R Z1850 u104 104),(R Z2779 u50 50)⟩,⟨⟨(R u40 Z363 40),Z4038,(R u40 Z363 40),(R u40 Z363 40)⟩,Z1251,Z2083,Z3004⟩,⟨Z614,Z1411,Z2252,Z3333⟩,⟨(R u82 Z907 82),Z1536,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3697⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,(R (R Z1151 u31 31) u55 55),Z1893,(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R u65 Z440 65),Z4067,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1285 u81 81),(R Z2116 u97 97),Z3112⟩,⟨Z664,Z1436,(R Z2302 u61 61),Z3496⟩,⟨Z961,Z1623,(R u119 Z2632 119),Z3760⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3940 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1191,(R u98 Z1937 98),Z2920⟩,⟨⟨(R Z510 u66 66),Z4113,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1328 82),(R u98 Z2160 98),(R Z3201 u61 61)⟩,⟨Z707,Z1478,Z2339,Z3575⟩,⟨(R u82 Z1010 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2681,Z3803⟩⟩,⟨⟨⟨Z303,(R (R Z3969 u15 15) u79 79),Z303,Z303⟩,Z1225,(R u48 (R u40 Z2019 40) 48),Z2966⟩,⟨⟨(R Z561 u79 79),Z4155,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2219 u111 111) u123 123),(R u63 Z3268 63)⟩,⟨(R u48 Z790 48),Z1509,(R Z2379 u112 112),Z3619⟩,⟨Z1058,Z1791,(R u119 Z2727 119),Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u81 81),(R u40 (R u34 Z1800 34) 40),(R u119 Z2739 119)⟩,⟨⟨Z329,(R (R Z3977 u15 15) u79 79),Z329,Z329⟩,Z1230,(R u48 (R u40 Z2029 40) 48),Z2977⟩,⟨⟨Z594,Z4160,Z594,Z594⟩,Z1394,(R u48 Z2224 48),(R u63 Z3273 63)⟩,⟨(R u48 Z796 48),Z1515,(R u63 Z2394 63),Z3637⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),Z1866,Z2793⟩,⟨⟨(R Z403 u104 104),Z4048,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1262,Z2093,(R Z3017 u114 114)⟩,⟨Z625,Z1421,Z2265,Z3384⟩,⟨Z924,Z1542,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3721⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3924,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u119 Z1159 119),(R Z1903 u97 97),(R u119 Z2855 119)⟩,⟨⟨(R u65 Z450 65),Z4075,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1293 18),(R u34 Z2128 34),(R Z3121 u123 123)⟩,⟨(R Z670 u79 79),Z1441,(R (R Z2323 u111 111) u125 125),Z3536⟩,⟨(R u18 Z972 18),Z1643,Z2652,Z3765⟩⟩,⟨⟨⟨Z275,Z3951,Z275,Z275⟩,Z1202,Z1958,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z532,Z4121,Z532,Z532⟩,Z1341,Z2179,(R (R Z3224 u125 125) u128 128)⟩,⟨Z715,(R (R Z1495 u95 95) u125 125),(R u48 Z2345 48),Z3591⟩,⟨Z1027,Z1764,Z2693,Z3817⟩⟩⟩,⟨⟨⟨⟨Z88,Z3874,Z88,Z88⟩,(R u18 Z1077 18),(R u34 Z1813 34),Z2755⟩,⟨⟨Z336,Z4019,Z336,Z336⟩,Z1235,Z2065,(R Z2991 u50 50)⟩,⟨⟨Z599,Z4164,Z599,Z599⟩,Z1400,Z2231,Z3319⟩,⟨Z817,Z1528,(R u48 (R u40 Z2446 40) 48),Z3661⟩⟩,⟨⟨⟨Z139,Z3906,Z139,Z139⟩,(R u82 Z1121 82),(R Z1874 u33 33),(R Z2801 u114 114)⟩,⟨⟨(R u1 Z417 1),Z4055,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,Z2103,Z3087⟩,⟨(R Z639 u15 15),Z1426,(R Z2275 u112 112),Z3452⟩,⟨Z936,Z1548,Z2598,Z3735⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3930,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1176 u95 95),(R u34 Z1910 34),(R u40 Z2875 40)⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,(R u18 Z1303 18),(R u98 Z2145 98),Z3194⟩,⟨Z698,Z1447,(R (R Z2328 u111 111) u125 125),Z3542⟩,⟨(R u82 Z997 82),(R (R Z1655 u95 95) u128 128),Z2656,Z3786⟩⟩,⟨⟨⟨Z282,Z3958,Z282,Z282⟩,Z1214,Z1971,Z2958⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,(R (R Z1364 u31 31) u59 59),(R Z2195 u59 59),(R Z3228 u125 125)⟩,⟨Z719,(R (R Z1499 u95 95) u125 125),Z2364,Z3602⟩,⟨Z1039,(R Z1769 u33 33),Z2700,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3882,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1088 18),(R u98 Z1839 98),Z2767⟩,⟨⟨(R Z351 u79 79),Z4032,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1245,Z2076,Z2997⟩,⟨Z610,Z1406,(R u48 Z2240 48),Z3325⟩,⟨(R (R Z827 u79 79) u112 112),Z1533,(R u48 Z2458 48),Z3684⟩⟩,⟨⟨⟨Z176,Z3913,Z176,Z176⟩,Z1132,Z1887,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨(R u1 Z424 1),Z4062,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1277,(R Z2112 u97 97),(R Z3094 u59 59)⟩,⟨Z653,Z1430,(R Z2297 u61 61),Z3491⟩,⟨Z951,Z1617,(R (R Z2620 u55 55) u59 59),Z3756⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3937,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1187,(R u40 (R u34 Z1918 34) 40),Z2898⟩,⟨⟨Z498,Z4110,Z498,Z498⟩,(R u82 Z1322 82),(R u98 Z2154 98),(R Z3198 u61 61)⟩,⟨Z703,(R (R Z1470 u31 31) u61 61),(R u48 Z2332 48),Z3560⟩,⟨(R u82 Z1007 82),(R u98 Z1735 98),(R Z2671 u50 50),Z3799⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z3964 u15 15) u79 79),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1222,(R (R Z2006 u104 104) u111 111),(R Z2962 u123 123)⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,Z1370,Z2205,(R u63 Z3265 63)⟩,⟨Z723,Z1503,(R Z2376 u112 112),Z3616⟩,⟨Z1051,Z1781,(R (R Z2722 u55 55) u61 61),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3886,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1107 82),Z1852,Z2781⟩,⟨⟨Z391,Z4040,Z391,Z391⟩,Z1254,(R Z2086 u33 33),(R Z3012 u114 114)⟩,⟨Z615,Z1412,Z2253,Z3335⟩,⟨(R u82 Z910 82),Z1538,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3704⟩⟩,⟨⟨⟨Z187,Z3917,Z187,Z187⟩,(R (R Z1153 u31 31) u55 55),Z1894,(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R u65 Z443 65),Z4068,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1286 u81 81),Z2117,Z3113⟩,⟨(R Z665 u79 79),Z1437,Z2307,Z3498⟩,⟨Z963,(R Z1628 u31 31),(R u119 Z2633 119),Z3761⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3945,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1192,(R u98 Z1938 98),Z2932⟩,⟨⟨Z512,Z4114,Z512,Z512⟩,(R u82 Z1329 82),(R u98 Z2161 98),Z3220⟩,⟨Z710,Z1479,(R u48 Z2341 48),Z3577⟩,⟨(R u82 Z1011 82),Z1746,Z2682,Z3805⟩⟩,⟨⟨⟨Z310,(R (R Z3970 u15 15) u79 79),Z310,Z310⟩,Z1226,(R u48 (R u40 Z2020 40) 48),Z2968⟩,⟨⟨(R Z563 u79 79),Z4156,(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R Z1390 u95 95) u123 123),(R Z2220 u123 123),(R u63 Z3269 63)⟩,⟨(R u48 Z792 48),Z1510,(R Z2381 u112 112),Z3620⟩,⟨Z1063,Z1792,(R u119 Z2729 119),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1074 u81 81),(R u34 Z1802 34),(R u119 Z2742 119)⟩,⟨⟨Z330,(R (R Z3978 u15 15) u79 79),Z330,Z330⟩,Z1231,(R u48 (R u40 Z2031 40) 48),Z2978⟩,⟨⟨Z595,Z4161,Z595,Z595⟩,Z1395,(R u48 Z2228 48),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u48 Z797 48),Z1516,(R u63 Z2396 63),Z3639⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z1867,Z2794⟩,⟨⟨(R Z404 u104 104),Z4050,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1264,Z2094,Z3071⟩,⟨Z628,Z1423,Z2269,Z3424⟩,⟨Z926,Z1545,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3722⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3925,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u119 Z1162 119),(R Z1904 u97 97),Z2859⟩,⟨⟨(R u65 Z452 65),Z4076,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1297 18),(R u34 Z2131 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z671,Z1442,(R Z2324 u111 111),Z3538⟩,⟨(R u18 Z981 18),Z1649,Z2653,Z3773⟩⟩,⟨⟨⟨Z276,Z3955,Z276,Z276⟩,Z1210,(R u40 Z1959 40),Z2946⟩,⟨⟨(R Z533 u15 15),Z4122,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1343,Z2185,(R (R Z3225 u125 125) u128 128)⟩,⟨Z716,(R (R Z1496 u95 95) u125 125),Z2361,Z3594⟩,⟨Z1032,Z1765,(R Z2696 u114 114),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3875,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),(R u98 Z1827 98),Z2756⟩,⟨⟨Z342,Z4022,Z342,Z342⟩,Z1236,Z2067,Z2992⟩,⟨⟨Z600,Z4165,Z600,Z600⟩,Z1401,Z2233,Z3321⟩,⟨Z820,Z1529,(R u48 Z2448 48),Z3665⟩⟩,⟨⟨⟨Z172,Z3907,Z172,Z172⟩,Z1126,(R Z1875 u33 33),(R Z2802 u114 114)⟩,⟨⟨(R u1 Z420 1),Z4059,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1271,Z2106,Z3091⟩,⟨Z650,Z1427,Z2276,Z3456⟩,⟨(R Z940 u17 17),Z1551,(R (R Z2615 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3934,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,(R u34 Z1911 34),(R u40 Z2878 40)⟩,⟨⟨Z486,Z4104,Z486,Z486⟩,(R u18 Z1306 18),(R u98 Z2148 98),Z3195⟩,⟨Z699,Z1452,Z2329,Z3543⟩,⟨(R u82 Z998 82),(R (R Z1656 u95 95) u128 128),Z2664,Z3787⟩⟩,⟨⟨⟨Z287,Z3959,Z287,Z287⟩,Z1216,(R Z1984 u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z547,Z4129,Z547,Z547⟩,(R (R Z1366 u31 31) u59 59),(R Z2196 u59 59),(R Z3229 u128 128)⟩,⟨Z720,Z1500,Z2365,Z3613⟩,⟨Z1043,Z1777,Z2706,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1089 18),(R u98 Z1840 98),Z2768⟩,⟨⟨(R Z352 u79 79),Z4034,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1247,Z2077,Z2998⟩,⟨Z612,Z1407,(R u48 Z2241 48),Z3327⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1534,Z2488,Z3686⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,Z1135,Z1888,(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨(R u1 Z426 1),Z4063,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1280,(R Z2114 u97 97),(R Z3096 u59 59)⟩,⟨Z654,Z1432,(R Z2299 u61 61),Z3493⟩,⟨Z952,Z1618,(R u119 Z2621 119),Z3758⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3938,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1189,(R u34 Z1922 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4111,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u82 Z1323 82),(R u98 Z2157 98),(R Z3199 u61 61)⟩,⟨Z705,(R (R Z1471 u31 31) u61 61),(R u48 Z2333 48),Z3561⟩,⟨(R u82 Z1008 82),(R u98 Z1736 98),(R Z2673 u50 50),Z3800⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z3965 u15 15) u79 79),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1223,(R u48 (R u40 Z2013 40) 48),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z559 u79 79),Z4153,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1381,Z2211,(R u63 Z3266 63)⟩,⟨Z777,Z1504,(R Z2377 u112 112),Z3617⟩,⟨Z1052,Z1789,(R (R Z2724 u55 55) u61 61),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1108 82),Z1854,Z2782⟩,⟨⟨Z400,Z4044,Z400,Z400⟩,(R Z1256 u17 17),(R Z2088 u33 33),(R Z3013 u114 114)⟩,⟨Z616,Z1413,Z2257,Z3337⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1539,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3716⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3918,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z1898,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R u65 Z446 65),Z4069,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1287 u81 81),(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z666 u79 79),Z1438,Z2309,Z3517⟩,⟨(R Z966 u81 81),(R Z1629 u31 31),Z2636,Z3762⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3946,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1197,(R u98 Z1948 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z515,Z4118,Z515,Z515⟩,(R u82 Z1331 82),(R u98 Z2163 98),Z3221⟩,⟨Z711,Z1481,(R u48 Z2342 48),Z3579⟩,⟨(R u82 Z1012 82),Z1752,Z2690,Z3806⟩⟩,⟨⟨⟨Z316,(R (R Z3971 u15 15) u79 79),Z316,Z316⟩,Z1227,(R u40 Z2021 40),Z2969⟩,⟨⟨(R Z564 u79 79),Z4157,(R Z564 u79 79),(R Z564 u79 79)⟩,(R Z1391 u123 123),(R (R Z2221 u111 111) u123 123),(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u48 Z793 48),Z1512,(R u63 (R u48 Z2385 48) 63),Z3632⟩,⟨Z1064,(R Z1795 u97 97),(R u119 Z2730 119),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1075 u81 81),(R u40 (R u34 Z1810 34) 40),(R Z2751 u125 125)⟩,⟨⟨Z332,(R (R Z3979 u15 15) u79 79),Z332,Z332⟩,Z1232,(R u40 Z2034 40),(R Z2989 u50 50)⟩,⟨⟨Z597,Z4162,Z597,Z597⟩,Z1398,(R u48 Z2229 48),Z3317⟩,⟨Z814,Z1525,(R u63 Z2399 63),Z3641⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1119 82),Z1868,Z2799⟩,⟨⟨(R Z405 u104 104),Z4053,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1265,Z2096,Z3085⟩,⟨Z637,Z1424,(R Z2270 u112 112),Z3427⟩,⟨Z934,Z1546,Z2594,Z3724⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3928,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u119 Z1168 119),Z1905,(R u40 Z2871 40)⟩,⟨⟨Z455,Z4077,Z455,Z455⟩,(R u18 Z1299 18),(R u34 Z2132 34),(R Z3123 u128 128)⟩,⟨Z694,Z1444,(R (R Z2325 u111 111) u125 125),Z3539⟩,⟨(R u18 Z983 18),(R Z1653 u95 95),Z2654,Z3774⟩⟩,⟨⟨⟨Z277,Z3956,Z277,Z277⟩,Z1211,(R u40 Z1962 40),Z2947⟩,⟨⟨Z541,Z4123,Z541,Z541⟩,Z1344,(R Z2191 u59 59),(R (R Z3226 u125 125) u128 128)⟩,⟨Z717,(R (R Z1497 u95 95) u125 125),Z2362,Z3595⟩,⟨Z1037,Z1766,(R Z2697 u114 114),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3880,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R u98 Z1828 98),Z2761⟩,⟨⟨(R Z347 u79 79),Z4024,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1239,Z2070,Z2994⟩,⟨⟨Z604,Z4166,Z604,Z604⟩,Z1403,(R u48 Z2235 48),Z3323⟩,⟨(R (R Z825 u79 79) u112 112),Z1530,(R u48 (R u40 Z2450 40) 48),Z3670⟩⟩,⟨⟨⟨Z174,Z3908,Z174,Z174⟩,Z1129,Z1880,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1273,Z2109,(R Z3092 u59 59)⟩,⟨Z651,Z1428,Z2281,Z3488⟩,⟨(R Z941 u17 17),Z1552,(R (R Z2616 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3935,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1184,(R u40 (R u34 Z1916 34) 40),(R Z2881 u55 55)⟩,⟨⟨Z489,Z4108,Z489,Z489⟩,(R u82 Z1316 82),(R u98 Z2151 98),Z3196⟩,⟨Z700,Z1455,(R u48 Z2330 48),Z3553⟩,⟨(R u82 Z999 82),(R (R Z1657 u95 95) u128 128),Z2665,Z3789⟩⟩,⟨⟨⟨Z288,Z3960,Z288,Z288⟩,Z1217,(R u119 Z1996 119),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,(R (R Z1367 u31 31) u59 59),Z2198,(R u63 Z3235 63)⟩,⟨Z721,Z1501,Z2374,Z3614⟩,⟨(R Z1046 u17 17),Z1779,Z2719,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3884,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),(R u98 Z1841 98),(R Z2778 u50 50)⟩,⟨⟨Z353,Z4035,Z353,Z353⟩,Z1248,Z2080,Z3003⟩,⟨Z613,Z1410,(R u48 Z2242 48),Z3328⟩,⟨(R u82 Z906 82),Z1535,Z2499,Z3690⟩⟩,⟨⟨⟨Z185,Z3915,Z185,Z185⟩,Z1141,Z1892,(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R u65 Z437 65),Z4064,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1282 u81 81),(R Z2115 u97 97),Z3111⟩,⟨Z663,Z1433,(R Z2300 u61 61),Z3495⟩,⟨Z960,Z1620,Z2623,Z3759⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3939,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1190,(R u98 Z1936 98),Z2912⟩,⟨⟨(R Z509 u66 66),Z4112,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1325 82),(R u98 Z2158 98),(R Z3200 u61 61)⟩,⟨Z706,(R (R Z1473 u31 31) u61 61),Z2335,Z3572⟩,⟨(R u82 Z1009 82),(R u98 Z1739 98),Z2678,Z3801⟩⟩,⟨⟨⟨Z300,(R (R Z3966 u15 15) u79 79),Z300,Z300⟩,Z1224,(R u48 (R u40 Z2016 40) 48),Z2965⟩,⟨⟨(R Z560 u79 79),Z4154,(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1388 u95 95),(R (R Z2217 u111 111) u123 123),(R u63 (R u48 Z3267 48) 63)⟩,⟨Z789,Z1507,(R Z2378 u112 112),Z3618⟩,⟨Z1057,Z1790,(R (R Z2726 u55 55) u61 61),Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1109 82),Z1855,Z2787⟩,⟨⟨(R Z401 u104 104),Z4045,(R Z401 u104 104),(R Z401 u104 104)⟩,(R Z1259 u17 17),(R Z2089 u33 33),(R Z3015 u114 114)⟩,⟨Z617,Z1414,Z2258,Z3339⟩,⟨Z917,Z1540,Z2525,Z3718⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z3919 u15 15) u79 79),(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1155 u31 31) u55 55),(R Z1899 u97 97),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨(R u65 Z447 65),Z4073,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1288,(R u34 Z2122 34),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z667 u79 79),Z1439,Z2311,Z3521⟩,⟨Z970,(R Z1630 u31 31),(R Z2644 u123 123),Z3763⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3949,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1199,(R u98 Z1949 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z522,Z4119,Z522,Z522⟩,(R u82 Z1332 82),Z2170,Z3222⟩,⟨Z713,Z1490,(R u48 Z2343 48),Z3585⟩,⟨Z1023,Z1754,Z2691,Z3810⟩⟩,⟨⟨⟨Z319,(R (R Z3975 u15 15) u79 79),Z319,Z319⟩,Z1228,(R u48 (R u40 Z2025 40) 48),Z2971⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),(R u63 Z3271 63)⟩,⟨Z794,Z1513,(R u63 (R u48 Z2388 48) 63),Z3633⟩,⟨Z1069,(R Z1796 u97 97),Z2733,Z3860⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
