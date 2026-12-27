import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2568015 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619602099) (lf 16443662515) (lf 15436374118)) (node (lf 14161436819) (lf 8389107757) (lf 3326211) (lf 133055537627226)) (node (lf 10551960965571011592206) (lf 16443416787) (lf 3391835) (lf 10551960965571011592206)) (node (lf 1400875) (lf 1089999767986790562) (lf 16643981328) (lf 1400875))) (node (node (lf 10134610055) (lf 16443187381) (lf 9298262528114529304756) (lf 128654538260526)) (node (lf 47832447049751) (lf 1876181) (lf 3178789) (lf 136354877866086)) (node (lf 2214797329) (lf 12617996333166656897094) (lf 3244397) (lf 2214797329)) (node (lf 6862972516324592599178) (lf 15503777959) (lf 138548666662936) (lf 6862972516324592599178))) (node (node (lf 5033385995) (lf 101717107875993) (lf 1693423836756607080) (lf 12482797626)) (node (lf 828746454143238280) (lf 15772377291) (lf 3522863) (lf 828746454143238280)) (node (lf 1482925) (lf 16711884953) (lf 3408249) (lf 1482925)) (node (lf 25841409253391) (lf 1630361895557480490) (lf 16643981340) (lf 25841409253391))) (node (node (lf 10671480967) (lf 103916399583387) (lf 139104060407996) (lf 16643981379)) (node (lf 120407194820747) (lf 102157552558725185994768402) (lf 3473729) (lf 120407194820747)) (node (lf 100617059360903) (lf 16980353243) (lf 3506559) (lf 100617059360903)) (node (lf 7583703087) (lf 138554371817700) (lf 136350046027806) (lf 7583703087)))) (node (node (node (lf 1204363) (lf 133603213598867) (lf 66528306159669) (lf 1335408)) (node (lf 46731190542357) (lf 138551150149804) (lf 3482023) (lf 15704342629)) (node (lf 10671571086) (lf 14832803989) (lf 3162467) (lf 10671571086)) (node (lf 32438747488267) (lf 958565) (lf 10939990040) (lf 32438747488267))) (node (node (lf 13356032135) (lf 30239992635415) (lf 2040023) (lf 138550143057966)) (node (lf 87421443301511) (lf 12027664485213765386246) (lf 3309861) (lf 136355146301546)) (node (lf 811043) (lf 12617996332616565440534) (lf 3441009) (lf 811043)) (node (lf 3020251149) (lf 62129454243913) (lf 11677319196) (lf 3020251149))) (node (node (lf 13624270987) (lf 1116994424628641944) (lf 1121530463204868280) (lf 15369453626)) (node (lf 1269787) (lf 128657491845258) (lf 3424567) (lf 1269787)) (node (lf 1368103) (lf 12765570287955625000986) (lf 3539321) (lf 1368103)) (node (lf 1360112928808026126) (lf 129758144512170) (lf 95668115193886) (lf 1360112928808026126))) (node (node (lf 1812111379) (lf 103366643826842) (lf 8658067577) (lf 15369683030)) (node (lf 981871590588432522) (lf 133605361361107) (lf 3178821) (lf 981871590588432522)) (node (lf 1384489) (lf 6376087639) (lf 10603446288) (lf 1384489)) (node (lf 7583703081) (lf 1657395039200706664) (lf 12214255651) (lf 7583703081)))) (node (node (node (lf 1105927) (lf 8929061900174174208146) (lf 112434676543674628493180980) (lf 100067235512366)) (node (lf 17044108140563) (lf 175930450870304) (lf 3424537) (lf 16241279077)) (node (lf 18144022470673) (lf 48934106587207) (lf 3408231) (lf 18144022470673)) (node (lf 90068884478223274941366282) (lf 2007269) (lf 117657945423896) (lf 90068884478223274941366282))) (node (node (lf 40133852274697) (lf 1396146124410372118) (lf 1990839) (lf 119858981978166)) (node (lf 100615985488019) (lf 15503777927) (lf 3424553) (lf 16912449648)) (node (lf 1859747) (lf 66526426882133) (lf 3359091) (lf 1859747)) (node (lf 12684992683) (lf 66528037642313) (lf 14362001436) (lf 12684992683))) (node (node (lf 1171471) (lf 33539064422427) (lf 14020102025498824900668) (lf 136351925076026)) (node (lf 50029859659795) (lf 1663175) (lf 3359035) (lf 50029859659795)) (node (lf 30239724199943) (lf 120410684874907) (lf 3391869) (lf 30239724199943)) (node (lf 96768768655502) (lf 68727060930667) (lf 117658348077086) (lf 96768768655502))) (node (node (lf 5570256915) (lf 4094124085) (lf 1056889) (lf 133055269191766)) (node (lf 1302559) (lf 1089988771796639890) (lf 3211591) (lf 1302559)) (node (lf 10920940892388331929608) (lf 1802456) (lf 12482723856) (lf 10920940892388331929608)) (node (lf 32439284441139) (lf 1990771) (lf 1335363) (lf 32439284441139)))) (node (node (node (lf 4764852231) (lf 12685058227) (lf 139104933028053) (lf 119858445107246)) (node (lf 30238650327059) (lf 614467) (lf 3408159) (lf 16913309820)) (node (lf 2214846481) (lf 52232641470535) (lf 3391851) (lf 2214846481)) (node (lf 129205167038635) (lf 1612345848116068390) (lf 128653061865496) (lf 129205167038635))) (node (node (lf 1812062219) (lf 12282388631) (lf 1117025763931635894) (lf 12214730806)) (node (lf 118209782210711) (lf 7047028745) (lf 3359023) (lf 118209782210711)) (node (lf 1482915) (lf 16711885015) (lf 3539315) (lf 1482915)) (node (lf 15906349229) (lf 58830516477995) (lf 15435874332) (lf 15906349229))) (node (node (lf 96217938911371) (lf 1414163272302936090) (lf 139104127525053) (lf 1876035)) (node (lf 50031738707979) (lf 1728595) (lf 3350935) (lf 50031738707979)) (node (lf 88859811084653856798556166) (lf 120410617757850) (lf 3383707) (lf 88859811084653856798556166)) (node (lf 62125695688749) (lf 68727060930605) (lf 126454441230366) (lf 62125695688749))) (node (node (lf 12013723795) (lf 33539064504349) (lf 3195139) (lf 15369715802)) (node (lf 10551681742394114621454) (lf 7852466261) (lf 3342675) (lf 10551681742394114621454)) (node (lf 15637749927) (lf 106994141352965631956762658) (lf 15435874320) (lf 15637749927)) (node (lf 32439284424723) (lf 1666395641519816754) (lf 14631067738) (lf 32439284424723))))) (node (node (node (node (lf 1138823) (lf 102816485367955) (lf 1099011914909499570) (lf 15704342563)) (node (lf 7748434236364146507923) (lf 8389107741) (lf 3350935) (lf 136354072559706)) (node (lf 87421577519247) (lf 14832836821) (lf 3490139) (lf 87421577519247)) (node (lf 32438747504683) (lf 827491) (lf 16912449552) (lf 32438747504683))) (node (node (lf 11208351879) (lf 12685058197) (lf 9298276040562678857908) (lf 11677859886)) (node (lf 47832446984199) (lf 1867988) (lf 3195173) (lf 138553901154406)) (node (lf 319523) (lf 12617996333166656897046) (lf 3342701) (lf 319523)) (node (lf 8633859947400709554314) (lf 1044962122311188646) (lf 10603446300) (lf 8633859947400709554314))) (node (node (lf 5033517067) (lf 833265998702641304) (lf 1693423836756607064) (lf 117660227125306)) (node (lf 972861642219094152) (lf 14698504331) (lf 3277107) (lf 972861642219094152)) (node (lf 1876141) (lf 1794139) (lf 3424633) (lf 1876141)) (node (lf 1360113478899417126) (lf 130307900137643) (lf 16912449564) (lf 1360113478899417126))) (node (node (lf 11745222791) (lf 102816351084699) (lf 1139544861982818492) (lf 16912449603)) (node (lf 120409073901723) (lf 102158438020455122562727954) (lf 3506497) (lf 120409073901723)) (node (lf 127005875364007) (lf 139103053766869) (lf 3539327) (lf 127005875364007)) (node (lf 62125695688721) (lf 130307833233580) (lf 138549069316126) (lf 62125695688721)))) (node (node (node (lf 1335435) (lf 6863008549520194945170) (lf 64329148440629) (lf 16241680498)) (node (lf 117108257235091) (lf 4094042145) (lf 3514795) (lf 15705350250)) (node (lf 10671538318) (lf 9003002018649834406036) (lf 3309923) (lf 10671538318)) (node (lf 58827831894059) (lf 1876195) (lf 95667712540696) (lf 58827831894059))) (node (node (lf 13745036271623) (lf 170427993702438) (lf 2039991) (lf 102266795671606)) (node (lf 100615985504407) (lf 12027736542807803314182) (lf 3326245) (lf 138554169589866)) (node (lf 1368227) (lf 14430036119) (lf 3457393) (lf 1368227)) (node (lf 4094042157) (lf 62129454243881) (lf 12214255644) (lf 4094042157))) (node (node (lf 11476885643) (lf 1531963) (lf 2072701) (lf 126456320278586)) (node (lf 32437673631771) (lf 6241755211) (lf 3473719) (lf 32437673631771)) (node (lf 30239724216359) (lf 12765570287955624935450) (lf 3187075) (lf 30239724216359)) (node (lf 96218744414351) (lf 129758144315562) (lf 100066161770526) (lf 96218744414351))) (node (node (lf 1812127763) (lf 103366643761306) (lf 8658067569) (lf 126458199326806)) (node (lf 981886983751221386) (lf 120410819158163) (lf 3227973) (lf 981886983751221386)) (node (lf 3288670247) (lf 6376087583) (lf 1335312) (lf 3288670247)) (node (lf 7583703057) (lf 13577380161132188991536) (lf 12215148598) (lf 7583703057)))) (node (node (node (lf 1006706695) (lf 4094074931) (lf 112434676557187076642734132) (lf 102266258800686)) (node (lf 30238650343447) (lf 1441222253529661472) (lf 3490073) (lf 16242221170)) (node (lf 2214846493) (lf 52232775721031) (lf 3424615) (lf 2214846493)) (node (lf 90068884532266470469812234) (lf 1892455) (lf 119856968712216) (lf 90068884532266470469812234))) (node (node (lf 11275411590) (lf 12416639155) (lf 1892567) (lf 15369420854)) (node (lf 118208171532435) (lf 126458200121478) (lf 3162411) (lf 136355683172466)) (node (lf 368681) (lf 66526426882121) (lf 3391859) (lf 368681)) (node (lf 15906218155) (lf 66528037642281) (lf 14630469660) (lf 15906218155))) (node (node (lf 25839664226315) (lf 32439015923739) (lf 14020102025498824769596) (lf 138550948364346)) (node (lf 50029859659787) (lf 1663119) (lf 3391803) (lf 50029859659787)) (node (lf 56628540203047) (lf 120960977617098) (lf 3416479) (lf 56628540203047)) (node (lf 96218677297294) (lf 62129722712141) (lf 119857371365406) (lf 96218677297294))) (node (node (lf 10403094675) (lf 4094124077) (lf 1056881) (lf 136353804124246)) (node (lf 18144022454287) (lf 1744981) (lf 3342663) (lf 18144022454287)) (node (lf 11879653543) (lf 1859683) (lf 14362001424) (lf 11879653543)) (node (lf 63225610018867) (lf 64329148555315) (lf 14362001443) (lf 63225610018867)))) (node (node (node (lf 2617434119) (lf 12148170901) (lf 139104664330421) (lf 11677769774)) (node (lf 47830836371475) (lf 680003) (lf 3440927) (lf 128658296356966)) (node (lf 18143888220177) (lf 52232641470487) (lf 3441003) (lf 18143888220177)) (node (lf 102816082649227) (lf 1612345298024710182) (lf 10201464856) (lf 102816082649227))) (node (node (lf 2885804043) (lf 12282290327) (lf 2039929) (lf 133053121708086)) (node (lf 7896026202252887867526) (lf 1663051) (lf 3408175) (lf 7896026202252887867526)) (node (lf 1417385) (lf 14564384921) (lf 3342709) (lf 1417385)) (node (lf 1433647) (lf 1630362445917470794) (lf 15704342556) (lf 1433647))) (node (node (lf 10671480971) (lf 1414162721943142426) (lf 139104597410012) (lf 15435874371)) (node (lf 102815008776339) (lf 63227623530515) (lf 3375425) (lf 102815008776339)) (node (lf 100617059377319) (lf 1810525) (lf 3408255) (lf 100617059377319)) (node (lf 3288719401) (lf 62129722466349) (lf 128653464518686) (lf 3288719401))) (node (node (lf 14161207443) (lf 68723570860085) (lf 3227907) (lf 126458467762266)) (node (lf 10551960966121102983190) (lf 7852499029) (lf 3359063) (lf 10551960966121102983190)) (node (lf 12416589993) (lf 106994141370980030466244642) (lf 15704342544) (lf 12416589993)) (node (lf 63225878470707) (lf 1666395641519685682) (lf 1876003) (lf 63225878470707))))) (node (node (node (node (lf 1204359) (lf 102816619585683) (lf 2007157) (lf 15704809578)) (node (lf 15944596496403) (lf 139100906021045) (lf 3416479) (lf 138553095848026)) (node (lf 87421510402190) (lf 16443449557) (lf 3318163) (lf 87421510402190)) (node (lf 25841543503883) (lf 860261) (lf 10200776728) (lf 25841543503883))) (node (node (lf 11208417415) (lf 16443220149) (lf 2040051) (lf 133052584837166)) (node (lf 87421443301523) (lf 1630279) (lf 3227941) (lf 15704391786)) (node (lf 352291) (lf 12617969311018801217558) (lf 3375473) (lf 352291)) (node (lf 8633913990596238000266) (lf 1908841) (lf 286748) (lf 8633913990596238000266))) (node (node (lf 10403045515) (lf 1116994424628740248) (lf 1693423836756508760) (lf 119859250413626)) (node (lf 972878684850667668) (lf 15772246155) (lf 3359031) (lf 972878684850667668)) (node (lf 1876149) (lf 52232909905947) (lf 3449251) (lf 1876149)) (node (lf 1360113478899417102) (lf 129207851638955) (lf 10603487262) (lf 1360113478899417102))) (node (node (lf 11745353871) (lf 846779546229620890) (lf 1056863) (lf 119861129461846)) (node (lf 120409073868947) (lf 120410953392339) (lf 3522881) (lf 120409073868947)) (node (lf 127005338427527) (lf 16980353237) (lf 10200743952) (lf 127005338427527)) (node (lf 7583703085) (lf 138554371768492) (lf 11677319203) (lf 7583703085)))) (node (node (node (lf 1335443) (lf 8929061901273753084066) (lf 68727597867093) (lf 16644333688)) (node (lf 116560313360530) (lf 175925887369248) (lf 3547567) (lf 917605)) (node (lf 87421510402190) (lf 1761367) (lf 3342691) (lf 87421510402190)) (node (lf 58827026554891) (lf 1908965) (lf 100065759117336) (lf 58827026554891))) (node (node (lf 22541129293831) (lf 170427993702422) (lf 1990887) (lf 12214362166)) (node (lf 118208171548823) (lf 15503909063) (lf 3162407) (lf 16241279088)) (node (lf 1400995) (lf 972895731106496662) (lf 3482023) (lf 1400995)) (node (lf 7315267629) (lf 66527500754985) (lf 12482723868) (lf 7315267629))) (node (node (lf 13624369291) (lf 33539064487979) (lf 68727329366077) (lf 128655343566906)) (node (lf 50029859676187) (lf 7315497035) (lf 3506487) (lf 50029859676187)) (node (lf 56628003282983) (lf 12765570287405265141786) (lf 3219847) (lf 56628003282983)) (node (lf 96768768688294) (lf 129207784521898) (lf 102265185058846) (lf 96768768688294))) (node (node (lf 3422740499) (lf 102816283967642) (lf 1056893) (lf 128657222615126)) (node (lf 8043618172539877081226) (lf 120410953375891) (lf 3293509) (lf 8043618172539877081226)) (node (lf 3288670217) (lf 6376054815) (lf 11677319184) (lf 3288670217)) (node (lf 11879678120) (lf 1657395039200706608) (lf 12482723875) (lf 11879678120)))) (node (node (node (lf 1543626759) (lf 7852171315) (lf 139104664576213) (lf 11677491246)) (node (lf 47830836387863) (lf 175930450772000) (lf 3391773) (lf 16644874360)) (node (lf 18144022437905) (lf 52232775720983) (lf 3457383) (lf 18144022437905)) (node (lf 102816082665643) (lf 1612345848116297798) (lf 15369175064) (lf 102816082665643))) (node (node (lf 1138699) (lf 100617327796375) (lf 1892535) (lf 126456051843126)) (node (lf 100615985488007) (lf 5973286983) (lf 3244331) (lf 138554706460786)) (node (lf 10773348927599370633250) (lf 66526426882073) (lf 3424627) (lf 10773348927599370633250)) (node (lf 12685025453) (lf 136355080077480) (lf 827420) (lf 12685025453))) (node (node (lf 25840603766799) (lf 1414163272303001642) (lf 14020102025498287898684) (lf 14362001475)) (node (lf 50031738740763) (lf 1630351) (lf 3440955) (lf 50031738740763)) (node (lf 56628003266567) (lf 120960977617050) (lf 3473789) (lf 56628003266567)) (node (lf 1450033) (lf 68726792478765) (lf 10604027934) (lf 1450033))) (node (node (lf 12013707411) (lf 4094124061) (lf 3162371) (lf 138552827412566)) (node (lf 18144022421519) (lf 5973385299) (lf 3342667) (lf 18144022421519)) (node (lf 12416524455) (lf 63229100089443) (lf 14630469648) (lf 12416524455)) (node (lf 63225878454323) (lf 64329148424243) (lf 14362632278) (lf 63225878454323)))) (node (node (node (lf 4764917767) (lf 16443154611) (lf 9298276040563618513076) (lf 15369355310)) (node (lf 47832446984211) (lf 811075) (lf 3490079) (lf 15435956326)) (node (lf 2214830105) (lf 47834326425623) (lf 3457387) (lf 2214830105)) (node (lf 129205167055019) (lf 15504007367) (lf 133051108442136) (lf 129205167055019))) (node (node (lf 5033287691) (lf 828762948696850582) (lf 66528306077785) (lf 136351656640566)) (node (lf 10330573015638421454868) (lf 58829979607051) (lf 3440943) (lf 10330573015638421454868)) (node (lf 1482921) (lf 16711885013) (lf 3252619) (lf 1482921)) (node (lf 26941189349415) (lf 1630362445917470762) (lf 917532) (lf 26941189349415))) (node (node (lf 11745222795) (lf 103916399648939) (lf 139104597409980) (lf 15704342595)) (node (lf 120407194820755) (lf 63228026216531) (lf 3408193) (lf 120407194820755)) (node (lf 96218610196615) (lf 68725718605853) (lf 3441023) (lf 96218610196615)) (node (lf 62125695688745) (lf 110016824881924623227781164) (lf 10604118046) (lf 62125695688745))) (node (node (lf 12013756563) (lf 68723570860061) (lf 3285391) (lf 128657491050586)) (node (lf 10551960966121102983182) (lf 14564368595) (lf 3424599) (lf 10551960966121102983182)) (node (lf 15637815465) (lf 1053968771944571042) (lf 917520) (lf 15637815465)) (node (lf 63225610002451) (lf 1666395090623021106) (lf 1876131) (lf 63225610002451))))) (node (node (node (node (lf 1335431) (lf 133603213631667) (lf 68727597867123) (lf 917539)) (node (lf 29139004497941) (lf 139100906021037) (lf 3449251) (lf 15436914790)) (node (lf 10671571094) (lf 16443482325) (lf 3514795) (lf 10671571094)) (node (lf 58827026571307) (lf 893029) (lf 86871619387416) (lf 58827026571307))) (node (node (lf 13355901063) (lf 1499191) (lf 2040039) (lf 136351119769646)) (node (lf 100615582834835) (lf 56630687883271) (lf 3260709) (lf 133056611369066)) (node (lf 417827) (lf 12617996333166656798742) (lf 3408241) (lf 417827)) (node (lf 4094009387) (lf 66528037642343) (lf 1335324) (lf 4094009387))) (node (node (lf 11476787339) (lf 9150418326558640242840) (lf 16711884985) (lf 12483076154)) (node (lf 7969822186296669536392) (lf 129207314768011) (lf 3408183) (lf 7969822186296669536392)) (node (lf 1026919682631073954) (lf 50033349713947) (lf 3473785) (lf 1026919682631073954)) (node (lf 1360113478899384334) (lf 129758144512202) (lf 10940039198) (lf 1360113478899384334))) (node (node (lf 1204243) (lf 103366643826858) (lf 25636634718) (lf 14362124374)) (node (lf 120409073868939) (lf 133605092925651) (lf 3547567) (lf 120409073868939)) (node (lf 8486322021408760414342) (lf 138553297944788) (lf 229392) (lf 8486322021408760414342)) (node (lf 3288670225) (lf 62129722695729) (lf 11678277678) (lf 3288670225)))) (node (node (node (lf 89070240874630) (lf 8929043885775664726162) (lf 68727597867061) (lf 16912769148)) (node (lf 1237015) (lf 175930450870320) (lf 3383707) (lf 1876080)) (node (lf 18144022470681) (lf 52232775721043) (lf 3359079) (lf 18144022470681)) (node (lf 90067113590792198824411146) (lf 1941733) (lf 102264782405656) (lf 90067113590792198824411146))) (node (node (lf 22541666230281) (lf 170427993604118) (lf 1990871) (lf 117659958689846)) (node (lf 100615582834823) (lf 14430036103) (lf 3309863) (lf 16643981424)) (node (lf 1466531) (lf 1777753) (lf 3539313) (lf 1466531)) (node (lf 11879686315) (lf 57731273269289) (lf 548892) (lf 11879686315))) (node (node (lf 13624500363) (lf 33539064487963) (lf 14020102025498824900700) (lf 12483166266)) (node (lf 50031738724379) (lf 7315628109) (lf 3522871) (lf 50031738724379)) (node (lf 56628540153895) (lf 121510733373595) (lf 3375485) (lf 56628540153895)) (node (lf 96768768688270) (lf 1941613) (lf 10603749406) (lf 96768768688270))) (node (node (lf 3422773267) (lf 1548349) (lf 8658034801) (lf 14362214486)) (node (lf 85837127663781805736280076) (lf 133605361344659) (lf 3342661) (lf 85837127663781805736280076)) (node (lf 7046832169) (lf 1810649) (lf 12214255632) (lf 7046832169)) (node (lf 1466419) (lf 1657395039200673840) (lf 12483584058) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 4094074901) (lf 134706483601589) (lf 117659421818926)) (node (lf 47832447000599) (lf 581699) (lf 3359007) (lf 16912449637)) (node (lf 2214846489) (lf 48934106488855) (lf 3359083) (lf 2214846489)) (node (lf 129204361732267) (lf 1612345848116297766) (lf 126454038577176) (lf 129204361732267))) (node (node (lf 2885787659) (lf 12282388647) (lf 1761463) (lf 128655075131446)) (node (lf 118208171532423) (lf 7047028807) (lf 3309867) (lf 138555109113976)) (node (lf 1417379) (lf 14564384981) (lf 3473779) (lf 1417379)) (node (lf 15906250925) (lf 1925227) (lf 1875996) (lf 15906250925))) (node (node (lf 25840603750407) (lf 1414163272303001626) (lf 139104664395965) (lf 14630469699)) (node (lf 50031738707987) (lf 13557612686) (lf 3522875) (lf 50031738707987)) (node (lf 56628540137479) (lf 120960977551514) (lf 3359103) (lf 56628540137479)) (node (lf 3288719405) (lf 68727060930637) (lf 15369224222) (lf 3288719405))) (node (node (lf 10403111059) (lf 8389107771) (lf 3187075) (lf 14630559834)) (node (lf 52228882915351) (lf 7852433491) (lf 3162451) (lf 52228882915351)) (node (lf 11342766217) (lf 106993846205060452603936802) (lf 1875984) (lf 11342766217)) (node (lf 63225475784723) (lf 1666395641519816786) (lf 14630469667) (lf 63225475784723)))) (node (node (node (lf 9597689991) (lf 12685090997) (lf 9150688575524852891828) (lf 126455514972206)) (node (lf 30238650327047) (lf 11953940565911115726914) (lf 3522847) (lf 133056342933606)) (node (lf 2214830097) (lf 52232641372183) (lf 3178861) (lf 2214830097)) (node (lf 129204361715851) (lf 15504007335) (lf 136349643374616) (lf 129204361715851))) (node (node (lf 2885902347) (lf 101717107974297) (lf 13872528070710125199448) (lf 138550679928886)) (node (lf 10330573015638421454856) (lf 12175256454401242972170) (lf 3457327) (lf 10330573015638421454856)) (node (lf 1876137) (lf 14564368537) (lf 3375481) (lf 1876137)) (node (lf 26941189316623) (lf 1630362445917274154) (lf 16241279004) (lf 26941189316623))) (node (node (lf 96217938911367) (lf 103916399648923) (lf 139104597278908) (lf 917571)) (node (lf 102815008776331) (lf 50033618214931) (lf 3440961) (lf 102815008776331)) (node (lf 127005338443943) (lf 14832853205) (lf 3473791) (lf 127005338443943)) (node (lf 3288719377) (lf 139104127639725) (lf 133051511095326) (lf 3288719377))) (node (node (lf 14161240211) (lf 4094009373) (lf 3293443) (lf 14630649946)) (node (lf 10551960966121102950414) (lf 14832804051) (lf 3490135) (lf 10551960966121102950414)) (node (lf 12416524425) (lf 1089997568963535010) (lf 16241278992) (lf 12416524425)) (node (lf 92487031319405306755432466) (lf 16443662547) (lf 15435874339) (lf 92487031319405306755432466))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ae60f581e10ad9 0x1aee14b829d0729 0x143a35ec6b907dd 0x156424b46bf8ab2) (w 0x12f2360c4db092f 0x156426d44bd8a8a 0x1b1606a80fa8d87 0x150a272c48d09c9)) (q (w 0x151429446c78a8a 0x7ac14a46c98a86 0x1b362ac84b88d97 0x10fa367c1eb07dd) (w 0x1584233443f874e 0x1274368c48b0ac3 0x119a36ac0ff0da7 0x14fc36bc48f0aae))) (q (q (w 0x1b6e2ac853e8db3 0x1b7624385430885 0x10fc1ca86bf0a7d 0x156426846df874e) (w 0x13b428284a88dc3 0x110a371c29f026a 0x122428a46e58db2 0x10fa374c39b0dcf)) (q (w 0x1b0c25c46d98db2 0x1b6e36d84c48973 0x1492375c2c106a5 0x123424f46ed8ab2) (w 0x1bbe0ce81d2893f 0x9aa378c1530385 0x12342b146f38302 0x9d42de46f588ce)))) (q (q (q (w 0x1be6054810a8def 0x71235ec3a70d79 0x82400746fb8316 0x2e408646fd825e) (w 0x1c0613b828e8dff 0x1c0e0f081c30972 0xfaa287c6ed0a1d 0x1172382c4450d92)) (q (w 0x136a383c1b10366 0xb042dd47098dc2 0xbf4151470b8b66 0x3fa386c35506e2) (w 0x42a387c2930d82 0x1940844711815a 0x17d62fa800e8e27 0x1c5619d80ad0185))) (q (q (w 0x132238bc0650c21 0x154c26e4719890e 0x1c76149871b8aa2 0x134a38fc3690ba5) (w 0x1c8e24c87218aa6 0x19d22fcc5f9001d 0x3a392c68506d2 0x17bc00747278c1e)) (q (w 0x1ca61b282a28bdf 0x1574233472b86e2 0x1cbe19f82a28e5b 0x1bd426747318e56) (w 0x1cce03286188deb 0xda439ac6690e61 0x1ce602d85f88e6f 0x71c39dc489097d))))) (q (q (q (q (w 0x16c007473d89c2 0x178c1b686748e7f 0x18bc1b486308e83 0x19a41b486788e87) (w 0xa8c2fe800e8e8b 0x13162ac84c48bfb 0x136a3a3c6db045d 0x1d2e1178749898a)) (q (w 0x1274117848b0999 0xe3c1c8845a8e9b 0x1d462a284fc8e9f 0x156427d47538936) (w 0x126a3aac53f09f7 0x17ac00747578e32 0x1d66296855e8bd7 0x71c25fc467097e))) (q (q (w 0x130624684c08eb7 0x12723aec5530aa1 0x194086448b8916 0x37c02d8108893b) (w 0x1d8603281ce8ebf 0x129c0ff847d0985 0x1a64307814683ff 0x4d424184aa88fb)) (q (w 0x129e16183568907 0x422255c07b06a9 0x29408344c380b2 0x17e23b1c0db0c1f) (w 0x1d9607180df01b6 0x4323b3c19d0399 0x3a3b4c0df00b2 0x41a3b5c0df01b6)))) (q (q (q (w 0x154c280476d81ba 0x121c28983988edf 0x12f625e84c8890f 0x13262e4836d0c2d) (w 0x1dc62eb836d0cd1 0x199238fc71f0ba1 0x1c7e38f836d06d6 0x74a3b9c2c306a5)) (q (w 0x9d42e1477582c6 0x1b0c2ab477784ee 0x16e2361c4670526 0x18a23bcc64b04ea) (w 0x1a0a3bdc5a90506 0xe623bec5e106d6 0xdb4339477f874e 0x143c1f747818bc2))) (q (q (w 0x1e162f3800e8f07 0x1ce03983090119 0x2362ef83750bb5 0x110a3c3c4890a55) (w 0x156428b4789880e 0xfa436484448f17 0x123c26882588f1b 0x9f40c5825889a3)) (q (w 0x92409e82448f1f 0x4ec0a08246848b 0x9260ef8294848f 0x11940ef873d0529) (w 0x1e4e16c832c8f23 0xb5a29ac5450a69 0x1bb428b47958592 0xef4376c3eb0a2f)))))) (q (q (q (q (q (w 0x1e662ac85308f2f 0xa423cdc20504d1 0x14923cec4530e36 0x14fc222479f8f32) (w 0x19bc21786ac8f43 0x10cc217869e8f47 0x19ac21686708f4b 0xe9c3c647a58f4a)) (q (w 0x15023c6c46507a2 0x110422787a78eba 0x1eae07181088f53 0x1eb6148870904ad) (w 0x9a413681b10345 0x1ec62a584748f5f 0x1ece09a80010942 0x17820c3c187031a))) (q (q (w 0x154c299418d880e 0x110c18a822c8f6b 0x123c242853f098e 0xc5623285310a66) (w 0xc3c11686db0885 0x119418a83fb0636 0x92626d8248862b 0xc6e29985530a21)) (q (w 0x121635084330ce5 0x121421384290cd5 0x6360c685e2890b 0x131e21284290ce1) (w 0x131c359842f0ce5 0x18bc21886708a23 0x10dc217863a8a67 0x12e414945338a66)))) (q (q (q (w 0x11d4000463b838a 0x7ec3d2447588ee 0x1b6e3ae852688ef 0x12ae06e84ab0219) (w 0x6923dbc2b305ad 0x6be0e981d1035e 0x1ee6095812d03a5 0x1c2412c41af835e)) (q (w 0x1c2623282770522 0x114a246c48d09ad 0x54c1cd44d7880e 0x4c41c5837e8f77) (w 0x1efe370854e8f7b 0xb5a3e0c0610215 0x101c18a47c38582 0x1e823e3c1fb0f8b))) (q (q (w 0xe9c22247c9874e 0x122624484e08f97 0x1f360a4818103a5 0x1f3e23282750f59) (w 0x14aa3e8c19d039d 0x9bc22f44898912 0x1f3a3eac4050fa7 0x136c14a47d783f6)) (q (w 0x1f6e0fd83fc8fb3 0x1f76213842506fd 0x1f7e218843506fd 0x184032876b0341) (w 0x4b4083810b0096 0xd8e1b182a28fc3 0xc1420f47e386a6 0x1f9e07283548fcb))))) (q (q (q (q (w 0x73a28ec52d0a39 0x73a3f4c1b3036e 0x11843f5c1b1036a 0x5cc0e747e98fd2) (w 0x5cc01281668fdb 0x16ca3f7c1cf03a6 0x12c0e947f18fae 0x95a3fac1af0fe7)) (q (w 0x1ee43c247f783f6 0x154c28c47f9801e 0x1fee18082f08a33 0x11823fec48d04a9) (w 0x152c27b47ff860e 0x20061af82a289ef 0x1943c2480386e2 0xb041ac480580c2))) (q (q (w 0x1be603086f8900f 0x1ebe136812d0f5d 0x15f2404c4650d95 0x1112405c62303be) (w 0x784405480d866a 0x1ae4405480f8376 0x1f2e23287ca9017 0xfb2408c3d108a9)) (q (w 0x1514289481387a2 0xab615682d6902b 0x7b240bc3030545 0xc141b848198282) (w 0x207619b82a29037 0x12f611784bd0385 0xdd4247853107ed 0xfbc2878398891f)))) (q (q (q (w 0x1cec0e2450f88ca 0x1cee03282d68a63 0x207e2fc83690be9 0xfb22c4c589001d) (w 0x1ec427448218a4a 0xc4015829f0002 0x2f405f8089010a 0x7e43d940318236)) (q (w 0x1e0c1cb408983e2 0x108a274c3a702a6 0x13a2211c457044a 0xbfc1b8445788ca) (w 0x1e0e182845a89d3 0x1ec632183690c89 0x208e33280cf0b61 0x209633583690cf5))) (q (q (w 0x209e30b83690c31 0x20a62c883690b25 0x20ae33783690cfd 0x2ea1bec38b06f9) (w 0xd8422f407b80f6 0x8b43a48294905b 0x7fe0ff81348e93 0x156a417c4070dc9)) (q (w 0x10cc1bf48318ede 0x6e422d437f885e 0x8b43ab80fe9067 0x11b41418290906b) (w 0x20e60718268906f 0xeea1e2c3c504d9 0xcf4151483b87a2 0x8741128266907b))))))) (q (q (q (q (q (q (w 0x210606580fa907f 0x210e2b281110b09 0x119a3f6c7ed03a5 0x1b4428148458ab6) (w 0x211e0bf80328da3 0x119a37ac6f50459 0x14b6296855f8abe 0x8b2369c6d301f5)) (q (w 0x11bc31148498eae 0x21362a988449097 0x2146227884f8aa2 0x15462a885530ab5) (w 0x1452277c4ef053d 0xe9c1ca84670eb2 0x1c6c22a45158c46 0x31442380c28e37))) (q (q (w 0xcbc19a858b0116 0x14b42954759888a 0x188c1d383e90a57 0x10bc41384250c4e) (w 0x13fa296c61f079e 0x154422a44ff8a0e 0xd742d4455188ce 0x96c2468562908f)) (q (w 0xd7c1a9425b88ce 0x1b241f448538a5a 0x139c2674855887e 0x1260248108899f) (w 0xdc2273c0cd0b91 0xb042964857865e 0x23c083452d90a6 0x1e862ac87a090a7)))) (q (q (q (w 0x8c242cc0270215 0x10b4296485b899e 0x212c21286268a5b 0x1e842ab452d8a5a) (w 0x14b415147a188ce 0x28407d452d8c3a 0x217e1d3839490bb 0x113a275c4eb053d)) (q (w 0x218e1f488618db6 0x964269c84d09a5 0xa8c17e84e8909b 0xb5a274c52d0c3a) (w 0x3c16283cd008e 0x23c08540478566 0xa7e276829e8a5b 0x1af2276c36b08cd))) (q (q (w 0x141c28148658a56 0x219e07383588a07 0x188a434c0a10459 0x145430f46d98db2) (w 0x1b6636c861e8a2b 0x219631188650c3d 0x1baa269c4d304ad 0x21b6413886b86be)) (q (w 0x1054437c36508b5 0x11fc069800090e3 0x211c15d85050696 0xb7c0ab83c70a16) (w 0xca41cc837306f6 0x186c2f286150a2a 0x187c31183a7076e 0x156c2a985010142))))) (q (q (q (q (w 0x15742a2851309fa 0x3342d4415789da 0x185c18888470692 0x14fc2808157088a) (w 0x155c2ad85590aa6 0xe9c30b861109da 0x4220abc61f0c46 0xb7e3b587630e7e)) (q (w 0x11c29f80790eb1 0x155c1b985590806 0x162c37c84670a2a 0xe9c30b85e7066a) (w 0x55c2e4861f0c46 0x1094313886f0c52 0xfc42748431085e 0x187c31183a70f42))) (q (q (w 0xd22023c4250c4e 0x33c1a4c4671062 0x1be416f86130b52 0xcd4188858b108e) (w 0x172402387a10bce 0x185c21883f102ae 0x13a44378629085e 0x10943138623074e)) (q (w 0x11e43586190c3e 0xa8a0abc72908b5 0xa8a023c61d008e 0x187a16fc61d10da) (w 0x151429486230d7a 0xe9c20284410a86 0x1094313861f0c46 0x212c21782df008e)))) (q (q (q (w 0x682023c4250c4e 0x11a16fc25d0362 0x4c41be4047885a 0x84609782108623) (w 0x10821bec391083d 0x4c41c0441f8722 0x83e097820e8703 0x6920d0c12d0341)) (q (w 0x4b40d141a5825a 0x59e09581668347 0x83220ec3910839 0x4bc105420d825e) (w 0xf8e1c783e28417 0xf921dac38d0769 0xe3c1f043e5871e 0x108602d880487c3))) (q (q (w 0x1f72276c3910fc9 0x4c43ef44fd8262 0x108e18384228a03 0xb7a1bfc13106fd) (w 0x4940c842df825e 0x10fe237843e8323 0xafa208c3890821 0x4940c942bf8532)) (q (w 0x104e1c484128327 0xb8a1eec38707b9 0xa6c17042e38536 0x63e092818e85c3) (w 0xaaa0acc12302b1 0xa5c15442ab852e 0xde609483788553 0xdea1bbc12906ed)))))) (q (q (q (q (q (w 0xdac362437b8252 0x145623786de8a27 0x1c0a2a1c7b90fdd 0x4940c3455788e6) (w 0x11fe23f8000830f 0x2240c4810001 0x11ec000447988f2 0x11ee25081348003)) (q (w 0x4d2250c4a30269 0x12a409a44a3894a 0x5c62588170826b 0x1252233c56308cd) (w 0x151424844958aa6 0x5c62a281708923 0x1422249c5070925 0x152c25644a58a96))) (q (q (w 0x12b62a584b28953 0x128223cc54d08f1 0x14f400044a18a9a 0x128e29e84a28003) (w 0x11fa258c53d09d5 0x141414f447f8a0a 0x120626c8480853f 0x3a095c12b001d)) (q (w 0x4c400741398272 0x4b6096800e8263 0x3a097c12f001d 0x17c40074137826e) (w 0x13662e3800e8967 0x3a275c601001d 0x182400745058c16 0x14262d3800e8a0f)))) (q (q (q (w 0x3a29ec60d001d 0x15ac00745458c0a 0x1e0038146801f 0x51a005c00b028d) (w 0xa741bc400d801a 0xdde14e8376828f 0x51a1bcc29d06f5 0xe0c1bb41478706)) (q (w 0xde61c1837886ef 0x108a1bdc38b0701 0x11b438043818722 0x152e1b6885c8847) (w 0x21922a6c46f0d79 0x18a4212862708d2 0xb9c180882702ae 0x13a430e82a305d2))) (q (q (w 0xcc414f4047808e 0x10b402342e78666 0xf440ab8628808f 0x18741d383e9079e) (w 0x4ba0abc0470c42 0x188a198c00b000e 0x9d414844e982ae 0x15660ea82928aa7)) (q (w 0x136a2adc7a7087d 0x14ac1f6455d8dae 0x158e24483ec8a57 0x15ae22187550645) (w 0x13a621284e90c4d 0x187c18386d70a4a 0x10bc413861d0546 0x149440d84e88b4f))))) (q (q (q (q (w 0xa8c30f85a70dae 0x11c421788270c3a 0x8b2274c4250c4e 0x25c0f7852f099e) (w 0xc142c5840302ae 0x18743118803067e 0x184402383110c3e 0x189c21786170862)) (q (w 0x187415182e9084a 0x1094313847109d2 0x55e066854a808f 0xf8a274c0c90211) (w 0x21bc2d3c45f0372 0x179635c83ec8b8f 0x14322f3c55d0529 0x1407545f18902))) (q (q (w 0x1816028810a8c03 0x188431183d10aa1 0x1826368834a8aa3 0x16a2295c3d10a55) (w 0x4742d4460b906e 0x11a305c60b0c1b 0x13a41a54047885a 0x186e1e382bb05a6)) (q (w 0x186430d84e70695 0x114a273c3c70576 0x1af43bd85270eba 0x1894203835b0c46) (w 0x187415183650c52 0x114a30dc0470c3e 0x189a30fc77b109e 0xd6c30f461b8c36)))) (q (q (q (w 0x11c3128627080e 0x187415183650c52 0x188621988268c3f 0x187a2b5c0970ad5) (w 0xa8c1af861b0c42 0x1dbc273461b8c3a 0x11542a88845079e 0x213c2d486290ef6)) (q (w 0xd7c1b287bd06b6 0x109c023861d0546 0x10a441344e78c36 0x1874151835f09ce) (w 0x157414844e78c36 0xf340d983e48aa3 0x139c1b8461b878e 0x1886011812a8c3f))) (q (q (w 0xf3c36b85250bc9 0x18422f2c62908b6 0x15ae2b586d9086a 0x139c2b584070bc9) (w 0xc1419786230c4e 0x185c16e833f0b16 0x1874151861f066e 0xdda2b5c0470c4a)) (q (w 0x157430545e58be2 0x9bc30685508be3 0x162c2f88629105a 0x186430f833f060a) (w 0x15ae30e82a30ad6 0x18442f8c0b50215 0x18942b6811b0fae 0x10842d484c9008e)))))))) (q (q (q (q (q (q (q (w 0x38c06e87850c26 0xd543b9858b0192 0xbf419f88270992 0xa8c2b58371066e) (w 0x1b8a19fc4e70c3a 0x187a210c3d907ae 0x1874151833f067a 0x139e2d3845a867f)) (q (w 0xaec1a944198832 0xb0430d456b85b2 0x162e13b86c28adb 0xa542d3c48907dd) (w 0x169e2d382928b53 0x116c230822506f9 0x148e2418522844b 0x894305c3030f05))) (q (q (w 0x18361d98440844b 0xdda308c3d1089d 0xb2c1dd46138a16 0x101c30842cb859e) (w 0x39c1638356859f 0x9b414381a2858f 0x9ac10c820e8347 0x7bc116461184da)) (q (w 0xd5c03f82f08c3f 0x189e0f484228c4b 0xf341e3819907c9 0x18a63ea82908333) (w 0xa42312c62506a5 0xa1c23046b984ee 0x1f410746bd87be 0x63a362c26704d6)))) (q (q (q (w 0xfda0c7c47b095a 0x3ea256c72d0a6a 0xbf431246d18126 0xbf437546258dd6) (w 0x1b7e0d981a08db3 0x1b8e18383010dd5 0x1b6220cc4190545 0x7a424143038606)) (q (w 0x53c1cb46d983ca 0x28407f4701875a 0xbbc07283588e07 0xb5c02681088e7f) (w 0x144e05085128eab 0xd523acc2b105ad 0xb74191476b85d6 0x1e0e05881068ef7))) (q (q (w 0xf1a3c2c6d70f91 0x20d23dcc3f10f7a 0x11cc31147c98126 0x6dc22e4623867e) (w 0x1f76055810a8fab 0x1036207840d0841 0x9b23efc19b04d5 0x157421147e5833a)) (q (w 0x1fbe141863e8abb 0x11523cbc3d10f2d 0xecc210480584fa 0x76c23d44218762) (w 0x34c23f483183ae 0x86413640d181a2 0x67413540d384d6 0x211e02e82d6906b))))) (q (q (q (q (w 0x212e3f6816703a5 0x74a42ec21908bd 0xb0431248658052 0xd5c03f83528c4b) (w 0xc44201843890db 0x37c06d85ea90df 0x826104826890e7 0x99a43ac3a102cd)) (q (w 0x3f243bc26b00fa 0xdf243cc0cd06d6 0x204243dc3ff0602 0x1e3e13e878f0f7e) (w 0x1f2a3dfc36306a9 0xfe23a3c1530e8e 0x1e7c1f447cb83f6 0xc6e18d83f68f3f))) (q (q (w 0x74a43ec3cf07d9 0x6f41de487f8292 0x1b9c28e83eb072e 0xa22440c4650f0e) (w 0x1d2c14a48838432 0x221e03c812e910b 0xd641ab82ff0545 0x59c09d81a49113)) (q (w 0x212c02581af1096 0x9d43a582909117 0x2cc3b6474b88ca 0x22360cd86108edb) (w 0x74a3a4c4650e91 0x1d52447c12d0256 0x78433f475580b6 0x1d2e08e874a9123)))) (q (q (q (w 0x224e13a811f0525 0x17c244ac1211011 0x1b7c1e345f180c2 0x2cc08346df879a) (w 0x22660ef8748912f 0xfda44dc2750b61 0xf3c1e5489d86ea 0xfee3da83fa913f)) (q (w 0x70a22bc1e308ad 0x7ec11548a18982 0x12e625c81c29147 0x229626d84c50455) (w 0x17d2453c1b907c9 0x9a2454c0b50162 0x60444f41a38346 0xbc417f83569157))) (q (q (w 0x2ea433c86705e3 0x1eca456c0030012 0x1142457c1830312 0x9ec12a47a78f4e) (w 0x25c442427b83e2 0x17e2458c12108ca 0x71a459c0a50152 0xa4c26d86cd0c0a)) (q (w 0x22cc2d9811f0506 0x22c42c987310d0a 0xda43a2871f08ca 0xda444883690aea) (w 0x614029863a8c0b 0x13c4250847904fe 0xfd415c83250556 0x12442218445017e)))))) (q (q (q (q (q (w 0x136c26f84fb0d8e 0x226414a81fd03e6 0xcd404b846503be 0x19dc45988290b66) (w 0x52c0a886570bee 0x1c7c2ba842d0d02 0x54c41284270d06 0x1ec2029c3690c0a)) (q (w 0x18406487650fe2 0x1c7c029810b020e 0x54c412842d0d02 0x16ca029c3690c0a) (w 0xda42ba8053023e 0x3ac030810880a7 0x20f439541858bf2 0x14e02987428557))) (q (q (w 0x71c36684db1125 0x1d9411e87b10292 0x1ce43c180b100fa 0x1c7c232805100c2) (w 0x2d4058881e8573 0x77c15c43258e3e 0x14c192810b0b66 0x14e1b4871f0aea)) (q (w 0x18ec0aa814d115d 0x1f3c13a879103ea 0x10c43408891023e 0x195c2fb867708ca) (w 0x19c2ba80c900a2 0x1ce42d987650f62 0xc94083810b00c2 0x10d441283690e3e)))) (q (q (q (w 0xa8c1f1860a829b 0x1cc439582ab048e 0x1e2434041558e8a 0x2094294842d0d8e) (w 0x20ac0f1878d1026 0xdc419784470d06 0x11520efc57508ca 0x16cc293875d0506)) (q (w 0x20ac0f183d11026 0x55434281df06b6 0x5562ba84650cfa 0x143c18f83130e8d) (w 0xfba0efc153074e 0x1d743c3844f0842 0x91e23285410a8e 0x1104210886107d9))) (q (q (w 0x1f1420381f3048e 0x77c412842d0d02 0x195c2fb867708ca 0x21f41e441df86d2) (w 0x12f426581810f0e 0x54c085808f045e 0x109c30d882505a6 0x78c0ef868309fa)) (q (w 0x1194151882b05e6 0x1a1438f87450aea 0x9120efc35b06d2 0x77c1b884470e5e) (w 0x9120efc7450e86 0x5540ef87310556 0x14c1b48745029a 0x53641e837080a7))))) (q (q (q (q (w 0xfb423a83db08f5 0x2f40158087010a 0xae2328031017e 0xc600182c50f6d) (w 0xc2042c4651019 0x1a14409867d084e 0xcbc19a872b0d06 0x16c1b4874508ca)) (q (w 0x2022043c71f00a6 0x21c015849309c6 0xd432b85f70cee 0xda4029805b0a5a) (w 0xae0f1811b0e3e 0x55629784e51011 0x1d52015c11b0056 0x1c7c00184270566))) (q (q (w 0x1e1c04380be83bf 0x224c26f84e10922 0x1d943d8852d08ca 0x78c08d80030212) (w 0x16c415802b005e 0x15d41b480530e3e 0x77c341402b86d2 0x95c370854f09ae)) (q (w 0xc4216868103f6 0x1ec413e878f0cfa 0x2ac06487650e86 0xdc41ad810b0212) (w 0x1cc4342800308ca 0x1cbc38f805b1056 0xda401585930e8a 0xae1b485b300a6)))) (q (q (q (w 0xacc017c3a103a5 0x22cc05487550096 0x209c39981090216 0x14e1b4871f0056) (w 0x12c45687750565 0x42408580030eaa 0x1e540ce8184810f 0x17e4012802703a6)) (q (w 0x42403b8053010e 0xac39988270216 0xfe2015c3690e3e 0x12fc0e4405386ea) (w 0x177406585bc810f 0x11cc35841858c9e 0xf24453826a83bf 0x91e3fe8466848b))) (q (q (w 0x1c28242b984ee 0x42a179c6930016 0x183a054c0a900be 0x114310431f81ba) (w 0x21dc1edc1cf039a 0x1c74408444784d6 0x11e6141811f06ba 0x124622e830706f9)) (q (w 0x8cc13344a188c2 0x12f63d384408467 0x29605280db0219 0x12fe02c805f0271) (w 0x5d60bd81750399 0xa1c1ef84910d79 0x132e14386c48923 0x6ba1bec7ff06f9))))))) (q (q (q (q (q (q (w 0xf22271c1d3032e 0x9aa0cbc19707be 0x1072278c1950fd6 0x14340a3437d86fa) (w 0xcbc222441d8906 0x36c44b44fb86e2 0x17c02c800e8a1f 0x160c203857e8b27)) (q (w 0x18161ba86348bef 0x42a305c28504cd 0x6741e64621804a 0x1c7621683108d7b) (w 0x1172399c3d10bb5 0x886110873987c6 0x7423a1c35b10ad 0x2294147474782ca))) (q (q (w 0x8401281d08f13 0x1e461d383ea8f1f 0x2342ec47a783c2 0xc6e18d83948f63) (w 0x1b840e2803904b1 0xef23e2c18b0d9a 0xd6c23047cf8316 0xdd4374855e8fe3)) (q (w 0x182606786088dd3 0x1ff632883350b1d 0x1ffe31e83350b19 0x742404c42d0bbd) (w 0x1b420bcc17d02f2 0x72c13646d1821e 0x20360588205021a 0x140227ec38b09f9)))) (q (q (q (w 0xe2c1bf45018716 0xae186802a86ff 0x21d240fc0b91151 0x11ac40948258052) (w 0xcc600683309027 0x204226bc46909ad 0xda43bd481188d6 0x1c0e1b6870286d3)) (q (w 0x1e9a248c1410921 0x11a4417477b88de 0x209e23588628f4f 0x1e72306c46f0c19) (w 0xe14210479d88da 0x10361c3840c870b 0xb3a210c47308f1 0x2444642cf88de))) (q (q (w 0x20be032879488f3 0xae22c5c46d0b15 0x7ac21042b988da 0x21860d983e28843) (w 0x218e026834f0591 0xe5a43ac2830f39 0xc300487d86ea 0x1440a481d08c03)) (q (w 0x22462868378911b 0x1ada44bc2b3105d 0x41a44cc6a3074e 0x13c0d048a58156) (w 0x223a0d0c3c9078e 0x6ba453c0b1016a 0x17426c48a98582 0xf941e448ad80c6))))) (q (q (q (q (w 0x1a7c1d386b287cb 0x1a6c1d386a8915f 0x22ce006888e9163 0x1c005800d0a79) (w 0x101c33a48b58d2a 0x67422348b78ce2 0x22ee03b80e89173 0xfda45ec07704d1)) (q (w 0xd8423048bf85ba 0x1a4c20386989183 0x80419848c38d2a 0x231e006812a918b) (w 0x232635884070d59 0x18f20c7c1a7031d 0x6342ef48cb880e 0x1c7638e8402919b))) (q (q (w 0x11023ffc7ff0c5d 0x18c3ac48cf874e 0x10c421588cc8eb3 0x204436d8812919b) (w 0x23463c388128db7 0x1362103c20704cd 0x50411048d3808a 0x235619a83688443)) (q (w 0x234a46bc3e30941 0x6dc25048d38042 0x6dc1e448d991ae 0x78c2b448db87ca) (w 0x11a442784d691bb 0x237e07283da909f 0x20a2470c1fb0459 0x238e2ca88010866)))) (q (q (q (w 0x169a472c4651109 0x119408f828303d6 0x10a42c2859f074e 0x166c2b288290b42) (w 0x238c2cb88010e52 0x2d42c445978b2a 0x1cf414745a78162 0x20a6419845e8e7b)) (q (w 0x4b2419c19510ed 0x1642471c00d000e 0x18da473c0a10126 0x168a474c62b0316) (w 0x18ba067c0cf01aa 0x256473858d012a 0x13aa2c6c00b001d 0x1a1c005800d000e))) (q (q (w 0xbce00682f291cf 0x157a450c8a108cd 0x28411748eb88d6 0x23be25c828e91db) (w 0x95412b803f0321 0x18dc0a9869a91e3 0x1aaa479c1c70df6 0x11b438d48f58846)) (q (w 0x11b42ae471b8846 0x11cc23886ae8abb 0x23e61e887ce91ef 0x74247dc1650745) (w 0x11b422a415d82ba 0x23fe02a85d091fb 0x41a480c4cf0455 0x103c20e481f903e)))))) (q (q (q (q (q (w 0x4cc0ac441d880e 0x7ec451801b11e2 0x4ce37084c511c2 0xfaa0acc01b02b1) (w 0x1f2a478c441089a 0xfa23e5c671116e 0x110422282b5081a 0x1e1c37386c710be)) (q (w 0xe9c0f488eb0e5a 0xef628e83bc856b 0x21b2481c05d039d 0x18c0d749058582) (w 0x1b6444882b4920f 0xa8a15ac46d0aba 0x19a438f855d85d2 0x242e08985b09213))) (q (q (w 0x1b5c486c4db0522 0x244613b846d121f 0x46438480cb0b61 0x6042e889110ae6) (w 0xd6c38686649223 0x244648886428e1b 0xad429f840f0881 0xad61d3846d0dae)) (q (w 0xf3c2b981eb0e35 0xb0437583cb06b6 0x19bc15a871f1212 0x199c32a87a50a22) (w 0xfc433682770be6 0x12bc25b8132856b 0x6c04c803f08fe 0x8ac470825504ae)))) (q (q (q (w 0x6e0fd84c50dc2 0x1b5c47080f704ad 0x9dc23684c50dc2 0x1c7a07bc67103f6) (w 0x6c48641338582 0x9dc23685f30caa 0x6e31786710ba2 0x32406a870d08a9)) (q (w 0x4cc36b84d30a9e 0x1ef41e483cd079e 0x174413b846d0cd2 0x18bc33881fb0cda) (w 0xf2c1c9801a8797 0x1c7200dc1bb056a 0xe9c25e84050aba 0x19a4339866f07a2))) (q (q (w 0x19ac1db827708da 0x11b4487871f084a 0x6c21685d104ee 0x11b407b890c8037) (w 0x6c31785d104ee 0x127200dc6431222 0x238412b808f0192 0x3de0fd84c50dc2)) (q (w 0x20ba15ac4db0845 0x74c42580030052 0xf2e27482590302 0x19bc1d386cf0ae5) (w 0x11b414884e10f0e 0x1444335864304ee 0x47c2d8445587e2 0x10b422a84bd8ae6))))) (q (q (q (q (w 0xa4407b84da88ab 0x18bc338827708da 0x6c22a84bd0c86 0x1b8403283ca8037) (w 0xf2e0a481cc81ef 0x1eb222ac09f08e9 0x6c0f785b10196 0x190c2e8827708da)) (q (w 0x221a386c5d11216 0x2a4083810900b2 0x136c2ac81ce8e37 0x17d437084bf0096) (w 0x32403e82570416 0x6c0f7871b0152 0x1c34321827708da 0x1e402f80ba80fb))) (q (q (w 0x95c06481070212 0x1f414884db0dc2 0x9dc236801b03de 0x6e25e870d0c86) (w 0x179a03ec72f06e1 0x10b433540a988e2 0x6c39a86748177 0x1443e682588417)) (q (w 0x1b8436880f911ca 0x32c14684db092e 0x17440ea85b104ea 0x6041e5428d8c5e) (w 0x1c8438c8259045e 0x1d2a1e5c4990936 0xf2c36880f9111a 0xa342d882750196)))) (q (q (q (w 0x190c1058591012a 0x104a04ac5d10c5e 0x12a423d40f985ee 0xa36239866e8417) (w 0x25217bc3610e3d 0x1ea04ac5d11216 0x41c08483550042 0x13ea03dc0c91046)) (q (w 0xe9c14884df0d8e 0x19ac33784250ce6 0x190c2d88275085a 0x1ec3eb84d28797) (w 0xf2c33881fb0e6a 0x25400d86750c5e 0x1ee32185b104ea 0x1ea1e5c3a70cdd))) (q (q (w 0x134a03dc28d097a 0xeb40b8441383f6 0x128c000802d029e 0x6441db80f68003) (w 0x19ac3398001096a 0xdc0d4842d084a 0x3bc33881f103f2 0x12543fb825904ae)) (q (w 0x136c26e84df0dc2 0x208c2b9811f1126 0x199c32a81d506c2 0x19d40dd862f0be6) (w 0x1ec1ad80950036 0x632185b104ea 0x1b8412c81810ec1 0x15cc08f829109b6))))))))) (q (q (q (q (q (q (q (q (w 0x6c33a83611046 0x16c413a807b012a 0x614680010c86 0x108a00dc1530909) (w 0xde4380402d83c2 0x11d423f847b0a16 0x8bc0c48183002a 0x1b3426286bf0386)) (q (w 0x136c0fd81f103f2 0x11b421187890e7a 0x19ba01bc15304ee 0x624240407b83c2) (w 0x9540a8806b0a1a 0x228c47087f706ee 0x195433887cb03f6 0x1b843cc80bb0be6))) (q (q (w 0xdc21184db098a 0x195433385f300f6 0x19d413b8673076e 0x190c31780010c2e) (w 0x25625c8422806f 0x19d40a985570cdd 0x1f3a05dc66d0316 0x11ec28583d5028e)) (q (w 0x7ec0fc847508fe 0x1e2c3e2825504f6 0x136c0a8814b0dc2 0x62c13b8423012a) (w 0xdc33680bb00f6 0x18bc2f986670caa 0x190c00086750c2e 0xe6c1d782a8806f)))) (q (q (q (w 0x142c2798379072e 0x11d423f848108f6 0x131435f822f002a 0x60c0fd81f103f2) (w 0x1e2439e84db0312 0x9dc2368423012a 0x7ec263409582a6 0x70c25d872104aa)) (q (w 0x199c32a80948177 0x1ec1db86750be6 0x25621d862f090a 0x1ec00d82770175) (w 0x10ec04a866d0316 0x430b862f006e 0x8aa00dc6430cea 0x26422a40378296))) (q (q (w 0x2ee0c58246812b 0x22424088910e01 0x3e41fe40ef83f2 0x129429d837707f2) (w 0xe6207bc47b0906 0xfe200ec01d0796 0x142c09a83770812 0x3bc00e822e81f3)) (q (w 0x6240c184c50d7e 0x1ec14788ef09b6 0x11c42f986670caa 0x1ec477401d82a6) (w 0x54c238801d0316 0x3be03d8788803b 0x11c407781fb0039 0x11dc00ec89b02a6))))) (q (q (q (q (w 0x18bc00086170ce6 0x3e43d241718c86 0x1ac0c4818308fe 0x1e64116825704aa) (w 0xa3c26d84c50dc2 0x17cc333865500f6 0x3bc0a58151003a 0x1ec147401d88e2)) (q (w 0x62c12a86e109b6 0x19cc2388171003a 0x190c31780010c2e 0x109400ec6431136) (w 0x102c1a282e081df 0x13e41bb83f907fa 0x11fc24080f70a16 0x1ac0c581890306))) (q (q (w 0x1b5c47087f704aa 0x52c26286e10f32 0x1e2426d815302a2 0x195414681fb051e) (w 0x10ec22585f30cce 0x226c317861700f6 0x432180ef0ce2 0x2222000c01d0036)) (q (w 0xff200dc3cd0096 0xbe4208401d86ea 0xf7203dc441088a 0x14641e040ef8a46) (w 0x10fa0b8c375108a 0x1d7436384d70e86 0x19bc14884dd09be 0x11b42188671116e)))) (q (q (q (w 0x19cc321867504ee 0x421a866b0002 0x13a402c881e8323 0x6420d4c0010192) (w 0xa520c8c0010856 0x226c14841f188e2 0x11c436b84db08e2 0x2123c6430ce6)) (q (w 0xe5a123c2470856 0x1b8435f82590f9a 0x11041f9829109b6 0x137c37086c704ae) (w 0x19444d829109b6 0x1194321871f0352 0x19ac1d384310ce2 0x91c3378001086a))) (q (q (w 0x8941b841a98ce6 0x6a4170c361051b 0x6a60c880010862 0x14426d84e909a1) (w 0x1c7c232863b0526 0xdf438342f98316 0x6841e481410362 0x78417c866d0a02)) (q (w 0x190c218889b0cde 0x185c12381910002 0x10c414641a18352 0x64400081a106c2) (w 0x1e4424481f08323 0xf3c339857303d6 0x139414a41a18cde 0x10d40d0866a8353)))))) (q (q (q (q (q (w 0x64412384650002 0x64625e80010856 0x170a0d0c8d109c1 0x7420f8c5bf080e) (w 0xa6c194424780c6 0x744311428d852e 0x1440a481bf05f3 0x18c3a341bf83aa)) (q (w 0x79e0f38294868b 0xde605088490a95 0x74a1bec05d0fd9 0x1b5c124439780c6) (w 0xe6600588e28493 0xeb6006800b01d1 0xbca1d7c1530eb5 0xa0c35842f38d26))) (q (q (w 0x33433f43cb8b7a 0xe6413643d58b7a 0x28431843318662 0x122c43c43f38cca) (w 0xc00280e88813 0x1c006858c8817 0x11c40f085e68823 0x115637983be888b)) (q (w 0x2c003800d0a11 0x1c006850688e3 0xb741fe44778016 0x36423f449583f6) (w 0xf4441340d781ae 0x12660a9887c81b3 0x192c32788cf0ca1 0x128e46e85dc8937)))) (q (q (q (w 0x12a6327818b0d49 0x104223bc68f08ed 0xb0436f44118aee 0x1ac43d386ac896b) (w 0x194c0c586aa8973 0x12e625c86ae8977 0x12fe0058007118d 0x14a262c7d50e71)) (q (w 0x14e35686a51192 0xf32263c3d110a1 0x16dc23844d1825a 0x135e06e878288e3) (w 0x22b200fc01f0065 0x40c469403380ca 0x2ae05585a68207 0x1b3a110c21f0441))) (q (q (w 0x1e445e44dd88e6 0x137e237879080f3 0x63a270c3650b8d 0x36c406418f824a) (w 0x1076094841c89f7 0x222077c38701dd 0x1dc0814089824e 0xe1e20a84e08207)) (q (w 0x14aa20ac3890839 0x2c4096441d88d6 0x14c34e44e1816a 0x4bc13640538d5e) (w 0x148e26f867e8a17 0x14ae2c083350ac9 0x22622abc7fd0c85 0x159a2acc7a10f4e))))) (q (q (q (q (w 0x210c2c3458d822a 0x169c087858c8b4f 0xa361468654821f 0x10fa2c6c1b907c9) (w 0x4ba2e3c4df0d92 0x156445745e7840a 0x17401845598f42 0x15662ac84b88be7)) (q (w 0x95a154c4f30551 0x1a0a065c27d0196 0x15a2279c67b0a46 0x43c2d385a30236) (w 0x148e1e785c6821f 0x70a2d3c12d07c9 0xda4457461783c2 0x2c427d823c8c77))) (q (q (w 0x1da428344fb840a 0x10dc0c844fb89f6 0x9a4102812c8d07 0x36c284469384d6) (w 0x674102826c8d7f 0x4bc096826c8d93 0x360ad800c8d9b 0x14f2367c0590dfd)) (q (w 0xff2368c0db01be 0x72093c1270252 0x674285401d85ba 0x1f7c34941298d92) (w 0x87610e885c8a17 0x1a4e02680450f6d 0x1b262ed836d0cd9 0x119447c83d10dd9)))) (q (q (q (w 0x1bb60bd81ec8dc3 0xb8419783cf0e09 0x118420285228de7 0xf8c0dc852388be) (w 0xbdc40182e1065e 0x7841d386e10bc6 0x17343c087710bba 0x1b241b685df06ea)) (q (w 0x12d40c8836d0bb2 0x10d4280842b0006 0x1bfe2f884c90862 0x6bc15183031005) (w 0xc37f816100c6 0xc6a37fc5f10ee2 0x148a187c30f0626 0xc3c2e34313850e))) (q (q (w 0xf8a291c3d10637 0x200c170832f0626 0x7843c0877105ee 0xb861b684c90bba) (w 0xb8446685230e81 0x177c0f083a7011a 0x1e041b685dd0bb2 0x10c436486ff0856)) (q (w 0xc4e2f884c9086a 0x119448581e10b51 0x19ac1d385d10992 0x10ac2f88781086a) (w 0x1efa189c3130cde 0x116c130828510f6 0x116e3b882f708c2 0xf441d3808d0635))))))) (q (q (q (q (q (q (w 0x17742ec85df119a 0xc6e21a843106da 0x19bc1ba83a70f2d 0x1d0418d85330cd6) (w 0x89c232886108b6 0x10d4364842b0f02 0x7440ea83970302 0xc4c03186ff02c2)) (q (w 0x98441643138be2 0x140416083cd0ada 0xb0415188890dc6 0x17c43b886ff0626) (w 0xc6e0b089068627 0x1f02189c4370625 0xc4c001871f064a 0x19ec1b585d88627))) (q (q (w 0x1a141b585e2864b 0x175c1b586788a47 0xc4e21b83128a67 0x9b22e3c065111d) (w 0xdac2ee45d18336 0xdac2e446e38cfe 0xe9c2d445c98c32 0xdb426c461988ca)) (q (w 0xdb42ec44d98bea 0xdb42ee46ff8cd6 0xc6424747018cde 0xc3c21f85150a7e) (w 0x177c046818d0633 0x123e3c0836d074e 0x1b843a086f31005 0x1dc42328781074e)))) (q (q (q (w 0x173426481e10e3e 0x1c7c1b682e1011a 0x68a170c6c90e02 0xb840c880e5040a) (w 0x10ac18984d90e3e 0xc3c2a3843e8347 0x177c04688cd1102 0x642170c3a706da)) (q (w 0xb3c16c835b0fce 0x220429b8555113a 0xb8433888b706ea 0x13240d1874107a2) (w 0xe9c364871f0862 0xc4c26c842b0f02 0x154a0d1c6ff0e02 0x15242d184e5023a))) (q (q (w 0x2161b68465010a 0x6bc3f4841b0019 0xb4c175808b0616 0x2142c3872f0546) (w 0x1e041d387710b9a 0xbdc43687010856 0x68c37f836d0e3e 0x116a006c31309b2)) (q (w 0x394102826d10c2 0x642042c42b0e3e 0xc4c26c8085001a 0x2344668318801b) (w 0x2161d3836d0bbe 0x1102045c80110d9 0xaec41d851b0d8e 0x19c445b83750116))))) (q (q (q (q (w 0xe9c0068741010a 0x1194364842b0f02 0x1bfc38f84310ee2 0x3618984d90e02) (w 0xb042b682f710d9 0x1ef418984d9001a 0x219a006c71f0862 0x1b22042c00901ce)) (q (w 0xbc41ac408b891e 0x241618693011b 0xc4c00684310e3e 0x19f41b585da801b) (w 0x1a041b585de8347 0x3621b800c859f 0xf44232832f10a9 0xf4442a42e1874e))) (q (q (w 0x119434586991186 0x145c1f442f1874e 0x227217bc4650776 0xc6623283d10f3e) (w 0x5040dc84ed1059 0xf8a21fc361044a 0xd84112843f0c4a 0x116e06e876a887f)) (q (w 0x10c421fc43f1005 0x129a247c3610e9e 0x10dc247451581c2 0x101c170448f8856) (w 0x14f42a284eb0a0a 0xc4c26b87270a0e 0x10c43de848f0ada 0x145e1b8800d0a2a)))) (q (q (q (w 0xe9c1ba830f0ab5 0x141420383d1089e 0x17d429e854509d6 0xc3e23287270a0e) (w 0x232227c4d70019 0x113c18780e10586 0x123c2b6800d0626 0x145c1ad84310f7a)) (q (w 0x642187c42b086e 0x434027823904da 0xac18986930f6e 0x113e006805b061e) (w 0x17d43c180db0321 0x34227802b0626 0x1f9a006c437061e 0x20741b842ed85da))) (q (q (w 0x128c1b68572861f 0x1732189c70103c6 0x32227c64306da 0x54c442400d886a) (w 0x18a4220448f83c6 0x14bc29484e50d8e 0x1f1c2e544a388ca 0x1a3a275c00d06da)) (q (w 0x18ba178c68705e2 0x141600685cb06da 0x1e9428bc36d0bbd 0xdb427585de8a37) (w 0x13ae0068001089e 0x1a542b6843305e1 0xcbc19c881d0716 0xf441ba82f68aab)))))) (q (q (q (q (q (w 0x15562aa837085ef 0x1554187c74f061d 0xdb43e385de8aab 0x14a21b6c001089e) (w 0x1322227c4650dba 0xfa418983a511f6 0x1c041e884651026 0x22dc2038516874b)) (q (w 0x113c1d245178e82 0x1bfa227c32f0f02 0x1f9c26c844f05c2 0x1dcc1a982d109d6) (w 0x1dc4151870105fa 0xdec3c085170e82 0xc2a170c5550d92 0x99c107883f0436))) (q (q (w 0xefc228818104de 0x1494293878b0eba 0xaec16884d9074a 0x11943b983530fce) (w 0xdec3b882a3001a 0x155438086c907a2 0xb4404284d88437 0xb0c04242fd8562)) (q (w 0x99c09e820e810b 0x7141d18181076a 0x132402880230626 0xc2e006875905ae) (w 0xc2c15d835108a9 0x1e2c3ae845104de 0x14bc29285270982 0xbac17e84d9074a)))) (q (q (q (w 0x1dc415184650436 0x1c0436483d106f6 0xc6210dc555010a 0xe9c33882f70ad6) (w 0x145c3a087010116 0x22e2aa86c90f02 0x1bfc170821b06d9 0x1d04282800d0116)) (q (w 0x22e2aa87810a2e 0x1e1c0e288ab07d9 0x119429c85370982 0x86c1fb851a8437) (w 0x14403184c90626 0xb1c17e81310f86 0x4cc436870109d6 0xdcc37582d90aaa))) (q (q (w 0x22c2b687bd0726 0x15543a087810a2e 0x15543b8814c8117 0x1dc421f408b8116) (w 0x1dc40a6808b0aaa 0xdac318408b8aaa 0x1732099c00d0b96 0x1c7a10dc64506d6)) (q (w 0x15a2163c08b0866 0xfbc0f5857506d6 0xe9c22085470f0e 0x101c37182c7064a) (w 0x148c16784650efa 0x22c38f84290116 0xb8640e872a858f 0x22c38f8533058e))))) (q (q (q (q (w 0x1bfa163c42f0117 0xcbc380842d0f1a 0x1d043c086c90116 0xa8a175c371058e) (w 0xbf63a782f7870e 0x22c212808b05d6 0x1dc42ae86ea85d7 0xb1e04582eb058e)) (q (w 0x22c163842f0e3d 0xce434a82a28117 0x1a2c1d380d8858f 0x1a6434a88c30d0e) (w 0x15b440082eb8d1e 0xd6c1bf84290866 0xc2e217808b06c2 0xc2c04587711001))) (q (q (w 0x148c20380d88617 0x68c37183a70e52 0x1df4299808b06b6 0x1c7c2198325059e) (w 0x6742e440d98616 0x2384117821b02a6 0x23c2208549099e 0xb441e7832d0792)) (q (w 0x148c30d8407104e 0xdbc151872b05fe 0xc9406c86e3074e 0x1194167837f0866) (w 0x14cc38f808b06b6 0x22e185877d0266 0x22a06cc4650f51 0x10a4185871f085e)))) (q (q (q (w 0x1592045c30b0e3e 0x4842b34133823e 0x108434041a3823a 0x101c2fb88c90d4e) (w 0xe9c06c41f183e2 0xf2c2dd85b907a2 0x3660f8879d0506 0x16f4358867f06ba)) (q (w 0x7c62de857d023e 0x166a099c1330b09 0x159a10dc57d0242 0xb3e2fb858310ea) (w 0x22c15780b70659 0xc2e09b85a685a3 0x1b6a189c887020d 0xb3c2c0431983d6))) (q (q (w 0xa0c203879c859f 0xce60f58618864b 0xefa185c1310615 0x4ec412435187a2) (w 0x7a0d2c1af034a 0x1c4438a80c502fe 0x5fe1b7808b015a 0x6860f581a11129)) (q (w 0x1a6a1b5c33b06e1 0x7c4357436d8672 0x68406c86a883e3 0xb3c0f585a91132) (w 0x36623281a303e2 0x22640d0836d0d51 0x48423281eb0b52 0x207417882c6859f)))))))) (q (q (q (q (q (q (q (w 0xb1e219832f066e 0x16c2178c1210671 0xcde01586650842 0xce606d80df0a0d) (w 0x1a3c40e872b03e1 0x165a0f8c433085e 0xa8c18480d902fe 0xb1c1b8835b05d6)) (q (w 0x16a206cc433085e 0x11c41d381eb023e 0x50c34a86870aee 0x11943958145027e) (w 0xdbc3a7881c82ff 0x10cc0f880d902fe 0x20ac19b866c81b3 0x1c940bfc02b0ae6))) (q (q (w 0xc1439541f181b2 0xa8c0f8872909ce 0x204a06cc0d90e8a 0x212a0aac1eb02aa) (w 0x10a406c41f18336 0x10620bfc17f05d7 0x1d140bf86750e52 0x36601580d905d6)) (q (w 0x15fc35381a10b39 0xbae0f5857082ff 0x1e1c228881304ee 0x110c2a085470eba) (w 0xc261e88465080e 0x160419bc1a10b3d 0x116c28343098612 0x207417282d10a2a)))) (q (q (q (w 0xdb6400808b0546 0x15142c481a1001d 0xdb416382d10e4e 0xb941b58515085e) (w 0x36440082a308b6 0x222a163c2e10116 0x42408580e3016e 0xdd422b861d00ca)) (q (w 0x10bc17984330d0e 0x18cc345868f0aee 0x51409f81430d2a 0x364045800d058e) (w 0xa0c18c42c78852 0xbce34782a285c3 0x15dc34c82e10b6d 0xd6c40083198d16))) (q (q (w 0x3641af82f306c2 0xdb601287c086d7 0x6040c58047072e 0x23c30f40478116) (w 0x10b43e0830510de 0x96426a87191006 0x193c2de827d008e 0xba41aa80c901c6)) (q (w 0x1a9400686390d1e 0x1ac422d85150a0e 0x3641b582f3058e 0x1eac32743058116) (w 0x18418286ad0f8e 0x1ac428a845b0a0e 0x19bc1b580d90116 0x3431c86af058e))))) (q (q (q (q (w 0x38c327430585e6 0xc0418a87bf03f6 0xbf427386ad080a 0x1abc31c82f3060a) (w 0x22c006866f0d1e 0xbf61b582c701b2 0xc24180c7c70c99 0xb1c00082fd02fe)) (q (w 0x10b41674305801a 0x55218ac57b0b32 0x5562b28585023e 0x15c400780470e11) (w 0x3240aa81a10346 0x145422d82e906aa 0x6842ca40478116 0x11c151857702ab))) (q (q (w 0xdac06c82fd062a 0x6863978802808f 0x9dc4098489051d 0x192418ac46503d6) (w 0x68434583878aee 0x11e17e80d9008e 0xc143fe87c702fd 0x34163800105fa)) (q (w 0x1ffc18486368343 0xb1c00681a102fe 0x17ba0bfc04705fa 0x116c37c800f062a) (w 0xe1c04585150546 0x68418086a68343 0x417e836b01b2 0x1f20d0c00d058e)))) (q (q (q (w 0x340bf81a10c66 0xbf2023c04706d6 0x11c2c086a9066e 0xa8c22d853d0df2) (w 0x22c28a80470d2a 0x1ad2023c36b01b2 0x4843a481fb085a 0x160c17e81eb059e)) (q (w 0xb1c00080970ca6 0x168400680470c7e 0x116c39386f9008e 0x145402386990546) (w 0x11e1b580d90116 0x38c1ab82d30211 0xdac06c808b008e 0x139c40d82a2808f))) (q (q (w 0xdac02381218e9e 0x1a3c400814c808f 0x11220bfc04701b2 0x4fc1c8838d0486) (w 0xd7c15181a1828a 0x11c06c800d06de 0x15dc0aa86988487 0x5fc121814d0d16)) (q (w 0x1d3c20c414d808e 0x3641b0804702ab 0xc64401414d829a 0xdc41ad836102fe) (w 0x364023814d0682 0xa8c174886a808f 0x4015856d0716 0x366023800d085e)))))) (q (q (q (q (q (w 0xc2a0a6c0610219 0xb4c162810b0166 0xa8c17f861b05a2 0x2074023808b06e2) (w 0x2cc05b85fc82ff 0xf941e387e1058a 0x5fc0a182a1071e 0x5fe023808b06fe)) (q (w 0x90e006802b0002 0xc2c03082b10f85 0x1ef4400851510da 0x90c160856d0716) (w 0x366023808b01b2 0x1442121c75f0115 0x20ac2b987a505e2 0xac1f8842f0b22))) (q (q (w 0x67446d87d0858f 0x46c1ae8874859f 0x164433988b70b62 0x15cc3928665058e) (w 0xcfa163c02b02fe 0x42c167808f091e 0x6642d882d30236 0xb1c21d84fd090a)) (q (w 0x1644317882b0ae6 0x34232802b02fe 0x46e02380d90116 0xb042b6838b1111) (w 0x22c06c811b01c6 0x90c18540d9808e 0x1be40bf80010ec6 0x11c04580d9001a)))) (q (q (q (w 0x21b437c830a8003 0x15b41c588010a2a 0x364000802b0582 0x1792000c0470116) (w 0x47c251400d853a 0xf3c1d383e90b62 0x1ca443887a50a22 0x19a441585730546)) (q (w 0x423283f1085e 0x98407540d98056 0xb143f081090166 0x11741e383c905a6) (w 0xe2c1c88143071e 0x4045836f0e56 0x22e000830f008e 0x22c00086690e55))) (q (q (w 0x7ac2b1411b8056 0x20f411283cf112a 0x1ca439b85910236 0x19a4332882b0ae6) (w 0x119401580d90116 0xc0c1b8402b8002 0x22e1b0874f0546 0x602380010056)) (q (w 0x1b5a015c1a30265 0x11a435840478002 0x42a840d988de 0x46408985668237) (w 0x5fe000858a8267 0x6662e981130b65 0x21e0008153010d 0x17720d1c14f045d))))) (q (q (q (q (w 0x36435b42258e66 0xae600082b88487 0x3ea163c3a709b9 0x15d2167c0010e9a) (w 0x78414742d1823e 0xbf600086c285e3 0x170a121c46d0485 0x11b40ef42ff8226)) (q (w 0xc060cd812c83bf 0xa440ea826f088d 0x1a740a986388607 0xc26000872c860b) (w 0x15a2054c0010151 0xa52185c5a3023e 0x41a443038606 0xc2e099830a861f))) (q (q (w 0x3fa07dc00101f5 0x419040ff8002 0x3f600080fc862b 0xd2a080c0010201) (w 0x419343198002 0xc9e00083288643 0xd32191c0010645 0x438743298002)) (q (w 0xcfe00086d4866f 0x21021a4c0010f4d 0x437a434b8002 0xdae00086e4869b) (w 0x21121c3c00108cd 0x42b0438d8002 0xf1e000855e874b 0x1b4a12dc00104b5)))) (q (q (q (w 0x430443cb8002 0x108600086e88833 0x214221fc0010959 0x442744498002) (w 0x115600084d2889f 0x2ea22bc00111d5 0x420e40bb8002 0x5c60008170883b)) (q (w 0xeba22dc0011141 0x442643af8002 0x1116000844488cb 0x104a233c0010f91) (w 0x42ac44138002 0x12260008784890b 0x131a247c0010971 0x43d044a38002))) (q (q (w 0xa36000828c895b 0x74a000c0010491 0x81411a812f0042 0x102620483a48493) (w 0xc9a25cc1cf0c45 0x8c0b344c78ea6 0x23fc2b94167839e 0xcc61d683308993)) (q (w 0x3ea269c05501fd 0x1a604880bd00d2 0x11fc09a8271051d 0x52c0a881830312) (w 0x139426081c7038a 0x135606481008123 0x406080849f070d 0x1ce1b880730185))))))) (q (q (q (q (q (q (w 0x30e2bf811f0b7d 0x13661c384e5051d 0x208226ec75d0719 0x75417e44eb808e) (w 0x14460c5825a8a0b 0x1bba28ac26f05f9 0x174097451782c2 0xa943ca412f872e)) (q (w 0x148e0ce884a8a37 0xca2187c2dd061d 0x1c459452785ba 0x11cc17940078016) (w 0xa8439581de85e7 0x59c0e641df85e6 0x14a627e83c882cf 0x14be0ea87611015))) (q (q (w 0x188a299c2bb0a4d 0xcf4179453783a6 0x1f620efc8f703be 0xebc31542f3808e) (w 0xcfa19ec8f30c96 0x77c023453983be 0x151e0ef811a8a83 0x11c292454984de)) (q (w 0x674181455187de 0x15660ef825a8aab 0x1ed42adc1df0719 0xe922afc3fd0abb) (w 0x77c1a6456183be 0xc9a2b5c1fb0ac7 0x1374228458589fe 0x161e0ef843e89bb)))) (q (q (q (w 0xf2a2c4c4ff0ac1 0x784179458b8142 0xfee1fd838c8b23 0x15822cbc1df05f9) (w 0xf1a2ccc0fb0916 0x11ac26e459d8a3a 0x6dc45c44dd87a2 0x77c1d745a18372)) (q (w 0x16462398590875f 0xe5a2d3c21303fd 0x12f436545a982ca 0x11c2b981df09b6) (w 0x9bc2cb45b183be 0x17260ea82f28b7f 0xe1a2d8c5b10cdd 0x119431545df83be))) (q (q (w 0x324137818104c2 0x17d61a781088bcb 0x130437d81e30c71 0x221c3d783870c56) (w 0x18402881df069e 0x18dc38b856f00ca 0x1241a785f5020e 0x10b42a14049869e)) (q (w 0x422030c19b08f2 0xe8a0f1c06510e6 0xc622a1c42d06f6 0x9dc281863f0fe2) (w 0x32423285e5074a 0xf0c31581df0302 0xc318882f033a 0xaec01283970e26))))) (q (q (q (q (w 0xc66032802705ae 0xc6403280e31151 0x194012802705ae 0x19408587130006) (w 0x194017884a8633 0x69402584c2805f 0xc640f18065005e 0xb2402484aa834b)) (q (w 0x69416b87550bd6 0x42a024c31900ca 0x78e38981a580ee 0xbc16b82c50bd6) (w 0xbe024831900ca 0x67c2f580650349 0x42418c8049005e 0x7ac17e402f80ca))) (q (q (w 0x77c184404983be 0x6ac10b87b2834b 0x1a405e816d0026 0x4e07f80bf052a) (w 0x154a034c4070891 0x131422340bd8226 0xdd429a83f9080a 0xf340ef86a50612)) (q (w 0x7bc35687bd009a 0x21dc13382070a0e 0x58428581630d3a 0xb741ba843e817f) (w 0x39433786ad0cfe 0x10dc218840503be 0x66c35287390a0e 0x1a7405f819d032a)))) (q (q (q (w 0x2fe0b0850b02c6 0x2fc142828708ed 0xb6421f40bf82b6 0x1a9428383750106) (w 0x1a7413687e50336 0xf2c18e843e8107 0xf9435283750842 0x44c04180c904c2)) (q (w 0x1ab446484fb0bba 0x10c4280866f0d5e 0x10dc2de81df0856 0x231423b821f0446) (w 0x5840ad81490d1e 0x20e0b1869d017e 0x237c02884090cfd 0x77c0d881b50fd6))) (q (q (w 0xce42ee85bd0226 0x15f20b1c08302c2 0x9b20b6c5bd023e 0x20c0d88163046e) (w 0x20c0b0850a8107 0x65411b826682c7 0x12c13341b18106 0x90c18786ac840f)) (q (w 0x10dc21584310cde 0x141c072867f06ba 0x1a3c0d888c5040e 0x20c05f86b102b6) (w 0x5840b185bd0192 0x77c08c85148107 0x7542ee857d0a16 0x74c0e68769008a)))))) (q (q (q (q (q (w 0x2fe0cd80030106 0x7340ba81b508ed 0x8cc11e4163843e 0x81e29a80528363) (w 0x73412e830911ae 0xc2210bc1ef0ece 0x1bba103c8d9040e 0xbf210fc20700c6)) (q (w 0x74c02f85dd0232 0x15f410f826f04ba 0x7bc09d821703aa 0x6dc1e48206842f) (w 0x11dc0ca81cd036a 0x10d43de842b042e 0x8040f780830862 0x77c05f82050a0e))) (q (q (w 0x8f40b181b0817f 0xa420b1c083017e 0x77c02384db02da 0x90423b416d84de) (w 0x88446b41b1847e 0x166c19a848f036f 0x6740ca816d0362 0x10dc357866f02c6)) (q (w 0x10c405f823d0856 0x4c14840838106 0xe4249848b09b6 0xcfc1d280470796) (w 0x181c32f85dd022e 0x1742009c1df0d1a 0x2c405a85070672 0x45c19f40bf8106)))) (q (q (q (w 0x77c08983ca82c7 0x9b406485bd0bba 0x2fe041808f017e 0x77c2ee8119066d) (w 0x1440ea80590afa 0x8d40e981cd0492 0x20c047826f017e 0x2fc11c8266817f)) (q (w 0x44c2de40bf8106 0x7440ea82fd02db 0x77c13785dd0476 0x20c05f819b09c2) (w 0x166c0ef81628363 0x1440108507014e 0x13842ee808f0362 0x29e05f80830336))) (q (q (w 0x2bc2cd83350025 0x9a433780770a0e 0x1abc04784370472 0x29c041819b09c2) (w 0xf02009c42b017e 0x2a42f040838b3a 0x2fe0ef82f2814f 0x193a0b1c1130b81)) (q (w 0xd5206ac67f01aa 0x10041ff82690702 0x216c1c341b1884a 0x85e0ef8082840f) (w 0x1dfa05dc1df0175 0x7ec12d421f862e 0x32e39180ca8443 0xb8a111c1df08b5))))) (q (q (q (q (w 0x8ce190832705ea 0x8de162819f0799 0x1bba00dc2c10035 0x5ce0ce81cf02e6) (w 0x31208bc11708cd 0x46426940c5902e 0x178c11283ea8473 0x202c17e42258bba)) (q (w 0xf2211fc1df0436 0x1b1c1844241833a 0x78e03281e28487 0x1dd2124c0290f29) (w 0x2e445385f3033e 0x10dc15940b980ca 0xb16001869284b7 0xb2602587750d25))) (q (q (w 0x1322065c0cb0695 0x1782171c0550a56 0x77c26c43198a9a 0xcd60a084ca8643) (w 0x43219bc86107c6 0xe06071805f016a 0x1afa03cc0790219 0x11b435c43c181be)) (q (w 0xffe2d0824087d7 0xb8a164c0450591 0xcdc1f042e381e2 0xf8623584a2866f) (w 0x1212200c46f11e1 0x77c14940d981b2 0x111e23784888527 0xb22034c46900d1)))) (q (q (q (w 0x67412242c98006 0x36621d80d88893 0x5720d8c1b10805 0x6fc054415d80c6) (w 0x33606685aa88cf 0x11a62ec88cf0bc1 0x11ae2ee81eb0ad1 0x1ddc2d682830ca5)) (q (w 0x4be09781d288db 0x1762242c1df0441 0x74a244c6350142 0x9bc190448f82ca) (w 0xda62c483688927 0x113a251c46b05f9 0x44c2db44ab8506 0xc3ca44c58bae))) (q (q (w 0xc3e0ef830e8997 0x1062269c1df078d 0x1b9c269441983be 0x13860c5846489b3) (w 0xa42251c1df0945 0x5b42ee429183be 0x10ac276837082db 0x1a72276c1411052)) (q (w 0x1ab433f86a5003a 0x7841f644fb8cde 0x13ec29783ec8a03 0xb1429a878701d2) (w 0x77c21b8309078e 0x21dc135826703de 0x10d41e781b3050e 0x1282074c4ed06c2)))))))))) (q (w 0xa1c0a080e90856 0x3a4215849081d3 0x60422d40e98862 0x6ce08f85808283) (w 0x143c0470569 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,70371898556433),(3,8412526041763293757582),(5,1026919682631073931),(6,32040297801453765893636102),(7,80273610948624),(9,102816619552880),(13,1058471271926030475),(14,111829881547431942942285874),(15,11275460745),(21,1245217),(22,1441220607819079727),(23,100067303481398),(24,1058472370631721099),(25,96217066496030),(27,1396146124410445865),(35,3383424),(36,62126433763345),(41,916151800548492185391416082482),(48,56523997470041351514079371),(52,563016481593196636),(57,7969804172997873025160),(60,6936818032266620067982),(61,931043344366755122988932988980),(62,15302623385),(65,576519582752784426),(66,1089991520709730443),(67,4722830383870988599310),(68,2028404386284037923462673126735878),(69,16980467931),(70,8929210537655118545042),(72,589390329183402363656569190938310137233422),(74,117570471175457090184601610),(82,842260551761551502),(83,1116979572227964958),(84,8120565792),(85,824246153117777944),(92,1058446529491361943),(93,481918149437308975),(94,1441222253462413341),(95,393248),(97,16241279009),(98,8412710694294543057044),(101,37781108803955435071840278),(102,819705163584626715),(103,86867525984283),(104,122407096840658888262115334),(105,102816485294234),(106,981886980864598043),(107,122407096840672632358789126),(108,1135040162440355928),(116,139100771770541),(119,307042983687456028022492430370),(123,4125806661722910743014263376384913609589063714),(124,549957784193497929607120731413282958934050),(125,1288047087694594070),(126,1288047087694594062),(127,1288047087694561294),(128,576477796478664718),(129,85222285762590),(135,10604445729),(139,247725469376651278),(141,8590426144),(144,16980459740),(147,203417369329699),(148,71031291808897980798419078),(149,91819019944070),(150,94018043199622),(151,806240551976616082),(152,124804368777350),(153,270367),(154,14905419600110310195234),(155,95117554827398),(156,99515601338502),(160,770185908246143014),(163,194621209362531),(166,87421510402183),(170,139104932937948),(171,86441553801710807428620317),(172,10847144907794660253719),(174,96768768680071),(177,136347495178271),(179,8486322025807343861928),(182,10604118049),(184,4722884455657577725994),(185,1058448728514699406),(186,101716571013289),(188,128104850071694),(191,68723436552224),(194,102265185501211),(195,2170465435547780508135207559380998),(198,9298275992726473170974),(199,247606446115881703097323814922),(200,14362820694),(201,10994736881380184383498),(203,1139539913509036205),(204,119857371365409),(208,1121522215793639576),(209,1396172513025007638),(210,420),(212,238052857741344),(215,8633913992245169733770),(216,73450582456313818746601626),(217,136347495178269),(219,76473708765685620539859116),(223,3288653839),(239,129),(241,11745353875),(243,1441222252254461969),(248,69520134529876093897367686),(255,2312442300355490579888528234397714),(259,576490992228941846),(260,1094478076094660755),(261,10884029392041627942946),(262,1089973376620331187),(263,1089971177462849682),(264,1089973376486105234),(267,58830449360938),(269,10201464865),(270,139102986346675),(271,886401642303803699714391851031),(272,4722884429266077171738),(273,26391433527334),(274,911200039874463469576680505374),(281,846853145309220564801958363154),(283,129207784300683),(284,1288055334031769617),(287,95667713081404),(288,1062978719843836079),(289,3088512),(290,9298217483319410770074),(291,96768768655495),(292,8634058103033588433031),(301,126457193357446),(317,11585118260682304167978),(323,70377133269040),(326,188030850195478),(328,21475328032),(329,175925887369248),(335,14942313105852063088706),(340,1837515931799576582),(341,16980582628),(342,127008023068814),(348,68723436568618),(351,1486237360156401674),(354,126458199761035),(355,1657391190909968401),(356,963870937316548747),(357,1630361895557636173),(359,2029313002488157388822),(360,119852807495709),(367,851278747542053002),(368,4612194984015327109137),(369,74961296707166631301996559),(371,122408203798455938494070850),(373,102262165159985),(374,990912328974688403),(376,1441222257086529583),(377,8590327840),(379,139104530284772),(380,96768164479022),(382,70372771102752),(383,138546786869279),(384,842269349062525062),(385,11806758476523108302880),(386,1035927977369919527),(388,3440768),(389,1294369),(391,517964540790104090),(392,15705358563),(393,806231754809622662),(394,1540279456911474758),(396,111230325773319648175775774),(397,8633913996643820191879),(399,120407194804371),(400,491568),(401,1540279456911474710),(402,4612231017210392608797),(403,1540278906820018198),(404,1558295504352788506),(408,68916815340722098231640222),(410,9335142475223409205418),(411,1090001417656557750),(412,842260551895662704),(414,6125867125761287662362824324538382),(415,576478346570022926),(418,127005405601927),(420,68727597850712),(421,10551803340134145040406),(422,70372435574806),(424,13356005721448724906026),(433,139103523545307),(436,517963990832963606),(437,70376865300568),(438,11208482951),(443,194620672491619),(444,3209981194294905790490),(445,16242262243),(446,96218677321867),(447,1859799),(448,8080516178032161185927),(450,2535600816102142132265419658395682),(451,3539072),(454,3408000),(459,96218677297287),(460,1026919682631098536),(466,3506304),(470,68916815309192502525018267),(471,463901001410535438),(474,16644907176),(478,1914089222441812010),(480,842260551895662620),(482,8670992143371883397274),(483,3473536),(485,576478346570055702),(490,119854283874331),(493,792729753094414482),(494,13429788193594314162220),(496,563013732679901276),(497,15906717868),(498,1135036313881641130),(501,175930249535520),(505,8043744286519219970071),(509,576524531696025650),(511,1058470169796796589),(512,931042135330241528719900909616),(516,4722776328030002585614),(517,119857371897991),(518,2535600817311215543840439949131810),(520,98967590600720),(521,4722884429816101527578),(522,37783396502000237560561704),(524,414381198463688733),(526,68727060914224),(527,1135041812513849524),(528,4722884455657577693222),(529,175930249535536),(543,576524531696156754),(546,66528037167136),(547,66528037625944),(548,9298217483319410811034),(551,563016481593065532),(554,576493741612089370),(555,28455182449),(557,576487143736950822),(562,576493741612023834),(563,66523070988303),(564,931005871429635986757021212702),(565,10603601950),(566,16912957501),(568,98967590600732),(570,14351864145614343323654),(571,98967590600816),(572,8929066404873044705419),(573,14315123789751604543522),(574,1135006073687965820),(575,14942159955973048975366),(576,15089733908562725388294),(577,15089887040847405711394),(578,517946396431958042),(579,1896072624640409638),(580,8486322015906839584791),(581,3514655),(582,3547451),(583,1040427732599685255),(585,1548336),(586,111829881506892948957519927),(587,3383583),(588,108203104088588605979025455),(589,113648177664765879827464250),(590,96217939001494),(591,3547423),(593,86865445388318),(594,3187043),(595,120960977158283),(596,1053944574902657067),(597,563016481593065501),(598,70376865202264),(600,14647165200672710262850),(601,80273610948675),(602,8670987648568281907338),(604,96768432914478),(605,9298212957725321977899),(606,14362001441),(607,1026919682631073959),(608,3547439),(609,96217939001483),(610,15369224225),(611,1292580927314640918),(612,963857187447627791),(613,1053962172860842119),(615,3547447),(616,8670987639219748421766),(617,424),(618,1288114707659669518),(619,120408805466259),(620,359),(622,563013732679901244),(623,13577348635934797389872),(624,4722848401019082498074),(625,6862977020473640075402),(626,3547457),(627,139104597393628),(628,10671472667),(629,70376328364080),(631,15052993570294320398402),(632,842269349196808334),(633,111230326025554212321706032),(635,3187027),(638,2040035),(639,3514711),(640,1657395039200706607),(641,3514715),(642,97315369484320),(643,80273610948720),(644,80273610948636),(645,6936818045462168944774),(647,118210050646163),(648,4722848400468722704410),(649,86441553801713007995387935),(650,103912439152672),(651,8670811988390866698375),(652,3416427),(653,1053962169102712903),(654,3481963),(657,71032878246906568029356166),(659,12765664862997775466522),(660,136905037275306),(662,10671472663),(664,1914056233065988110),(665,12766061192959392145434),(666,3449203),(667,93469629595694),(668,17594266599438),(670,1116972981198831736),(672,413),(673,1053969871657287846),(674,1053922586415644778),(675,491552),(676,1548320),(677,10551929453568162258970),(680,70376328331312),(681,1441222253462421533),(682,11806974655902627397664),(683,9150548933144977547322),(684,32438948806682),(685,416),(686,371),(687,63228495937586),(688,428),(689,3691397142),(693,63225878470678),(694,138554237534427),(706,1932092074401251350),(707,63779392733266),(709,4722758326275943948314),(710,9298226495469085237418),(712,7583686688),(713,788217355763310608),(715,4026925088),(716,17594266632214),(723,2312442301262406305528384630046738),(724,127005338452103),(728,1753174),(735,12683968544),(739,788217355763269766),(740,11879317536),(751,432),(755,842273747645841542),(759,837749804301860922),(760,12282224775),(764,981864992377716826),(768,119859250946183),(770,8486321992267675230262),(773,1139513522210095274),(774,1693419988130340905),(775,87421510426771),(776,8929066404872709161106),(777,222108463186019),(779,1360149213027319846),(784,91819892392071),(785,1425454),(787,1441220607819079721),(797,56829527456619355599091873626943315990),(833,12483747926),(861,196819561537603),(862,1058470170803527855),(864,2629919),(866,8929070911221921120426),(870,842257802512646278),(871,7932924206644854997131),(872,9150427321111833264248),(876,15089945614031377539106),(879,8670987639222433071242),(883,3481959),(886,12416589996),(887,1058448728514674830),(888,11142297321521979711530),(891,7516692539),(892,10671562887),(893,11142315338119512449038),(894,1094477525801844870),(897,10551929453568162258958),(901,111607544496156),(904,118208171548814),(905,11745353882),(908,3449143),(915,1134987379708313724),(916,16980410589),(917,16980410584),(920,16980410521),(924,1139544861848338604),(925,111063963394207),(927,1094495119531794579),(935,16980418780),(936,3449175),(939,2547999),(940,127007150432391),(942,3416445),(943,12550660235),(945,102815008759955),(946,842260551895662682),(948,842269348257251467),(950,120410952949907),(951,3416411),(956,126456320278589),(957,13577348635934797389871),(959,13208413754460270542886),(963,3481969),(967,96768768532615),(969,972895730300797011),(970,1053962172860842122),(973,846779546565034131),(977,7651328086),(984,8929278100442668883998),(986,3416435),(987,1035945575596540038),(988,1062978720112394355),(989,13208332681418425950255),(990,16242229475),(992,10671538311),(993,129207314727054),(999,13355929156955920621615),(1000,1058448728581857422),(1001,139104597278781),(1004,226507985649696),(1005,13651108582383788974135),(1006,100615985504398),(1009,1139536064748863690),(1010,1058448728716075162),(1011,990912328639144083),(1013,103915594293390),(1014,96218677321870),(1015,1135007165749575709),(1017,788221204657979531),(1018,8633913992245169840270),(1020,657603620183785518),(1021,1103514963975757970),(1024,15302631643),(1026,114852675792881974466011165),(1027,129207314825370),(1028,127004197142558),(1029,1425457),(1031,401455),(1032,14020088508102268911676),(1034,3449191),(1036,12148154536),(1047,8634058120078233428106),(1048,14315123789751940145186),(1049,846779546028318867),(1050,1058449279075868826),(1051,175930249314333),(1052,986391685037965471),(1053,13356005721448725102666),(1054,16711975129),(1059,111063963394187),(1061,8486322025257252274310),(1065,10671570967),(1067,1802329),(1068,109412078436487),(1071,13208413754460270772294),(1072,15906717867),(1073,128657693171867),(1074,896312544523829383),(1076,1396163716932059167),(1077,129207314850002),(1078,120960977551507),(1083,103366643761299),(1086,13208386729564038815782),(1087,96218677100583),(1089,138551150141612),(1091,98416425255046),(1092,125359024062618),(1093,579425458483194356600140841094),(1095,788210208669253766),(1099,579425459663930092505896403078),(1100,9298276032309361516649),(1103,129206173646957),(1105,1396179110363324454),(1106,100615985512601),(1107,6752296548333794738314),(1112,9150639029324163661929),(1114,1116991675178483832),(1117,981871590588473482),(1119,13651113095330339184727),(1120,139104060399804),(1125,9150404784419448447030),(1127,13872528070710125273191),(1130,103367622207080622914215958),(1131,76473708765685620539818156),(1132,76473708765685620539818161),(1135,8080516174183870578843),(1136,1396179110363324438),(1139,1035926881885814886),(1140,8633913996085943459883),(1142,1396163716931960863),(1146,11807051242930184871984),(1150,1711436585126035516),(1152,238047958810662),(1153,96768768688267),(1154,129207382007955)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568015,get4 s2568015 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568015 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xad632683750c95 0x132a248c6050c6d 0x1940e9884b0052 0x132e0c586f08943) (w 0x8ba276c37f0799 0xe1c26784ad062e 0x53605a814c862f 0xbca27dc0630a2d)) (q (w 0x14ae0ef85178616 0x1a8a297c1d103aa 0xe04297454d87a2 0x145a1c0c06302c2) (w 0x534295451781c6 0x188c40781df0a2e 0xa0c2dc43818702 0x22fc33345178d46))) (q (q (w 0xe241c186770d22 0x14be0c684688a57 0x15e42c183a70801 0x100629781190b02) (w 0x203c17985f10615 0x654376452f83be 0x18c0b0839703a2 0x30a297c52f0c46)) (q (w 0x1394179828f0802 0x11c29f8525070e 0x98c12e814d11b2 0x7b4013813d047a) (w 0x10ac0ca879503aa 0xe5c27d801303a2 0xc0ef806302c2 0x14bc21a83810862)))) (q (q (q (w 0x15cc25e80008803 0x13ee0ef84010c46 0x15a62bc801d0af5 0xff42b481190f61) (w 0x176a2b4c19905ba 0x15ce2ec85d3003a 0x17c40ef85690351 0x1ed41c3880b09f6)) (q (w 0x10d40ef8401071a 0x6a227dc4310702 0xe1c40584fb0186 0x13ee21881df0802) (w 0x8f40a4814104cd 0x9c3ca414183be 0x9222b4c0030042 0x7bc2b4823d0046))) (q (q (w 0x14bc1c0800309f6 0xf3c280816c8047 0xbf40c083c90be2 0x5040a4826f08b6) (w 0x188c21887bd047a 0x77c02385251016 0xe3c398810e8283 0xbf41e48245029a)) (q (w 0x77c13782df04be 0x149a122c80b0006 0xf3413582bb0192 0x202c18581a885bf) (w 0x6a620081df070e 0x1a7c356877b0d65 0x19bc3bd867289f7 0x13cc27d82df0cd6))))) (q (q (q (q (w 0x53413183c9079e 0x188c3de82450352 0x14941d285031016 0x77c21a8401008e) (w 0x8c21583810862 0x99c137823e829b 0x77c1e783c307da 0x15f402a85dc8353)) (q (w 0x8fe18c85d880ab 0x8e4171863b0ae9 0x132402a8551047e 0x6a41e48181038a) (w 0x2d4057802705ae 0x5340a0808f0042 0x130429280230856 0xe1c023848b09fe))) (q (q (w 0x1004311880b074a 0x1ef41c081df0a5e 0xbca011c431086a 0x13fc19140559016) (w 0x8f421882108283 0x6a6001831a829b 0x7c6001805d03e1 0x2062108c1eb05e5)) (q (w 0xf9c2284239827a 0x84c07c423f851e 0x110446783b3070a 0xa7c1ec840708de) (w 0x113c034853507ae 0x16bc2d285b50612 0x3e620383e108de 0x90c203846f0885)))) (q (q (q (w 0x1102121c5c108de 0xdda122c46f0762 0x183423d84a5058e 0x84c2d285b50ace) (w 0x3e417a83fb087e 0x149429f83d9048a 0x90c023844f00d2 0x1704203846f07c2)) (q (w 0xdc4197834880d3 0x1704034835b01f3 0x90e2c683c880d3 0x12b2122c3ff07c9) (w 0xe9c0d1814f043e 0x53e2378387099e 0x2ce05b80b30a79 0x16c210fc0510fa1))) (q (q (w 0x10cc0c8428f8852 0xb1e02e853c853f 0x8460ef81190421 0x12d2122c19d0489) (w 0x77c00042df8036 0x7ac23982f28003 0x30e061857f0d5a 0x9601280210ddd)) (q (w 0x151a171c36106a9 0x87c07e42f384ee 0xe1c17e849f03aa 0xbd60ef8464843f) (w 0xbf616b804f0f29 0xf2c08d824f0699 0x203c37d411b83be 0x7dc16d83fc849f)))))) (q (q (q (q (q (w 0x147c29084750962 0x5bc1f383dd01de 0xadc01e8019035a 0x130443e81c908b6) (w 0x1ed41e386e7070e 0xdd404182cd071a 0x3be20384dc8033 0x2fa0b7c42f0185)) (q (w 0x166c2b281eb0056 0x7ac08c817e835b 0x72621680c282ff 0x9520fbc4250185) (w 0x6f60fd88a3037a 0x9562cd80970c71 0x30a0d6c0930359 0x7d412b42b786ea))) (q (q (w 0xadc04141f584f2 0x6040ce86a9085e 0x18c16b82bb0d42 0x1f62041c1df055e) (w 0x38c02385e102c6 0x18c15780030f2a 0x13ac357404783be 0xdfc0238241079e)) (q (w 0x1404183db03aa 0x118c35b404783be 0xfe41e7844d080a 0xf1c29a851d0776) (w 0x104c0ef826f0612 0x18f406181fb06ea 0x1aa443181a9085e 0xb5c15d80c90d42)))) (q (q (q (w 0x77c32882af00c6 0x3b405987c08107 0x1400180830f86 0x11e02382af00c6) (w 0x178443b826f043d 0x96c3ca408383be 0x122c07e80511096 0x140648083074a)) (q (w 0x36c2f080e50012 0x17840b181df0726 0x162c31e408381b6 0x10cc21a86730167) (w 0x17840b180830d42 0x20e0ef80c901b6 0x18f40a480a1059d 0xb24339816303a6))) (q (q (w 0x14f421985e100ba 0x3b606485a90da2 0xb1429e80230165 0x77c07680c9061a) (w 0x108435e86a88167 0x52415280c30f7a 0x7c40e988470862 0x77c350805d009a)) (q (w 0x11c0598672843f 0x11e076821f0a7a 0x1782059c505039d 0x3b6028806501fe) (w 0x144032833f0bc1 0x77c13780b303be 0x77c2e481ce8167 0x20c102826481ff))))) (q (q (q (q (w 0x3fc02e80630a7a 0x2cc13540ff8166 0x8c426785de839f 0x18f4059826703de) (w 0x74a059c14901fe 0x20c0598397058e 0x145443b40b3839e 0x14f40e6811903aa)) (q (w 0x1942f0837d00c6 0x3fe0ef87ed0b02 0x19cc2cf833b018d 0x24e03a80a10126) (w 0x3b408a80c10b3d 0x24c11884cd0916 0x9b40f7888700ea 0x160403285e102ea))) (q (q (w 0x14f404181770292 0x18f41be87ed00c6 0x19ca049c0ff02b6 0x58c21980b30142) (w 0x12740da85e102ce 0x81444388b50c7a 0x20c43b826d01a6 0x20e04980050012)) (q (w 0x1fac4818063026d 0x34c13588b5036a 0x11a049c0830126 0x11e049808302c6) (w 0xcc368836d03a5 0x20c04980470bc2 0x11e23580be8067 0x20e0ef83b10959)))) (q (q (q (w 0x24e2f184230b99 0x1912059c1df05e1 0x22c435240c182fe 0x7ec0e08206818f) (w 0x30a076c1df0442 0x105c06140ff8862 0x58e20180c2822b 0x30a0bbc3f1083d)) (q (w 0xfc41bd417f8dfa 0x73e0ef8294839b 0x1102103c3f1041d 0xba4061420f83be) (w 0x88617780c2843f 0x114a12dc1df07d1 0xfc421c426583be 0x8361f8820c84f3))) (q (q (w 0x1fea14ac1df07dd 0xfc43de42b787e2 0xb360ef836a858f 0x11e2167c73f0185) (w 0x77c21042db87e2 0x82610480c285d3 0x1152177c3f111ad 0x77c03d42f183be)) (q (w 0x5c60ef817080f7 0x126a0f3c1df03cd 0x77c209430983be 0x3661f880d88633) (w 0x2012029c3f100a5 0xfc4042431b83be 0x21e0ef8086810b 0x1b12181c1df0605))))))) (q (q (q (q (q (q (w 0x77c048433f87e2 0xcf60ef833c8123 0x154a05ec1df0179 0x77c204434983be) (w 0xdae0ef8554869b 0x40219bc3f1066d 0x77c112410183be 0xdb61f88610844b)) (q (w 0xcd20d8c1b10185 0xfc4046433587e2 0xdde0ef8510811b 0x17221bdc1df08d1) (w 0x77c270438183be 0x1560ef8054870b 0x14aa143c1df050d 0x77c11f438787e2))) (q (q (w 0x30e17b80c2847f 0x6217bc1df062d 0xfc40db401983be 0x77e37b864e836f) (w 0x42a18bc2750a8d 0x9aa1c6c05f016e 0x2a21cbc2090602 0x1b440ea8593023e)) (q (w 0xc0421483db111e 0x37c1c680db0782 0xe361c686cd074b 0xe321d8c407041d) (w 0x164030438d8a1e 0xe941c686cf0ed2 0x1640cf884a80c3 0xdd41de419f8006)))) (q (q (q (w 0x24042ef438d89a6 0x1934174864a874b 0xef61d3887c8767 0x193432584990c55) (w 0xf1e2b586388787 0x188a1bbc1fb06ed 0x60410b436b86d6 0x16ac08f856e8793)) (q (w 0xf5e13782908797 0x3a0d9c1b30b81 0x2842cc43d9823e 0xf7613a831887b7) (w 0x56611681590455 0x6f2076c0ed0201 0x4742db41bd8516 0x47c23843e18b2a))) (q (q (w 0x4fc15143e58822 0xa8a1f2c36507ca 0xf961b283e5028a 0xd941f281430545) (w 0x52c0ee81c686cb 0x25607a809508f6 0x8aa0e3c4590fcd 0x1c64242818110fe)) (q (w 0x8321f2c1fb034a 0x37c16d420d8432 0xb6e02f848e8433 0x36c43b81cb00f1) (w 0x2941f0854680f3 0x7bc1d240a58396 0xa1425f80a504da 0x4ac06d807904de))))) (q (q (q (q (w 0x57c0b281490432 0x1bba017c435005e 0xed203cc02f00ca 0x29615883a302fa) (w 0x74405281e30601 0x1e40e6806503a6 0xbe3118427005e 0x171c1a281650149)) (q (w 0x86421381cd03c6 0xe7c1224079886a 0x1e603c80650dde 0x1e2052c5850ac1) (w 0xa0c2db402f805e 0xbe017862280f3 0x57e06e80e10bdd 0xa2441b88390989))) (q (q (w 0x11f415085b706ce 0x19240a18145027e 0x13942b188e103de 0x1ca0bec5df099e) (w 0x175c083810b003e 0xdc40be808f0142 0x18cc21485b10342 0x4fc0a281f70856)) (q (w 0x9bc1b28546803f 0xe4400f845d0e9e 0xda433c401f871e 0x5f61b0874e80e7) (w 0xeec15d836f06a5 0x1a3c34583d106ea 0x1464191856d05b2 0x11f40d2855b0ea2)))) (q (q (q (w 0x165404b807302fa 0x18cc00f832f0682 0x10a421588e70b62 0xe2c0a281f7084e) (w 0x113a00fc143027e 0x7c34a807380f2 0x50c09f847d06b6 0x1e423e417d828a)) (q (w 0x1e60a2813f0286 0x239c34a84470d1d 0x51409f81430392 0x53c20641a1803e) (w 0xccc34786590bf6 0x1e447e82650342 0x6942ad88150eba 0xd6c23e801f0d2a))) (q (q (w 0x4fc0a181c911ce 0x5f407f8633028a 0x19a4039816e80f3 0x11f400f869500f2) (w 0xd6c0a28143027e 0x7c07c869480e7 0x4fc0a2807308fa 0x215c22340798286)) (q (w 0x724473801f0d2a 0x5140a1813f00f2 0x184311401f80e6 0x7e00f868e80c3) (w 0x15dc1b281eb0525 0x9bc34785df09ca 0x1d3c1c7839108ba 0xf441c6401f803e)))))) (q (q (q (q (q (w 0x23c26a810280e7 0x1644327407980a2 0x40e0c2859881f3 0x4fe00f82e50545) (w 0x1caa0a1c01f0e61 0x7c3944145803e 0x5f600f8362829f 0x20f20c2c01f0545)) (q (w 0x7c00541a1803e 0x74e00f88888017 0x200210cc01f0fc5 0x7c1d64265803e) (w 0xa8e00f83988543 0xcc2003c01f000d 0x7c06242e5803e 0x6e00f801a818b))) (q (q (w 0x1f2155c01f0555 0x7c061407d803e 0x7e00f82de8187 0xd2a16fc097045d) (w 0x44c05080bd0d82 0x1954050828c817b 0xcc605080a48647 0x157414d829d0fb5)) (q (w 0xa7420385868683 0xd0432043458536 0xd2e214828c8683 0x7dc32d885f0cc1) (w 0x136414e82970392 0xa7414b87ba86a7 0x10141b2845e86c7 0xa6c14e8587088a)))) (q (q (q (w 0x198c24986610cbe 0x197c0f08661068a 0xd8c213865a868b 0x18541a281a5102a) (w 0xd4e1a9865e868b 0x14b40524345868a 0xd1414d829700ca 0x173a1b1c16f0caa)) (q (w 0x5bc32a83630662 0xd2a198c29b052e 0xe6c1fe86610452 0x1d4440a853510be) (w 0xa6c14e8297034a 0x8a632d83310cbe 0x12cc19480e70cad 0x6743f285a90192))) (q (q (w 0x2a198c29b0532 0x198c1be83350c16 0x14742d4883b0966 0x197410b84d30302) (w 0x89c14e82990662 0x158428182290cbe 0x7bc2af400b868a 0xd0414d829d0016)) (q (w 0x37419486568017 0x173c047849d0192 0xa6c14c8323051a 0x158428184ff068a) (w 0x724114800b0866 0x10dc316400b8452 0x10d431642298016 0x10f435d428d8016))))) (q (q (q (q (w 0x69427f8815062a 0x10ac33085610b0e 0xa3432d82290caa 0x18b414d829d052e) (w 0xa42005c3530016 0x1e4a114c0fb0d82 0xa361ca83fd054a 0xa5e07e86c1039d)) (q (w 0x1a10ec21d040d 0x6740b984f101a6 0xa6626788ec82e7 0x15214dc11d0691) (w 0xdd41e440558376 0x3ea104c20910ee 0x151a07dc22d0eae 0xc560b6829d83be))) (q (q (w 0x40a191c0e501ba 0x19bc2ee80a102da 0xc8c171410382de 0xc7c2cd43298442) (w 0x9dc2a385bd023a 0x40c32783290d62 0x6c2081c0ff0c72 0x40c002817f078a)) (q (w 0x24191822106b2 0xc7c0e48310863f 0x14081817f0362 0x40e11083230012) (w 0x32a0d8c2e30d61 0x14a065c5bd02da 0x10a41e7820d08ba 0xd6415d83bb086e)))) (q (q (q (w 0x156c1ba851d0f6a 0x7bc219869d09a6 0xc8c40386a50206 0xb8c029420d8102) (w 0x10ac434863880a7 0x1ed433781ef00a6 0x201c0d287190ab6 0x12a4311849d0bba)) (q (w 0x24443869d02e2 0x40c40386a5000a 0xc8c04083590576 0x193c0ef80ba80a7) (w 0x32c2ee42218d4a 0x18e42ee80a10c9e 0x12740d8866f086a 0x7bc02982210c46))) (q (q (w 0x201c0028009110e 0x14e10680810646 0x166a065c2090d39 0x5d40288117018a) (w 0x12742ee86390fda 0xc942de40c588ee 0x1ac43f3835b0206 0x1abc21380ca822f)) (q (w 0x31412e845d022e 0xaec3f3807503de 0xcdc352820306b2 0x5b40818205100e) (w 0x244438323093a 0x1d60408053000a 0x45c0b384270d5d 0x20cc0ca8335036a)))))))) (q (q (q (q (q (q (q (w 0x12740b680750276 0x8140028009110e 0x40c040832300a6 0x154083816c80a7) (w 0x2444380530c46 0x5da029c323000a 0xc8c3f3830705c6 0x80c02980810206)) (q (w 0x14e2a4832304d2 0x14c10d876302d9 0x183c03ac31500a7 0x135c03a40c58646) (w 0x9543b6866e8197 0x193c06280cb078e 0x1d603a810300a6 0x19fc1ae81430d61))) (q (q (w 0xc6a062c5bd00ea 0x12a42a782bb113e 0xbd42a084190302 0x9f403a80c90cfe) (w 0x50c35886230c9e 0x16f4002833903c6 0x228a062c0c50c1e 0xa6c2de40cb860a)) (q (w 0x150426d80c50b36 0x45e0a982de8207 0x193c06d854904d1 0x2400283130206) (w 0x474081864f01b6 0x3162de80c50b36 0x1662000c0010c45 0x1d406285dd07aa)))) (q (q (q (w 0x148a081c0c502da 0x41a6831500a2 0x10cc11380750cfe 0x1408180a10cde) (w 0x16f406285dd0222 0x1abc23382e8823b 0x1443ca8429054a 0x44408e86a5069a)) (q (w 0x1d42de867f0afa 0x19bc00484330d3a 0x3142ee81030142 0x47606283148207) (w 0x15f408e80130001 0x314081863902da 0x7fa08ec0ff0003 0x84c13f84db03ce))) (q (q (w 0x2f407d8229092e 0x181c31c80a102ae 0x15f408e81110d1a 0xf542de867f00ce) (w 0x43d180750bba 0x2c0c34001818a 0x1d600582e680cf 0x120205ec00b08fd)) (q (w 0x2c27740c58016 0x446005847481f7 0x1032068c00b01a1 0x2c044411d8016) (w 0x35e00580d68113 0x62048c00b0121 0x2c04a40198016 0x2560cb84488017))))) (q (q (q (q (w 0x23209dc2510389 0xb0c004830d058a 0x59e21a868301fe 0x3fc0b384370109) (w 0x74c00d888a810b 0xc15681f106fe 0x59e02e80850586 0x211c1d087f303a5)) (q (w 0xc02e81670f6e 0x131c2a5405d8586 0x99425341678142 0xb0c276803082ef) (w 0x61e0bb80450096 0x5dc0cbc16f0589 0x13d41e982be8363 0x18ac06287cf042e))) (q (q (w 0x124431b863911d2 0x1464050809b0bd2 0x9d412c409b8ab6 0x32447485ab0c56) (w 0x5dc07385df091a 0x1743118187010a 0xea415482e8836b 0x17b41e18153018a)) (q (w 0x7161bb864f0c96 0x71432683dd0b75 0x5404d81b50132 0x1664245881501fa) (w 0xd0c0d88561034a 0x17431180c9006a 0x2140bb80e7030e 0xa9c00a82328137)))) (q (q (q (w 0x16c423d808909ee 0x7e40d584ff03ba 0x21c111816f0426 0xddc2ac83850ac2) (w 0x17342ee818b02a6 0x17542e285db0bb2 0x5da0d5c3430b96 0x7f411841b5858a)) (q (w 0x193402b8153038a 0x133c07681010c96 0x15e0d288150bbe 0x16ec0ec81f50015) (w 0xcf430186890c9a 0x26404f80f5038a 0x20540da830d00ae 0x177c0d284c1091a))) (q (q (w 0x26c1e5816d0362 0x21401a81870356 0x39c064805d0c46 0xc2a005c17701c2) (w 0x21aa01ac17701c2 0x6142ae83fd05b2 0x7ec2ed801b06e6 0x32402e862306ee)) (q (w 0x3842e680850b96 0x384404817701ce 0x2a02bc1770016 0x1f4c17a40998392) (w 0xadc0b388e90c56 0x2410c817d05b2 0xa94064805d0c46 0x16c402b803505ae)))))) (q (q (q (q (q (w 0x114161800b055a 0x5dc0738099010a 0x18fc13e82f48013 0x188c47485ab0c56) (w 0x32402e800907b6 0x16c402b803501ce 0x114161800b055a 0x6a004c08502ee)) (q (w 0x2c16b8009073a 0x261618177008a 0x4c4004890509a1 0x502005c86d0012) (w 0xb342b1856107ea 0x5ec003401b812e 0x74201ac1d1029a 0xc27180350472))) (q (q (w 0x140b080630dde 0x18c1c081d08007 0x2bc05a810f02c2 0xde414f40038006) (w 0xd606a864f03f6 0x171a02bc11108f5 0x641c6405d8c42 0x60c0c480888033)) (q (w 0x177c246825705ea 0x170c03485bc810b 0x25e05b87c080d3 0xc2a04cc1af0c45) (w 0x2b40154097812e 0xf740b7409b820e 0x10dc0af85090796 0x25c04d80c901c2)))) (q (q (q (w 0xc6204dc30b0eda 0xcec01540af88da 0x1fc16a832c816f 0x1c44083804501d6) (w 0x26c05b802b015a 0x1fe17f85e2808b 0x26e2d681130b99 0xc2a056c1030a0d)) (q (w 0x8fc1074045808a 0x1d7c1ec8508816f 0x114185850f012e 0xbdc24381a4808b) (w 0xfc0208216812f 0x1060ca8622807f 0x188a06ac4f10c45 0x5cc31140e18606))) (q (q (w 0x3ae35e862281cf 0x174c34280c10ae9 0x3b610581588183 0x18e207ac46d0a8d) (w 0x15c201ac435006a 0xd601a81018422 0x10cc0c885130b55 0x177c2a3849f04ea)) (q (w 0x19fa01ac435006a 0xd601a85750422 0xd2081c0a10ad5 0x12da01ac1c90266) (w 0x28408d4113817a 0xb5c02882968237 0xac406487591016 0xb04132800b06ae))))) (q (q (q (q (w 0x15ac2b8400b806a 0xc2c00541418796 0x10d41e5400b81e2 0x48c30b860681e3) (w 0x4861b08120829b 0xa4201ac00b006a 0x150426d803508da 0x193c0778652806b)) (q (w 0x5020afc6510c9a 0x11425e80a10232 0x72401a84350796 0x4661ba828c806b) (w 0x19440a0c3490b81 0x96a0b3c54109b6 0xc24202845d079e 0x150429f852504de))) (q (q (w 0x192c0b3864f074e 0x159a01ac547006a 0x151c13a81df0422 0x1ea01ac0f5006a) (w 0x188a03dc4830a76 0xcbc22341678352 0x1bc0d185a682db 0x151c2b187190502)) (q (w 0x103c05b406f834a 0xd60998034816f 0x1aaa099c1e9039d 0x1014273417385e6) (w 0x1ac20bbc37507f2 0x6c2c7417b87d6 0x3ce079813a8037 0x4ee16b88651095)))) (q (q (q (w 0x620bec2bb02e1 0xa9c033401980e6 0xeac0fe81f30032 0x54c1e182310766) (w 0x18ac32585ed0c8e 0x69440a87190c9a 0x193c22386508033 0x3424a41838c96)) (q (w 0x1743fa400d8146 0x176389806503c6 0x35e24a80d70c25 0x61e389819700b9) (w 0x1c4c250804b00b9 0x78c0cf85c68097 0x62430087128313 0x60e2ab8182832b))) (q (q (w 0x193c32883a7012d 0x6c328409782a6 0x188a00dc1910aae 0x674311415b82b6) (w 0x5860b086228323 0x188a031c0630c45 0x17c311416582ca 0x65e0cd862280bf)) (q (w 0x188a02cc0590c45 0x194311419b8396 0x67639d862280cb 0x188a0cfc7ed0c45) (w 0x6ec36f41a39096 0x6ae41786228353 0x188a0bac1750c45 0x229c31141af893a))))))) (q (q (q (q (q (q (w 0x6d63c786228363 0x188a0bcc1790c45 0x237c31141c5912e 0x7e0dd801e8397) (w 0x188a0ddc8470c45 0x142c31141d18986 0x4a6094862283b3 0x188a003c0070c45)) (q (w 0x1f9431141dd906a 0x25604a862283bf 0x188a0f1c7130c45 0x90431140138026) (w 0x7d611b862283cf 0x188a0fcc2c90c45 0x2e431141fd8fa2 0x5760ae86228173))) (q (q (w 0x188a097c12f0c45 0x7c431141ff8942 0x826122862283e3 0x188a105c2470c45) (w 0xcc3114025804a 0x83618086228067 0x188a107c3e50c45 0xb6c3114211872e)) (q (w 0x8662e386228427 0x188a001c0030c45 0x1743114187830e 0x6260c4862280bb) (w 0x188a09dc13b0c45 0x654311404b8096 0x88602284bc832b 0x172018c05b0061)))) (q (q (q (w 0xbe2025c04b0012 0x9c403d405b83aa 0x151c29f81e903ca 0x21a03dc5410152) (w 0x324129810500a2 0x8bc04780a3010a 0x177c26781530456 0x168a042c32103b6)) (q (w 0xd42e6854704ea 0xdec08e825a810f 0xccc3c3853f03d2 0x111c22b85410642) (w 0x9dc2ec85c5074e 0x4761858086820b 0x7a605482eb0c9d 0xd242de81eb0acd))) (q (q (w 0x150426d81e90152 0x89c045819483d3 0x16e408f85788117 0x22e045811c83d7) (w 0x50c0a2816d0b35 0x8842ef84cf022e 0x7a40f5808b03d2 0x108c44c82948117)) (q (w 0x75426d85250436 0x1be40da81830a82 0x89c03281890216 0x47404581e9008a) (w 0xc8412681c2822f 0x8ac260880f012e 0x45c2ef84cf02a6 0x1a8a04bc1e90442))))) (q (q (q (q (w 0x25c325869d005a 0x45c045854109b6 0x150426d8140805b 0xb432881b30117) (w 0x25e17580be805b 0x45e1c4838307f1 0x69c0c9806d0225 0x8bc01d8015024a)) (q (w 0xebc37888a30456 0x52c07b401582a6 0x7ec13988a304e2 0x2cc00a864b0bfe) (w 0x54059403b83c2 0x7dc016401583c2 0x3de155802c80db 0x83a089c11b008d))) (q (q (w 0x1644065411b89d2 0x177c267822701f2 0x7ec08b803a8197 0x46e032811a8077) (w 0x150426d803b0d61 0x14d42ef84cf0982 0x404327403b834a 0x25e04b864e8203)) (q (w 0x47618580f701e9 0x3dc113856d0329 0x5ea08ec11d058e 0x3e42a084db0b22) (w 0x506185811d01ee 0x136c32580150c9d 0x177c26784c10a82 0x3244298562828b)))) (q (q (q (w 0xec13b831902db 0x4740a0814503f6 0x3dc016843b076e 0x47c2b8402d80da) (w 0x9941b8403b8b5a 0x54c451406d8342 0x5ac09180ec81ef 0x2fc451827304e2)) (q (w 0x45c2ef84cf0a8e 0x2fe0fd81a50a6a 0xb404bc393012e 0x3b208ec30b01db) (w 0xd9403e41418076 0xac178807d88da 0x7ec2b188530192 0x3b60a0811d01da))) (q (q (w 0x121208ec2d10b65 0x4d40e080bd0072 0x9c445180370122 0x133c051809d04e6) (w 0x177c2b182210642 0x17542c881e103f6 0xde2ee85cd0b8a 0xa7205ec5910d5d)) (q (w 0x3b405e80ed088a 0xa2c0e08090817b 0x41c06482f1090a 0x27445181170246) (w 0x158c2678535011e 0x7ec11085df034a 0x6c03e83208123 0x193c0f080bd008a)))))) (q (q (q (q (q (w 0x3b401b809101da 0x2e05e802d0016 0x6e05181510461 0x2e016800b0391) (w 0x2a01bc0dd035d 0x1c2a005c02d084e 0x1de413a834f02ee 0x3240148319033a)) (q (w 0x23c01b81af0432 0x2404c81490462 0x14d42ef84cf0686 0x1940fd800b034a) (w 0x9c19582b2805b 0xbf424280c9035e 0x19401681ff0302 0xa3a016c00b044e))) (q (q (w 0x324057401d803a 0x246005812080fb 0x176c01a8113051d 0x63204cc02d0016) (w 0x24407a40af806a 0x40402585cc8123 0x26405ec00b044e 0x174c081828e8133)) (q (w 0x2fc04c8087003a 0x2440d28535005a 0x19fa016c0bd03f6 0xfe4057801d0182) (w 0x69429a80bf06ea 0xb404881fb02e6 0x89c02580bd0016 0x46c185401d8016)))) (q (q (q (w 0x214a00ec01d0076 0x72016c8e100fa 0x8542c3407d8196 0x185c18e806707fa) (w 0x1eec1d580a3013a 0x1934327801902a6 0x191c32582b50786 0x20542ef84c1044e)) (q (w 0x7400581a50a6a 0x1a9400a869a8033 0x133c260854109b6 0x5600e800b0bbe) (w 0x15ac06488530911 0x6400a837701ee 0x133c113807d0442 0x25c00ac01d0bbe))) (q (q (w 0x3200ec30b0033 0x149c021809d0772 0x158428184850ad6 0x88416e8127092a) (w 0x5b4006c1a50a6a 0x7409081fb023a 0x541c9800b0076 0xa2c20e40438032)) (q (w 0x2c326801902be 0x109c02186530c9e 0x133c0164019802a 0x10c00c801d0bbe) (w 0x76092814c8033 0x16f2016c0f90031 0x642a382750b22 0x10e01d802d805a))))) (q (q (q (q (w 0x9cc04e814b00ad 0xe42b5861704e2 0x19f406b800c80af 0x3611081a50a6a) (w 0xddc05d80570df5 0x784090800d0316 0x69429a81170982 0x177c26781fb0036)) (q (w 0x1772006c2210016 0x32414580f310a6 0x1a941bb80bb0ad6 0x7402181fb001a) (w 0x177c26080150726 0x36016800b0032 0x2c2a084db11e9 0x178a00ac043001a))) (q (q (w 0x15ac06480f310a6 0x541bb80bb050e 0x177c260800d005a 0x6f400c804303f6) (w 0x133c246802d0086 0x7dc006c0190bbe 0x194417580a8802b 0x61a00cc64f002a)) (q (w 0x26c005800d0392 0x50c0c1401b8032 0x6600c8045002a 0x193400c841d0ca5) (w 0x193c00d81e10016 0x1ea00cc00d0392 0x544117401b874e 0x16d42d2801a805b)))) (q (q (q (w 0xd24045829d0ef2 0x7242a084db0a8e 0x54006844b0032 0x10e185801b81ea) (w 0x15e2bd811f0b75 0x2c00681c90095 0x3ea021c2270086 0x105416580750106)) (q (w 0x137436c813505f6 0x2dc408839303ca 0x414049862704ee 0x176c2e285d50bc6) (w 0x6401a85e10bba 0x136c2ad875d0a32 0x6c11085410a7e 0x34061404b8016))) (q (q (w 0x1ac2ac40678016 0xf404481110ac6 0x11ec2868147042e 0x185c00b814b0906) (w 0x1a5c25d84cb0df6 0x108c47a827104e6 0x6400681e10166 0x130400e854109b6)) (q (w 0x10c00580670bbe 0x224051802c802f 0x20c42528147007e 0x2141c281d703b6) (w 0x9dc143827b0572 0x1a3435886a50952 0x64006804b002e 0x130400e848d099e))))))))) (q (q (q (q (q (q (q (w 0x6c11080670bbe 0x2e00a80430016 0x1fe2006c21f06a9 0x19400481b1006e) (w 0x5605c810a8013 0x11402e82c503a1 0x16ac18b862a802f 0x33c29340198016)) (q (w 0x6e15d82c10ba6 0x7600c842b010d 0x7400ac0650029 0x6c110402d8032) (w 0x6e2b08503006a 0xf2c00a830b0059 0x6200ac00b005a 0x8ec29b402d886e))) (q (q (w 0x714162804f035e 0x59c004802d0f6e 0x5400c801d00ca 0x7615987948013) (w 0x5400480170615 0x5621a80188013 0x2400580f10012 0xf2c2c886388013)) (q (w 0x2200bc0090016 0x6c3dc401980aa 0xf3c07f80350b9a 0x17842ec81e109be) (w 0x150429280350bba 0x6e00b80090032 0x2ac2fc88d50a79 0xb604780b50162)))) (q (q (q (w 0x88408e85330351 0xb408380c9058e 0x13fc11082c7003e 0x5c00485610a06) (w 0x64022801b0062 0x93a00dc01701fe 0x50c087401f80a2 0x7841d38225005b)) (q (w 0x14942ee85e10bb2 0x1f7401540318a82 0x6400480350062 0xea00bc01b002e) (w 0x130402b8017003e 0x2400d80190bbe 0x2407880150013 0x10ac1e540098016))) (q (q (w 0x2600480190016 0x22005c0590215 0xd3c10e40158496 0x3ac0318130802f) (w 0x7c4160813b059e 0xb1c07f80090322 0x6600482c101d6 0x5e004801706d9)) (q (w 0x5c43b8081038d 0x1cc35b40178012 0x31c1d8401b8d42 0x150429f86a90d56) (w 0x6e00d86ae803f 0x14c34e817d0119 0x1cc2f140318012 0xde1008008806b))))) (q (q (q (q (w 0x2201dc2030011 0x644004403d850a 0x10e0bf8008807f 0x22025c0e50011) (w 0x37c004404f81c6 0x15e131800880a7 0x2202ec25f0011 0x99c004406781b6)) (q (w 0x1d6135800880d7 0x2203dc2690011 0x104004407d84da 0x20e0cb80088083) (w 0x22042c2050011 0x984004408784ba 0x22e3b180088113 0x22046c7650011))) (q (q (w 0x35400440918f36 0x25e00a818e8127 0x2204cc1cb0011 0x4a4004409b83b2) (w 0x28e3688008813b 0x22055c3c10011 0xce400440af81c2 0x2ce17280088163)) (q (w 0x2205bc33f0011 0x77c00440b983ba 0x25604a80088177 0x22009c0130011) (w 0xdac00440bd83ce 0x30619b8008817f 0x22063c2ed0011 0xdb400440cb83fa)))) (q (q (q (w 0x3560748008819f 0x2206bc1f10011 0x8c00440db8412 0x9601280088047) (w 0x22069c0d30011 0x83400440338066 0x37e108800881bb 0x22030c0610011)) (q (w 0x1d7c004402f805e 0x38e2f3800881c3 0x1ba004c0e70011 0x67c0034015802a) (w 0x18e4024856e800f 0x34c04980068093 0x1aa41a886b680df 0x152c05080148127))) (q (q (w 0x181c346869d0d62 0x562ef849f0c72 0x8f2011c4370045 0x232c1fb40e5836e) (w 0x73a073c4910c7e 0x9bc03540e983aa 0x13941eb807a81d7 0xec177407b8bbe)) (q (w 0x92410540ed810e 0x8ac31a40f180c6 0x1cc31f40f3877a 0x9bc03a40f58c6a) (w 0x152c2d840f78522 0x3e62ee863902de 0x12629c80a10091 0x2fe2ef84e5017d)))))) (q (q (q (q (q (w 0x27c0df80d101f9 0x564116822b095e 0x7204fc4cf093e 0x19406b81ab10b2) (w 0x18413c40d180c2 0x344012818881f7 0x432012c0650216 0x7202fc0b500be)) (q (w 0x6bc00481ab004e 0x9e030806501ae 0x37413c8265018d 0x34c2a480b680cb) (w 0x4fc13c406580ca 0x9941aa40b585c6 0xc2069c13f018f 0x7c1df81710a9a))) (q (q (w 0x2d4269851d01a6 0x33c0e981810576 0x1600c8065000a 0x360c2835f0019) (w 0x32018c049008d 0xb4c1e64005800a 0x26163803f0012 0x1ea024c08705dd)) (q (w 0x196020800901da 0x37403182af05f9 0x14004827900ca 0x176401a85da80cb) (w 0x1a14039867c806b 0x1c0c07340738cf6 0x16c400e82dd00a2 0x69429a85610916)))) (q (q (q (w 0x1b9c1de8516810f 0x16c05440b589a6 0x6c14880b50292 0x60400f854109b6) (w 0xcbc1d3811880b7 0x2a409180d9013e 0x7c00d80f501e6 0xec44382a302d2)) (q (w 0x1cc043807b03de 0x60406e8001006a 0x133c03280830082 0x14d426986e70bbe) (w 0x60028009034a 0x75400f80a90035 0x14004800101e2 0x603280830302))) (q (q (w 0x1d2004c0730cfd 0x6000801b8a92 0x7e000803f0185 0x16c400e80510061) (w 0x406f826f02de 0xc6002803f0106 0x8cc1a380a90125 0x48c03880c509f2)) (q (w 0x1c0c14c80a50072 0x122c2ef80a10a96 0x134c28e856109fe 0x18fc14182928073) (w 0xe400a40658b56 0xabc2d88065014e 0x3c417e81d5054a 0x4018801100c6))))) (q (q (q (q (w 0x150426d80830302 0x601f8005003e 0x3f438180cd07e5 0x158424585b10a72) (w 0x6000801a800b 0xfc1b080c108c1 0x3d431c40118112 0x4fc19640158c6e)) (q (w 0x6b42d8833b055e 0x122c2cc808f0a96 0xd42ee401f8ac2 0x4400a801f0063) (w 0x4064804b01ba 0x11a008c03f0302 0x106c0c2403581fa 0x10439c82ef0073))) (q (q (w 0x1c601f80010112 0x1e54157805b0159 0x3f42a580510b62 0x158424580830192) (w 0xc40c0803f002a 0x604000801100e2 0x3bc31c4011807e 0x16e31e86370c7e)) (q (w 0x1c60cf81ed0195 0x68c3ca80290a6d 0x44057402981ae 0x1182008c54109b6) (w 0x72039c36110c2 0x32407e80510816 0x3e41bd807581ae 0x5bc39c840500e6)))) (q (q (q (w 0x122c04480410192 0x1ce2a0853f0ac2 0x11c0ea854b00c9 0x58c08a82a302ba) (w 0x3742d88185043e 0xc44064804b02de 0x13942b0848b0082 0x2fc03980570bbe)) (q (w 0x1d2039c0010022 0x11c2b0848b02de 0x2fc000801100e6 0x7c272806480e7) (w 0x1ac02180470bbe 0x2640ea80c30b7e 0x35c00880010192 0xd2008c0bf00e6))) (q (q (w 0xa42b080510916 0x2fc00080c90022 0x20dc2d1400180e6 0xc2c00040118bc6) (w 0x7e28d83268003 0x1c2014c06d0001 0x2f406d83df05a6 0xd6163803f079a)) (q (w 0xd4000814f02a9 0x284028801e808f 0xc400a82dd000a 0x35c2b084ff0012) (w 0x142b940098b62 0x1f403781ef00a2 0x10a42d880090302 0x156c3da8001008e))))))) (q (q (q (q (q (q (w 0x128a002c029006a 0x4cc0f982bd012e 0x174c2ee85730a4e 0x2403a85cb0bb6) (w 0x1dbc21485b1070e 0x1584245855b0f6a 0x11c06485df09ca 0xa40008035000a)) (q (w 0x6185800103ee 0x13c006400581f6 0x2002c001000a 0x2002c005004a) (w 0x13c012400983c6 0x2e400b8882801b 0x7dc01380950176 0x427e83cd0a52))) (q (q (w 0x4006803f000a 0x402780d0800b 0x8f2000c009000a 0x22ec059815b02ea) (w 0x36c01f806b007a 0x38c04e806b0372 0x3fc16380bd03ea 0xfc00080030032)) (q (w 0x8c2a4809a800b 0x2004c30b0002 0x10ac000400d886e 0x141f188c0802b) (w 0x5e00480890082 0x1dc00e819b01c9 0x401180dd086e 0x15c0418041000a)))) (q (q (q (w 0x3fc00b80090112 0x3a417c40178002 0x58418580fd00a2 0x24064804b01ba) (w 0x122c0c080170062 0x42ef84e50ac2 0xc2c07e4019800a 0x4011801d00a2)) (q (w 0x20c00480c9000a 0x15842458019001a 0x5c00281810062 0xbba006c00101fe) (w 0x48200bc03700ba 0x1e411e4019800a 0xa840ad800702ea 0x5c035803d0032))) (q (q (w 0x3400485610916 0x3fc00080d5000a 0x3f425140058002 0x165c0ea84b900a2) (w 0x145a003c5610916 0x1340dd82a50efe 0x401180130256 0x1a009c1490066)) (q (w 0x3400480c901d6 0x11400340178616 0x4bc071801303f2 0x3400480c90046) (w 0x21426986e7000a 0x1600a8001002e 0x37401585490121 0x14000805f114a))))) (q (q (q (q (w 0x14da004c07d000f 0x38c0058059046a 0x402f80070012 0xc10c4007800a) (w 0x712001c06700a6 0x14c02780610046 0x1400080070006 0x18fc0ab86848003)) (q (w 0x1a400882910506 0x16185807a8007 0x18c1d181790769 0x150a003c1650562) (w 0x594158813d076a 0xfc00080dd040e 0xec01f80488013 0x2e02080050012))) (q (q (w 0x10cc2d880c70005 0x177c27285610916 0x14004800b0102 0x40e4830b0002) (w 0xc2c2ef84e501ee 0x10401c87388007 0x16001803f0112 0x178c004c35d061d)) (q (w 0x1fbc02d400b8ba6 0x2e034800b07b6 0x1c06e804b000a 0x73400084330b62) (w 0x1600180c9007e 0x12c00282ef0015 0x10cc2d8800701ba 0x22402080c90002)))) (q (q (q (w 0x1601f81cd0006 0x1a40cc800900fd 0x1c06e804b005a 0xfc0e680c90002) (w 0x72400180050442 0x177c27280af0002 0x109c00084350616 0xbc0e440038002)) (q (w 0xc0008041000b 0xaa004c01b000f 0x240e881370116 0x40038213005e) (w 0x1e00081c90006 0x40208213026d 0x14001806700a6 0x60018001000e))) (q (q (w 0x14c4269400380aa 0x1e12180b6800b 0x12001c30b0005 0x221c03e8181101e) (w 0x84028800101c2 0x1600181070212 0x4b409c828900d5 0xac02a4009826e)) (q (w 0x13f400340018002 0x3c1708544800f 0x4b421580b1000e 0x19c393835d0272) (w 0x23405580530286 0x1400180010df2 0x1c9c1ae84aa800f 0x2ac029814300ce)))))) (q (w 0x1be400380a3011a 0x1600180050002 0x1be407080430011 0x4002808b0286) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h28 h31 h32 h55 h59 h61 h78 h80 h95 h96 h97 h103 h104 h112 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u102 := (R u112 (R u104 (R u103 Z2039 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2042 103) 104) 112)
  have u120 := (R u112 (R u104 (R u103 Z2045 103) 104) 112)
  have u72 := (R u112 (R u104 (R u103 Z2046 103) 104) 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568015 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1262,(R u123 Z2942 123),Z4006⟩,⟨(R u65 Z452 65),(R u32 Z1515 32),Z3327,Z4130⟩,⟨(R Z750 u31 31),(R u98 Z2151 98),Z3735,(R Z750 u31 31)⟩,⟨Z1023,(R Z2539 u97 97),(R Z3916 u72 72),Z1023⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1329 82),Z3016,Z4029⟩,⟨Z531,(R u98 Z1742 98),Z3488,Z4156⟩,⟨(R u32 Z794 32),(R Z2191 u59 59),Z3813,(R u32 Z794 32)⟩,⟨Z1070,(R u123 Z2640 123),Z3939,Z1070⟩⟩,⟨⟨(R u1 Z212 1),Z1428,(R (R Z3093 u28 28) u59 59),Z4051⟩,⟨(R Z612 u80 80),(R u103 Z1892 103),Z3543,(R Z612 u80 80)⟩,⟨(R u82 Z910 82),(R u112 Z2268 112),Z3859,(R u82 Z910 82)⟩,⟨Z1141,(R (R Z2726 u55 55) u61 61),(R Z3959 u78 78),Z1141⟩⟩,⟨⟨(R u103 Z344 103),Z1481,(R (R Z3227 u125 125) u128 128),Z4099⟩,⟨Z659,Z2086,Z3617,Z659⟩,⟨Z960,(R u112 Z2358 112),Z3885,Z960⟩,⟨(R u32 Z1191 32),(R (R Z2800 u102 102) u120 120),Z3979,(R u32 Z1191 32)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1280,Z2969,(R Z4010 u120 120)⟩,⟨Z472,(R (R Z1552 u78 78) u96 96),Z3335,Z4143⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u98 Z2161 98),Z3765,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨Z1037,(R u34 (R u18 Z2561 18) 34),Z3921,Z1037⟩⟩,⟨⟨(R u65 Z130 65),Z1355,(R u127 (R u123 Z3050 123) 127),Z4033⟩,⟨Z543,(R Z1768 u39 39),Z3495,Z4160⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2196 u59 59),Z3828,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1082 18),Z2653,(R Z3943 u78 78),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1445 u96 96),(R Z3123 u128 128),Z4058⟩,⟨Z618,(R (R Z1903 u97 97) u102 102),Z3575,Z618⟩,⟨Z917,(R Z2299 u61 61),Z3864,Z917⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2748 u119 119) u125 125),Z3963,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1496 u95 95) u125 125),(R u63 Z3265 63),Z4117⟩,⟨(R Z666 u78 78),Z2096,Z3632,(R Z666 u78 78)⟩,⟨Z970,(R u63 Z2394 63),(R Z3897 u72 72),Z970⟩,⟨(R u32 Z1200 32),(R (R Z2880 u40 40) u55 55),Z3983,(R u32 Z1200 32)⟩⟩⟩,⟨⟨⟨Z88,Z1286,Z2990,Z4017⟩,⟨Z513,(R u32 (R (R Z1629 u28 28) u31 31) 32),Z3434,Z4147⟩,⟨Z779,Z2172,Z3786,Z779⟩,⟨Z1046,(R u98 (R u82 Z2587 82) 98),Z3929,Z1046⟩⟩,⟨⟨Z159,(R (R Z1367 u31 31) u59 59),(R u127 (R u123 Z3057 123) 127),Z4040⟩,⟨Z550,(R u103 Z1791 103),Z3510,(R Z4164 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2226,Z3833,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1107 82),Z2664,(R Z3950 u78 78),(R u82 Z1107 82)⟩⟩,⟨⟨Z300,Z1455,(R Z3199 u61 61),Z4063⟩,⟨Z631,(R u104 (R u103 Z1985 103) 104),Z3589,Z631⟩,⟨Z934,Z2320,Z3874,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),Z2755,Z3970,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1501 32),(R u63 (R u32 Z3271 32) 63),Z4121⟩,⟨Z724,(R Z2114 u97 97),Z3644,Z724⟩,⟨(R Z995 u28 28),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R Z3902 u72 72),(R Z995 u28 28)⟩,⟨Z1236,Z2912,Z3991,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1319 82),Z3003,Z4024⟩,⟨Z524,(R u34 (R u1 Z1666 1) 34),Z3462,Z4152⟩,⟨(R u32 Z785 32),Z2181,Z3803,(R u32 Z785 32)⟩,⟨Z1058,(R (R Z2619 u55 55) u59 59),Z3935,Z1058⟩⟩,⟨⟨(R u1 Z205 1),(R u123 Z1383 123),(R u123 Z3068 123),(R Z4046 u120 120)⟩,⟨Z557,(R u34 Z1815 34),Z3536,Z557⟩,⟨(R u82 Z903 82),(R u112 Z2255 112),Z3841,(R u82 Z903 82)⟩,⟨(R u82 Z1120 82),Z2719,(R Z3955 u78 78),(R u82 Z1120 82)⟩⟩,⟨⟨Z340,(R (R Z1471 u31 31) u61 61),Z3223,Z4088⟩,⟨Z638,Z2064,Z3613,Z638⟩,⟨Z940,(R (R Z2328 u111 111) u125 125),Z3881,Z940⟩,⟨Z1186,Z2768,Z3975,Z1186⟩⟩,⟨⟨(R u65 Z446 65),Z1506,Z3319,Z4126⟩,⟨(R Z745 u31 31),(R u34 Z2131 34),Z3706,(R Z745 u31 31)⟩,⟨(R u82 Z1000 82),Z2512,(R Z3912 u72 72),(R u82 Z1000 82)⟩,⟨Z1247,(R (R Z2934 u59 59) u61 61),Z3998,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1267,(R Z2963 u125 125),Z4007⟩,⟨Z455,(R u32 Z1516 32),Z3328,Z4131⟩,⟨Z761,(R u98 Z2154 98),Z3739,Z761⟩,⟨Z1025,(R u34 (R u18 Z2551 18) 34),(R Z3917 u72 72),Z1025⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1331 82),Z3017,(R Z4030 u120 120)⟩,⟨Z532,(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u102 102),Z3489,Z4157⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2193 u59 59),Z3817,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1072,(R Z2643 u119 119),(R Z3940 u78 78),Z1072⟩⟩,⟨⟨(R u1 Z213 1),(R Z1441 u96 96),(R (R Z3094 u28 28) u59 59),Z4054⟩,⟨(R Z613 u80 80),(R u103 Z1893 103),Z3559,(R Z613 u80 80)⟩,⟨(R u82 Z912 82),Z2276,Z3860,(R u82 Z912 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2736,(R Z3960 u78 78),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u103 Z345 103),Z1490,(R Z3228 u125 125),Z4101⟩,⟨Z660,Z2089,Z3618,Z660⟩,⟨Z961,Z2361,Z3886,Z961⟩,⟨Z1192,(R (R Z2802 u102 102) u120 120),Z3980,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1282,Z2975,Z4012⟩,⟨Z489,(R u32 Z1620 32),Z3337,Z4144⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2166,Z3773,(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨Z1038,(R u98 (R u82 Z2577 82) 98),Z3922,Z1038⟩⟩,⟨⟨Z146,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u127 (R u123 Z3051 123) 127),Z4034⟩,⟨Z544,(R Z1769 u39 39),Z3496,Z4161⟩,⟨(R u82 (R u65 Z859 65) 82),(R u123 Z2216 123),Z3829,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1087 18),Z2654,(R Z3944 u78 78),(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1447,Z3177,Z4059⟩,⟨Z621,(R u34 Z1910 34),Z3577,Z621⟩,⟨Z922,(R Z2300 u61 61),Z3866,Z922⟩,⟨Z1167,(R (R Z2750 u119 119) u125 125),Z3964,Z1167⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1497 u95 95) u125 125),(R u63 Z3266 63),Z4118⟩,⟨(R Z669 u78 78),Z2097,Z3635,(R Z669 u78 78)⟩,⟨(R u18 Z971 18),(R u63 Z2398 63),(R Z3899 u72 72),(R u18 Z971 18)⟩,⟨(R u32 Z1202 32),(R Z2881 u55 55),Z3984,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u18 Z1293 18),Z2991,Z4018⟩,⟨Z518,(R u32 (R Z1630 u31 31) 32),Z3437,Z4148⟩,⟨(R u32 Z780 32),Z2175,Z3787,(R u32 Z780 32)⟩,⟨Z1048,Z2594,Z3930,Z1048⟩⟩,⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),(R u123 Z1371 123),(R u127 (R u123 Z3061 123) 127),Z4043⟩,⟨Z551,(R (R Z1796 u97 97) u100 100),Z3517,Z4165⟩,⟨(R u18 Z890 18),Z2231,Z3835,(R u18 Z890 18)⟩,⟨(R u82 Z1109 82),Z2665,(R Z3951 u78 78),(R u82 Z1109 82)⟩⟩,⟨⟨Z303,Z1464,(R Z3200 u61 61),Z4064⟩,⟨Z633,(R u104 (R u103 Z1988 103) 104),Z3591,Z633⟩,⟨Z935,(R (R Z2323 u111 111) u125 125),Z3875,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),Z2756,Z3971,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z437 65),(R u32 Z1502 32),(R u63 (R u32 Z3273 32) 63),Z4122⟩,⟨Z726,Z2117,Z3651,Z726⟩,⟨(R u82 Z997 82),Z2488,(R Z3907 u72 72),(R u82 Z997 82)⟩,⟨Z1239,Z2921,Z3995,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1322 82),Z3010,Z4026⟩,⟨Z525,(R u34 (R u1 Z1668 1) 34),Z3463,Z4153⟩,⟨Z788,Z2183,Z3805,Z788⟩,⟨Z1063,(R (R Z2620 u55 55) u59 59),(R Z3936 u120 120),Z1063⟩⟩,⟨⟨(R u1 Z206 1),(R u123 Z1387 123),Z3071,Z4047⟩,⟨Z562,Z1852,Z3538,Z562⟩,⟨(R u82 Z906 82),(R u112 Z2256 112),Z3849,(R u82 Z906 82)⟩,⟨Z1129,(R (R Z2721 u55 55) u61 61),(R Z3956 u78 78),Z1129⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z1473 u31 31) u61 61),(R (R Z3224 u125 125) u128 128),Z4091⟩,⟨Z656,Z2074,Z3614,Z656⟩,⟨Z948,Z2329,Z3882,Z948⟩,⟨(R u32 Z1187 32),Z2769,Z3976,(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z447 65),Z1507,Z3321,Z4127⟩,⟨(R Z747 u31 31),(R u34 Z2134 34),Z3716,(R Z747 u31 31)⟩,⟨(R u82 Z1007 82),Z2513,(R Z3913 u72 72),(R u82 Z1007 82)⟩,⟨Z1248,(R (R Z2935 u59 59) u61 61),Z4002,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1273,Z2965,Z4008⟩,⟨Z460,Z1533,Z3331,Z4132⟩,⟨(R (R Z772 u80 80) u111 111),(R u98 Z2157 98),Z3756,(R (R Z772 u80 80) u111 111)⟩,⟨Z1026,(R u34 (R u18 Z2557 18) 34),(R Z3918 u78 78),Z1026⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1332 82),(R u127 (R u123 Z3045 123) 127),Z4031⟩,⟨Z539,Z1746,Z3491,(R Z4158 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2194 u59 59),Z3826,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1074,Z2647,(R Z3941 u78 78),Z1074⟩⟩,⟨⟨(R u65 Z231 65),(R Z1443 u96 96),(R (R Z3096 u28 28) u59 59),Z4055⟩,⟨(R Z614 u80 80),(R u103 Z1894 103),Z3572,(R Z614 u80 80)⟩,⟨(R u82 Z914 82),Z2289,Z3861,(R u82 Z914 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2745,Z3961,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u103 Z346 103),(R Z1494 u95 95),(R u63 Z3235 63),Z4114⟩,⟨Z663,Z2091,Z3619,Z663⟩,⟨Z962,(R u112 Z2367 112),(R Z3895 u72 72),Z962⟩,⟨(R u32 Z1197 32),(R (R Z2805 u102 102) u120 120),Z3981,(R u32 Z1197 32)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1283,Z2977,Z4014⟩,⟨(R (R Z510 u66 66) u78 78),(R u32 (R (R Z1627 u28 28) u31 31) 32),Z3339,(R Z4145 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),Z2170,Z3774,(R (R Z776 u95 95) u111 111)⟩,⟨Z1039,(R u98 (R u82 Z2583 82) 98),Z3923,Z1039⟩⟩,⟨⟨Z147,(R (R (R Z1364 u28 28) u31 31) u59 59),(R u127 (R u123 Z3055 123) 127),Z4036⟩,⟨Z545,(R u103 Z1789 103),Z3498,(R Z4162 u120 120)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2218 u111 111),Z3830,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1089 18),Z2656,(R Z3945 u78 78),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1452,Z3195,Z4060⟩,⟨Z622,(R u34 Z1911 34),Z3578,Z622⟩,⟨Z924,(R Z2302 u61 61),Z3868,Z924⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),Z3965,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1499 u95 95) u125 125),(R u63 (R u32 Z3268 32) 63),Z4119⟩,⟨Z670,Z2103,Z3639,Z670⟩,⟨(R u18 Z982 18),(R u63 Z2401 63),(R Z3900 u72 72),(R u18 Z982 18)⟩,⟨(R (R (R Z1234 u72 72) u96 96) u120 120),(R (R Z2883 u40 40) u55 55),Z3985,(R (R (R Z1234 u72 72) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1297 18),Z2997,Z4020⟩,⟨Z519,(R u32 (R (R Z1631 u28 28) u31 31) 32),Z3452,Z4150⟩,⟨Z782,Z2177,Z3789,Z782⟩,⟨Z1051,(R (R Z2615 u55 55) u59 59),Z3933,Z1051⟩⟩,⟨⟨Z194,Z1381,(R u127 (R u123 Z3062 123) 127),Z4044⟩,⟨Z555,(R u34 Z1801 34),Z3521,Z4166⟩,⟨(R u18 (R Z900 u2 2) 18),Z2233,Z3837,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1113 82),(R (R Z2699 u100 100) u120 120),(R Z3953 u78 78),(R u82 Z1113 82)⟩⟩,⟨⟨Z308,(R (R Z1469 u31 31) u61 61),(R Z3201 u61 61),Z4081⟩,⟨Z634,(R u104 (R u103 Z1991 103) 104),Z3593,Z634⟩,⟨Z936,(R (R Z2325 u111 111) u125 125),Z3877,Z936⟩,⟨Z1182,Z2762,Z3973,Z1182⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1503 32),Z3317,Z4123⟩,⟨Z729,(R u34 Z2119 34),Z3670,Z729⟩,⟨(R u82 Z998 82),Z2499,(R Z3908 u72 72),(R u82 Z998 82)⟩,⟨Z1242,Z2922,Z3996,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1323 82),Z3013,Z4027⟩,⟨Z528,(R u34 (R u1 Z1669 1) 34),Z3465,(R Z4154 u120 120)⟩,⟨(R u32 Z789 32),Z2185,Z3806,(R u32 Z789 32)⟩,⟨Z1064,(R u123 Z2634 123),Z3937,Z1064⟩⟩,⟨⟨(R u1 Z207 1),(R Z1388 u95 95),Z3085,Z4048⟩,⟨(R Z588 u28 28),Z1872,Z3539,(R Z588 u28 28)⟩,⟨(R u82 Z907 82),(R u112 Z2261 112),Z3854,(R u82 Z907 82)⟩,⟨Z1130,(R (R Z2722 u55 55) u61 61),(R (R Z3957 u78 78) u120 120),Z1130⟩⟩,⟨⟨(R u103 Z342 103),Z1478,(R (R Z3225 u125 125) u128 128),Z4093⟩,⟨Z657,Z2076,Z3615,Z657⟩,⟨Z949,Z2339,Z3883,Z949⟩,⟨Z1189,Z2779,(R Z3977 u120 120),Z1189⟩⟩,⟨⟨(R u65 Z449 65),Z1510,Z3324,Z4128⟩,⟨(R Z748 u31 31),(R u98 Z2145 98),Z3719,(R Z748 u31 31)⟩,⟨(R u82 Z1009 82),(R Z2537 u97 97),(R (R Z3914 u72 72) u120 120),(R u82 Z1009 82)⟩,⟨Z1251,(R (R Z2938 u59 59) u61 61),Z4004,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1274,Z2966,(R Z4009 u120 120)⟩,⟨Z471,Z1535,Z3333,Z4142⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u98 Z2160 98),Z3763,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨Z1027,(R u34 (R u18 Z2560 18) 34),Z3919,Z1027⟩⟩,⟨⟨(R u65 Z129 65),Z1341,(R u127 (R u123 Z3049 123) 127),Z4032⟩,⟨Z541,Z1766,Z3493,Z4159⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2195 u59 59),Z3827,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1081 18),Z2652,(R Z3942 u78 78),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1444,(R u123 Z3107 123),Z4057⟩,⟨Z615,Z1898,Z3574,Z615⟩,⟨(R u82 (R Z916 u66 66) 82),Z2294,Z3862,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2747 u119 119) u125 125),Z3962,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z406,(R (R Z1495 u95 95) u125 125),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4116⟩,⟨Z664,Z2093,Z3620,Z664⟩,⟨Z967,(R (R Z2380 u78 78) u102 102),(R (R Z3896 u72 72) u78 78),Z967⟩,⟨(R u32 Z1199 32),Z2872,Z3982,(R u32 Z1199 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1285,Z2978,Z4016⟩,⟨Z512,(R u32 (R (R Z1628 u28 28) u31 31) 32),Z3341,(R Z4146 u120 120)⟩,⟨Z778,Z2171,Z3784,Z778⟩,⟨Z1044,(R u98 (R u82 Z2586 82) 98),Z3924,Z1044⟩⟩,⟨⟨Z158,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u127 (R u123 Z3056 123) 127),Z4039⟩,⟨Z546,(R u103 Z1790 103),Z3505,(R Z4163 u120 120)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2223,Z3832,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1103 82),Z2657,(R Z3947 u78 78),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1453,(R Z3198 u61 61),(R Z4061 u120 120)⟩,⟨Z628,(R u34 Z1922 34),Z3579,Z628⟩,⟨Z926,Z2311,Z3873,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),Z2753,Z3967,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z423 1),Z1500,(R u63 Z3269 63),(R Z4120 u120 120)⟩,⟨Z695,Z2109,Z3641,Z695⟩,⟨(R u18 Z983 18),(R u112 (R u104 Z2472 104) 112),(R Z3901 u72 72),(R u18 Z983 18)⟩,⟨Z1235,(R (R Z2884 u40 40) u55 55),Z3986,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1305 18),Z3001,Z4023⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),Z3460,Z4151⟩,⟨(R u32 Z783 32),Z2179,Z3801,(R u32 Z783 32)⟩,⟨Z1053,(R (R Z2616 u55 55) u59 59),Z3934,Z1053⟩⟩,⟨⟨(R u1 Z200 1),(R u123 Z1382 123),(R u127 (R u123 Z3063 123) 127),Z4045⟩,⟨Z556,(R u34 Z1802 34),Z3524,Z4167⟩,⟨(R u82 Z902 82),(R u112 Z2250 112),Z3839,(R u82 Z902 82)⟩,⟨(R u82 Z1115 82),Z2700,(R Z3954 u78 78),(R u82 Z1115 82)⟩⟩,⟨⟨Z317,(R (R Z1470 u31 31) u61 61),Z3222,Z4083⟩,⟨Z637,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3596,Z637⟩,⟨Z937,(R (R Z2326 u111 111) u125 125),Z3880,Z937⟩,⟨(R u32 Z1184 32),Z2767,Z3974,(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z443 65),(R u32 Z1504 32),Z3318,Z4125⟩,⟨Z737,(R u34 Z2125 34),Z3697,Z737⟩,⟨(R u82 Z999 82),Z2511,(R Z3911 u72 72),(R u82 Z999 82)⟩,⟨Z1245,(R (R Z2933 u59 59) u61 61),Z3997,Z1245⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1325 82),Z3015,Z4028⟩,⟨Z529,(R u34 (R Z1729 u2 2) 34),Z3467,Z4155⟩,⟨(R u32 Z791 32),Z2188,Z3810,(R u32 Z791 32)⟩,⟨Z1065,(R u123 Z2635 123),Z3938,Z1065⟩⟩,⟨⟨(R u1 Z211 1),Z1423,(R Z3092 u59 59),Z4049⟩,⟨(R Z590 u28 28),(R Z1874 u39 39),Z3540,(R Z590 u28 28)⟩,⟨(R u82 Z909 82),(R u112 Z2262 112),Z3858,(R u82 Z909 82)⟩,⟨Z1135,(R (R Z2724 u55 55) u61 61),(R Z3958 u78 78),Z1135⟩⟩,⟨⟨Z343,Z1479,(R (R Z3226 u125 125) u128 128),(R Z4095 u120 120)⟩,⟨Z658,Z2077,Z3616,Z658⟩,⟨Z950,(R u112 Z2356 112),Z3884,Z950⟩,⟨(R u32 Z1190 32),Z2788,Z3978,(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z450 65),(R u32 Z1514 32),Z3325,(R Z4129 u120 120)⟩,⟨(R Z749 u31 31),(R u98 Z2148 98),Z3722,(R Z749 u31 31)⟩,⟨(R u82 Z1010 82),(R Z2538 u97 97),(R Z3915 u72 72),(R u82 Z1010 82)⟩,⟨Z1260,(R u123 Z2941 123),Z4005,Z1260⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
