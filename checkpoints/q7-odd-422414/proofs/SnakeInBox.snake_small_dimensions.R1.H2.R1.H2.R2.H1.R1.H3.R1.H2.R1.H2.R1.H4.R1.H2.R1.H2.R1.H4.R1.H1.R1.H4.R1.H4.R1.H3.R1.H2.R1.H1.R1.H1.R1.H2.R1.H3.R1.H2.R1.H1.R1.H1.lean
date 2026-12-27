import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2082668 : Store4 := (node (node (node (node (node (lf 155655) (lf 35738222026781) (lf 139104597410012) (lf 155655)) (node (lf 117108525703317) (lf 8707854109071898132620) (lf 136349911810076) (lf 117108525703317)) (node (lf 88521156264080) (lf 5906235424) (lf 88521156264080) (lf 88521156264080)) (node (lf 16174686353) (lf 508967238012370992) (lf 16174686353) (lf 16174686353))) (node (node (lf 900803498022609030) (lf 1581121) (lf 3178821) (lf 900803498022609030)) (node (lf 88520954929289) (lf 1522279351851835410) (lf 105565599039546) (lf 88520954929289)) (node (lf 1908903) (lf 1044962122311188646) (lf 1908903) (lf 1908903)) (node (lf 1499191) (lf 133605898215603) (lf 1499191) (lf 1499191))) (node (node (lf 3154255887) (lf 4899528711) (lf 3309941) (lf 3154255887)) (node (lf 12550643867) (lf 1777753) (lf 1982578) (lf 12550643867)) (node (lf 7315234859) (lf 130307900334283) (lf 7315234859) (lf 7315234859)) (node (lf 35737953542169) (lf 2039929) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 7674566190327676371080) (lf 15772262603) (lf 85772107743256) (lf 7674566190327676371080)) (node (lf 2214830105) (lf 120960373571738) (lf 2214830105) (lf 2214830105)) (node (lf 1450033) (lf 131957302051020) (lf 1450033) (lf 1450033)) (node (lf 67624059232299) (lf 8255332411) (lf 67624059232299) (lf 67624059232299)))) (node (node (node (lf 1204363) (lf 68723839311925) (lf 1007727) (lf 1204363)) (node (lf 3691192343) (lf 7583965257) (lf 1425454) (lf 3691192343)) (node (lf 1368103) (lf 133606435250403) (lf 1368103) (lf 1368103)) (node (lf 11289920813158069854226) (lf 132506990543024) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 10403045515) (lf 35737886392352) (lf 3342661) (lf 10403045515)) (node (lf 119309428072601) (lf 6241820755) (lf 133053390143546) (lf 119309428072601)) (node (lf 1908921) (lf 66528037642343) (lf 1908921) (lf 1908921)) (node (lf 101717107957911) (lf 133605831098546) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 96216999387271) (lf 1646665) (lf 85771570872336) (lf 96216999387271)) (node (lf 103914654638235) (lf 729113) (lf 131956831289446) (lf 103914654638235)) (node (lf 26941189349415) (lf 129758144512202) (lf 26941189349415) (lf 26941189349415)) (node (lf 12953526455) (lf 66527433523256) (lf 12953526455) (lf 12953526455))) (node (node (lf 3422773267) (lf 1679437) (lf 1245208) (lf 3422773267)) (node (lf 270361) (lf 8389369933) (lf 270361) (lf 270361)) (node (lf 62125695688721) (lf 7584211047) (lf 62125695688721) (lf 62125695688721)) (node (lf 549472143847800858) (lf 68727732019293) (lf 549472143847800858) (lf 549472143847800858)))) (node (node (node (lf 10134610055) (lf 106115557187741) (lf 3178789) (lf 10134610055)) (node (lf 188423) (lf 132505178546321) (lf 102266795671606) (lf 188423)) (node (lf 15503581351) (lf 1892455) (lf 15503581351) (lf 15503581351)) (node (lf 133603213598867) (lf 67627817787475) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624500363) (lf 106115489988768) (lf 3277139) (lf 13624500363)) (node (lf 7969822190145161560200) (lf 14832836821) (lf 128655746220096) (lf 7969822190145161560200)) (node (lf 102816082649227) (lf 16175145191) (lf 102816082649227) (lf 102816082649227)) (node (lf 101167352135830) (lf 13724936101522781667380) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 44533509398541) (lf 14027399367) (lf 105562780467216) (lf 44533509398541)) (node (lf 121508719763613) (lf 136903761928345) (lf 138554169589866) (lf 121508719763613)) (node (lf 495422350444281870) (lf 1941613) (lf 495422350444281870) (lf 495422350444281870)) (node (lf 16711622839) (lf 136905574121656) (lf 16711622839) (lf 16711622839))) (node (node (lf 10403111059) (lf 14832738507) (lf 138548666662936) (lf 10403111059)) (node (lf 35736342732817) (lf 14832803997) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953460911) (lf 7449927727) (lf 12953460911) (lf 12953460911)) (node (lf 102816351084699) (lf 563017031416119356) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13355901063) (lf 105565801365660) (lf 3326245) (lf 13355901063)) (node (lf 83573018345606) (lf 131955422724240) (lf 131953610063926) (lf 83573018345606)) (node (lf 127005875364007) (lf 495453140528414758) (lf 127005875364007) (lf 127005875364007)) (node (lf 3825639475) (lf 549502933931933746) (lf 3825639475) (lf 3825639475))) (node (node (lf 112710479126669) (lf 1745097) (lf 3309929) (lf 112710479126669)) (node (lf 102814874558611) (lf 16443416725) (lf 138551351017536) (lf 102814874558611)) (node (lf 102266259726474) (lf 16175145161) (lf 102266259726474) (lf 102266259726474)) (node (lf 35737953558581) (lf 139104933028053) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 114909770817679) (lf 15638077641) (lf 131951059927056) (lf 114909770817679)) (node (lf 8117414157133615939732) (lf 1810587) (lf 136355683172466) (lf 8117414157133615939732)) (node (lf 96768768688294) (lf 132507057873101) (lf 96768768688294) (lf 96768768688294)) (node (lf 136902151184537) (lf 8389615731) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 14161240211) (lf 15906513101) (lf 1277980) (lf 14161240211)) (node (lf 88521223381137) (lf 139103053652125) (lf 88521223381137) (lf 88521223381137)) (node (lf 132504104607919) (lf 62129454063665) (lf 132504104607919) (lf 132504104607919)) (node (lf 102816283967642) (lf 139104664527069) (lf 102816283967642) (lf 102816283967642))))) (node (node (node (node (lf 141838208024582) (lf 68723839311931) (lf 139104597409980) (lf 141838208024582)) (node (lf 116558434312338) (lf 1712209) (lf 138548935098396) (lf 116558434312338)) (node (lf 105563922071704) (lf 1859683) (lf 105563922071704) (lf 105563922071704)) (node (lf 1080969475564880016) (lf 132507057856721) (lf 1080969475564880016) (lf 1080969475564880016))) (node (node (lf 9597722763) (lf 35738222010417) (lf 3195205) (lf 9597722763)) (node (lf 119307817394327) (lf 16309199059) (lf 1523770) (lf 119307817394327)) (node (lf 1515697) (lf 127558852591782) (lf 1515697) (lf 1515697)) (node (lf 30790016974870) (lf 134156727894226) (lf 30790016974870) (lf 30790016974870))) (node (node (lf 3154239499) (lf 1468229558448218118) (lf 3187075) (lf 3154239499)) (node (lf 12550627475) (lf 729173) (lf 2031736) (lf 12550627475)) (node (lf 7315267629) (lf 130307900334251) (lf 7315267629) (lf 7315267629)) (node (lf 66524816023605) (lf 66528238960728) (lf 66524816023605) (lf 66524816023605))) (node (node (lf 7674638247921714299016) (lf 129206375243915) (lf 100065759117336) (lf 7674638247921714299016)) (node (lf 4362346525) (lf 1810525) (lf 4362346525) (lf 4362346525)) (node (lf 35737416622125) (lf 138554371817676) (lf 35737416622125) (lf 35737416622125)) (node (lf 270248416591036442) (lf 8255266875) (lf 270248416591036442) (lf 270248416591036442)))) (node (node (node (lf 9799024774) (lf 35738221912093) (lf 999534) (lf 9799024774)) (node (lf 204823) (lf 5436416017) (lf 126455514972206) (lf 204823)) (node (lf 56628540203047) (lf 15705358563) (lf 56628540203047) (lf 56628540203047)) (node (lf 102816619585683) (lf 132506722107568) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 11476787339) (lf 106115557105825) (lf 3162439) (lf 11476787339)) (node (lf 6789122479188201341064) (lf 7852466261) (lf 136351925076026) (lf 6789122479188201341064)) (node (lf 1908873) (lf 1621357445551800392) (lf 1908873) (lf 1908873)) (node (lf 101717107859607) (lf 2007157) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 79174434898054) (lf 5436416071) (lf 95667175669776) (lf 79174434898054)) (node (lf 121506840682651) (lf 8120901657) (lf 131957099724906) (lf 121506840682651)) (node (lf 61026184060971) (lf 129758144512170) (lf 61026184060971) (lf 61026184060971)) (node (lf 106115288719513) (lf 136905641238745) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 5570453523) (lf 7315529805) (lf 128653061865496) (lf 5570453523)) (node (lf 4362346513) (lf 6241755165) (lf 4362346513) (lf 4362346513)) (node (lf 35737416605713) (lf 7584210991) (lf 35737416605713) (lf 35737416605713)) (node (lf 103916399648939) (lf 68727732019261) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 11208351879) (lf 139101174472891) (lf 3195173) (lf 11208351879)) (node (lf 450583) (lf 131955422757064) (lf 105565330604086) (lf 450583)) (node (lf 12282290311) (lf 57731273252903) (lf 12282290311) (lf 12282290311)) (node (lf 102266796662930) (lf 67627817787443) (lf 102266796662930) (lf 102266796662930))) (node (node (lf 7453250302387237781643) (lf 106115221553312) (lf 3318163) (lf 7453250302387237781643)) (node (lf 3959660571) (lf 16443449557) (lf 131954281152576) (lf 3959660571)) (node (lf 129205167055019) (lf 16712016103) (lf 129205167055019) (lf 129205167055019)) (node (lf 101167352037526) (lf 139104933028083) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 2951695242168969052172) (lf 14564270279) (lf 1179664) (lf 2951695242168969052172)) (node (lf 103914386137229) (lf 136354006204616) (lf 133057014022256) (lf 103914386137229)) (node (lf 495422350444249102) (lf 68727060930667) (lf 495422350444249102) (lf 495422350444249102)) (node (lf 136901614297241) (lf 136905573990584) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 12013723795) (lf 15906480331) (lf 100066027552796) (lf 12013723795)) (node (lf 2214830097) (lf 16980353229) (lf 2214830097) (lf 2214830097)) (node (lf 11879702673) (lf 1974385) (lf 11879702673) (lf 11879702673)) (node (lf 103366643826858) (lf 563017031415988284) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 13356032135) (lf 138551351550138) (lf 3162419) (lf 13356032135)) (node (lf 100065692762246) (lf 1728595) (lf 133053121708086) (lf 100065692762246)) (node (lf 1450151) (lf 495452590436827174) (lf 1450151) (lf 1450151)) (node (lf 7852171315) (lf 134706483716307) (lf 7852171315) (lf 7852171315))) (node (node (lf 112159850864778) (lf 1745101) (lf 3342697) (lf 112159850864778)) (node (lf 10537361555) (lf 5906251798) (lf 1884262) (lf 10537361555)) (node (lf 128655344124075) (lf 16712016073) (lf 128655344124075) (lf 128655344124075)) (node (lf 35737953558553) (lf 136355885498580) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 97317584773261) (lf 15638143177) (lf 133050571571216) (lf 97317584773261)) (node (lf 8117414157133615939724) (lf 1728715) (lf 138554706460786) (lf 8117414157133615939724)) (node (lf 96768768688270) (lf 139104127639757) (lf 96768768688270) (lf 96768768688270)) (node (lf 16711622809) (lf 8389615723) (lf 16711622809) (lf 16711622809))) (node (node (lf 14161436819) (lf 14027432077) (lf 128653330300956) (lf 14161436819)) (node (lf 106113677893785) (lf 6241853521) (lf 106113677893785) (lf 106113677893785)) (node (lf 132503030849681) (lf 508967238281003088) (lf 132503030849681) (lf 132503030849681)) (node (lf 1548349) (lf 139104664527037) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1138823) (lf 68723570860061) (lf 139104597278908) (lf 1138823)) (node (lf 116558702747794) (lf 7583965261) (lf 100067235512366) (lf 116558702747794)) (node (lf 105563922071696) (lf 63229100089443) (lf 105563922071696) (lf 105563922071696)) (node (lf 1466419) (lf 132506990739664) (lf 1466419) (lf 1466419))) (node (node (lf 11476770955) (lf 35738154893344) (lf 3260741) (lf 11476770955)) (node (lf 119307280507017) (lf 16309182611) (lf 128655343566906) (lf 119307280507017)) (node (lf 1450121) (lf 127008761233574) (lf 1450121) (lf 1450121)) (node (lf 30790016876566) (lf 134156727894194) (lf 30790016876566) (lf 30790016876566))) (node (node (lf 3154239495) (lf 127007083520135) (lf 3219847) (lf 3154239495)) (node (lf 12550627467) (lf 729161) (lf 2064508) (lf 12550627467)) (node (lf 4094009357) (lf 130307900137643) (lf 4094009357) (lf 4094009357)) (node (lf 66524816023577) (lf 66528238960696) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 7674638256168252850316) (lf 15772246155) (lf 102264782405656) (lf 7674638256168252850316)) (node (lf 270365) (lf 8389369941) (lf 270365) (lf 270365)) (node (lf 35737416622097) (lf 138554573168844) (lf 35737416622097) (lf 35737416622097)) (node (lf 549472143847866410) (lf 2072701) (lf 549472143847866410) (lf 549472143847866410)))) (node (node (node (lf 4765048839) (lf 68723839311917) (lf 3293443) (lf 4765048839)) (node (lf 3691192343) (lf 7583965201) (lf 131953073193006) (lf 3691192343)) (node (lf 12282355879) (lf 16242229475) (lf 12282355879) (lf 12282355879)) (node (lf 133603213631667) (lf 1085497268139327664) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13624270987) (lf 106115490054320) (lf 3211591) (lf 13624270987)) (node (lf 7969822190145161576596) (lf 14564368595) (lf 138550948364346) (lf 7969822190145161576596)) (node (lf 1044936280432230536) (lf 1621361844068098120) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 100617327796375) (lf 68727597867123) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 95667176464522) (lf 7047028807) (lf 100065222246416) (lf 95667176464522)) (node (lf 103914386186389) (lf 8120901657) (lf 133056611369066) (lf 103914386186389)) (node (lf 61026184060967) (lf 129758144315562) (lf 61026184060967) (lf 61026184060967)) (node (lf 136902151184567) (lf 136904835801273) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 10403094675) (lf 6241755149) (lf 131951596797976) (lf 10403094675)) (node (lf 270353) (lf 8389369885) (lf 270353) (lf 270353)) (node (lf 62126769446957) (lf 7449960551) (lf 62126769446957) (lf 62126769446957)) (node (lf 103916399648923) (lf 68727731888189) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 13355835527) (lf 139100906021021) (lf 3260709) (lf 13355835527)) (node (lf 100615582834835) (lf 114912656949392) (lf 1490998) (lf 100615582834835)) (node (lf 15503646887) (lf 61029808365639) (lf 15503646887) (lf 15503646887)) (node (lf 133053122240658) (lf 64329148424243) (lf 133053122240658) (lf 133053122240658))) (node (node (lf 86321394720907) (lf 178126521466952) (lf 3162467) (lf 86321394720907)) (node (lf 3959644179) (lf 16443482325) (lf 133053792796736) (lf 3959644179)) (node (lf 129204361715851) (lf 136905372803273) (lf 129204361715851) (lf 129204361715851)) (node (lf 100617260679318) (lf 136905641320661) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 2951695242168969052168) (lf 15638012103) (lf 126453501706256) (lf 2951695242168969052168)) (node (lf 121508719730837) (lf 119311240331416) (lf 136355548954736) (lf 121508719730837)) (node (lf 495421800352890894) (lf 13429734148749316948012) (lf 495421800352890894) (lf 495421800352890894)) (node (lf 12953526425) (lf 136904768684216) (lf 12953526425) (lf 12953526425))) (node (node (lf 14161207443) (lf 13758980237) (lf 102265050841116) (lf 14161207443)) (node (lf 4362346525) (lf 14832738461) (lf 4362346525) (lf 4362346525)) (node (lf 16174686383) (lf 62129856716849) (lf 16174686383) (lf 16174686383)) (node (lf 103366643826842) (lf 563017030879117372) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 84122371432583) (lf 138551150198940) (lf 3211577) (lf 84122371432583)) (node (lf 1253401) (lf 7718215763) (lf 136351656640566) (lf 1253401)) (node (lf 1515687) (lf 127558852821190) (lf 1515687) (lf 1515687)) (node (lf 4094107701) (lf 134706483716275) (lf 4094107701) (lf 4094107701))) (node (node (lf 112160656171146) (lf 14228750536) (lf 3309933) (lf 112160656171146)) (node (lf 102814874558603) (lf 5906153494) (lf 1917034) (lf 102814874558603)) (node (lf 128654538793098) (lf 1925227) (lf 128654538793098) (lf 128654538793098)) (node (lf 66524816023607) (lf 138554908754132) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 114910844690577) (lf 14564270217) (lf 136349106503696) (lf 114910844690577)) (node (lf 8117414155484147122316) (lf 1728667) (lf 138555109113976) (lf 8117414155484147122316)) (node (lf 96768768655502) (lf 139104396091597) (lf 96768768655502) (lf 96768768655502)) (node (lf 1531963) (lf 8389615675) (lf 1531963) (lf 1531963))) (node (node (lf 46731190542357) (lf 15906611405) (lf 131951865233436) (lf 46731190542357)) (node (lf 106113677893777) (lf 6174736416) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953460881) (lf 508967238281003056) (lf 12953460881) (lf 12953460881)) (node (lf 35738222026805) (lf 139104664395965) (lf 35738222026805) (lf 35738222026805))))) (node (node (node (node (lf 1204359) (lf 35738221977629) (lf 139104060407996) (lf 1204359)) (node (lf 1237015) (lf 5436448785) (lf 105564793733166) (lf 1237015)) (node (lf 19596214316) (lf 194621209395299) (lf 19596214316) (lf 19596214316)) (node (lf 63225878470707) (lf 132506990739632) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 13624254603) (lf 35738154827808) (lf 3293509) (lf 13624254603)) (node (lf 119307817394325) (lf 133055135768722) (lf 131953878499386) (lf 119307817394325)) (node (lf 1908913) (lf 1908841) (lf 1908913) (lf 1908913)) (node (lf 30239925518358) (lf 134156727763122) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 96216999387275) (lf 13423403142) (lf 83572547584016) (lf 96216999387275)) (node (lf 2213753419977885646860) (lf 991321) (lf 128658296356966) (lf 2213753419977885646860)) (node (lf 1433647) (lf 129207851638955) (lf 1433647) (lf 1433647)) (node (lf 11511308765289750364184) (lf 66528238829624) (lf 11511308765289750364184) (lf 11511308765289750364184))) (node (node (lf 7674638256168252850312) (lf 128656552321162) (lf 105563317338136) (lf 7674638256168252850312)) (node (lf 4362346521) (lf 6241820701) (lf 4362346521) (lf 4362346521)) (node (lf 62126769446959) (lf 7584211051) (lf 62126769446959) (lf 62126769446959)) (node (lf 549472143847866394) (lf 68727732084797) (lf 549472143847866394) (lf 549472143847866394)))) (node (node (node (lf 10134560903) (lf 68723839311901) (lf 3350935) (lf 10134560903)) (node (lf 188435) (lf 132505178579089) (lf 136351119769646) (lf 188435)) (node (lf 11745419399) (lf 16242262243) (lf 11745419399) (lf 11745419399)) (node (lf 133602945163411) (lf 1990771) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 11476885643) (lf 106115490054304) (lf 3162451) (lf 11476885643)) (node (lf 7969822186296669536392) (lf 16443416787) (lf 1572928) (lf 7969822186296669536392)) (node (lf 1400875) (lf 136905372803303) (lf 1400875) (lf 1400875)) (node (lf 101167352135846) (lf 13724918087124272185396) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 95667176464518) (lf 5973286921) (lf 102264245534736) (lf 95667176464518)) (node (lf 103914386186381) (lf 136903762026649) (lf 136355146301546) (lf 103914386186381)) (node (lf 495422350444281894) (lf 129207784521898) (lf 495422350444281894) (lf 495422350444281894)) (node (lf 12416639129) (lf 136905574121688) (lf 12416639129) (lf 12416639129))) (node (node (lf 12013707411) (lf 14027432139) (lf 136349643374616) (lf 12013707411)) (node (lf 532513) (lf 16980353237) (lf 532513) (lf 532513)) (node (lf 62126769446929) (lf 7449960495) (lf 62126769446929) (lf 62126769446929)) (node (lf 103916399583387) (lf 68727329235005) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 11208417415) (lf 139101174472861) (lf 3309861) (lf 11208417415)) (node (lf 100615582834823) (lf 131955422757008) (lf 128655075131446) (lf 100615582834823)) (node (lf 100617059360903) (lf 61029808136231) (lf 100617059360903) (lf 100617059360903)) (node (lf 133053390676114) (lf 67627683307571) (lf 133053390676114) (lf 133053390676114))) (node (node (lf 112710479093899) (lf 1679561) (lf 3211625) (lf 112710479093899)) (node (lf 3959644171) (lf 14832803989) (lf 136352327729216) (lf 3959644171)) (node (lf 129205167022219) (lf 16712081641) (lf 129205167022219) (lf 129205167022219)) (node (lf 1515577) (lf 139104664576213) (lf 1515577) (lf 1515577))) (node (node (lf 88520417992841) (lf 14564335817) (lf 128652524994576) (lf 88520417992841)) (node (lf 8117288054694580748428) (lf 1810643) (lf 138554572243056) (lf 8117288054694580748428)) (node (lf 792729753094504590) (lf 139104396091627) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 16711688377) (lf 1121530463204868280) (lf 16711688377) (lf 16711688377))) (node (node (lf 12013756563) (lf 14832771277) (lf 105563585773596) (lf 12013756563)) (node (lf 4362346521) (lf 16980353181) (lf 4362346521) (lf 4362346521)) (node (lf 106114751783057) (lf 62129722499121) (lf 106114751783057) (lf 106114751783057)) (node (lf 103366643761306) (lf 563013732344234044) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 10268844169) (lf 138551351550108) (lf 3277113) (lf 10268844169)) (node (lf 119307280507029) (lf 5704933395) (lf 138550679928886) (lf 119307280507029)) (node (lf 1368201) (lf 127558852821158) (lf 1368201) (lf 1368201)) (node (lf 7852204085) (lf 134706483585203) (lf 7852204085) (lf 7852204085))) (node (node (lf 1171471) (lf 1630279) (lf 3285391) (lf 1171471)) (node (lf 10537361547) (lf 5503500310) (lf 1966192) (lf 10537361547)) (node (lf 128655344099466) (lf 4501501008774590709802) (lf 128655344099466) (lf 128655344099466)) (node (lf 66524279136281) (lf 138555110105300) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 6493974569610265067656) (lf 1663051) (lf 138548129792016) (lf 6493974569610265067656)) (node (lf 1318945) (lf 1663131) (lf 1318945) (lf 1318945)) (node (lf 96218677297294) (lf 138554573168874) (lf 96218677297294) (lf 96218677297294)) (node (lf 67624059232307) (lf 8255332459) (lf 67624059232307) (lf 67624059232307))) (node (node (lf 86321931657363) (lf 15906480269) (lf 133051376877596) (lf 86321931657363)) (node (lf 106113677861009) (lf 6174670880) (lf 106113677861009) (lf 106113677861009)) (node (lf 16174817457) (lf 508967238280806448) (lf 16174817457) (lf 16174817457)) (node (lf 35738222026797) (lf 139104127525053) (lf 35738222026797) (lf 35738222026797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121e0b4816f090d 0x121c225816708a1 0x137e1b484ba890f 0x122a270c2570479) (w 0x1232245c4c906d6 0x122e245836906e2 0x11b2271c1650451 0xc72166c4d5059a)) (q (w 0x3bc180446d8612 0x139e08e81b089cb 0x7da274c13302bd 0xa0c18044eb825e) (w 0x13be1cd834889db 0x8a2278c18d03e5 0xb1c1e344f382ce 0xd9c1b684c889eb))) (q (q (w 0x13de16383008993 0x106a0c8c1910015 0x41c0c484110886 0x106e0b3814e8313) (w 0xe9a27cc3570709 0x84425644fb8766 0x85425044fd8972 0xf3a27ec4fd042e)) (q (w 0x2fc00544ff866a 0x103c21445018176 0x26a281c419046a 0xbcc11e450580e2) (w 0x1426163849c8a0f 0x41c20e84450825 0x10862108234883b 0x103e083840f0831)))) (q (q (q (w 0xf5220cc3b307a5 0x84c0fa450b8242 0x7d401781f28a1b 0x144609981588a1f) (w 0xe92289c1330699 0xecc1e745158766 0x14661ae83888a2f 0x146e08883310645)) (q (w 0x35615b80d50109 0x120a28ec1190645 0x102a28fc2030402 0x804254452187b2) (w 0x10740e3452388fe 0x1496098815a883b 0x149e1b683690995 0x6c2294c17102b9))) (q (q (w 0xe2a295c0950316 0x123a296c25704b6 0x2340d2448f858e 0x14c610782248a5f) (w 0x79a299c2cb078d 0x3040804535830e 0x94015805e8a6f 0xe1c13c83628a73)) (q (w 0x6140f9453b8716 0x55229ec1fb025e 0x4f40fc4155825e 0x15060fd81f48a7f) (w 0x6922a1c161044d 0x58411445458212 0x6ec0de846e8a8f 0x13ae0fd84ea8a93))))) (q (q (q (q (w 0x8a22a5c1bf078d 0xd5c1a5454d837a 0xeac0fd84048a9f 0x154e1ab84008aa3) (w 0x141a2aac35106fd 0x2240d1450785de 0x15660c381a28aaf 0x89a2adc2af054d)) (q (w 0x10ba2aec1f703f6 0xeac1e3442f8886 0x15861d684c48abf 0x11622b1c3270791) (w 0x59c2b2c48d02ca 0x121c2b24567828e 0x15a60df84b68acb 0x15ae1c281270711))) (q (q (w 0x15b6159825d0479 0x15be193810b0631 0xf4a2b8c32906f9 0xf522b9c3cf0252) (w 0xe9c2604575824e 0x8c4091822e8aef 0x15ee0c681b48af3 0x41a2bec18d03f1)) (q (w 0xacc20045038a06 0x16061d984008aff 0xf3a2c1c10b034d 0xff410f45858676) (w 0x162612982468b0f 0x89a2c5c28d0601 0xb2417e458d8402 0x1214020844c8b1f)))) (q (q (q (w 0x164617182fc890b 0xc8a2c9c18d0751 0xe8a2cac25904a2 0xe7c1dd45978612) (w 0x16660bf8386873f 0x8ba2cdc32f0715 0xc9c1c5459d81f6 0x71411483c902c2)) (q (w 0x22c16482bc8b3f 0x168e1ad83488b43 0xaf22d2c265069d 0x7ec0fb408d811a) (w 0x16a617682fc8b4f 0x16ae08981cf0365 0x8d22d6c2110b39 0xf7420544298852))) (q (q (w 0x16ae04b85aa8b5f 0xbfa2cec2170b39 0x75411945b18506 0x16d607182248b67) (w 0x152a2dbc1d307a5 0x5fc116454b8596 0x16ee16082fc8b73 0xf52151c2a30479)) (q (w 0x16f6199831f023a 0x6e18f801b048d 0xcbc1e745bf863a 0x17062838580879f) (w 0x68a213c4270469 0xbbc20045c38126 0x171617182fe85df 0x8f22e3c1fb0459)))))) (q (q (q (q (q (w 0xcbc1c245c984c2 0x17360e282248b97 0x6ba2e7c1bb0451 0x2122e8c1b1002e) (w 0x8842b245d380de 0x236164808c8acb 0x41a001c40d0005 0x104c083440d8822)) (q (w 0x104e20a81068823 0x8d2083c417020d 0x109411a44158846 0x105e2218434846b) (w 0x1042211c4430855 0x111420a4411888a 0x104e21f8412882b 0xa11ac43f0469))) (q (q (w 0x10cc21340038866 0xabe157839e884b 0x89a1cfc02f0279 0x24c15d44278406) (w 0x10ce1ed840a8857 0xf3a21ac20d081d 0x151c1c443cf876a 0xcbc2a1838a887f)) (q (w 0x111610984068887 0x102a2a3c1b70b8d 0xa6c15d45c787c6 0x175e04582ba8bab) (w 0x4c00545d98596 0x8942a883c68bb7 0xd54212843c8aa3 0x10f61ef840a86ab)))) (q (q (q (w 0xfc22eec3e10815 0xee42b9435386a6 0x17861b084008bbf 0x10022f1c3b90801) (w 0xac42bf45e58776 0xe2412c83868aff 0xf240cf83b08bcf 0x9cc133419f8786)) (q (w 0x17a619583c28763 0x17ae1ac82610691 0xb822f6c0ef0449 0x15aa2f7c0c504ca) (w 0xe4415d45f186ae 0xc9412a831e8723 0x17ce10981f684ab 0x17d61d383fd03e9))) (q (q (w 0x154a2fbc0c103e9 0x7e2277c35709de 0x96c27c45f9832a 0x2f40fb44f984ae) (w 0x17961ae85e4817b 0x8f22fdc18d035d 0xd92178c2f505e2 0x16c422145fd84fa)) (q (w 0x16c60e6822c8887 0xc022ffc1970369 0xb041e946018582 0xc8c11f85a08c07) (w 0xc7412985be8c0b 0xb44167823c863b 0x18260ec82328c0f 0x9de158827709c1))))) (q (q (q (q (w 0x168a270c1d907a9 0x1dc0ca45a384c2 0x6d2305c1f303ee 0x7441ea460d8316) (w 0xf52308c3330c1f 0xcdc1c386138246 0x642c4461586ae 0x186608a81ae8c2f)) (q (w 0x7d2133c26705c1 0xecc2b9461b831a 0x187e1ac823c8c3b 0x178e28385e30479) (w 0xd5c27c857f05a5 0x5b60b6840e8c43 0x622311c21303e5 0x73411741898332))) (q (q (w 0x109422083ae8c4b 0x13e42bf823c8c4f 0x9cc1b1457f86ae 0xcc42cc43638ad6) (w 0x18a611f82bc8ad7 0xf522f2c23b0bc9 0x67a315c33303b6 0xd820cfc4250882)) (q (w 0x6440fa462d8476 0xf441fd822c8c5f 0xe12318c17f03ae 0x18ce1ae84010796) (w 0x18c619b86310b31 0xf4431ac2b30779 0x9d613a803a8c6f 0x18e600b80750015)))) (q (q (q (w 0x7da31dc13703ed 0x4bc0a8463d8262 0x19062d484728c7f 0x1272321c2c90601) (w 0x4cc0fc4645838a 0x19260b382268c8f 0x892206c1630819 0x14620e0c1fd0382)) (q (w 0x58c0834519851e 0x193606081f68c97 0x193e15982ad0745 0x109a328c04902b9) (w 0x4fc0af465382ca 0x195e088831e8cab 0x16ca2c8c0df0b21 0x4440ac465982fa))) (q (q (w 0x7dc03b81f28cb7 0x197e08481528cbb 0xa522a2c5450649 0x1cc005426f84de) (w 0x198e0b784268cc3 0x69a332c1190365 0x3c42c646678212 0x163617b847881e3)) (q (w 0xf54334c32706f9 0x19b60b385ce8cd7 0xef2337c06308a5 0x5419243fd87fa) (w 0xcbc18f46718026 0x19d60b282268ce7 0xe6230fc52d0c3d 0xb5c2024305860a))))))) (q (q (q (q (q (q (w 0x64c16d834f03d6 0xecc1d283a300f6 0xd2c139834e8cef 0x19ee02084528cf3) (w 0x11e233ec0ed08a1 0x11e233fc4a30166 0x12ba340c4c50b52 0xd2a341c37d02ce)) (q (w 0x176a342c67906ca 0x176e0ad81590052 0xeea343c1f70cba 0x1a262038403056a) (w 0x6d608b80970369 0x91a2edc0c30bb5 0xc2418f425584aa 0x48c08e81588d17))) (q (q (w 0x1a3e11f83248d1b 0x1a46091811d02ad 0xe1a349c28d097d 0x1584260469586ae) (w 0x1a5e1d984028ac3 0xd3a34cc27d06c1 0x4cc346469b8266 0x1a7e0eb82328d3b)) (q (w 0x1a6620186990809 0x7da328c10f0ca1 0x1240ab46a1843e 0xa4a351c173021e) (w 0xe0e13c82590706 0x1a96008801702b9 0x6cc0d786a78cc2 0x1aae28384068d53)))) (q (q (q (w 0xe02356c12107a1 0x8dc14c438186d6 0xac09f4297852e 0x474346813f82ba) (w 0x85432642998246 0x1abe109822c8c9b 0x402358c32f070d 0x75c35746b385ee)) (q (w 0x1ade0bf86ae8d6b 0x163a35cc1d707a1 0xa4411e46bb81ee 0x1afe199831e8d7b) (w 0x1b0618f812702b9 0x11ba361c1cd07a9 0x11a2237c2c70592 0xac0ac46c58592))) (q (q (w 0x6bc03981968d8f 0x1b1c0ae46c98366 0xf44159861e8d8f 0x57230fc3d50a76) (w 0x14ea365c1270242 0x44418546cd866e 0x764108822e8d9f 0x174c10881928da3)) (q (w 0x2cc0f3406f80de 0xb5236ac2050da7 0xff211dc2370476 0x9c13a43fd856a) (w 0x9d6077867c804f 0x1b4233ec0ff0cb1 0xedc17746d181f6 0x3d607a85a885df))))) (q (q (q (q (w 0x1360268005009d 0x1a0a027c0f70b99 0x45c2ff45cd86d6 0xa7e14f84248bff) (w 0x6e23683090035 0x6ca341c13f02b1 0x1e41d446d78022 0x1166349845880f3)) (q (w 0xd2c1a480310271 0x1f603e85028693 0x101236cc32f07a1 0x95419246db8432) (w 0xc96132834c84ab 0xf236ec5070809 0x1c40fa46df84fe 0xe7e1cf81f48dc3))) (q (q (w 0x2a371c343070d 0x19a41e846e5818a 0x1b9e08d85fa8cd3 0xf5a374c10d02b1) (w 0x4cc34343d7864e 0x1bb608a830c8dd7 0x1ba2377c0c503f1 0x1240af46e982ea)) (q (w 0x17ec00b81b08093 0x18b41dd46f1831a 0x4021ddc6990d12 0xcec11e462d82fa) (w 0x8bc31685b08de7 0x1b5e00986d68deb 0x96612c825707a9 0xef237bc12702b1)))) (q (q (q (w 0x45c0af43bd831a 0x55e09381568df3 0x7e22bac57502b1 0x4640d746fb80e2) (w 0x1bfe08a81b28dfb 0x262380c11504a9 0x46c36181b30146 0x16c62d8822f024e)) (q (w 0xbf2381c1710cb5 0x18d41ea4705858e 0x75c199870787a2 0x1c0e09987028e13) (w 0x140a297c1bf0a5d 0x9b40a2824f0586 0x15411384e505fe 0x4340d9405380a6))) (q (q (w 0xd7414a4055839e 0x12520a2c3870716 0x131a127c4bb0216 0x1662136c37106de) (w 0x16e419b83d107f6 0x16661d983d08a07 0x8f229ac3e10a69 0xf7c252470b851e)) (q (w 0x22c231470d87c2 0x24c0d2470f8126 0x1c46085852e834b 0x6ec389c0e70449) (w 0xd9613f83648e2b 0xfcc17e83ab0c05 0x159c24384b28e2f 0xdbe1b784bc890f)))))) (q (q (q (q (q (w 0x196032812500c1 0xe9a259c1770461 0xb942124567831a 0x10d610484348e33) (w 0x10a238dc1330c99 0x1c6238ec2e905ca 0xe3c364471985d2 0x1c8609a815a8e3f)) (q (w 0x952292c0470a49 0xa2c1aa46718ce2 0xc2408886be8e47 0x1c9610182248d7f) (w 0xf52393c2610699 0x5d41c54729866e 0x1c960de87248e57 0x196a396c0fb0b65))) (q (q (w 0x5c4396413f827e 0x181c1e7823c8e5b 0xf3e2cd828f0522 0x64a36ac3dd0da9) (w 0xcc434a472f80f6 0x180e30182fc8e63 0x77e20581df0345 0x18aa399c2c10b15)) (q (w 0x181c31547358582 0xcdc30383d48e6f 0x1b4a39cc1db06ba 0x1fc06c46d38402) (w 0x1cf61d984048e77 0xa6609486950531 0xcb239fc3330b31 0xc6e18c831b049a)))) (q (q (q (w 0xe24296827d0479 0x1d061848676865b 0x179c385c2ef0e15 0x1d160bf86948e87) (w 0xa35cc3330d71 0xe22021c0450086 0xac4196404586ae 0x1d1e0fd81e6865b)) (q (w 0xe2a3a4c30904a9 0x3bc213474b866e 0x1d3e0db85ec8e9b 0x62235ec28f0d79) (w 0x1a60f481e500d2 0x19940d786c70d4d 0x5d414c41898232 0x199636386a88533))) (q (q (w 0x1aa60ba86a7821a 0x1b22363c5eb0bc5 0x49c2cc4751821a 0x17162e284068ea7) (w 0x131a30fc61f070d 0x892264c4c90a4e 0xb1c2614527837a 0x158a3abc2fd0eab)) (q (w 0x12bc24a838b037a 0x130c18082830d26 0x6e40b581068eb3 0x10d43adc225044e) (w 0x10d617f871d0e32 0x1d6606f87550eb1 0x13ae11384eb02a1 0x58424a854d095d))))) (q (q (q (q (w 0x1d6606f87590986 0xc9c1e183ef044d 0xc0414186930716 0x1a9c244816505fa) (w 0x19923aec4c3095e 0x1d74262475f822e 0x2f609880bc8ebb 0x1d862c58175097d)) (q (w 0x102c2f483150731 0x21c1d683d9057a 0x6bc0d984c1030a 0x1c6421c811b0bf6) (w 0xbf4180828b0986 0x1d743b0818306e6 0x1d643aa8315898a 0xfbc17e439981be))) (q (q (w 0xeb60de83c7044a 0x114422f80df089a 0xe6422943ef858e 0x1d641f7845c8733) (w 0x19021ccc399039e 0x11ca1d6c2c7075a 0x87c0fa43ef81ea 0x5841c584d688a3)) (q (w 0xf24114832706f2 0x127c0de83010506 0x16a21d6c2c7075a 0x12e425b8477058e) (w 0xac27680628c83 0x4240aa4759804a 0x2a0aac1af03f2 0x18ee2d5821f0c76)))) (q (q (q (w 0x1d7616380f508f1 0x2a350c1370d41 0x1d7426247618b56 0x190407c84c30ebb) (w 0xe661cc80f901be 0x12623b1c29b0855 0x1d96226816f066e 0xfc40a18719020d)) (q (w 0xaf412586270ecf 0x24c17282e90602 0xf4c1d587668c4f 0x189c3b4c2c1058a) (w 0x89c38b84950372 0xc5c12146278782 0x10840d38423001a 0xaf41258767072a))) (q (q (w 0xb9417483010856 0x12540dc87690126 0x189c38b840b044e 0x4cc24442e98bda) (w 0x189e3b282268bdb 0x1224242816502a1 0x4bc22684970266 0x17b62f68456890b)) (q (w 0x92c38c875b0c96 0x24c17e82bd0602 0x1c6611382250372 0x50c1bb826b06a9) (w 0x17b20a1c3f705fe 0x1c74207816302d6 0xb0c1e983ab0286 0x6e438c82c1058a)))))))) (q (q (q (q (q (q (q (w 0xf6c2428227044a 0x7d40fd82e90812 0x1d2c2b2435583f2 0xc0438c828302b2) (w 0xdde113816107b6 0x115c265828d0869 0xcdc2b281590266 0xddc16082c507aa)) (q (w 0x69c113810902c2 0xa360c2809307b6 0xe7434285eb0c0d 0x121431383d107aa) (w 0xd54146849b092e 0xa361ec83db0812 0xc9c19b837d08b1 0xbf411182c107aa))) (q (q (w 0x125404981a305fe 0xa341f6837787d6 0xd561aa81850812 0xe6406f80f905d2) (w 0x1324099848a85d3 0xfde1ea862b066e 0x37414d802705c1 0xfdc16080a70576)) (q (w 0x24c0fb80f90816 0x102c2dd83f6804f 0x7ec0138398814f 0x37c1cc80f906aa) (w 0x4cc366402785d2 0x5bc27184990912 0x107c0e3822902c2 0x11341e0809d0826)))) (q (q (q (w 0x83410481f7004e 0x3e406f82e903f6 0xe640ed80c10732 0xe7419b8684804f) (w 0x13220b7c3d307aa 0xf54315816f066e 0x9e01384c4838f 0x82605181210365)) (q (w 0x8360e983d307a2 0x960fb802501b9 0xcdc0ac8565044d 0x7ec0f58121024e) (w 0xf542d5800b004a 0x8341de86350102 0x14ac07c80df031a 0x28c285402583a6))) (q (q (w 0x30401281b1035e 0x96013839903a6 0xf4c05783b50ba5 0x12ec1848678804f) (w 0x131a106c37106de 0x102c1ed84970b06 0x71c013862b010e 0x192a013c18502de)) (q (w 0x109411282270372 0xbb417283ed08e6 0xc0415e82fd0496 0x5bc04983ee82df) (w 0x181c134820d0816 0x1a8c24480270582 0x7403b819503e2 0x37c06280770016))))) (q (q (q (q (w 0x9e1cc8025020a 0x11e20b7c21f03e5 0x83605381c785da 0x83c1f585cd08f9) (w 0x87c0a18226843f 0x49c19b86a50912 0xb0c1ea80af064e 0xf6c17e82c1058a)) (q (w 0x21410681c7003a 0xe9c00583ab076a 0x87e19b861e803b 0xf64260424b8302) (w 0xb74061801d041a 0x11e200ec16f005e 0x720b7c717041e 0x4141cc80df004e))) (q (q (w 0x11ca00ec4c5004a 0x76c00e40278a62 0xeac0a1401d8732 0xb0416282c307a6) (w 0x83c0a1c22705fa 0x5bc1ed820d88f2 0x1260998048858b 0x9406f81c70589)) (q (w 0xbb40a141c78732 0x6142e14143841e 0x71c0db8451004e 0x7600e802501be) (w 0xdac25d8443097d 0xcec1ea402786e2 0x181c172c23d038f 0xd560b9865085d3)))) (q (q (q (w 0x1c5a00ec01d0989 0x11e410782ed03a6 0x63422843eb81be 0x11fc378800a87df) (w 0x14ac06f80c50286 0xfac1ec83db03a6 0xfbc31d84cc8287 0xfac1ed83d90286)) (q (w 0x1d820a1c1d30a56 0x13121f5c52b018a 0xe64012801d0286 0x142417e401d895e) (w 0x50e1b384be804b 0xd9e23c82ed0989 0xfbe06f83998eae 0x114a10fc17f043d))) (q (q (w 0x5fc3a543f78d26 0xb0419b84e08827 0xd9c17f82fd07ee 0xfbc07f80fb01be) (w 0x7600e83ef81f6 0x135220fc3710975 0xccc1914435858e 0x29e17180a68887)) (q (w 0x10240c283770519 0x12bc26282e3014e 0x34406581f701be 0x130a053c01d020a) (w 0x12bc2e1828d837a 0x61417180df004a 0x12ba053c0a7003a 0x5be07c80df02de)))))) (q (q (q (q (q (w 0x12bc1ed82e30419 0x3e417180df02de 0x5be262801d014e 0x83626183ad0c81) (w 0x37c05380f902de 0x34406581f4814f 0xf4c16085908197 0x32c16c81f50b0e)) (q (w 0x37c106801d014e 0x29e00e80a70196 0x29a068c3db093d 0xb64228416f83b6) (w 0x170c01240cb8196 0x6dc00e82e301be 0x32c053816f030a 0xad41de4025803a))) (q (q (w 0x37c0e98602814f 0x7401280a705c6 0x741718756804b 0x74065802501be) (w 0x96c16a401d87de 0x961e983d10562 0x29e19b83330915 0x118a065c36b097d)) (q (w 0x119a0b7c5490c8a 0x102a106c5490ad2 0xdde24482b186de 0xef21d6c32f07a9) (w 0xcbc36c83d50566 0xdc406584bb03a2 0x3741ad803a877b 0x654004807f027a)))) (q (q (q (w 0x2ba01dc73d080e 0xee40ca85d300e6 0x7c0ed85730832 0x7c0ed80ae87df) (w 0x13541ab84ce889b 0x1166163858a88a3 0x854060803b03e9 0xee082864d05ee)) (q (w 0xd5c1c2805d0d29 0xdc406584bb065e 0xd44334438586de 0x1262231c1670766) (w 0xe8c14d84630856 0xf4419983370616 0xecc1f782c10152 0x4f432e447381f2))) (q (q (w 0xb8223fc1950012 0xd840ca827300f6 0x11fe23f81ed07fe 0xd74242c60707dd) (w 0xe1407c847308fe 0x1212239c01d0912 0x7407c847306b6 0x1604179848488e7)) (q (w 0x12f41ef84c0890b 0x98424fc40b0933 0xb44303850705c2 0x654061807b07de) (w 0xe1407c8473090a 0xfbe00e84890076 0xd0c054873f0615 0xe9c16e81f90c3a))))) (q (q (q (q (w 0x7ca054c3b30a2a 0x10f4269439f873e 0xcdc1e8443d8996 0xfec324843d0e9e) (w 0x10f6244839f03f6 0x441c1812700c5 0x7c22683d50a0a 0xee4042860703b6)) (q (w 0xb6406186df080a 0x11361ad81f50a1e 0x7ec239c649097d 0x2a421e8357089a) (w 0xec1c280f901be 0x2a61f7801d0912 0x10f620382d903e9 0xe1e19b8181070d))) (q (q (w 0x12160fd8649097e 0x37c1f780a9087a 0x12bc00e84890076 0xdac1ab84be8077) (w 0xfdc18040a986de 0xe1e39c838687df 0xb8401883450279 0x10140fa8407055e)) (q (w 0x193417b82150182 0xe5c1d58576855f 0x61421583c70536 0x6f416381a30816) (w 0x10f624a84c30126 0xcc418582a30745 0x2a421e42a38672 0x32c21e43398912)))) (q (q (q (w 0x10fc02e8730898f 0x125426184bb037a 0x10f406f836f06e2 0x12bc2448339098e) (w 0x7401d82af020a 0xc41a283b08077 0x101c2ad82e100bb 0x85406084050e7a)) (q (w 0x19aa19cc64d05ee 0x31417043b186a2 0xa9c13981130016 0xb3c30381b30a0e) (w 0x118c1d880a305a2 0x9ce0e9852b02ce 0x9cc153c387097d 0xba2139c489070a))) (q (q (w 0x100c17982b503a6 0x37c1398485080e 0xce408284af0912 0x7401d81d30a56) (w 0x2c09b849e84e7 0x1a2405485ab05d3 0xfac0fb81f5031a 0x2a1d8c52b0912)) (q (w 0x3140f683eb8ba2 0x12ec0c0873083db 0x100e1b783710196 0x2c163811b0eb1) (w 0x6c40fc80a10986 0x37c0c685fb0de2 0x169424f44638a56 0x17ba242c6ff061a))))))) (q (q (q (q (q (q (w 0x127c19283ff0baa 0x16ac0058485010e 0xffe29584c3058e 0xffa242c2650015) (w 0x7e2263c01d03d6 0x118c26385d105d2 0x12241d881ed0806 0xabc082852b003a)) (q (w 0x73c01d801d04e6 0xe741a7403b8076 0x9ce0fd867483db 0x118e17582e70851) (w 0x19d40f0c1e102a1 0x7a40a58226898f 0xc0c2b745058812 0x114c32984c48a13))) (q (q (w 0x152606f85318946 0x2a42298273080d 0x114c0b284c684e7 0x9cc263c67b0816) (w 0x414251856985ee 0xec244854901be 0x11e417680268a93 0x16bc2624027898a)) (q (w 0x128c28f80270adf 0xf4428484ba804f 0xecc3a08677036e 0xf8425e84c1044a) (w 0x11e4100840b07c6 0xe1425184950a13 0x3e424480df004e 0x6921c2c03b0a92)))) (q (q (q (w 0x14120a6c229029a 0x11e4100843d0cfe 0x13643a180448b07 0x161e26a84cf08a2) (w 0x8922c1c5830945 0x3e42c141df83be 0x122406f83850a92 0x1b221c2c4af0076)) (q (w 0xec25145918242 0x81c105841c8b77 0x1ca22e6c2270452 0x28c37f45d183a6) (w 0x32c25d832f07aa 0x13122e9c1d306e2 0x117a2eac2270406 0x174c2b745ed8b5e))) (q (q (w 0x1cf426046038912 0x189e11385dd03f6 0x174416883370289 0xbdc31381610aca) (w 0x12242e980df020a 0x4161c285bb0c06 0x1cf420c82f30c0d 0x89c2ee81fb0a46)) (q (w 0xb442e0414583a6 0x130425e841906ae 0x106410485988a47 0xf8c29181d309a6) (w 0x5140b3840b07c2 0x174c301810501f2 0x74c01d848901be 0x1062082c5bb070a))))) (q (q (q (q (w 0x45436442098e66 0x2a41a481cf0612 0x37c2298653098a 0x12ec1b783850946) (w 0x148e01d848906e2 0x19fc2ddc2010a09 0x148c07c85d188f2 0xec24484a301be)) (q (w 0x7860f0840a8a47 0x174e113820108f1 0xf8c23d85630d29 0x120423e82c70816) (w 0x58428f82010446 0xbbc2e4447d82ce 0x1144267834d0bce 0xf841f1812f09b2))) (q (q (w 0x1b540f381e309ba 0x2cc112841d0332 0x12f2059c48109aa 0xa0c0ccc4bf008a) (w 0xb1c0b3816109ca 0x102c1ee83e3098a 0x59c0b1847d0166 0x152407c85d302c2)) (q (w 0x37c04e84a30a46 0xe140d0803b0912 0xa44385403b820a 0xec25740b386ae) (w 0x41637686c88077 0x79e1ab85810692 0xd3402285e704dd 0x197c0d9429186ae)))) (q (q (q (w 0x89c0c28540870b 0x3bc113441d834e 0xdbc1a1831e88a3 0xfdc0a885cb065e) (w 0x130c25d812f0506 0x42408581f700a6 0x10740fd819d037a 0x1254049867509c6)) (q (w 0x114c0b2867b01de 0xef430c84ba833b 0x7de0e9848906e2 0x5540c685210981) (w 0x14ac19c84c503ee 0x55624480c103a6 0xabc16381cf0629 0x3040ce81550986))) (q (q (w 0x3bc244867b08a6 0x109416182fc82ab 0x41c143828b08c6 0x81c1058053081e) (w 0x114c23c81650cea 0x55424480ef0cf6 0x536077814c80a7 0x69c0a7853d044d)) (q (w 0x53e0b3809301de 0x18d20aac3ed0449 0x1b641ea82d10036 0x6760ed801b865e) (w 0x12ec065836f0806 0x6f40a641f786e2 0x81e0fb814d8986 0x19c02f827b0de5)))))) (q (q (q (q (q (w 0xf541e98127076a 0x9843b182e08417 0xb04168860705e2 0x130425e801f0416) (w 0x6dc20583d907b6 0x9ee01f84c50182 0x82c160815505f9 0xf6426081db003e)) (q (w 0x3bc01f827b0816 0x42c18d4155898a 0x6c21d83070976 0x6e4206840f082e) (w 0x58c25e83c1036e 0x12ea00dc167097e 0x6c1e781a50216 0x13ac0b08167097e))) (q (q (w 0x102c1ec83db0982 0x81c07784c502aa 0x1cec19c401b8182 0x30400d821505ee) (w 0x3bc0db82c48037 0x1314107822505da 0x12620aac47901de 0x1cf42038195089a)) (q (w 0xb64061822703f6 0x1c2ad420b81de 0x141c130858905c2 0xb4430383d10646) (w 0x12ec3a0862b0666 0x12fc0a781090216 0x192085c495070e 0x181c2e0827f04f2)))) (q (q (q (w 0xa9a032c41905a2 0x1264085820b02ce 0x102c01f815500ca 0xec02982070036) (w 0x1960ed8489092a 0x12fc0b3820b09d5 0x554032840b070e 0x125410380ef0036)) (q (w 0x10f401d848900a6 0x14c2448495040e 0x7c08d805e8037 0x6342fd81f90056) (w 0x454096402b806a 0x32c25d81810662 0x7c1ec840b06e2 0x16ac005802b0982))) (q (q (w 0x73c26280c10a56 0x7d40c583388057 0x3040158215055e 0x30c005402b8912) (w 0x12f2032c0c500bf 0x42e26286a10866 0x59c0d080ef0b99 0x7dc0858387097e)) (q (w 0x19423c809d0782 0xac2d5852b0016 0xec24480530036 0x7e408d85388217) (w 0xffa0a7c18d0bf6 0x100c00f814f05d2 0x42c261875d0762 0x16ac032852b0016))))) (q (q (q (q (w 0x1224029801b0056 0x6e00d81cf0076 0x1732015c1c30449 0x14c4244405382ca) (w 0x67425d410b81de 0x12241b880cb06de 0x5562b784a2829f 0x15a20a7c01b029e)) (q (w 0x3bc24484a30806 0x1bca0cec14f0036 0x181c1ea83d30772 0x7de1f084c08387) (w 0xb74205819309f6 0x70a103c4a30176 0x11440fd80db0072 0x76c1c384bf02ce))) (q (q (w 0x128c17b8569040e 0x122401d814f033a 0x36a0a7c01b01de 0x181c05840db8436) (w 0x1fc06b801f0072 0x20415a80d8803f 0xf541e9833b047a 0x6760e986070436)) (q (w 0x81e05f80bb0ec1 0x81c06d419d833a 0x42c0ce82f50072 0x36e0a7801b0076) (w 0x1642085c1d30385 0x16620cec3d50832 0x6c40d981970242 0x2c01b80d7013e)))) (q (q (q (w 0xbe40e9819d0b56 0x79c1b7401f803e 0x59431340378196 0x7a04fc0ef08a6) (w 0xdc04f85ab0a02 0x36c25182f70216 0x74c00d84890076 0x9c244401f829e)) (q (w 0x16ec284402781de 0x128c33f849508f2 0x6c244802701de 0x17442514037803e) (w 0x14c23a403b81de 0x14e0d080ef089e 0xbcc1ae8219080d 0x5142b2809f8216))) (q (q (w 0x122404e803b00a6 0x129a01dc3c101de 0x11d42e68167013e 0x6841e080ef013a) (w 0xb8c36d40538912 0xecc20c82c105fa 0x27c0b380ef09a6 0x14c0a2840b07c2)) (q (w 0x74c013803b0806 0x3bc244801f006e 0x53424a401f8036 0xde1ee84c4804f) (w 0x122425180270add 0x3bc2018272804f 0x3bc2a684c28077 0x161c0de81de80a7))))))))) (q (q (q (q (q (q (q (q (w 0x59c20583e107c6 0x131c049805302c2 0xbdc01d849501de 0x160c01384890946) (w 0x792013c0ef0912 0xaec1118069072a 0xb1c20483c90786 0x14e07785048077)) (q (w 0xa14144829f0085 0x3bc15d830103c2 0xcac12082bc80d3 0xc21b80910076) (w 0xdc41b5864b0822 0xac0a58163058e 0x1d3402980b7016a 0xe0d080ef0406))) (q (q (w 0x7ec100858d080d 0x11440b087308057 0xc26280a90056 0x32c25184c30976) (w 0xe244837106de 0x12f201dc3310715 0x1a41f184bf06ae 0x784021808f0816)) (q (w 0x7fc0fe802b020e 0x11b425d402b858e 0x175401582268087 0x662015c0ef0912) (w 0xf8c26084bd0166 0x16bc262840b07c2 0x59c0b084bf08a6 0x128c261802b02ca)))) (q (q (q (w 0x6c00f80270006 0x143c1f540038912 0xd3c1d082e08037 0x6cc0d7866104ca) (w 0x4a408e831e803f 0xae0ed8728804f 0xf6c26540538c0e 0xa3424a406989ae)) (q (w 0xe8c39783a4811f 0xe00184ae8123 0x1a3a013c0270e7d 0x39423b409d8212) (w 0x12a41f184cc813f 0x11fc2e240b38e1a 0x37c07f83f7073e 0xddc0598213045e))) (q (q (w 0xeea05ac0030c62 0x2cc357821302fe 0x122400180b50562 0x1382059c00303aa) (w 0xf7c26840b58c6e 0x2de059837707b2 0x2dc266843309b5 0x2ce059848906de)) (q (w 0x2de10981d5045d 0x1ada06bc1d50d5d 0x5fc11940db83aa 0x128c1f184bc820f) (w 0xdda0a2c40b0217 0x46c18f414b8216 0xf8c267414d824e 0x3b4224414f8956))))) (q (q (q (q (w 0xfdc180816381ca 0xdbc127815282cb 0x1abc0b084890cf6 0xc0a580b701fe) (w 0x1a641ce814c816f 0x84c35780b7073e 0xc059814b01b6 0xa05bc00303aa)) (q (w 0xc0ea80db820e 0x5361ee84a4820f 0x76407d821d0b71 0xe640018107016e) (w 0xc08380df01f6 0xf6c27e4197816e 0x88425e837707c6 0x70e04984948343))) (q (q (w 0xc0ec81a1045d 0xf8c1ed84ac8343 0x8bc0d0821c83bf 0x68605b800303b2) (w 0xefc15c82b30161 0x2c430b80aa83b3 0x8f4122800a8157 0xe9c16d82810066)) (q (w 0x33406a80d300de 0xc8c055808100fe 0x76411780910616 0x49c08d8297009a) (w 0x4ec1af817d024a 0xc0ea80030b66 0x12441f1849680df 0x53c16381648103)))) (q (q (q (w 0xc037865906ee 0x2dc0cb81a10166 0x5a41f4845e80df 0x1a41c0837b05fe) (w 0xc9c20583f706de 0xdbc1f782c109c2 0x37c07d80ff0732 0x1224001819700de)) (q (w 0x740834069816e 0x1382037c069016e 0x49c1fb81630c02 0x1b442d9817d0157) (w 0x34e0ea85ac8167 0x34c0be81630731 0x1a403780b30b66 0x1a400e8003016e))) (q (q (w 0x741194069816e 0x5fc059c1cb00df 0x1a40e586b7016f 0x16c206ac14b0006) (w 0x72c2958213012e 0x6c0c683bb070a 0x1abc0b0852b06de 0x84c11780ff0cf6)) (q (w 0xc03484890396 0x114a00dc0d50296 0xe6206ac4bf02d2 0x49c08d85fb016a) (w 0x72c2d6867d02c6 0x1a40a5801b0166 0x1964001401b8006 0x2ce3aa830080d3)))))) (q (q (q (q (q (w 0x19fc29a84c10b32 0x58c09384a3092a 0x7ec119806907ee 0xc2ce80db045e) (w 0x36c065815480d3 0xb82034c0690912 0x154c2f2802f0736 0xd1c28382950272)) (q (w 0x18c414880450bce 0x5fc05ac3570692 0x41e07d821c81b7 0x41c116817f0005) (w 0x6c03480ff01b6 0x82426140db8006 0xf8418084c1058e 0x102c251819908a6))) (q (q (w 0xa5c06f801b067a 0x1a407f80db07ee 0xdfc25f41078006 0xb8c203813986a2) (w 0x3fc1fb80df05fe 0x41c001822b02c2 0x128a06dc06901b6 0x36c0aa4037806e)) (q (w 0x41e1ab856a81b7 0xaac13581410e45 0xfd40f482ff05fa 0x131410282ed07e6) (w 0x19fc22984bb020e 0xdc406584a308f2 0xcf406d840906d6 0x3fc07d80df0036)))) (q (q (q (w 0x754001848900d2 0x35c03740698006 0x1a4001817f03aa 0x7542d680aa81af) (w 0x1be0ea806f0cfa 0x84c0ea85ad0731 0x7542d6816300de 0x1a406b82130cfa)) (q (w 0x7b4202406f8006 0x182c0f982d905be 0x19ec065863f0be6 0x7411681610912) (w 0x75433e806f045e 0xc00d806901ae 0x3b42f6844e80d3 0x33400f406f8196))) (q (q (w 0x4bc17182c10162 0x1bc0a882ff0602 0x46c06586c907ee 0x8cc0b0817f024a) (w 0x16ac0e580fb042e 0x12fa00fc67d0cf6 0x4b419380d50702 0x1be1fb81b30142)) (q (w 0x1bc08480d502a5 0x8cc05a80cb0cf6 0x7c10e867d0396 0xc00d80690912) (w 0x4bc09c834c803f 0x32c33d83f702a2 0x46c0d98095090a 0x7c037c16102fe))))) (q (q (q (q (w 0x19f42d581cb0036 0x7e00180690912 0x122400f806f0459 0x19f42d581cb0036) (w 0x2da00fc00300d2 0xd94019406f8426 0x2c0628137064a 0x14ac242821300de)) (q (w 0xc02019c5ab0396 0xfdc065837f086a 0x1234247858a80df 0x1a241a8806f0896) (w 0x6cc05184e1003a 0x5fc093811b0bf6 0x8bc11680df02c2 0x19f4026801f0066))) (q (q (w 0xc00d80690396 0x3bc07484668007 0xccc2cc86c88037 0x5241be401d822a) (w 0x3a40728460803f 0x1362e384a28067 0x67c19383290085 0x8fc260858f05ce)) (q (w 0x1684144828507c2 0x130c25e83010816 0x13425f84a308f2 0x51c001846f08d2) (w 0x48415186c88087 0xe241c5804507f6 0x1464276817f0426 0x10c0bf82330202)))) (q (q (q (w 0x51c001846f07ca 0x18b411640438426 0x51c0018043045e 0xc641a8801e8087) (w 0xc9c18181e30b02 0xecc1d1818505c6 0x130427d82fd0b32 0x102c2eb83e10536)) (q (w 0x128c25f867f0976 0xb040a3800308d2 0x7ec109819d003a 0x10c37a80430a06) (w 0x7e0e481470006 0x2a41b8856b0975 0xcc00f80438196 0xbf200fc1470006))) (q (q (w 0x1554166404588de 0xb0417183d5080e 0x49c1fb830105fe 0x8b407e816102fe) (w 0x51c00181c9045e 0x10e021801f042e 0x10c06f81c9045d 0x7e257801f042e)) (q (w 0x11ba021c0010541 0x51c00182c10d86 0x5f40bf812707de 0x724117822d01be) (w 0x1a63628680809b 0x1be0be80fd0d3d 0xc041f782830825 0xc36240a180de))))))) (q (q (q (q (q (q (w 0x12aa050c0a1028e 0xeac1f883c307ba 0xb841b183410746 0x131404382bb0536) (w 0x48406481b30d92 0xe2c1198351064e 0x7240fd817f0712 0xc04141804d0422)) (q (w 0x28423782fd05c6 0x8ca026c1470006 0xfba051c17d01fa 0x11bc0e480a3009a) (w 0x1360a380030142 0x1340a3800300d1 0x3b40748446809b 0x13401980a300d3))) (q (q (w 0x12bc0a380030392 0x77c0a6401f803e 0x193c19d82d4809b 0x129a050c5990832) (w 0xd22051c4cb07c6 0x442bd40a986ae 0x77c02684d08157 0x2c6198853a809b)) (q (w 0x45405ac127063d 0x356110801e816f 0x1b8206bc147090d 0x3ac33a407380e6) (w 0x3ae07584e281b7 0x87a00ec1d10039 0xda42b840fd8c62 0x11ac1f18464820f)))) (q (q (q (w 0x4e60708482824b 0x2a09dc10d0a21 0x137c25f41418316 0x52e0b882328293) (w 0xf22023c0470e41 0xd4081414d8652 0x15ea01ac06700c6 0x1bba0aac18d09ce)) (q (w 0x5040fa41658262 0x65e0fb84a282d3 0x7e20ccc1350b49 0x8a20cec1330316) (w 0x18320d0c30106ea 0x72e2c98075021a 0x76625883df0969 0x102a0efc3e10945))) (q (q (w 0x3bc04f41a18342 0x78607784ae813f 0x2a0f1c21502d1 0x18f40b4419d833a) (w 0x12ec1b684bc82d3 0x1e603b807883cb 0x3720f3c12302b9 0xcec30740dd8182)) (q (w 0x226044855883d3 0x13520f6c1b707ad 0x7de22e84ab0cc6 0x124a0fcc24f0a5d) (w 0x3bc25841fd841a 0x11dc070846683ff 0x8260738460840f 0x12f2105c3370c1d))))) (q (q (q (q (w 0x38c10441438286 0x52e0ea814a81c7 0xc2a104c3570bcd 0x38c103420d8d72) (w 0x81e05e862e81c7 0x2a107c1110885 0x2e605e82070172 0x11a405ec0f70cd9)) (q (w 0x3de25784bf092a 0x8940b081fb0d0d 0x9f41388512840f 0x81e1038228843b) (w 0x12ba10fc1230ea5 0xbc27842218452 0x158426142238c36 0x43434681b28457))) (q (q (w 0x2c008815e845f 0x1be2120c18b035a 0x1c3c15d42458022 0x9ae2e1849484cb) (w 0x9c600280090131 0x1bea139c29b0acd 0x634377427b8316 0x9ce1d5827284fb)) (q (w 0x2760d3809d057d 0x122213fc1870b85 0x5bc0fe428d82ea 0xa4619785be83fb) (w 0xc3a14ac3570d8d 0xcdc28b85bd0c2a 0xa8e136840a853f 0x1a52153c3570d55)))) (q (q (q (w 0x107c244833702ea 0xa7e14f840b03ca 0x1854155c61d0931 0x93c20d429f853e) (w 0x102409781330912 0x13041a583e10946 0x12fc257833b0c1e 0x18742d185e3053e)) (q (w 0x161428342b18556 0x7a411e42b387f2 0xacc20283b9032a 0x7a62d181f30cba) (w 0x128a0f9c0e70b9d 0x187426083e103d2 0xace1fd857283d3 0x7a615582b103d2))) (q (q (w 0x125400181f308d1 0xee411e833b0c1e 0x7b41be42b5880a 0xbdc04f84090452) (w 0x59c15982b507f2 0xd440f481330912 0xf8425185a30562 0x12fc257861d0982)) (q (w 0x9aa0f4c2ab053e 0x187418641ed830a 0xccc30941e983d2 0xf8425181330cb6) (w 0x145a158c61d0982 0xac615884990666 0x1224308862b01ed 0x7a614f81e90562)))))) (q (q (q (q (q (w 0x81a158c1d10d4d 0x93c0d242b38266 0x93e04784ae834b 0x125215ac6710d81) (w 0x137c20542b9830e 0x39c0b08220857f 0x464257846902b2 0x39e0db81cd03a6)) (q (w 0x7360d9861707a9 0xc02110c1750cb5 0xb161e4822906f2 0x91a042c2b70109) (w 0x94c0f382b7802a 0xb36099868484a7 0x17a16cc3db06a5 0x6141cf4015802a))) (q (q (w 0xb7616e83a885b7 0x2d608880b50cb5 0x1ec0ca42e98266 0xd6c130851280f7) (w 0xc8412882b685db 0xcc4088803b02ba 0x94606082e08077 0x146c0ae8595056d)) (q (w 0xa2c21042b78d9e 0x72433242f5850e 0x90217cc10d02e2 0x9060d6815f0052) (w 0x46431c830b0b25 0xc1e09881330bf6 0x1852182c3df0609 0x46c27443158afe)))) (q (q (q (w 0xa9a18cc13302b6 0x6ec2ab42a78412 0x2bc02b80ac8637 0xc7e1c9854a80af) (w 0xcae36f87270079 0xac213bc2770659 0x1c1a10dc21b02e2 0x43410d818d0dee)) (q (w 0x44098802902d2 0xc04c40298352 0x127a196c18b0437 0xc3c05b81750992) (w 0x6b40c684e90ebe 0x2de0d481410dae 0x85417b80c101b1 0x37201ec061007a))) (q (q (w 0x40c02d821505ee 0x60a01ec17d007a 0xf424c80d5062a 0x13e4151403d8912) (w 0x193202dc1830912 0x122433d8151025e 0x189408086310916 0x16e0b0805b0426)) (q (w 0x16c0c0848b0815 0x8dc36b812d007a 0xc8c383825b04b2 0x3c0d6818d04b6) (w 0x20c0d480b70032 0x62c0a080970472 0xa8a01ec1a9038e 0x19ba02dc18d0932))))) (q (q (q (q (w 0x85409380db0656 0xf4400f81fb03d6 0x8f414983b90dba 0x148426285a3052a) (w 0x3c36b84c1083e 0x63418681a9007a 0x2dc244805b0282 0x50400c81ad0886)) (q (w 0x6619b8706801f 0x76409780c50ab9 0x9d201ec40b02a2 0xc1422a405b8c62) (w 0xf4020845708b6 0x18c40b0818100b6 0xd74147838c807b 0x974052856d0042))) (q (q (w 0xf42444021825a 0xf441d5802102ea 0x6340c283370416 0x6a40078005035a) (w 0xf609886e88043 0xf4244826d0041 0x6341878673001e 0x15fc1d64021835a)) (q (w 0xd5c1a6830d04c6 0x63401081370a9e 0x262010c1a9001e 0x8400c403d8c0e) (w 0x5a200cc1a9031a 0x12240078005018a 0x1c1c01481568043 0x4c40d681a9031a)))) (q (q (q (w 0x4c40af4029801e 0xa02020c1ad001e 0xfec020802d0046 0xf4414b803d07fa) (w 0x634093817307aa 0x6a400c80050316 0x12240148021001e 0xcb200cc4890562)) (q (w 0x640a3800f000a 0x661578100801f 0x2a010c0d50911 0xb5c1d1402380e6) (w 0x8617c80208053 0x2aa007c00f0365 0x14cc23340138026 0x1762016c225096e))) (q (q (w 0x3c0d7403d84e6 0x10608981d1001f 0x55202dc3070361 0x2400284990436) (w 0x12c2030c1ef0a7e 0x1bc40db85b50392 0x314061847b0016 0x1842be81fb0182)) (q (w 0x9ec37240618932 0x7bc24c86f10362 0x2c009869080e7 0x7bc03980c50186) (w 0x11aa039c0610932 0x7240e784b10e26 0x5542be8307036e 0x12640fd806100e6)))))))) (q (q (q (q (q (q (q (w 0x8c00981e680c3 0x88c02d810d0af6 0xe7c24c806109e2 0x88c011405b80c2) (w 0x46409e827a8047 0x18e42c9830b0016 0x2410d40618932 0x6c42fd80610262)) (q (w 0x18413e84990de2 0x126437885fb0362 0xb401e84b680c3 0x6dc112846703a2) (w 0xb60fd821301c6 0x38411281c90971 0x1264016848308e2 0x1840db805b07b6))) (q (q (w 0x1b9404b80c103f6 0x1264278857d04f6 0x6ac0f3813c805b 0x1264009800500c2) (w 0x8dc1334013805a 0x17d4094851d048e 0x2c0e580750616 0x8c0f780610262)) (q (w 0xf601684990026 0x7bc01e82710a7d 0x12640098023005a 0x12e2016c061039e) (w 0xb40e484710e26 0x4c01181fb039e 0x6dc02d83db0932 0x4742bd401380c2)))) (q (q (q (w 0x4e03084990026 0xb625083e30961 0xb201ec6fd0005 0xf8c22b405b81de) (w 0x4c0854061889e 0x11d41f1847a8027 0xc10b84b280e7 0x3b4092807300c2)) (q (w 0x37c02d80e901ca 0x8542fb405b809a 0x27c0be823080eb 0x27c10980df02c6) (w 0x11aa03ac05b00ea 0x20e23d81d501c2 0x8440ea813908e1 0x2641ed80828133))) (q (q (w 0x20e02d821100ea 0x11ec0be80f308ad 0x5f4079845e8133 0x8cc04c83db0906) (w 0x1d406f82110106 0x5c41cf408380b6 0x16c06f80830462 0x20e07784b880b7)) (q (w 0x7fa03ac05b00ea 0x16e02d807507b6 0x1d60ff83db0105 0x3f2041c3b30745) (w 0x7c4120409983ae 0xee0ba803a814b 0x90a055c13302b5 0x1ac0d380b78626))))) (q (q (q (q (w 0x108421884230542 0xbf417582a9046a 0xf6c25e406b849a 0x34424b40c3898a) (w 0x133c1ed84dc818b 0x14541d9820c81a3 0x157a06ac0c30932 0x12640a783a7037e)) (q (w 0xa6c16480130102 0x1842c580a281b7 0x28e119817d02fe 0x4c04080db0855) (w 0x75409240db8782 0x75c0a782c701b6 0x53c16380a281bb 0x28e02d80dd01aa))) (q (q (w 0x30c05182130af1 0x3760b8813c8147 0x4a429480150645 0x374357839f023a) (w 0x84c0fa802f0616 0x7d416e80c30c46 0x5624c80c30426 0xbd4217804300d5)) (q (w 0xaf417e830105ce 0x18403983c30856 0x12641c780ff01f6 0x36a017c2c70126) (w 0x5406a814f058e 0xe9c1d5802e8087 0x10c092842b0536 0x28c02d8499058e)))) (q (q (q (w 0x3540a780130102 0xaac0614015802a 0x1272017c2c10986 0xbc14d80130856) (w 0x16640ed82648087 0x10c28a830b0666 0x4c24c829b005e 0x13ec261402f8186)) (q (w 0xbe24c802f0186 0xba00ac015095d 0x23c2a84043858e 0xf04061805b0026) (w 0x4e0218015005e 0xb8c017805b0e09 0x85405c40138026 0x1c004804a802b))) (q (q (w 0x4ec09185fa805f 0x1b3c09f4043821a 0xf8424d405b8616 0xe5c15d40618922) (w 0xb435d812480d7 0x18c428b857f05a2 0xcd411b82e3032e 0x75c17b8218805b)) (q (w 0x1a3407b848880e7 0x74403986970686 0x1874303802503ae 0xb417983b30052) (w 0xdc08581970a0e 0x64c03b82e0804b 0x18c06b82268053 0xe0c00d80cf0022)))))) (q (q (q (q (q (w 0x6cc10c82e10436 0xa4010818f003e 0xd0c27d81590912 0xb5405082ad0682) (w 0xf3409381210256 0xd5c39e81fb04b6 0x15cc2c0835b0c0e 0x65c01b83b3004a)) (q (w 0xd0401484fa803f 0x16642c081d10cee 0x65c01b8025003e 0xa414d82648053) (w 0x181c00f859903a2 0x15cc160858106b6 0x65c01b83b3004a 0x10ac24a401f8216))) (q (q (w 0x12ec08384c2804b 0xb60df85c28053 0x18e2e181850025 0x195c0ba82b70715) (w 0xdbc0f284890662 0x1de165859e80e7 0x2062ac85470a69 0x102a039c0730285)) (q (w 0x454007408f803e 0x28e127826a8143 0x33e35882790b35 0x199a06ac1910c8d) (w 0x87c35a40d78126 0x1e00385fe81b7 0x1a06ec23f0119 0x5c40554007812e)))) (q (q (q (w 0x2ae3308646812f 0x5e00b801109d1 0xec11083310dc5 0x8425740e182ea) (w 0xe2c02c853681c7 0x84c11682310252 0x3960a1840a80b3 0x16434381f10026)) (q (w 0x143202cc2130dd6 0x8b40db805903da 0x4740ae80210426 0x8b40ea8213045a) (w 0x1aca02cc1710426 0x84c2bc86b502fa 0x15e429b81f481db 0x3ce35a817d0426))) (q (q (w 0x2409e834505c1 0x3cc0ca807b03e2 0x36c07684450c16 0x2602c82130042) (w 0x125426181f908d1 0x8400480590912 0x36e16d81a280f7 0x36a076c0210929)) (q (w 0x18a419040db836e 0x1a2c30586890686 0x8b408e812901b6 0x1c3c010821302fa) (w 0x84004805908de 0x6203dc0ed00f6 0x15e4004807b00b2 0x2602c80030426))))) (q (q (q (q (w 0x130200cc3a90981 0xa6c04e40598122 0x31404981850746 0x4c00f818d004e) (w 0x16f41e5831c804f 0x18a41914027804e 0xb04001870f023a 0x94c107407b87a2)) (q (w 0x6341e8807b0222 0x4c013839d003e 0x9c1ce85730666 0xb0401240278026) (w 0x634041829b0c3a 0x7c013830b0186 0x1bc03440278026 0x1ee0bb860880d3))) (q (q (w 0xf1a041c1cf0d51 0xe8c26040918456 0x30e18484c0813b 0xc3a062c1910981) (w 0xe7426040db871e 0x3ce1d084c081db 0x130207bc39b0981 0xedc26040fd8766)) (q (w 0x41e15284c08203 0x1302089c18d0981 0xe3c1864123876a 0x4a617784c0824b) (w 0x1302095c4ef0981 0x1bc4260412d8dce 0x4de1c787088263 0x130209cc5670981)))) (q (q (q (w 0x1704260413b8b32 0x4fe20c84c0827b 0x13020a0c6bf0981 0xe3c08241518b2e) (w 0x55e1c78750820b 0x13020aac1550981 0x2e4260407980f2 0x5a634584c08173)) (q (w 0x13020bec38f0e0d 0xe3c2fc40238046 0x6061c7849882ff 0x18200ac0150981) (w 0x10c2604061871e 0x1e1c780068087 0x13020c1c61d0981 0x1d2426040d581aa))) (q (q (w 0x9e01384c08317 0x52a048c38f0121 0xa6c04e40df81be 0x6361e484c2813b) (w 0x63e12783c50985 0x13fa0c8c2830c85 0xd5c09e80fd09f2 0x24604884c281fb)) (q (w 0x38607080db0075 0x33e16980cf0479 0x57409980db0ce1 0x64c009415d82b2) (w 0x5840fd82a68327 0x6560de82290a4e 0x6720cbc0c305d1 0x45c02fc19900be))))))) (q (q (q (q (q (q (w 0x17c00b822e822f 0xc4409281df0266 0x17e35e8388802f 0x67619981d102f9) (w 0x6cc11380a50b4d 0x58411481b7035e 0x464071813302b2 0x5060a08148814b)) (q (w 0x75c1168217026d 0x12540a080810cfe 0x2060ee80210292 0x16f20a0c33302d1) (w 0x102a0b4c0c3063a 0x52404741a7804e 0x4540e683228353 0x52208ac33303a2))) (q (q (w 0x15d20d5c41f051a 0x6b634e81330a16 0xb0400181a7011e 0xfdc0b180b2835f) (w 0xc0e781568167 0x130c22c84be8367 0x15424a41c788a6 0x21e00180870126)) (q (w 0x17c40a2c1e50289 0xf841ca87468393 0x41d582a1080a 0x72418882430bd2) (w 0x105421c8431085a 0xb8c1738425046a 0xaf415d83990e0a 0xa0c143828b010e)))) (q (q (q (w 0x128c059837302c6 0xb1c229867f08f2 0x130c16383010986 0xa7c1b3400182c6) (w 0x21e18082ff0582 0x66c2db82b9075d 0x8141f986d50756 0xa7c21284c50882)) (q (w 0xf0416082c305f6 0x2ce229828b050e 0xb8c14f86330c0d 0x2cc2d482fd098a) (w 0x21e23c80870506 0x12fc1808735057d 0x58c251808707ee 0x31a000c001003e))) (q (q (w 0x704028816b00fa 0x12ba028c20101e2 0xa2c26280510c62 0x190c1fb85a9050e) (w 0x1b1423484a30cfe 0x1f623c800102c6 0x2da043c1630c85 0x14bc0df818d001a)) (q (w 0x12bc2118021092a 0xb9c02882bd0842 0xa2c251867f0986 0x21c0228479050e) (w 0x1f423781630116 0x114c00084690002 0x11607f807a801b 0x97c1a3833f0995))))) (q (q (q (q (w 0xc0c1f982e305c2 0x6ec0444051825e 0x5240cb814280f7 0x21e0c9840a80fb) (w 0x6c2044c181004d 0x8e08981310046 0x6f41e383950345 0x2761d5809c8167)) (q (w 0xc9205bc0ef0941 0xa0c2cf40c7826a 0x740e880a081df 0x102a050c19d003b) (w 0x49c19140f183ca 0xb0c15d41278236 0x52c001412f853a 0x13420540fb81f6))) (q (q (w 0x4c6084852e809b 0x1ba428880d70929 0x2d420581490356 0x2d60998647030a) (w 0x107c125811d0c09 0x51c00184690196 0xbb434e82e481af 0x4d62798488823b)) (q (w 0x14ca0a3c5210989 0x130c0e2814b8722 0x102c04586c501c6 0x7f403581a282c7) (w 0x1c3c255849d0012 0xc7c016416b87c2 0x7f40a5402d80c2 0x13140b5802d0012)))) (q (q (q (w 0x58c387840b07b2 0x64403b402d8d8a 0x7140d084bf0986 0xb436284c30812) (w 0x1252030c0e3005b 0x1de03084c3037e 0x1c3c25185590929 0x242030c07700c2)) (q (w 0x18401684af0012 0xb607480770d8a 0x190a030c23f024d 0xa6c09c407781de) (w 0x7142ec85330756 0x3be06182b48123 0x176414d855f02a1 0xbdc2a94139838a))) (q (q (w 0x1af41e3800d0756 0x52e1ab8129087e 0x7140a582c5097d 0x12bc362802d0986) (w 0xf9c27a414b8042 0x13e20581c5009e 0x840a584c5095e 0x244257414b8986)) (q (w 0x130c010802d0296 0x4c089810a8123 0x24601680910816 0x7140d08077097d) (w 0x24420480e30986 0x1de010801b0d8a 0x14ba048c0c30a89 0x37404840c3862e)))))) (q (q (q (q (w 0x42e03b849481bb 0x4e425f814d0975 0x1b1402784c5032a 0x1dc016816f0986) (w 0x6fc06e404f8216 0x12fc19484ba81bb 0x12bc1e483270e8a 0x102c01b81bf01ba)) (q (w 0x1c3c362804f0986 0xde0858077005a 0x102a09cc14f0815 0x4e4031c1bf00c6) (w 0x130a01bc10b006e 0x1dc387802d01ba 0x4c40ac40dd8216 0x12ea098c13302f2))) (q (q (w 0x53425f41398e22 0x12ec09c84890262 0x37426181bf095e 0x42c01b86c5009e) (w 0x6140fe85c2809f 0x102c06880130012 0x42c01b807700c6 0x30c25d4037809e)) (q (w 0x1cc0df823f0122 0xdc24a84c3011a 0x3a401680770e1e 0xde05982ba805b) (w 0x23c016c02d08d1 0xd40f18102809f 0x19ec11e825700ce 0x47c0a983b9007e)))) (q (q (q (w 0x59c08486ad0236 0x5c0e88489001e 0x7425f80650976 0x7a411d857f0082) (w 0xb4257840b0112 0x9aa00bc147009e 0x12bc24a81bb00d6 0x5c205808b0d8a)) (q (w 0x4ec30f8472802f 0x4b40fd84af0242 0x10c011800f0912 0x7442058027003e) (w 0x4d200ec017005a 0xc540dd84bf0566 0x60c11d84af092a 0x74047840b004e))) (w 0x5a2011c017005a 0x5840f940358666 0xf5409182d50a5a 0xfe016833707a2)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,102265051619472),(1,1425561),(3,6863013050369298194547),(4,16980123835),(6,12483526800),(7,1121499123901980838),(9,15704932475),(10,9334894770645156020338),(11,864774699057266713),(12,124258908258418),(13,12886147105),(14,7084373966606542569497),(15,16711630971),(16,1581239),(17,9334917275995754201113),(18,12214534226),(19,136904902140018),(20,1117019159009263664),(21,136905372663961),(22,2031768),(23,9866182799),(25,10470228001),(26,136904970133618),(27,4464630028177733246998),(29,132506655146159),(30,1040432681274720409),(31,72844569718210352776667161),(34,1121502421832638609),(35,1058442681200550027),(36,8670811983992216232071),(38,138554170097774),(40,326708793348210760721275948427355553120316),(41,136905372565657),(42,100617059246230),(43,65288783350142316842197135),(44,1099002566376079474),(45,1053967119858139311),(46,15906463915),(47,1085497266796888209),(48,15503597639),(52,1121502420624670753),(55,136902150955153),(57,1917039),(58,1135035761843724321),(60,124255217016946),(61,517949695235383321),(62,1080966726651101295),(64,5050914273559636056396482184962070),(65,132503433502873),(66,121506505072786),(67,1053944579601088622),(68,16712024187),(71,16711630958),(75,1058452027854938254),(76,16712081601),(78,124252666609747),(79,12886179873),(80,136904701304947),(81,136352328237106),(82,8671010148974031396896),(83,136904835448943),(84,9335137998015013798062),(85,71031291772857638706036870),(88,1135039612953878704),(90,8670987630975357501562),(91,105565598990369),(92,6936818041062914310258),(94,508942495712141337),(98,842271545871089778),(99,129758144094347),(101,16107036719),(103,8892371094353166794928),(105,106115422724249),(106,71031291772857637833588850),(107,9298280537009909784623),(109,15705333875),(111,106114617384993),(112,132506654728307),(113,1499200),(114,16108044410),(115,9187518981938387214506),(117,35737886384145),(118,134705409581170),(119,1058472917770485874),(120,15705358458),(121,124808731189362),(122,68725382848541),(123,134705409843314),(125,12953297049),(126,1139547611097555058),(128,139104664330354),(130,1022419382344015987),(131,14161174642),(137,102816619585650),(138,16711999671),(139,8670987630975894544551),(142,76473745627638676573348015),(146,15436898419),(147,15503769777),(148,139104060350578),(149,76473450479735696176791666),(151,7718215702),(155,1135044010798751859),(158,1139547610761724018),(159,1139547609419415666),(160,1121525515335024754),(161,16108044399),(162,15705358522),(164,16108011631),(170,102816619348082),(171,837770698043023475),(174,8523238031952899784819),(178,102816284008587),(182,1842034374364004401),(190,1135044010865786995),(191,6899902032168378056819),(192,15704481907),(196,1040432681274704047),(197,1058472917166243954),(198,136346421887032),(199,1116998272918913128),(203,1058472918575865970),(204,129207784300683),(207,307045703955143722258691358792),(210,1035927973611888687),(211,136904902066286),(212,136905305669818),(213,15436488815),(214,1121525514328563887),(215,1121480427506090073),(217,102266863558771),(218,824256600088977543),(225,1490967),(227,136355549151264),(239,12483256435),(240,1572897),(242,15705358447),(251,614090801897562876594272870432),(255,128655746220065),(259,6899870506965013037088),(260,1139543212648112304),(270,1058467422225785007),(290,824254950485975175),(295,136352328237113),(296,990907380299948189),(298,127008760971398),(310,128658296397871),(311,114912589840528),(314,12886081569),(315,132505983983792),(319,63225878478903),(328,1121528813870399688),(332,1139543209359646895),(339,1139543212648005808),(344,136901480022191),(345,8670811983985437507616),(346,127008761045158),(358,9298240006267967332527),(364,563013732679901244),(374,1139539912099848367),(376,14832697501),(396,129205167054990),(397,35737819299865),(426,11745239175),(435,16912711773),(460,138555109376032),(503,131951059730464),(507,16107307089),(513,139097952608303),(527,15435948079),(531,562985691509030944),(532,224306009833544),(537,8389509227),(581,131956831797359),(628,1058448728514674830),(635,8120827936),(648,1058448728581857446),(658,842269899086766219),(673,97311141625888),(684,517946396499173398),(699,134154512908402),(711,6174277657),(724,68725382578205),(725,12282175623),(737,3758546994),(749,842269899086971035),(750,7718420539),(751,139104932790485),(752,9335151511563212128460),(757,132506923581645),(759,1058466872805515403),(760,139104396075216),(766,138554573168861),(771,136903761952921),(784,1139547061341741273),(789,136904701575321),(803,1058448728716075162),(810,8633913992245169733770),(813,127005405601962),(828,129207784546474),(830,12953264273),(832,138548934803488),(833,1053944579198673062),(838,12416573610),(842,1139543212648366256),(845,1058470170803527855),(846,129205167136943),(866,1245273),(869,15637799054),(873,549474892626935837),(877,9335151500565276999836),(896,127008761110662),(897,1058472918978617519),(903,12215058455),(906,35738154885145),(909,1139539910891790493),(911,837770698042949747),(914,4612230989720387510304),(917,132506722107567),(918,106114617417881),(923,136904701477017),(938,2031705),(939,16643751968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082668,get4 s2082668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x61432380bd0911 0x11e425f85c30182 0x1b140dd80f5007e 0x694244403f898a) (w 0x12540dd803f0d3a 0x9c01a84af0046 0xb400e808f0816 0x2a40be4017802e)) (q (w 0x122424580a704da 0x74408281570142 0x61c18d84ae803b 0xb408a84950946) (w 0x464073800e8047 0x12540dd8206807f 0x50c09984af007e 0x5c011802d01c2))) (q (q (w 0x114c20180d68047 0x45424a81bb01d6 0x122425780cb065e 0x8e00b802d0046) (w 0x128c03d801d0929 0x7600b84af005a 0x7405a82df0d35 0x4940f2841f0912)) (q (w 0x7600b84090046 0xb4011c03500e5 0xac201ac01d002e 0xfe20f84890356) (w 0x80c01f87150929 0x52401680fd098a 0x6ec159404183ca 0x104251803f092a)))) (q (q (q (w 0x794257841f0912 0xb400b801d006a 0x2404740178036 0x1bc1fb401b805a) (w 0x2642c7830106ce 0x6c01680170d8a 0x5c4040401b802e 0x2406584a30912)) (q (w 0xb403981370132 0x5c00d80210e1e 0x7600d802d0046 0x5c01680990291) (w 0xca00dc01d0036 0x6c00b802d00d2 0x294001401788d2 0x6e0ef8181002e))) (q (q (w 0x130c25780370929 0x102c3aa801b0386 0x7603082bc8037 0xf6426282ed0e6d) (w 0x6c2058089003e 0x5a00dc0170006 0x5cc0ae401f8366 0x131438d80b6805b)) (q (w 0x102c0c083d907c2 0x5c001801b013e 0xb608c802c8037 0x1d54016817507dd) (w 0xc08c801f02ba 0x7740d9401f802e 0x7c24a402d802e 0x24c01b84c2803f))))) (q (q (q (q (w 0x7e00f8755095e 0x1c7a019c1870145 0x5c0e98119001e 0xd63158016801f) (w 0xaec23c829b04a1 0x87413084c50b52 0xa440a1403f85da 0x181c01f804181b6)) (q (w 0x5c01a82c105a2 0x3c25184950126 0x10e1608034801f 0xb3c168801d019d) (w 0x5b4213401d802e 0x156409781b90852 0xe4140835b098a 0xc0414183f70512))) (q (q (w 0x10c130801d097e 0x1b4c23c82d105e2 0x9a42048093030e 0x10400b80350c0e) (w 0x12bc24a803505a2 0x5c001800f005a 0x1c7a007c01f0036 0xda00dc017039e)) (q (w 0x784007401d8126 0x6e086801a801f 0x154122804b09d1 0x5c00d8133022e) (w 0xbc0bf401b8332 0x4cc34d82df0632 0x6c09284a3003f 0x25402a401b824a)))) (q (q (q (w 0x5c00380170016 0xcc24a40078332 0x49400d81dd000e 0x1e00b8003001e) (w 0x7200dc083002d 0x12bc2618495058e 0x7600b80030036 0x15416f80490155)) (q (w 0x66400b869b022e 0x49400b80030946 0xce0c280a2805b 0x128c34d82df0c8e) (w 0xb409280170006 0x5242ee800f000e 0x5a003c00f003a 0x49400385eb00a6))) (q (q (w 0x1c0d4801d801e 0x177c08e402d801e 0x4cc16686790c0e 0xc003801d005a) (w 0x1e0078125002e 0x1c0c0800f01e1 0x125413f84a2800f 0x5dc07f8233036e)) (q (w 0x1c01080170002 0x763968016801f 0x1c00e8703001d 0x60407080e4801f) (w 0x3e00b8003001e 0x34016c67d002d 0xc003872d006b 0x37c0014037802e)))))) (q (q (q (q (q (w 0x7c0784039802e 0xc0928021005a 0x2426283d9002e 0x1e003800f006e) (w 0x3e0ba805b0075 0x7e094817b00bd 0x5cc1aa818b0d05 0x5c00180070222)) (q (w 0x600b8001006f 0x21a01dc4f703ed 0x1002020c143005e 0xec262404985ee) (w 0x91c11b83610092 0x62c1fb80ed024e 0x6c380803d0312 0x1c07181cf0b56))) (q (q (w 0xdc00b80030222 0x44400380ee8077 0x178201ec0170006 0x91c170823701ee) (w 0x57c00280bf0062 0x1c17b80410caa 0x401b82750076 0x1a0c093800f056a)) (q (w 0x5c0018111007a 0x601e8073009a 0x18ac00782c107dd 0xdc13a80010282) (w 0x5c00180070222 0x5cc023800a8003 0x71a002c0170006 0x254002800f84ea)))) (q (q (q (w 0xc02a85ab0036 0x3340564005802e 0x12c17080110192 0x31c13786cb0256) (w 0x17c41048695054e 0x18840ba829906ae 0x3417b80170006 0x7a007c00f000e)) (q (w 0x5c001800706ae 0xd0c03c82e08023 0x6e003810700ba 0xde4154819f0985) (w 0xb041808025050a 0xb84036807100ae 0xb8c0038107002e 0xcc00c401f8eae))) (q (q (w 0x41c014801f0682 0x56c1a88007013e 0x8f4124801b0d1a 0x1b6c203810106b6) (w 0x12fc1f2875705c6 0x5cc023800b0022 0x5c001800f06aa 0x1410c8007013e)) (q (w 0xca40c7401b8002 0x1241d584bb0986 0xfec1a08058803f 0x7c25f4025800e) (w 0xb8401280110002 0x1fc07c80d9020e 0x5cc023800b0176 0xc0078355000e))))) (q (q (q (q (w 0x6c00282f7002e 0x128c39284c2801f 0x1424a84af098a 0x4f2002c1e1001e) (w 0x4fc168860706b6 0x5c0ed8007002e 0xa0c2a18388801f 0x128c1ac83010406)) (q (w 0xb0430381a9095e 0x1400784c5002e 0xac00b400f8002 0x1400781a90023) (w 0x40a281e10002 0x2c04a81548003 0x1c0898165036a 0x1caa002c0170006))) (q (q (w 0x63418083270506 0x12bc24a84c3037a 0x1c205875500fa 0x400280170006) (w 0x125412781a2801f 0x3c0098185000a 0x140e18001007a 0x1c0cb400f8002)) (q (w 0x8a009c0170006 0x4c013840b000e 0x3e0008007001e 0xc2c15d809d078d) (w 0x93c16380930566 0x1c25784c3092a 0x1400780170006 0x7940d340138002)))) (q (q (q (w 0x6bc00881488037 0x3c00380170582 0x181c0d640118026 0x5c0018011007e) (w 0x1424a80930026 0x3c003801b0002 0xb6402840058026 0x131405881fb0756)) (q (w 0x1d403981070aee 0x31400a80b903fe 0x144432d800b04aa 0x4440b983550a4a) (w 0x1404f80c104ea 0x5c0018001000e 0x41c1858018801f 0x149400580c501aa))) (q (q (w 0x304007817306aa 0x4002809f04ea 0x600b8003000e 0xb40004005806a) (w 0x1400483988017 0x400b8003003a 0x240218680801f 0x740078045001a)) (q (w 0x3600080170006 0x1400080fb002d 0x17f413b80ae800b 0x31c07985ef010a) (w 0x191c025809b0332 0x14442ed810f023e 0x1a340698171005e 0x840038133012e))))))) (q (w 0x5c00180010012 0x10ca001c0050016 0x3400184bd03ca 0x40028009098a) (w 0x10072 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h31 h39 h59 h64 h84 h86 h90 h95 h109 h111 h123 h125 h128 h143
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u97 := (R (R Z4080 u39 39) u103 103)
  have u43 := (R (R (R Z4103 u39 39) u103 103) u107 107)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have good : Claims4 f s2082668 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1503,(R (R Z3224 u125 125) u128 128),(R u1 Z9 1)⟩,⟨Z498,Z1955,Z3959,Z498⟩,⟨(R (R Z825 u79 79) u112 112),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨(R u84 Z1227 84),(R (R Z2884 u64 64) u184 184),(R u84 Z1227 84),(R u84 Z1227 84)⟩⟩,⟨⟨(R Z189 u66 66),Z1606,Z3632,(R Z189 u66 66)⟩,⟨Z596,(R (R Z2089 u33 33) u45 45),Z4050,Z596⟩,⟨(R u84 (R u82 Z1000 82) 84),(R Z2643 u119 119),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1341,Z2958,Z1341,Z1341⟩⟩,⟨⟨(R u15 Z308 15),(R u43 Z1755 43),Z3848,(R u15 Z308 15)⟩,⟨(R u109 Z654 109),Z2223,(R (R Z4111 u39 39) u103 103),(R u109 Z654 109)⟩,⟨(R u18 Z1083 18),Z2732,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1406,Z3071,Z1406,Z1406⟩⟩,⟨⟨Z401,(R u109 Z1886 109),Z3918,Z401⟩,⟨(R u15 Z778 15),(R (R u109 Z2327 109) u125 125),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1182,(R (R Z2802 u86 86) u114 114),Z1182,Z1182⟩,⟨Z1456,(R u63 Z3137 63),Z1456,Z1456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1513,(R u63 Z3238 63),(R u65 Z28 65)⟩,⟨(R u15 Z518 15),(R u48 Z2028 48),(R (R Z4022 u39 39) u103 103),(R u15 Z518 15)⟩,⟨Z917,Z2525,Z917,Z917⟩,⟨(R Z1259 u17 17),(R (R Z2909 u119 119) u128 128),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1631 u31 31) u64 64) u160 160),Z3641,(R u65 Z231 65)⟩,⟨Z610,(R u34 Z2122 34),Z4062,Z610⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2652,(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1370,(R (R Z2964 u123 123) u125 125),Z1370,Z1370⟩⟩,⟨⟨Z332,Z1799,Z3896,Z332⟩,⟨Z700,(R u48 (R u43 Z2230 43) 48),Z4154,Z700⟩,⟨Z1130,(R (R Z2747 u119 119) u125 125),Z1130,Z1130⟩,⟨(R u84 Z1425 84),(R (R (R Z3096 u59 59) u64 64) u188 188),(R u84 Z1425 84),(R u84 Z1425 84)⟩⟩,⟨⟨(R u1 Z423 1),Z1905,(R (R Z3928 u39 39) u103 103),(R u1 Z423 1)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u48 Z2343 48),(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨Z1192,(R u63 Z2811 63),Z1192,Z1192⟩,⟨(R (R Z1471 u31 31) u157 157),Z3185,(R (R Z1471 u31 31) u157 157),(R (R Z1471 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1529,Z3488,(R u65 Z125 65)⟩,⟨(R u43 (R u15 Z530 15) 43),Z2056,Z4034,(R u43 (R u15 Z530 15) 43)⟩,⟨(R u84 Z950 84),Z2594,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1280,Z2918,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1656 u95 95) u128 128),Z3703,(R u65 Z239 65)⟩,⟨Z617,(R u98 Z2154 98),Z4074,Z617⟩,⟨Z1063,(R u84 Z2680 84),Z1063,Z1063⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2990 u50 50),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z369,(R u98 Z1826 98),Z3903,Z369⟩,⟨Z713,Z2269,Z4161,Z713⟩,⟨(R (R Z1153 u31 31) u151 151),Z2753,(R (R Z1153 u31 31) u151 151),(R (R Z1153 u31 31) u151 151)⟩,⟨(R u84 Z1429 84),(R (R Z3119 u123 123) u128 128),(R u84 Z1429 84),(R u84 Z1429 84)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1936 98),Z3939,(R u65 Z443 65)⟩,⟨Z791,(R u109 Z2362 109),Z791,Z791⟩,⟨(R u84 Z1213 84),(R u63 Z2824 63),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1490,(R (R Z3199 u64 64) u190 190),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1547 u86 86) u90 90),Z3496,(R u65 Z129 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R (R Z2062 u103 103) u112 112),Z4046,(R (R Z560 u79 79) u107 107)⟩,⟨Z961,(R (R Z2616 u59 59) u179 179),Z961,Z961⟩,⟨(R u18 Z1290 18),(R (R Z2934 u59 59) u185 185),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z288,(R u98 Z1736 98),Z3799,Z288⟩,⟨Z650,(R u98 Z2163 98),Z4078,Z650⟩,⟨(R (R Z1070 u81 81) u86 86),(R u84 Z2692 84),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z1395,Z3003,Z1395,Z1395⟩⟩,⟨⟨Z388,(R u98 Z1837 98),Z3914,Z388⟩,⟨Z720,(R u111 (R u109 Z2306 109) 111),Z4165,Z720⟩,⟨(R (R Z1177 u95 95) u119 119),Z2782,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1439,(R u63 Z3125 63),Z1439,Z1439⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1943 98),(R (R Z3949 u39 39) u103 103),(R u65 Z450 65)⟩,⟨Z814,Z2375,Z814,Z814⟩,⟨Z1217,Z2878,Z1217,Z1217⟩,⟨(R (R Z1499 u95 95) u125 125),Z3220,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1504,(R (R Z3225 u125 125) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R (R Z509 u66 66) u90 90),Z2011,Z3960,(R (R Z509 u66 66) u90 90)⟩,⟨(R (R Z826 u79 79) u112 112),Z2488,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,⟨(R Z1232 u86 86),Z2897,(R Z1232 u86 86),(R Z1232 u86 86)⟩⟩,⟨⟨(R u65 Z221 65),Z1617,Z3633,(R u65 Z221 65)⟩,⟨Z598,(R u109 Z2096 109),(R (R Z4053 u39 39) u103 103),Z598⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2645 u119 119) u123 123),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R Z2959 u123 123) u125 125),(R (R (R Z1364 u31 31) u59 59) u155 155),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z1769 u33 33) u39 39),Z3866,(R u15 Z314 15)⟩,⟨(R u109 Z663 109),(R u48 (R u43 Z2224 43) 48),(R (R Z4112 u39 39) u103 103),(R u109 Z663 109)⟩,⟨(R u18 Z1089 18),Z2733,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1407,(R (R (R Z3092 u59 59) u64 64) u188 188),Z1407,Z1407⟩⟩,⟨⟨Z402,Z1888,Z3923,Z402⟩,⟨(R u15 Z780 15),Z2329,(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1184,(R (R Z2804 u86 86) u114 114),Z1184,Z1184⟩,⟨(R (R Z1468 u31 31) u157 157),(R u63 Z3139 63),(R (R Z1468 u31 31) u157 157),(R (R Z1468 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1514,(R (R (R u63 (R (R (R Z3247 u31 31) u47 47) u59 59) 63) u64 64) u191 191),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u43 (R u15 Z519 15) 43),(R u48 Z2029 48),Z4028,(R u43 (R u15 Z519 15) 43)⟩,⟨Z935,(R (R (R Z2537 u81 81) u97 97) u114 114),Z935,Z935⟩,⟨Z1273,(R (R Z2910 u119 119) u128 128),Z1273,Z1273⟩⟩,⟨⟨(R u65 Z232 65),Z1646,Z3642,(R u65 Z232 65)⟩,⟨Z612,(R u34 Z2131 34),Z4063,Z612⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2670 u20 20) u50 50),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1375,Z2965,Z1375,Z1375⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 Z1800 34),Z3900,(R (R Z348 u79 79) u103 103)⟩,⟨Z701,(R u43 Z2233 43),Z4158,Z701⟩,⟨Z1133,(R (R Z2748 u119 119) u125 125),Z1133,Z1133⟩,⟨Z1426,Z3111,Z1426,Z1426⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1917 34),Z3935,(R u1 Z426 1)⟩,⟨(R u15 Z785 15),(R u48 Z2344 48),(R u15 Z785 15),(R u15 Z785 15)⟩,⟨Z1196,(R u63 Z2815 63),Z1196,Z1196⟩,⟨Z1478,Z3186,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1530,Z3489,(R u65 Z126 65)⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z2058 u103 103) u112 112),Z4035,(R u43 (R u15 Z531 15) 43)⟩,⟨(R u84 Z951 84),Z2604,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z1282 u81 81) u90 90),Z2919,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z244,(R (R Z1657 u95 95) u128 128),Z3756,Z244⟩,⟨(R u15 Z621 15),(R u98 Z2157 98),Z4075,(R u15 Z621 15)⟩,⟨Z1064,(R u84 Z2682 84),Z1064,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),Z2992,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z377 u136 136),(R u98 Z1827 98),(R (R Z3906 u39 39) u103 103),(R Z377 u136 136)⟩,⟨Z714,(R (R Z2270 u107 107) u112 112),Z4162,Z714⟩,⟨(R (R Z1154 u31 31) u151 151),Z2755,(R (R Z1154 u31 31) u151 151),(R (R Z1154 u31 31) u151 151)⟩,⟨Z1430,(R (R Z3120 u123 123) u128 128),Z1430,Z1430⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1937 98),Z3944,(R u65 Z446 65)⟩,⟨(R u48 Z792 48),(R u109 Z2363 109),(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R u84 Z1214 84),Z2859,(R u84 Z1214 84),(R u84 Z1214 84)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3200 u64 64) u190 190),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1548 u86 86) u90 90),Z3553,(R u65 Z130 65)⟩,⟨(R (R Z564 u79 79) u107 107),Z2064,Z4047,(R (R Z564 u79 79) u107 107)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z2620 u59 59) u179 179),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u18 Z1297 18),Z2946,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 Z1739 98),Z3800,(R (R Z296 u66 66) u86 86)⟩,⟨(R u109 Z651 109),(R (R (R (R u43 Z2193 43) u47 47) u59 59) u171 171),(R (R Z4108 u39 39) u103 103),(R u109 Z651 109)⟩,⟨(R (R Z1071 u81 81) u86 86),(R u84 Z2693 84),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z1400,(R (R Z3015 u90 90) u114 114),Z1400,Z1400⟩⟩,⟨⟨Z393,(R u98 Z1839 98),Z3915,Z393⟩,⟨Z721,(R u111 (R u109 Z2313 109) 111),Z4166,Z721⟩,⟨(R (R Z1179 u95 95) u119 119),Z2787,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u84 Z1440 84),(R u63 Z3126 63),(R u84 Z1440 84),(R u84 Z1440 84)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1944 98),Z3956,(R u65 Z452 65)⟩,⟨Z815,(R u48 Z2446 48),Z815,Z815⟩,⟨Z1218,(R (R Z2880 u64 64) u184 184),Z1218,Z1218⟩,⟨Z1500,Z3221,Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1510,(R (R Z3226 u125 125) u128 128),(R u65 Z24 65)⟩,⟨(R (R Z510 u66 66) u90 90),(R u48 Z2025 48),Z4017,(R (R Z510 u66 66) u90 90)⟩,⟨(R (R Z827 u79 79) u112 112),Z2499,(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨Z1235,(R (R Z2906 u119 119) u128 128),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1629 u31 31) u64 64) u160 160),Z3637,(R u65 Z226 65)⟩,⟨Z600,(R u109 Z2109 109),Z4060,Z600⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2646 u119 119) u123 123),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2960 u123 123) u125 125),(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R u15 Z317 15),Z1782,Z3868,(R u15 Z317 15)⟩,⟨(R u109 Z664 109),(R u48 (R u43 Z2228 43) 48),(R (R Z4113 u39 39) u103 103),(R u109 Z664 109)⟩,⟨(R u18 Z1093 18),Z2736,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1413,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1413,Z1413⟩⟩,⟨⟨Z403,(R u109 Z1898 109),Z3924,Z403⟩,⟨(R u48 (R u15 Z781 15) 48),(R u48 Z2341 48),(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨Z1190,(R (R Z2805 u86 86) u114 114),Z1190,Z1190⟩,⟨(R (R Z1469 u31 31) u157 157),Z3177,(R (R Z1469 u31 31) u157 157),(R (R Z1469 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1515,Z3325,(R u1 Z104 1)⟩,⟨(R u43 Z522 43),(R u48 Z2031 48),Z4030,(R u43 Z522 43)⟩,⟨(R u84 Z948 84),(R (R (R Z2538 u81 81) u97 97) u114 114),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1274,(R Z2911 u128 128),Z1274,Z1274⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1654 u95 95) u128 128),Z3644,(R u65 Z233 65)⟩,⟨Z614,(R u98 Z2145 98),Z4064,Z614⟩,⟨(R u84 Z1021 84),(R (R Z2673 u20 20) u50 50),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1381,Z2966,Z1381,Z1381⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R u34 Z1802 34),Z3901,(R (R Z350 u79 79) u103 103)⟩,⟨Z703,(R u48 Z2242 48),Z4159,Z703⟩,⟨Z1136,(R (R Z2750 u119 119) u125 125),Z1136,Z1136⟩,⟨Z1427,Z3117,Z1427,Z1427⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z1923 34),Z3936,(R u65 Z437 65)⟩,⟨(R u48 (R u15 Z786 15) 48),(R u48 Z2345 48),(R u48 (R u15 Z786 15) 48),(R u48 (R u15 Z786 15) 48)⟩,⟨Z1197,(R u63 Z2817 63),Z1197,Z1197⟩,⟨Z1479,Z3187,Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1536,Z3493,(R u65 Z127 65)⟩,⟨Z541,(R (R Z2059 u103 103) u112 112),(R (R Z4038 u39 39) u103 103),Z541⟩,⟨(R u84 Z952 84),Z2606,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2922,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z275,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3765,Z275⟩,⟨(R u15 Z630 15),(R u98 Z2160 98),Z4076,(R u15 Z630 15)⟩,⟨Z1065,Z2690,Z1065,Z1065⟩,⟨(R (R Z1393 u95 95) u123 123),Z2994,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R Z378 u136 136),(R u98 Z1828 98),Z3912,(R Z378 u136 136)⟩,⟨Z716,(R (R Z2271 u107 107) u112 112),Z4163,Z716⟩,⟨(R (R Z1155 u31 31) u151 151),(R Z2776 u50 50),(R (R Z1155 u31 31) u151 151),(R (R Z1155 u31 31) u151 151)⟩,⟨(R u84 Z1437 84),(R (R Z3122 u123 123) u128 128),(R u84 Z1437 84),(R u84 Z1437 84)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1938 98),Z3945,(R u65 Z447 65)⟩,⟨(R u48 Z793 48),(R u109 Z2364 109),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R u84 Z1215 84),Z2869,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3201 u64 64) u190 190),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨Z172,(R (R Z1551 u86 86) u90 90),Z3582,Z172⟩,⟨Z565,(R u43 Z2067 43),Z4048,Z565⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2641 u119 119) u123 123),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u18 Z1299 18),Z2947,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3816,(R (R Z298 u66 66) u86 86)⟩,⟨Z652,(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),(R (R Z4109 u39 39) u103 103),Z652⟩,⟨(R (R Z1072 u81 81) u86 86),Z2700,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z1401,(R (R Z3016 u90 90) u114 114),Z1401,Z1401⟩⟩,⟨⟨Z399,(R u98 Z1840 98),Z3916,Z399⟩,⟨Z722,(R u111 (R u109 Z2315 109) 111),Z4167,Z722⟩,⟨(R (R Z1180 u95 95) u119 119),Z2793,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1447,(R u63 Z3128 63),Z1447,Z1447⟩⟩,⟨⟨Z472,(R u98 Z1948 98),Z3957,Z472⟩,⟨Z817,(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),Z817,Z817⟩,⟨(R u84 Z1225 84),(R (R Z2881 u64 64) u184 184),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1501,Z3222,Z1501,Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1512,(R (R Z3227 u125 125) u128 128),(R u65 Z25 65)⟩,⟨Z512,(R u48 Z2026 48),Z4019,Z512⟩,⟨(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R Z2513 u17 17) u33 33) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50),(R (R (R u18 (R (R Z900 u2 2) u17 17) 18) u20 20) u50 50)⟩,⟨Z1248,(R (R Z2907 u119 119) u128 128),Z1248,Z1248⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z1630 u31 31) u64 64) u160 160),Z3639,(R u65 Z227 65)⟩,⟨Z604,(R (R Z2114 u97 97) u107 107),Z4061,Z604⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2647,(R u84 (R u82 Z1009 82) 84),(R u84 (R u82 Z1009 82) 84)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2961 u123 123) u125 125),(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z329,(R (R (R Z1794 u97 97) u103 103) u107 107),Z3895,Z329⟩,⟨(R Z692 u142 142),(R u48 (R u43 Z2229 43) 48),Z4153,(R Z692 u142 142)⟩,⟨Z1129,Z2745,Z1129,Z1129⟩,⟨(R Z1418 u20 20),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z1418 u20 20),(R Z1418 u20 20)⟩⟩,⟨⟨Z404,(R (R Z1901 u97 97) u103 103),Z3925,Z404⟩,⟨(R u15 Z783 15),(R u48 Z2342 48),(R u15 Z783 15),(R u15 Z783 15)⟩,⟨Z1191,(R u63 Z2808 63),Z1191,Z1191⟩,⟨(R (R Z1470 u31 31) u157 157),Z3184,(R (R Z1470 u31 31) u157 157),(R (R Z1470 u31 31) u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1516,Z3328,(R u65 Z116 65)⟩,⟨(R u43 (R u15 Z525 15) 43),Z2053,Z4032,(R u43 (R u15 Z525 15) 43)⟩,⟨(R u84 Z949 84),(R (R (R Z2539 u81 81) u97 97) u114 114),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1277,Z2912,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1655 u95 95) u128 128),Z3697,(R u65 Z237 65)⟩,⟨Z615,(R u98 Z2151 98),(R (R Z4067 u39 39) u103 103),Z615⟩,⟨Z1023,Z2678,Z1023,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2989 u50 50),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R u34 Z1814 34),Z3902,(R (R Z351 u79 79) u103 103)⟩,⟨Z705,Z2265,Z4160,Z705⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2752 u119 119) u125 125),(R (R Z1151 u31 31) u151 151),(R (R Z1151 u31 31) u151 151)⟩,⟨(R u84 Z1428 84),(R (R Z3118 u123 123) u128 128),(R u84 Z1428 84),(R u84 Z1428 84)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1932 98),Z3938,(R u65 Z440 65)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u109 Z2361 109),(R u48 (R u15 Z787 15) 48),(R u48 (R u15 Z787 15) 48)⟩,⟨Z1202,(R u63 Z2821 63),Z1202,Z1202⟩,⟨Z1481,Z3196,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1542,Z3495,(R u65 Z128 65)⟩,⟨Z546,(R (R Z2061 u103 103) u112 112),Z4045,Z546⟩,⟨Z960,Z2613,Z960,Z960⟩,⟨(R (R Z1286 u81 81) u90 90),Z2931,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z282,(R u98 Z1735 98),Z3794,Z282⟩,⟨(R u15 Z632 15),(R u98 Z2161 98),Z4077,(R u15 Z632 15)⟩,⟨Z1069,(R u84 Z2691 84),Z1069,Z1069⟩,⟨Z1394,Z2997,Z1394,Z1394⟩⟩,⟨⟨Z384,(R u98 Z1836 98),Z3913,Z384⟩,⟨Z719,(R u111 (R u109 Z2303 109) 111),Z4164,Z719⟩,⟨(R Z1176 u95 95),Z2781,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u84 Z1438 84),(R Z3123 u128 128),(R u84 Z1438 84),(R u84 Z1438 84)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1942 98),Z3946,(R u65 Z449 65)⟩,⟨(R u48 Z796 48),(R u109 Z2365 109),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1216,Z2875,Z1216,Z1216⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3203 u64 64) u190 190),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z1552 u86 86) u90 90),Z3585,(R u84 Z184 84)⟩,⟨Z595,(R u43 Z2068 43),Z4049,Z595⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2642 u119 119) u123 123),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u18 Z1303 18),Z2948,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z300,Z1746,Z3823,Z300⟩,⟨(R u109 Z653 109),(R (R (R (R u43 Z2196 43) u47 47) u59 59) u171 171),(R (R Z4110 u39 39) u103 103),(R u109 Z653 109)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z2726 u181 181),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z1404,(R (R Z3017 u90 90) u114 114),Z1404,Z1404⟩⟩,⟨⟨Z400,Z1852,Z3917,Z400⟩,⟨Z777,(R u111 (R u109 Z2317 109) 111),Z777,Z777⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2801 u86 86) u114 114),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1454,(R u63 Z3135 63),Z1454,Z1454⟩⟩,⟨⟨Z486,(R u98 Z1950 98),Z3958,Z486⟩,⟨Z820,(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),Z820,Z820⟩,⟨(R u84 Z1226 84),(R (R Z2883 u64 64) u184 184),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1502,Z3223,Z1502,Z1502⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
