import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2546965 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16643981347) (lf 90119) (lf 90119)) (lf 11879686285) (lf 63227623530515) (lf 16980549853)) (node (node (lf 81605370723237347941498886) (lf 14362165334) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 4094074901) (lf 16711885001) (lf 3359031)) (node (lf 1269787) (lf 11658900734476825231388) (lf 1612345848116068390) (lf 3342701)) (node (lf 1876149) (lf 7047159881) (lf 132506990739632) (lf 827416))) (node (node (node (lf 4765048839) (lf 12483739702) (lf 4765048839) (lf 4765048839)) (lf 97318524477583) (lf 981902380739747986) (lf 3187075)) (node (node (lf 720655664502898824) (lf 1876074) (lf 720655664502898824) (lf 720655664502898824)) (lf 30239992635415) (lf 68725718605909) (lf 3227973)) (node (lf 981886983751221386) (lf 3825606689) (lf 108807456308923179341512744) (lf 3424633)) (node (lf 100617059360903) (lf 113813212455051) (lf 68727597867123) (lf 117658213859356))) (node (node (node (lf 5033287691) (lf 14631256154) (lf 5033287691) (lf 5033287691)) (lf 7583703057) (lf 52232775721043) (lf 3490073)) (node (node (lf 14161207443) (lf 16643981418) (lf 14161207443) (lf 14161207443)) (lf 3825655861) (lf 6376087631) (lf 3359063)) (node (lf 86441664369572064459407374) (lf 1745101) (lf 59930565173291) (lf 3506559)) (node (lf 11342766217) (lf 15906611405) (lf 9298262528114529304756) (lf 13825064990))) (node (node (node (lf 112709673787531) (lf 16643981379) (lf 112709673787531) (lf 112709673787531)) (lf 11289920812058490978322) (lf 118761685827734) (lf 3326245)) (node (lf 47830836371475) (lf 1116994424628740264) (lf 133056209641634) (lf 3359079)) (node (lf 417827) (lf 113812943986823) (lf 110016824881924623227781164) (lf 9664544784)) (node (lf 837765199746654370) (lf 13893189774) (lf 2072819) (lf 13825064995)))) (node (node (node (node (lf 1335431) (lf 12483674158) (lf 1335431) (lf 1335431)) (lf 8707709976289488486540) (lf 63228026183699) (lf 1139544861982818492)) (node (node (lf 113809185431687) (lf 138552827412566) (lf 113809185431687) (lf 113809185431687)) (lf 16443154611) (lf 51133398278171) (lf 3522871)) (node (lf 50029859659795) (lf 139100905971869) (lf 127558852821158) (lf 3457393)) (node (lf 56628540153895) (lf 15638143177) (lf 1990771) (lf 16107044888))) (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 96768768688270) (lf 6241820755) (lf 3285391)) (node (node (lf 1812111379) (lf 16242221170) (lf 1812111379) (lf 1812111379)) (lf 11437260579116744491030) (lf 14832853197) (lf 3211591)) (node (lf 6936696433977169445004) (lf 11806492702015303843872) (lf 132506789404873) (lf 3187075)) (node (lf 6715398561535624495238) (lf 119860459298954) (lf 68727329415221) (lf 126454307012636))) (node (node (node (lf 9597722763) (lf 1523818) (lf 9597722763) (lf 9597722763)) (lf 132503030849705) (lf 52232641470535) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8120639543) (lf 6375989279) (lf 3490135)) (node (lf 2214846493) (lf 1630279) (lf 1630362445917470762) (lf 9663922192)) (node (lf 15637815465) (lf 1695823) (lf 13872528070710125199448) (lf 1875998))) (node (node (node (lf 918828892453707914) (lf 13825253454) (lf 918828892453707914) (lf 918828892453707914)) (lf 102816485367955) (lf 48934106603545) (lf 3162411)) (node (lf 47832447049751) (lf 12685107371) (lf 958565) (lf 3506535)) (node (lf 1466531) (lf 118211393151111) (lf 1135039063399366828) (lf 138548129792016)) (node (lf 3288703019) (lf 44535523155985) (lf 1990843) (lf 14630469667)))) (node (node (node (node (lf 89070240874630) (lf 11677769774) (lf 89070240874630) (lf 89070240874630)) (lf 26941189316623) (lf 120410953392339) (lf 210015311609918)) (node (node (lf 783705509597364358) (lf 14630600794) (lf 783705509597364358) (lf 783705509597364358)) (lf 12685058197) (lf 12765570287955624935450) (lf 3408193)) (node (lf 102814874558611) (lf 516151) (lf 1908841) (lf 3424627)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 1666395641519816754) (lf 10469228572))) (node (node (node (lf 13355901063) (lf 12214681654) (lf 13355901063) (lf 13355901063)) (lf 3288719405) (lf 14564368595) (lf 3449251)) (node (node (lf 3422773267) (lf 16913309820) (lf 3422773267) (lf 3422773267)) (lf 100617327796375) (lf 14832803997) (lf 3359055)) (node (lf 18144022454295) (lf 614467) (lf 136905372803273) (lf 3416479)) (node (lf 3825541159) (lf 7315497035) (lf 139104933028083) (lf 136349911810076))) (node (node (node (lf 11476787339) (lf 16912957564) (lf 11476787339) (lf 11476787339)) (lf 797232803100295312) (lf 12617996333166656798742) (lf 3473695)) (node (lf 1237015) (lf 8120639541) (lf 1802400) (lf 3473755)) (node (lf 18143888220177) (lf 47834057990151) (lf 68727060930667) (lf 100065222246416)) (node (lf 1400875) (lf 43435743043599) (lf 136905641238745) (lf 16241279006))) (node (node (node (lf 25840603766799) (lf 131955220676686) (lf 25840603766799) (lf 25840603766799)) (lf 8929043885775664726162) (lf 66526426865689) (lf 3359023)) (node (lf 118209782145159) (lf 12550758555) (lf 2007269) (lf 3228009)) (node (lf 1384611) (lf 1035941177416278150) (lf 62129722695729) (lf 1335320)) (node (lf 4094042157) (lf 62127843418129) (lf 68727329366109) (lf 15435874339)))) (node (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 11142112670088899641358) (lf 133605361377491) (lf 8658034801)) (node (node (lf 44533509398543) (lf 138553095848026) (lf 44533509398543) (lf 44533509398543)) (lf 1499191) (lf 14832853195) (lf 3522881)) (node (lf 120409073885339) (lf 4228309023) (lf 66527500755017) (lf 3342709)) (node (lf 96218610196615) (lf 50033081278475) (lf 16309182643) (lf 100066027552796))) (node (node (node (lf 109962438189190) (lf 138550679928886) (lf 109962438189190) (lf 109962438189190)) (lf 3288702993) (lf 16443449557) (lf 3383707)) (node (node (lf 12013707411) (lf 136354877866086) (lf 12013707411) (lf 12013707411)) (lf 828762948696850582) (lf 139103053717661) (lf 3211601)) (node (lf 86440483642843358226989070) (lf 11953940565911115726914) (lf 8855486620552901755048) (lf 3383707)) (node (lf 7046832169) (lf 7315628109) (lf 139104933028021) (lf 11677319198))) (node (node (node (lf 13624500363) (lf 15435874371) (lf 13624500363) (lf 13624500363)) (lf 63225610018867) (lf 119311441649815) (lf 3195173)) (node (lf 30238650343447) (lf 136901614297269) (lf 63229100089443) (lf 3514795)) (node (lf 10805813393) (lf 98531217785703672605851654) (lf 68726792478765) (lf 119856431841296)) (node (lf 10994736873683535806474) (lf 12322848423038629232654) (lf 136905574121688) (lf 12214255651))) (node (node (node (lf 43432789794827) (lf 119861129461846) (lf 43432789794827) (lf 43432789794827)) (lf 4094074931) (lf 14564384969) (lf 3162419)) (node (lf 117659959222406) (lf 8389107765) (lf 57731273252903) (lf 3391851)) (node (lf 1482921) (lf 5973286983) (lf 13577380161132188794928) (lf 548888)) (node (lf 12684992683) (lf 1728595) (lf 14020102025498824900668) (lf 16107044899))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15906250925) (lf 63228026216531) (lf 16980484317)) (node (node (lf 96216999387275) (lf 131955757547606) (lf 96216999387275) (lf 96216999387275)) (lf 7852236853) (lf 1117012018962530504) (lf 3424567)) (node (lf 17044376608787) (lf 103916399665309) (lf 1612345298024710182) (lf 3285391)) (node (lf 1026919682631073954) (lf 14564270279) (lf 16175169712) (lf 1875992))) (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 1089988771796639890) (lf 3195139)) (node (node (lf 792713258540826760) (lf 16107044965) (lf 792713258540826760) (lf 792713258540826760)) (lf 11437260579666835947558) (lf 68725718605901) (lf 3293509)) (node (lf 1286173) (lf 11806195463340117327904) (lf 108807751456828358694338600) (lf 3449251)) (node (lf 127005875364007) (lf 120410416439435) (lf 66528306159701) (lf 119857237147676))) (node (node (node (lf 2885902347) (lf 1523813) (lf 2885902347) (lf 2885902347)) (lf 97318524526737) (lf 48934106587159) (lf 3522841)) (node (node (lf 12013756563) (lf 16912449642) (lf 12013756563) (lf 12013756563)) (lf 66524279136309) (lf 6376087583) (lf 3408215)) (node (lf 1318945) (lf 1876173) (lf 59930564976683) (lf 3539327)) (node (lf 15637749927) (lf 14832738445) (lf 9298276040562678857908) (lf 14362001438))) (node (node (node (lf 112710479093899) (lf 16912449603) (lf 112710479093899) (lf 112710479093899)) (lf 102816619602099) (lf 118211594469526) (lf 3162407)) (node (lf 47832446984211) (lf 136351858475176) (lf 827491) (lf 3408231)) (node (lf 811043) (lf 127008023060679) (lf 139104396091597) (lf 131951059927056)) (node (lf 783720904639398026) (lf 13893157006) (lf 2072795) (lf 13825761358)))) (node (node (node (node (lf 1204363) (lf 113261375242286) (lf 1204363) (lf 1204363)) (lf 1433647) (lf 102157552558725185994768402) (lf 1056863)) (node (node (lf 113811198713999) (lf 14630559834) (lf 113811198713999) (lf 113811198713999)) (lf 12685090997) (lf 50033349713947) (lf 3277117)) (node (lf 50029859659787) (lf 139100905906333) (lf 1044962122311188646) (lf 3482023)) (node (lf 56628540203047) (lf 14564270217) (lf 64329148555347) (lf 16241279000))) (node (node (node (lf 11208351879) (lf 12214640694) (lf 11208351879) (lf 11208351879)) (lf 96768768655502) (lf 7852433491) (lf 3293443)) (node (node (lf 1812127763) (lf 16643981413) (lf 1812127763) (lf 1812127763)) (lf 101717107957927) (lf 16980353243) (lf 3293511)) (node (lf 8117414157133615939732) (lf 11806492702015035408416) (lf 132506789404841) (lf 3219847)) (node (lf 8486285992611741450374) (lf 1679437) (lf 68727597867093) (lf 10469851164))) (node (node (node (lf 11476770955) (lf 16107651184) (lf 11476770955) (lf 11476770955)) (lf 132503030849681) (lf 47834326425623) (lf 3359007)) (node (node (lf 99516339626131) (lf 136355683172466) (lf 99516339626131) (lf 99516339626131)) (lf 66524279136297) (lf 14832836769) (lf 3539287)) (node (lf 18144022437905) (lf 47834058006599) (lf 1630362445917274154) (lf 9663963152)) (node (lf 12416524425) (lf 44535523139655) (lf 13872528070710125199416) (lf 15435874334))) (node (node (node (lf 1171471) (lf 15369617486) (lf 1171471) (lf 1171471)) (lf 102816619585683) (lf 66526426882121) (lf 3244331)) (node (lf 47832446984199) (lf 12685107355) (lf 1876195) (lf 3539303)) (node (lf 1859747) (lf 127007486173319) (lf 1135037413527748780) (lf 10469212184)) (node (lf 4094009387) (lf 62127843434569) (lf 1794235) (lf 14631067738)))) (node (node (node (node (lf 1105927) (lf 15369355310) (lf 1105927) (lf 1105927)) (lf 25841409253391) (lf 133605092925651) (lf 8658067577)) (node (node (lf 927820697673220230) (lf 131956025983066) (lf 927820697673220230) (lf 927820697673220230)) (lf 16443220149) (lf 12765570287405265141786) (lf 3440961)) (node (lf 120407060603027) (lf 516143) (lf 66528037642343) (lf 3473779)) (node (lf 88859811084653856798556166) (lf 50033081294923) (lf 1666395641519685682) (lf 10469269532))) (node (node (node (lf 13356032135) (lf 131953610063926) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 14832804051) (lf 3482023)) (node (node (lf 5570256915) (lf 15435907174) (lf 5570256915) (lf 5570256915)) (lf 828762948696850582) (lf 16980353229) (lf 3440975)) (node (lf 18144022454287) (lf 680003) (lf 136905372803241) (lf 3441021)) (node (lf 7046766631) (lf 5167996941) (lf 136905641320661) (lf 138548935098396))) (node (node (node (lf 13624270987) (lf 14362001475) (lf 13624270987) (lf 13624270987)) (lf 1080961229026328744) (lf 12617996332616565440534) (lf 3490079)) (node (lf 17044108140563) (lf 3825541145) (lf 1769632) (lf 3490139)) (node (lf 2214830105) (lf 56630151012359) (lf 62129722712141) (lf 12483428368)) (node (lf 58827026571307) (lf 12322848423588720623686) (lf 136905641238713) (lf 16643981342))) (node (node (node (lf 43432789811215) (lf 133054732320846) (lf 43432789811215) (lf 43432789811215)) (lf 8929061900174174208146) (lf 66526426767385) (lf 3457327)) (node (lf 100065692762246) (lf 846779546229620890) (lf 1892455) (lf 3309929)) (node (lf 1417379) (lf 1035945575462789254) (lf 62129722499121) (lf 11677319192)) (node (lf 7315267629) (lf 62127843385361) (lf 68727329366077) (lf 15436374118)))) (node (node (node (node (lf 4764852231) (lf 133052584837166) (lf 4764852231) (lf 4764852231)) (lf 11142112669538808283150) (lf 120410953375891) (lf 1056889)) (node (node (lf 88520417992841) (lf 15435874405) (lf 88520417992841) (lf 88520417992841)) (lf 31339772796967) (lf 14698569931) (lf 3547567)) (node (lf 120409073868947) (lf 4228243487) (lf 66527500754985) (lf 3252619)) (node (lf 127005338443943) (lf 58829979607051) (lf 133605898215603) (lf 12483526684))) (node (node (node (lf 1138699) (lf 1523779) (lf 1138699) (lf 1138699)) (lf 7583703085) (lf 16443482325) (lf 3244303)) (node (node (lf 14161191059) (lf 138553901154406) (lf 14161191059) (lf 14161191059)) (lf 101167352037526) (lf 139103053652125) (lf 3244369)) (node (lf 86441664369572614550798358) (lf 1679561) (lf 9150634525732254580904) (lf 3408255)) (node (lf 7046897705) (lf 14832738507) (lf 136905641074869) (lf 12214255646))) (node (node (node (lf 7453250302387237781643) (lf 868419) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225475784723) (lf 118211661586583) (lf 3227941)) (node (lf 47830836387863) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3162467)) (node (lf 10805805200) (lf 98531217821732469624815622) (lf 68727060930637) (lf 9664503824)) (node (lf 102816082665643) (lf 113813078204559) (lf 136905574121656) (lf 12215148598))) (node (node (node (lf 25840603750407) (lf 14362124374) (lf 25840603750407) (lf 25840603750407)) (lf 7852171315) (lf 16711885015) (lf 3277107)) (node (lf 48932092846103) (lf 4094009373) (lf 56631493189671) (lf 3457387)) (node (lf 1876137) (lf 7047028807) (lf 13577380161131920359472) (lf 13825064984)) (node (lf 11611234445) (lf 50033618231379) (lf 14020102025498824769596) (lf 16107462768))))) (node (node (node (node (node (lf 1138823) (lf 16912449571) (lf 1138823) (lf 1138823)) (lf 15906349229) (lf 50033618214931) (lf 139104664527069)) (node (node (lf 113809185431691) (lf 133055269191766) (lf 113809185431691) (lf 113809185431691)) (lf 12416622771) (lf 1794139) (lf 3473719)) (node (lf 17044376608779) (lf 103916399599773) (lf 128108608413863) (lf 3375473)) (node (lf 1368103) (lf 15638012103) (lf 16175136944) (lf 15435874328))) (node (node (node (lf 11208302727) (lf 113261912113206) (lf 11208302727) (lf 11208302727)) (lf 792729753094504590) (lf 1089990970819895442) (lf 3227907)) (node (node (lf 792721505079378060) (lf 16108003440) (lf 792721505079378060) (lf 792721505079378060)) (lf 11437260579666835947542) (lf 68725718605853) (lf 3342661)) (node (lf 85837127663781805736280084) (lf 11806492702015303909424) (lf 108807751488355205353373736) (lf 3473785)) (node (lf 127005338427527) (lf 119860593524939) (lf 66528306159669) (lf 10469810204))) (node (node (node (lf 5033385995) (lf 1876154) (lf 5033385995) (lf 5033385995)) (lf 132503030849709) (lf 52232775721031) (lf 3244315)) (node (node (lf 14161240211) (lf 133057014022256) (lf 14161240211) (lf 14161240211)) (lf 3825655849) (lf 6376054863) (lf 3424599)) (node (lf 18144022470681) (lf 1876181) (lf 58830516477995) (lf 9663873040)) (node (lf 12416589993) (lf 15906480269) (lf 2039929) (lf 14630469662))) (node (node (node (lf 95118293082253) (lf 117661569302606) (lf 95118293082253) (lf 95118293082253)) (lf 100617462112403) (lf 1777753) (lf 3211559)) (node (lf 30238650327047) (lf 136351858458792) (lf 860261) (lf 3424615)) (node (lf 1368227) (lf 118210990497927) (lf 139104396091565) (lf 133050571571216)) (node (lf 837764100167843978) (lf 113813011087502) (lf 2072763) (lf 14362001443)))) (node (node (node (node (lf 1335435) (lf 117659421818926) (lf 1335435) (lf 1335435)) (lf 26941189349415) (lf 102158438002440724053245970) (lf 1056831)) (node (node (lf 113811198697611) (lf 15369715802) (lf 113811198697611) (lf 113811198697611)) (lf 12416622741) (lf 12765570287955625001034) (lf 3350935)) (node (lf 10404098780955983101962) (lf 1135011022429913260) (lf 127558852591782) (lf 3359091)) (node (lf 56628003266567) (lf 15638012041) (lf 64329148424243) (lf 16643981336))) (node (node (node (lf 13355835527) (lf 15369420854) (lf 13355835527) (lf 13355835527)) (lf 96218677297294) (lf 5704933397) (lf 3326211)) (node (node (lf 3422740499) (lf 16644874360) (lf 3422740499) (lf 3422740499)) (lf 101717107957911) (lf 14832853149) (lf 3342663)) (node (lf 8117414157133615939724) (lf 11806492700915523780640) (lf 136904835915977) (lf 3375485)) (node (lf 8486322021408760414342) (lf 5436448843) (lf 112434528969722038816768052) (lf 131951865233436))) (node (node (node (lf 13624254603) (lf 16241868914) (lf 13624254603) (lf 13624254603)) (lf 132503030833297) (lf 12617996333166656897094) (lf 3408159)) (node (node (lf 116560313360530) (lf 138554706460786) (lf 116560313360530) (lf 116560313360530)) (lf 66524279136281) (lf 1802456) (lf 3359067)) (node (lf 2214846489) (lf 56630687899719) (lf 1630361895557480490) (lf 10939924496)) (node (lf 15637881001) (lf 44535523106831) (lf 13872528070710125068344) (lf 868382))) (node (node (node (lf 17043571204107) (lf 126457662455886) (lf 17043571204107) (lf 17043571204107)) (lf 133603213631667) (lf 48934106505241) (lf 3309867)) (node (lf 84023517546404981246148614) (lf 12550824107) (lf 1908965) (lf 3178857)) (node (lf 368681) (lf 127008023044231) (lf 1974385) (lf 245784)) (node (lf 3020251149) (lf 44535523123217) (lf 138554707230906) (lf 1876003)))) (node (node (node (node (lf 1006706695) (lf 126455514972206) (lf 1006706695) (lf 1006706695)) (lf 11142112670088899674150) (lf 118211795902611) (lf 8658067569)) (node (node (lf 1187857) (lf 133055537627226) (lf 1187857) (lf 1187857)) (lf 16443154581) (lf 121510733439179) (lf 3473729)) (node (lf 102814874558603) (lf 516127) (lf 62129454243913) (lf 3277173)) (node (lf 88859811120682653817520134) (lf 58829979623499) (lf 1666395090623021106) (lf 10940022812))) (node (node (node (lf 7305658333200028598407) (lf 133053121708086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719377) (lf 16443416787) (lf 3514795)) (node (node (lf 5570453523) (lf 131956831289446) (lf 5570453523) (lf 5570453523)) (lf 101167352135846) (lf 14832738461) (lf 3457359)) (node (lf 18144022421519) (lf 811075) (lf 132506789159081) (lf 3539325)) (node (lf 3825606697) (lf 6241787981) (lf 136905641320629) (lf 286750))) (node (node (node (lf 11476885643) (lf 14630469699) (lf 11476885643) (lf 11476885643)) (lf 1080961228892078224) (lf 119311441748167) (lf 3522847)) (node (lf 47830433718291) (lf 8120639529) (lf 14765719712) (lf 3539291)) (node (lf 2214830097) (lf 56630687883271) (lf 62129722712109) (lf 113259361976336)) (node (lf 58827026554891) (lf 12322848423588720623630) (lf 136905641107641) (lf 16912449566))) (node (node (node (lf 43433863553039) (lf 136353267253326) (lf 43433863553039) (lf 43433863553039)) (lf 1482805) (lf 14564384981) (lf 3506479)) (node (lf 117657878806662) (lf 1548349) (lf 57731273482311) (lf 3342697)) (node (lf 1482915) (lf 1646665) (lf 13577380161132188991568) (lf 12214255640)) (node (lf 7315365933) (lf 12396716465226540220488) (lf 68727329235005) (lf 868387)))) (node (node (node (node (lf 2617434119) (lf 136351119769646) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 133605092909203) (lf 1056881)) (node (node (lf 97317584773263) (lf 15436914790) (lf 97317584773263) (lf 97317584773263)) (lf 31339772796951) (lf 990912328639266970) (lf 3178821)) (node (lf 120409073868939) (lf 4228325425) (lf 66528037642313) (lf 3375481)) (node (lf 100616656707719) (lf 99740291233316286277107722) (lf 1099011914909499570) (lf 10469531676))) (node (node (node (lf 1812062219) (lf 13825949774) (lf 1812062219) (lf 1812062219)) (lf 3288670225) (lf 14832803989) (lf 3211543)) (node (node (lf 10403111059) (lf 16107044970) (lf 10403111059) (lf 10403111059)) (lf 100617260679318) (lf 9298154428528259072156) (lf 3293523)) (node (lf 86441664369572614550798350) (lf 1745097) (lf 9150666052578913616040) (lf 3441023)) (node (lf 11879653543) (lf 15906480331) (lf 9298276040563618513108) (lf 1523742))) (node (node (node (lf 86321394720907) (lf 16107044931) (lf 86321394720907) (lf 86321394720907)) (lf 63225610002451) (lf 118761685926086) (lf 3260709)) (node (lf 47832447000599) (lf 101717040857256) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 319523) (lf 118211393167559) (lf 68727060930605) (lf 15369109520)) (node (lf 96218878664843) (lf 13893189830) (lf 136905573990584) (lf 1523747))) (node (node (node (lf 43432789794823) (lf 15369683030) (lf 43432789794823) (lf 43432789794823)) (lf 4094107701) (lf 136903762043081) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 8389107757) (lf 1612345848116297798) (lf 3178861)) (node (lf 1482925) (lf 5973352521) (lf 132507057856689) (lf 14362001432)) (node (lf 15906218155) (lf 63227757764691) (lf 14020102025498287898684) (lf 16241279011))))) (node (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 15906218125) (lf 63227757748243) (lf 139104664395965)) (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 12685058227) (lf 51133398278219) (lf 3506487)) (node (lf 50029859676187) (lf 139100906021037) (lf 127558852821190) (lf 3441009)) (node (lf 56628003282983) (lf 13490512009) (lf 132506990739632) (lf 868376))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 96768768688294) (lf 5973385299) (lf 3260675)) (node (node (lf 1204243) (lf 16241279077) (lf 1204243) (lf 1204243)) (lf 11437260579666835849238) (lf 14832853205) (lf 3162439)) (node (lf 85837127663781805736280076) (lf 11806492702015303909408) (lf 136905372803303) (lf 3539321)) (node (lf 127005875298439) (lf 113263389532298) (lf 68727329415253) (lf 15369207836))) (node (node (node (lf 5033517067) (lf 15436562534) (lf 5033517067) (lf 5033517067)) (lf 97318524493969) (lf 48934106488855) (lf 3293467)) (node (node (lf 14161436819) (lf 136355548954736) (lf 14161436819) (lf 14161436819)) (lf 3825655833) (lf 6376054815) (lf 3473751)) (node (lf 18144022470673) (lf 125358554317000) (lf 1630362445917470794) (lf 85771570872336)) (node (lf 11879653513) (lf 1062970472097464460) (lf 66527500640313) (lf 827422))) (node (node (node (lf 918828891648401546) (lf 119860592590926) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945179827) (lf 66526426882133) (lf 3309863)) (node (lf 47830836371463) (lf 12685107379) (lf 893029) (lf 3457383)) (node (lf 1400995) (lf 127008023109831) (lf 132507057627309) (lf 136349106503696)) (node (lf 1417261) (lf 62127843434573) (lf 1990875) (lf 14362632278)))) (node (node (node (node (lf 1335443) (lf 119858445107246) (lf 1335443) (lf 1335443)) (lf 26941189349391) (lf 102158438020455122562727954) (lf 778303)) (node (node (lf 113811198697607) (lf 126458467762266) (lf 113811198697607) (lf 113811198697607)) (lf 16443187381) (lf 12765570287955625000986) (lf 3375425)) (node (lf 10404368996933625331722) (lf 1135011022027194524) (lf 127008761233574) (lf 3391859)) (node (lf 56628540137479) (lf 1044953874296258696) (lf 1666395641519816786) (lf 16912449560))) (node (node (node (lf 11208417415) (lf 126456051843126) (lf 11208417415) (lf 11208417415)) (lf 1450033) (lf 7852499029) (lf 3350935)) (node (node (lf 5570224147) (lf 16912449637) (lf 5570224147) (lf 5570224147)) (lf 101717107859607) (lf 16980353237) (lf 3244363)) (node (lf 8117414155484147122316) (lf 581699) (lf 136904835915945) (lf 3391869)) (node (lf 1384489) (lf 6241755211) (lf 112434676557187076642734132) (lf 133051376877596))) (node (node (node (lf 10403045515) (lf 16644522104) (lf 10403045515) (lf 10403045515)) (lf 132503030800529) (lf 12617996333166656897046) (lf 3440927)) (node (node (lf 116560313417877) (lf 138555109113976) (lf 116560313417877) (lf 116560313417877)) (lf 3825639449) (lf 14765719712) (lf 3391835)) (node (lf 2214846481) (lf 56630687948871) (lf 1941613) (lf 95667175669776)) (node (lf 15637749897) (lf 52232104534087) (lf 13872528070709319761976) (lf 16107044894))) (node (node (node (lf 17043571204103) (lf 13825294414) (lf 17043571204103) (lf 17043571204103)) (lf 133602945163411) (lf 66526426882073) (lf 3326251)) (node (lf 118209782145171) (lf 12550824091) (lf 1941733) (lf 3211625)) (node (lf 10773348927599370633250) (lf 963883583378350214) (lf 62129722695761) (lf 286744)) (node (lf 7315234859) (lf 62127843434513) (lf 2072701) (lf 1876131)))) (node (node (node (node (lf 1543626759) (lf 11677810734) (lf 1543626759) (lf 1543626759)) (lf 11142112670088899674126) (lf 133604958691475) (lf 1056893)) (node (node (lf 44532435656719) (lf 136354072559706) (lf 44532435656719) (lf 44532435656719)) (lf 9002857885867424759956) (lf 14832853203) (lf 3506497)) (node (lf 120407060603019) (lf 4228309039) (lf 62129454243881) (lf 3309941)) (node (lf 100617059377319) (lf 58829979639883) (lf 16443662563) (lf 95667980976156))) (node (node (node (lf 92368641532038) (lf 136351656640566) (lf 92368641532038) (lf 92368641532038)) (lf 7583703087) (lf 14832836821) (lf 3547567)) (node (node (lf 10134659219) (lf 133056342933606) (lf 10134659219) (lf 10134659219)) (lf 101167352135830) (lf 16980353181) (lf 3490127)) (node (lf 17044242358287) (lf 696397) (lf 9150666052579048063176) (lf 3359103)) (node (lf 3288670217) (lf 7315529805) (lf 139104933028053) (lf 1335326))) (node (node (node (lf 13624369291) (lf 1876035) (lf 13624369291) (lf 13624369291)) (lf 1466419) (lf 119311441748119) (lf 3178789)) (node (lf 17044108140551) (lf 8120639513) (lf 1859683) (lf 3318163)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 68726792478797) (lf 117657408552976)) (node (lf 10994466657705893576714) (lf 12322848423588720590862) (lf 136904835801273) (lf 11678277678))) (node (node (node (lf 25840603750411) (lf 138552290541646) (lf 25840603750411) (lf 25840603750411)) (lf 3825639475) (lf 136903762043093) (lf 3522863)) (node (lf 117659959222418) (lf 4094074909) (lf 57731273482279) (lf 3359083)) (node (lf 1417385) (lf 5436416071) (lf 13577380161132188991536) (lf 1523736)) (node (lf 11879686315) (lf 12396576851988690042896) (lf 14020102025498824900700) (lf 1335402)))) (node (node (node (node (lf 4764917767) (lf 138550143057966) (lf 4764917767) (lf 4764917767)) (lf 97318524510351) (lf 1089990970954121427) (lf 3162371)) (node (node (lf 97317584773261) (lf 868453) (lf 97317584773261) (lf 97317584773261)) (lf 31339772698647) (lf 1810525) (lf 3195205)) (node (lf 981870491076804746) (lf 4094107697) (lf 66528037642281) (lf 3408249)) (node (lf 127005875314855) (lf 120410416455883) (lf 2007157) (lf 113260167282716))) (node (node (node (lf 2885804043) (lf 14362820694) (lf 2885804043) (lf 2885804043)) (lf 7583703081) (lf 1761367) (lf 3375385)) (node (node (lf 12013723795) (lf 16241279082) (lf 12013723795) (lf 12013723795)) (lf 1515577) (lf 6376087639) (lf 3342675)) (node (lf 86441664369572614550765582) (lf 1876169) (lf 59930565173323) (lf 3473791)) (node (lf 12416524455) (lf 13758980237) (lf 9150688575524852891828) (lf 548894))) (node (node (node (lf 95117487743115) (lf 16241279043) (lf 95117487743115) (lf 95117487743115)) (lf 11289650596080848748562) (lf 118761685926038) (lf 3309861)) (node (lf 30238650327059) (lf 136351858475188) (lf 126459139874978) (lf 3342691)) (node (lf 352291) (lf 127007486189767) (lf 110016382146554406048989228) (lf 126453501706256)) (node (lf 102816082649227) (lf 113813011087502) (lf 136904768684216) (lf 1523875))) (node (node (node (lf 43433863667727) (lf 126458199326806) (lf 43433863667727) (lf 43433863667727)) (lf 7852204085) (lf 16711885013) (lf 3326259)) (node (lf 84628054252200188107210760) (lf 8389107741) (lf 1612345848116297766) (lf 3244397)) (node (lf 1876141) (lf 7047094345) (lf 16175169768) (lf 14630469656)) (node (lf 12685025453) (lf 63228026200147) (lf 16980549869) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d3a468c41908b9 0x1e22469c241046e 0xd2427e48d585ae 0x1b8639c86e091af) (w 0x1a3c325c7390c95 0x236e39c868e91b3 0x1b9c2e586330e49 0x1a6631b869891bb)) (q (w 0x194c19586350d2d 0x237e39187208d2f 0xcac2e586938d26 0x1c84391870691c3) (w 0x173431b87268e0f 0x1ce433848e38caa 0x239628985c88ce3 0x239e31c87370c21))) (q (q (w 0x1c72474c7390e6d 0x239427e88eb8dc2 0x18cc37348ed8a26 0x1c94478c50311df) (w 0x23a6474871c91e7 0x23de47288f58c22 0x13fa47cc71d0b95 0xafc15b48dd91ba)) (q (w 0x23f60e1853c91f7 0x1c1247fc02907c5 0x240e39b89018e72 0xea2482c6110af6) (w 0x18dc32a49078676 0x24260c582148cab 0xcaa485c2d70f09 0x1d04308490d846e)))) (q (q (q (w 0x24463298635121f 0x2022489c3111041 0xd9c44749158626 0x1ca433c491790f2) (w 0x246616482a28cf3 0x246e1c285050a75 0x170a48ec3a107b9 0x9401c45c3851e)) (q (w 0x247e2938580804b 0x1422490c71b0d41 0x18e439649238346 0x249e38586b4924b) (w 0x1a0a35bc6d90d6d 0x1cc434846838c62 0x24a619486918e5e 0x42495c4bf0f89))) (q (q (w 0x1b32089c113022e 0x44c42041178e72 0x1fac00841138fbe 0x46408881150fd7) (w 0x45c39641138226 0x24be4038010925b 0x1a923efc7df0021 0x24c633083390c5e)) (q (w 0x1842499c36707b9 0x12bc1a3473d8e7a 0x18cc33949358966 0x1f042638864926f) (w 0x132426287c29273 0x1fbc00849399272 0x1ce434047ef868e 0xa9c49dc68f0d03))))) (q (q (q (q (w 0x238e4718138927b 0x1b12343c6350d0d 0x24fe32786c58e46 0x1ce4360494188a2) (w 0x193a4a1c71d0d83 0x1f6c00849458d06 0x251e385873e8fb7 0x864339c6110ce6)) (q (w 0x18de31b86769293 0x19de41382c9110d 0x1cba4a5c1a30579 0x18d4329494d8e62) (w 0x984314867a8c6b 0x1f9c0c146298cba 0x1a7419c47e790fa 0x22c44038182929f))) (q (q (w 0x5bc3178660900f 0x1986027822c8c5f 0xaf24a8c3110f75 0x1b3a4a9c16502d2) (w 0x255e36189558e62 0x14c44acc9350999 0x149c464495b8bbe 0x195409c495d9176)) (q (w 0x16c62d885d88273 0x21fa328c9270ca1 0x1f124afc8830a4e 0x1b1a4b0c7d10806) (w 0xafc2ee496391de 0xf74029809092cb 0x131c43e496787c6 0xeec1a349698f92)))) (q (q (q (w 0x4fa4b5c4d107ba 0x1c8c359496d9282 0x202c26487b88d67 0x24ae49587c292df) (w 0x24ac26384c310f1 0x25c60d1822c9257 0xf8c1f0837300b2 0x236c39b4973811a)) (q (w 0xbfc39bc6110652 0x17ac2f4896092eb 0x1e5c17f881e92c3 0x1eac17f88c292ef) (w 0xc5418987b892f3 0x160c0fe822692f7 0x130c44b497d848a 0x144c280497f8fa6))) (q (q (w 0x1f4c26488749303 0x1f4c26388869307 0xc5434b813e930b 0x1f5e3eb80108d2f) (w 0x424a9c9530021 0x13643e647e38fc6 0x8a24c4c7d1130f 0x2636046898b83be)) (q (w 0x6aa4c7c41508bd 0x1b643a041ab82ca 0x4fa329c6530e83 0x13c42ed49919222) (w 0xe242c2499389da 0x1c263198708932b 0x1c7437bc7390ded 0x26661b583e2932f)))))) (q (q (q (q (q (w 0xb7e171817905bd 0x1c42171c2350655 0x1ce438647118e46 0x17ec34883268e73) (w 0x20a40c5888e8d23 0x267637b872c9337 0x1c324cfc7390e09 0x1c742e74925924a)) (q (w 0x17ec31887329343 0x13bc2b546318e42 0x268e4a6871e8e43 0x195c4d2c7290c3d) (w 0x7544d3c16f0006 0x16843e949a983a6 0x26b6398870e9357 0x16444d7c7390e39))) (q (q (w 0x26ce11785829363 0x1c3e38787310dc5 0x1f524dac2c91181 0xb1c3be49ab9356) (w 0x188430f8002936f 0x188601883e28c3f 0x7924dcc5a10b25 0xb243c649bb83ee)) (q (w 0xb343b649bd858e 0x27062d085fa937f 0x1a124e1c18b0a05 0x144c4d046338c66) (w 0x271628985ce8d0b 0x16fa358c9010d61 0x1c2c37d45bf8872 0x7e40ff82288df7)))) (q (q (q (w 0x24060de822883f3 0x1be2319c6330dcd 0x14a42bf46f98e62 0x142e0c2850a938f) (w 0x21da4e4c51109f9 0x8d43b149cb8b42 0x82c11b89cd9032 0x273646989cc939f)) (q (w 0x17f24e2c60b1389 0x11d41a349d18aa2 0x274e231845f06ba 0x117c4eac38306e1) (w 0xd7423049d788c6 0x10cc26649d988f2 0xd1c4eec43113b7 0x15e24e9c9d913a6))) (q (q (w 0x1c8c37249df8aa2 0x6ac0df82b68e47 0x278e254834693c3 0x2796017803308c5) (w 0xf724f3c437068d 0x5f412a49e986ba 0x160c0e4853a93d7 0x11e41a349ed8afe)) (q (w 0xda423149ef88ea 0x27ce240834693e3 0xaf24d7c9af0b99 0x5dc17249f584ae) (w 0x18e4386858e93ef 0x23ac27f470d89b2 0x10cc1a349f9938a 0x177c14785c093f7))))) (q (q (q (q (w 0x129c4f149fd8bb2 0x280623785cc93ff 0x18cc1534a038b42 0x14442ef46338a02) (w 0x17740e68538940b 0x7242ef4a078bb2 0x282e37d854a9413 0x424f0c9e10579)) (q (w 0x1cb42fe47718ee2 0x269434e46398c72 0x4234ec3390006 0x13c44fe417182e2) (w 0x120c26949a58bb2 0x5ba506c33b0682 0x12fc40749319262 0x13ac26f4a0f901a))) (q (q (w 0x28461c1836e89bf 0x5ba509c26d0579 0x36c09d46298c52 0x1cc43264a15898e) (w 0x184447485cc942f 0x1cea50cc5a111d3 0x18442468a1b92aa 0xe4c1cc869c943b)) (q (w 0x287e23d845e8727 0x25161528945027d 0x288630b82ff064d 0x1b322b5c3c10ad5) (w 0x288e24686398c72 0xe2512c5510a8d 0x72c013c027070e 0x289e2938584870f)))) (q (q (q (w 0x1aea367ca170d9d 0xfde1fb83391242 0xfee20283fb0d39 0x8bc35dc5110b09) (w 0xb5c19585cf1243 0x27ce23f89f2942f 0x28a61cb81070921 0x16142bf82030ad5)) (q (w 0x1d140a3876a9457 0x28be1b38462945b 0x259a480c9010459 0xf82518c3e30056) (w 0x4f2519c057009e 0x1b22329c6110ca6 0x24fc09f46878d0e 0x250409d4a35889e))) (q (q (w 0x67c29585089283 0x2446488813a946f 0x1b2251cc1bd0355 0x11443a0c6110e82) (w 0x28f639d86109477 0x1cea51fc0db0ee5 0x1844397c72f0e62 0xce239dc5f70e63)) (q (w 0x28fc22846a58d4a 0x29062378772947f 0x1b9e30889470dcd 0x28ea364c6d90d91) (w 0x17f24a3c0e90632 0x1a22397c6110e5e 0xa943a186898d36 0xc422f4a3b8c22))))))) (q (q (q (q (q (q (w 0xb41ee4a4388ba 0x1cfc3084a4587c2 0x1342385c70b0e7f 0x1a241544a478286) (w 0x292e23285de9493 0x2936521837108b9 0xd24527c46508b9 0xf74522837294a3)) (q (w 0xcc01882ba94a7 0x295e16d85de94ab 0x133252cc47b140d 0x11942664a5b88f6) (w 0xadc01781aa94bb 0x3a409d4a5f856a 0x298e1e084cc94c3 0x1dca481c9030c21))) (q (q (w 0x144c27e4a6585ae 0x14240df85de94cf 0x67c2844a698a5e 0xce2536c52f14d7) (w 0xcc1b746a18d42 0x143a537c5070a12 0x23f42874a7186d6 0x149c2ec48fd8a0e)) (q (w 0x29d60e1853894e7 0x28fa53bc1590e9d 0x29dc26a4a3f88ca 0x1a8c19c4a7787de) (w 0xb5c0a983268d47 0x140c0d9852494f3 0x11ec52641b389fa 0x1b4e36c86d294f7)))) (q (q (q (w 0xa92366c8db0d99 0x23dc40c48db81d2 0x11d45264a7d902a 0x1ace35986e494ff) (w 0x123a35ac70b0d69 0x134a372c6111436 0xf4a385c4d1086e 0xd9c22e4a1b869e)) (q (w 0x2a0e293857e9503 0x4f2542c0731321 0xb1c1954a8780e6 0x960e080249513) (w 0x9ca0e0c16b09bd 0x5940d4427382d2 0x137e27885bc8353 0x13822dec4f10b81))) (q (q (w 0x5a413844e182d6 0x7860b381e084e3 0x78a0f2c16703c9 0x5940d641e382ce) (w 0x1706276891a835b 0x14da2e1c4f10b85 0x13b429c453789da 0x14f6276853c8a73)) (q (w 0x14ea2b4c4ef0ad1 0x13c42df453b89da 0x246e0b389ba8b7f 0x1482472c61911c9) (w 0xcbc1ad452189ca 0xe76198839c86b7 0x148a0ecc15f03b1 0x1394292452389ca))))) (q (q (q (q (w 0x16be27485ae8a4b 0x9822d6c4e90b59 0x58412f426182c2 0x6460ae819084bf) (w 0x157a2b0c4e70ac1 0xccc207455f89ce 0x102e199840a881f 0x75a206c3330819)) (q (w 0x5740ca41d782be 0x64e0ae8192832b 0xd5a1acc32f06b1 0x58c26e4357865e) (w 0x136e0b184da89bb 0x2462476c61911d9 0xc6453049198622 0x298625884cc9377))) (q (q (w 0x25124d4c15f1351 0xcc41c949458632 0xfee19983fa8727 0x256a4b5c33b12d5) (w 0x185c4ba495b9326 0x28fe2638a3e92eb 0xa315c62b0005 0x188c001462d8c5a)) (q (w 0x189631280028c47 0x5ba001c6270005 0x19640b746278cae 0x196632d816e8caf) (w 0x5ba32dc65d02dd 0x1a7c19c416f8cbe 0x18463a186108673 0x190a320c6d90c81)))) (q (q (q (w 0x1a6c32446438d36 0x197639486da8c93 0x198a32fc7290d4d 0x1ca433446638e52) (w 0x188e39586228cd3 0xce232bc72b0cad 0x1c6c37843398e56 0x189638d86248d37)) (q (w 0x1a8232cc71b0cb1 0x1c0c001469f8e36 0x196e381865a8007 0x1aaa323c6d70c8d) (w 0x1b5c35e46a18dae 0x18ae36b862a8d4f 0x19ba351c6d70d45 0x1a3433f466f8d1a))) (q (q (w 0x18b6346862c8cff 0x420b2c1650021 0x5ac008417582ea 0x59e0b3801082d7) (w 0x420b4c1690021 0x1edc008417382e6 0x1aae3f980108d1b 0x4235ec7ff0021)) (q (w 0x1e5400846d78ff6 0x1b6e40180108db3 0x42378c7f70021 0x240c140118e9a) (w 0x3600681828013 0x1372007c00f0305 0xcd426d4183866a 0x60e271818289b7)))))) (q (q (q (q (q (w 0x138226dc4e309b5 0x70c2e044dd89d6 0x170626389ba89c3 0x251a381c00512e5) (w 0xd0c4b5471b898e 0x1cae4b184fc8e53 0xf723a1c3bb0999 0x4dc1ec474d8692)) (q (w 0x1b14493849308a6 0x28f439e873f12aa 0x1ede1cb8a1a8f2b 0x80c0bb853b0b09) (w 0x1fde4f687f38e42 0x172a3fdc5e91011 0x1c742bb85f9063e 0x28f44738709129a))) (q (q (w 0x240b447ff8e7e 0xb5c5104803801a 0x25ae1cb8a1c928f 0x24c24b9c3c10b05) (w 0x146c498437d86fa 0x3044f049bb8a32 0x239c3474a1b800e 0x2a2e4818578943b)) (q (w 0x19f2367c6cf0279 0x250c2274a8d8c56 0xe7c52949438b9a 0x2a4608385c0951f) (w 0x4f2549c56313d9 0xea2328c3d90ca2 0xf8c1ee8a9580a6 0x2a66540880a952f)))) (q (q (q (w 0x15fc2c282030e41 0x289437d873e9537 0x15e254ec8171032 0x26745124a9f8482) (w 0x2a8617e862e933b 0x15d2551c5b314e5 0x129451449039206 0x129431c8a28954b)) (q (w 0x18e62f7879712ee 0x1e5a553ca1d0655 0x3042104a7794ee 0x2aae1a084829553) (w 0x134235ac6b507a9 0x2abe25a8aad82b2 0x1ee2558c05103c5 0xfac1fd46398c72))) (q (q (w 0x173a559c07900fa 0x1444349c32b0d26 0x2ad62c1857f045e 0x1f5a55bc62d0d7d) (w 0x1f5e006800f0012 0x205c40c85510e5d 0x2ae62938a2a8e5f 0x118a545c5511515)) (q (w 0xdb42314abb883a 0x2afe4a686e2957b 0x17ea560c92d091d 0x130454c4ac38e62) (w 0x250a507c80f141e 0x1b4c374494381ba 0xe5c1a784fd091a 0x2b162a785829533))))) (q (q (q (q (w 0x2b1e2fb8551102d 0x2b1c396897b11cd 0x206c40e85a11032 0x1ee2563c49f0ff6) (w 0x203c5638ac98986 0xd1c257881f094e 0x5dc29d4ac79026 0x2b2e4f68a9b0ad6)) (q (w 0x2b1c4098347095e 0x163c29f85f6959b 0x1ce429fc94d091a 0x168438e871f022e) (w 0x2b3c52085c8959f 0x100c40b8a9b0a22 0x129c407849f101a 0x1fec40d881d0b42))) (q (q (w 0x204c1a384af103e 0x2a943dc4a41958e 0x205c4bd8a3d12aa 0x2b345208a811016) (w 0x12c43cb8433086e 0x12bc40f84a7101e 0x2b2a520c813068e 0x10dc5638a41141e)) (q (w 0xd1c2538433095e 0x1a641964a0f9026 0xbfc397432d8e6a 0x1e5c40f849f12f6) (w 0x141b983e29483 0x2b2e1d48ac780a6 0x2a644058acd94a6 0x29cc40a881709b2)))) (q (q (q (w 0x127c40684031482 0x129c40784b1095e 0x176428887fb1036 0xd1c21b843b141e) (w 0x154431c4a419026 0x281c540880b102e 0x1cf231cc8131032 0x136427e872312f6)) (q (w 0x18e45398815102e 0x10cc520845d0692 0x203c25884af103e 0x14443fd881b094e) (w 0x10dc21d8a0f0bb2 0x203c5648813068e 0x18e64098347094e 0x17ea507ca650655))) (q (q (w 0x168425282ff1252 0x1a644a387729253 0x129417f85fb0e6a 0x5924a3c1430b42) (w 0xb5c50c4a418056 0x250e166894294cb 0x129417f86310b99 0x52c51a46318b42)) (q (w 0x163a567c46f01b6 0x36c2274ad1935a 0x1cc3294ad38f72 0x195c37785208ca7) (w 0x151c37d86c695ab 0xe5c1a784d9089a 0x265c5124ad78806 0x265e2d084d911ca)))))))) (q (q (q (q (q (q (q (w 0x2b3a56cc4111499 0x52c50a4acf80e6 0x237c3478a1695b7 0x202256ec64f0c96) (w 0x2b8640f8adf8bca 0x25ec56746318c62 0x1e5c0ac874f0f72 0x1dcc23782d70c62)) (q (w 0x18e426646318806 0x1d3e2f588088c73 0x168440f4acf901e 0x20342018ad295c7) (w 0x17342f28ae295cb 0x1d0438e82d7122a 0x119440e8ae50d82 0xd1c31c84750ee6))) (q (q (w 0x24563fd881b1026 0x2b8e2ae855b1261 0x2b3a572c2570b21 0x2b244074915922a) (w 0x24563a789151593 0x29ba573c0db1321 0xfe422f4ae98a4e 0xd1c23f863895d7)) (q (w 0x13f231cc9151026 0x12942474915869e 0x31c50d4aed820e 0x50c4698a0e9437) (w 0x18443cb869902b2 0x8bc4944947928e 0x12d42c18797141f 0x251c40c84cd0782)))) (q (q (q (w 0x134c4bd8ae10286 0x206c40e880f0c72 0xb423149478ff6 0x2bbe288857e95c3) (w 0x2074532ca650ee5 0x2bc623287fb1036 0x207c31c84b309a1 0x251e4a3897b15e2)) (q (w 0x14223ebc8130fad 0x12ec1a34af1830a 0x18bc38044b98972 0x1c062a885f68977) (w 0x118422e80c10849 0x157e37f855e95e7 0x141a57ac4d70b21 0xe142bf4af786c6))) (q (q (w 0x114400b83d895f3 0xebc1e94afb86a2 0xef41d34afd876a 0xa7614e825e874f) (w 0x2af257ac25715e9 0xd242304abd81e2 0xee41d7854695ff 0x1a6e34d86fe9603)) (q (w 0x1c02581c62f0de9 0xe1428447018b42 0x2bbc27e4b058a1e 0x2c1e1b6846095df) (w 0xcaa584c365068d 0xe2454d4b0b8d1e 0x161e2a78586961b 0x25ac24f863109a1))))) (q (q (q (q (w 0x205c3a7880f0806 0x18c640d880d103a 0x18c2587c34f0899 0x1c0440b46318ff6) (w 0x29962328a649623 0x1dcc3cb897714f1 0x206c53284cc94f3 0x29e2589c81d103e)) (q (w 0x25dc2fd87350d32 0x1684589849f095a 0x29e640e881f1036 0x251e4a3847909a5) (w 0x2c5619e836315e5 0x17dc11785110b0d 0x237c4a6832b0b96 0x184439e8a3d0d32))) (q (q (w 0x251c0a1877305ae 0x207c40d85a10c62 0x2c42318c49f103a 0x18c440c8a3d129a) (w 0x206c53c8b13093e 0x18c63fd881f103a 0x14a619d85291535 0x18c24a3c0d115d5)) (q (w 0x9b415a463195be 0x141c01981a894f3 0xa141394aeb8a12 0x114a588c2bd0576) (w 0xd1a589c40701c2 0x11dc1a34b178a62 0x14b42834b1988fa 0x2bde2968af69637)))) (q (q (q (w 0x2c76283838314dd 0x29cc58fc43b13f9 0x14c44fe4b218a4e 0xb642ed4b23867a) (w 0x19a40eb4b258b72 0x14444fe4b278c4e 0x1cf4388858e9653 0x2cb603986969657)) (q (w 0x3bc597c26b0579 0x2cce28885009663 0x16f259ac2d90bb9 0xd0431c4b378526) (w 0xeec52d4b39867a 0x14e40bc85bc9677 0x127c2528a76967b 0x25ac2c585f694ef))) (q (q (w 0x1c14396857514ee 0xe5c40d88e7153a 0x205c40c8551159e 0x204c4fe85110a4e) (w 0x162e40f8b390c62 0xd241a78af31019 0x151c2a78aef14ef 0x28f454e87230df2)) (q (w 0x162c40a84d90e7a 0xe5c40d8485103e 0x162e59c8acf102e 0x25ac54ec49f0999) (w 0x205c567881b0806 0x2c5449a8a5a967f 0x12144098b3f101a 0x2cfe318858b159e)))))) (q (q (q (q (q (w 0x7bc0d9869b0ac1 0x15341bf83b70ade 0x1be41e984fd0a8e 0x1cf451e86b70e46) (w 0x205426c8a77121e 0x2ce42c585ef167e 0x17144088817072e 0x206c56784850c62)) (q (w 0x162e2018b0e8adf 0x1b24569469b8e82 0x20343b98403121e 0x2b3c2b7846508f6) (w 0x2cd22b7c6311036 0x36409d46318b6a 0x29de066812e9023 0x3ca2b7c7fb0add))) (q (q (w 0xe443a64acf800a 0x2c3e0e4853895a7 0x294a59ac3670a0d 0x13f259fc3dd0706) (w 0xd2440a8b4189b2 0x118240ac3dd1266 0x6aa47fc36911fe 0x16425a1c5330a4e)) (q (w 0x2bca5a2c5a904b2 0x28ba5a3c33d06ba 0xfe42314b4981de 0x2d3619c86a89697) (w 0x2d3e11d823f0c5d 0x2d4628d818909fd 0xf825a9c0e9027d 0xeec4f34b558722)))) (q (q (q (w 0x2d5e1c283dc93cf 0x10745acc0ef08bd 0x2d761de857e96b7 0xf725afc5271266) (w 0x7142c24b6188aa 0x24cc54a83e296c7 0xd7454b4a9586ce 0x1fce1de87f296cb)) (q (w 0x27b25aecb5d1535 0xeec4fd47f38fe6 0x23d647a85ce93f7 0x2a6a5b3c67b04bd) (w 0xf6c24e4b698a22 0xdfc27e43db88c6 0x2db60d38a7096d7 0x2dbe0d3836b0a19))) (q (q (w 0x2a025b8c4310849 0x2dce1b384610182 0x2dd606280bd145d 0x2dde283838911f9) (w 0x6a258dc35f1635 0xb6c2ed4b79837a 0xef41ee4b7b8a5e 0xc9c14185ca96fb)) (q (w 0x2e06201844e96ff 0x1ee25c1c4030899 0x29f25c2c80d15ce 0x5345c24b878b42) (w 0x1dcc1f1806b0f72 0x2abc31c89ef0706 0x204c2b7880b09a6 0x107422e4b8582b2))))) (q (q (q (q (w 0x2ad453e4b8986ba 0x120c16b85a106ce 0x206c3b98465103a 0xe0c31c83bd0ff6) (w 0x202c59c83e107c6 0x1d0451f4a7d8ade 0xd2453e847b101a 0x28fe2b7880b07c6)) (q (w 0x28d606d84031469 0x203423d8a651039 0x2032532c465146a 0x1fec40d4a7d95ce) (w 0x28fc0358a650ff7 0x1d3c51fc773101e 0x133426881430f72 0x239c3424a65903e))) (q (q (w 0x2b9e1c18a968d0b 0x18e42b7880b09a6 0x2e2e53284ad096a 0x255e246895708a5) (w 0x255c20185e91035 0xd7440680db1012 0xf841f183910692 0x1dcc31c856f1016)) (q (w 0xd7447f8966971b 0x1dcc5c6806b14fa 0x2e2c0a184cb0f72 0x12d42568639101e) (w 0x15bc4058a65093e 0x1d045c144cb970a 0x20744f68b868e83 0x15bc405847b06ce)))) (q (q (q (w 0x20323b9c4651026 0xf041a487730e82 0x119425e833b0e52 0x202c59c84d309a2) (w 0x132c40f880f0ade 0x207c51f87b88e83 0x20723b9c7410286 0x205c38088151652)) (q (w 0x1cf451e8723129a 0x207c40784a51032 0x12f41dd85890f2e 0x2ce43b984cd0996) (w 0x1ee62b7880b1026 0x144440b86e71029 0xeec53187b90afe 0x1dcc26684cb097a))) (q (q (w 0x1b9e2b7880b1672 0x203c25289770e5d 0x1cbe2658797103e 0x2c842c18a0f1039) (w 0xeec3738a530e5e 0x133425e833b14c6 0x203c3a081430ee6 0x204c2b7880b1672)) (q (w 0x207c2c484cb0f2e 0x132e56f87fb0e9e 0x1a922b7c33b15cd 0x18142ec467f8cfe) (w 0x1b9e2dc85dc8c0b 0x132e40f86170995 0x134c26884811269 0x132e56f84ca8e5f))))))) (q (q (q (q (q (q (w 0x1b0a367c6cf1549 0xf042bf46c395a2 0x149c2834741868e 0x1dce21c85bc8e9f) (w 0x14f23cbc2930bb5 0x5923dcc3890392 0x11823fdc02f0182 0x19a40ec480b86d2)) (q (w 0x11bc3ba480f8c4e 0xb5c41b4813906e 0x205e17f8838902b 0x2b8a40cc36907c5) (w 0xc9a40ec51d0a3e 0x17ea40fc2d105f2 0x25de17c832704fe 0x283e11882330c4d))) (q (q (w 0x28fe084810b0c55 0x299625a84b1068d 0x8cc0b74a7d899a 0x343ed4ad18462) (w 0x1e6256fc82d001e 0x8845bc4817902e 0x2456f4b298056 0x2ce6043822a95bf)) (q (w 0x8a25bcc0db0ee9 0x9141144b858496 0x2e2e04683e4970f 0x2e3648081ad0459) (w 0x8b24f1c43713c5 0x89a48dc22b1236 0x36c4b64b8f83ca 0x2e460cd850892db)))) (q (q (q (w 0x2682554c4311551 0x20b456f49a18d82 0x32c088812a95bf 0x8dc28986929727) (w 0x173c47585008d27 0x2e560e181ac91d7 0x160a5cbc19b044d 0x130c09e4b9983fe)) (q (w 0x23bc5774b9b820e 0x2e7604483e295df 0x2c343f94b9f86d2 0x2c7e58f85d8961b) (w 0x2cf64fe8b3d140d 0x140c5d0c70f0b1d 0x11743fd84609747 0x2e9e1228582974b))) (q (q (w 0x1522387c70f0b21 0x1bec2bb84ff041a 0x2ea6305870911de 0x118249ec93d0655) (w 0xda44f88bab96e2 0x2ebe05f8168975b 0xaea5d8c1eb134d 0x5941164bb38346)) (q (w 0xb1c49e4bb582ce 0x143c0e181a8927b 0x10c42304bb78a0e 0x143a5dcc36913e2) (w 0xd242814bbb86ce 0x2efe1b38bb6977b 0x5e40df8273056d 0x269a5e0cb110356))))) (q (q (q (q (w 0x163a0c3c18d030e 0xe441ef4bc389b2 0x2f1e1ae8b3c978b 0x2d361978b4d06ad) (w 0x20a45e4c5eb1041 0x164e4d685929797 0x22725e6c6370429 0x2f3e27584ed166a)) (q (w 0xf8a5e8c5eb108d 0x11541f14bd386ce 0xcd427189a697ab 0x13bc2bf88a497af) (w 0xe142304bd989da 0x1be43714bdb8712 0x2cda5eec5030a9a 0xb44ea46078c0e))) (q (q (w 0x2c424eac46308be 0x2bfa59bcbc10056 0xb42874aff88ca 0x268c2fc4bdf8056) (w 0x2f8626e850e9347 0xf8a5f1c36107c5 0x14225f2ca9b070a 0xb1c3bf4be78a4e)) (q (w 0xce435c83f497d3 0xfd62d088988673 0x27d235cc35f1269 0xeec1d449f5830a) (w 0x2fb62c484dc97d7 0x325f7c38506e5 0x10ec26642098412 0xe0c1b94bf18bba)))) (q (q (q (w 0x2fd6178822c97e7 0x15fa5fbc4d90b21 0x1fc3a44bf98a62 0x1c43aa4bfb80ea) (w 0x24e25fdcbfb0f82 0xd3c1eb4bfd88f6 0x30061f7857a97ff 0x2642339c6730435)) (q (w 0x62c4a44c0380fe 0x3016074844e9293 0x19b2603c61d1191 0x1af2604c1d70c56) (w 0x302e454800d0012 0x211400680090fbd 0x303e18b8808981b 0x240b38165044d))) (q (q (w 0x13c5204c11801a 0x9c2520c229044e 0x3042609c2f30bd2 0xc544a84c11801e) (w 0x24006868c92a3 0x1ac41ea4c158f92 0xfbc1cb89df182f 0x1f240078c149833)) (q (w 0x129419689d0982b 0x288a0aac2ff02aa 0xe5c17f87c312c2 0x1e444ea8551094a) (w 0x44406287cd0f8a 0x183c30682f30bd6 0x1f0460a81db0452 0x26244d588dc865b)))))) (q (q (q (q (q (w 0x1f4c30685e90fa2 0x26ac4d885ca91bb 0x95c13687d11312 0x172a4d8c7d30c1a) (w 0x91452049a39346 0x183c3068c1893ab 0xd3c2018ba29447 0x306e582836e9833)) (q (w 0x30760e281bf044d 0x2e9a60fc3490a1d 0x21140074ba78aca 0x308e5ed853a9843) (w 0x2082612c4dd0a11 0xe5c1e94c0f981e 0x30a61cb83d4984f 0xaf2615c41d13ad))) (q (q (w 0x6841164c2d8342 0x2dcc2eb8b34985f 0x30ce28285d89863 0xaf261ac3130fad) (w 0x17a42124c3785da 0x30e623184610862 0x1d9261dc9cb10e5 0x225261ec7690b42)) (q (w 0x78c1794c3f8b42 0x209c18b880c9883 0xbcc05f8c129887 0x311e26c882e988b) (w 0x19a624c2e91839 0x179441c40678786 0xcec19e84bc8787 0x1f32626c4d11897)))) (q (q (q (w 0x6941154c4f8aa2 0x2ce2629cbdf18a3 0x59c60a81998332 0x59259cc1db03be) (w 0x8a411380870106 0x17a46124b399672 0xa4017822a984b 0x9241228c1498ab)) (q (w 0x17741c48a7498af 0x29d42ef4c598bb6 0x31642de8439067a 0x9f41da837c98b7) (w 0x17dc2ba81f1036a 0xdf630a85770bf2 0x1a322bac4ff0f95 0x1f5262ec0850112))) (q (q (w 0xc1e17a830713a2 0x8dc62fc5130aed 0x9341278c1498c3 0x9dc056829c98c7) (w 0x319632f8626853b 0x1ad626083970d69 0x1ef2633c2c70ed9 0xe5c3e24c698bca)) (q (w 0x31b64c487ca98d7 0x13f2637c3970921 0x2e8427e46b38d66 0x2bcc00383709743) (w 0x15444814c71884a 0xe2429e49038c2a 0x1422639c5d7039a 0x1c2104c758a5e))))) (q (q (q (q (w 0x11bc4a1442186de 0x31de29683469287 0x2a5a63cc08b07c1 0x31ee52983730776) (w 0x12e625c830b0c11 0x23c626c88f10e7d 0x1dda63ec40312ad 0x2e9263fc84f08de)) (q (w 0x160a640c0050066 0xe5c4614c83840a 0x321e14482b4990b 0x2932644c0ef0d19) (w 0x13fa645c45d070a 0x323e3898c8d91de 0x89a55fcabf09fd 0x2fc1394c9180a2))) (q (q (w 0x8aa139c2bb056a 0x258c27f4c919922 0xad406881851702 0x119428885d7056e) (w 0x325663487d49927 0x3743b64c978c2e 0x34415b87bb1933 0x119448786c9089e)) (q (w 0x325e64b84030bae 0x325c4a889891925 0x70c1154c938b12 0x2fbc1f14c978392) (w 0x2f9619d8be49937 0x327619d83a907c1 0x204264fc5330b09 0xe142ef4811828a)))) (q (q (q (w 0x258c2294ca188ba 0x183c26c84030a06 0x328e188882692c7 0x2092652c9ef09a5) (w 0x2de44134ca780fe 0x32a623c89e296f3 0x181a554c4571551 0x13bc2b546078876)) (q (w 0x29d62768a748ad7 0x2e4a4efc61513bd 0x3c4014b938606 0x270630989c09007) (w 0x30124e8c61513a1 0x12fc5c04c05898e 0x30b60788c2c9703 0x28a2606cc211819))) (q (q (w 0x13043db4a298982 0x2bb62618aec8f6f 0x2a92543c4c9150d 0x13042c54aa58982) (w 0x308623e8b148b17 0x2c4a19fc33f1645 0x184c40f4b13898e 0x2c8e2638b52903f)) (q (w 0x31825a9c16317ad 0x11f46504bd78c32 0x1ca61a0872898c3 0x302234dc4c10d35) (w 0x264c62c4c0982be 0x12e60bf84b898b3 0x286247bc61911ed 0x131457d4a198c26))))))))) (q (q (q (q (q (q (q (q (w 0x2a3e19d8a8e95f7 0x1a42494c6131251 0x139c57146918c2e 0x255e25f895695c7) (w 0x25da40ec4e51039 0x130c51a49778c2e 0x24f6188893c946b 0x26ea0c3c15d030d)) (q (w 0x131c4b649bb89ca 0x55630e815492db 0x2a62349c3130d25 0x13243ca4a99898a) (w 0x1ffe30987fe8f2b 0x2b7255ac61b1569 0x186c50b4add8c36 0x3dc00380f8942f))) (q (q (w 0x3e625f8b8281ef 0x2c8a5c1c47d168d 0x17ac61c4b238632 0x1c0630c87009873) (w 0x5524b5c4c112d5 0x12fc63e41558482 0x2b5e2628ad698fb 0x202349c61d0d25)) (q (w 0x2b82040c6250c76 0x684588463b8052 0x328606c877695c3 0x1a42655c24b0b09) (w 0x136427f4cad85fe 0x24c62a98930995f 0x32c601985051729 0x13b41028c110fad)))) (q (q (q (w 0x7923ebc5850b06 0x32ce1138c9103fa 0x1c8265acbef07b9 0x13bc2c04cb78676) (w 0xd3c45d4cb989da 0xdc42304cbb90ee 0x32fe01482ba997b 0x316265bccb70a75)) (q (w 0x32741b94cc18346 0x331602c83e09987 0x14f2663ccc10575 0x114229ec509160a) (w 0x144c46749a19342 0x2c0c2914cc99176 0x333629385da9997 0x333e047808d0d19))) (q (q (w 0xad2668c08f0c41 0xa2415b4cd384ca 0x144c4654cd58bb6 0x144c4604cd7916e) (w 0x3c5da4cd99166 0x3400786da99b7 0x143a66ec8ad0012 0x16844444c1b9836)) (q (w 0x1532670c88519bf 0x2f408f4ce3872e 0x3244014809299cb 0x24b42fd4ce78456) (w 0xe3401c4ce995da 0x33ae04580a2871b 0xf74676c4990999 0x2c05e8c4099df))))) (q (q (q (q (w 0x33c6201858e9883 0x27ba679c46f0ed9 0x125422e4cf5896a 0x136455f85f899ef) (w 0x3d255fc60d0aa2 0x16844584cf98062 0x302a67dc8ad1152 0x3c36d892f0b42)) (q (w 0x33f667d8009001a 0x24006800f02d5 0x68c29e4cff89d6 0x340e13188029a03) (w 0x21ca682c00f02c9 0x2312683c76507de 0x2252684c8c90b42 0x15da685c7af094a))) (q (q (w 0x13642898591133e 0x7ac593499f8c1a 0x343e0af80471a1b 0x1a2a688c5eb0f89) (w 0x168441b468b8cb6 0x345606d8b809a27 0x299a409c813104d 0x10ec59e4d1789b2)) (q (w 0x245626c89149a33 0x172a5abcb570a71 0x19bc3524d1b8a26 0x123c0f6842d03ae) (w 0xcc43078127024a 0x40c3164125808e 0x90c60a41ed820a 0x98c179442d9672)))) (q (q (q (w 0x313c3e7466f8606 0x29e401782b69673 0x340c15b4a7984da 0x3476017819d189f) (w 0xad268fc66b03ad 0x1f2460a8d0305b2 0xf5c1a48be09a43 0x183c0ed822d00d6)) (q (w 0x34961cb8d109a47 0x98c135852f0859 0x10b60d182b50bb6 0x90c693c1db044d) (w 0x1d2421682db1a42 0x315a216c1a307de 0x149c2c285db05b2 0x1ef44bd842d0f9e))) (q (q (w 0x34a60d18c24885b 0x10b460086b11a45 0x90c3a4822f0c1a 0x76c0d182270bd2) (w 0x2f4179442d8f7a 0x333c1358b2f0d63 0x144421687c11a47 0x315c0ff87cf1a52)) (q (w 0x76c0d18971044e 0x1ef416d82d9182a 0x8b40ff8d22885b 0x1f12691c1db044e) (w 0x17ac3e687d51446 0x1d24116806b0bca 0x348e0ed8d230f82 0x113a695c47b01e9)))))) (q (q (q (q (q (w 0x17943ea4d2d92c2 0x34c662b897a9a5f 0x348e11782431a45 0xad2699c04f0d19) (w 0x2f7c0e6817104d6 0x17a43de4d358a12 0x1f0c23789a09a6f 0x2cbc07787d301a2)) (q (w 0x144434683491a42 0x14245ef850f1a6a 0xafc3de860f0c1a 0x26ac36149a18eda) (w 0x258423785e5089e 0x315434680ef0f86 0x1f2468182bd01a2 0x26243e8876d0c1e))) (q (q (w 0x8ac26e89a10f96 0x1ef44a881db03be 0x34d63e98d3712f6 0x153c28985810f9d) (w 0x1bec38e85490b9e 0x1f4c30686c70d82 0x3443e1846f1a5a 0x7443078b2f01de)) (q (w 0x26243b682bf0f9a 0x8ac26e89a10f96 0x1ef44a881db03be 0x7343e98d3712f6) (w 0xbb461649a19a6a 0x25ec3de81df0d1a 0x34943de4d2d92a2 0x34e62f289aa9a4b)))) (q (q (q (w 0xafc3de860d0b9a 0x168c33f4d3b8fa6 0x19fe2ca858f04be 0xe4469283e50f81) (w 0x1bdc281854d0692 0x88c69d871d0dc2 0x74469689a1030a 0x1f2a692c97b0f9a)) (q (w 0x13744a88d251246 0x15d2692c97b0b12 0x1c740c281a30dc2 0x14440e685cf1a6a) (w 0xafc4bd89510c1a 0x305416c8d250fa6 0x1f2c4c481db032e 0x25ec3de89510346))) (q (q (w 0x26b433f45758b12 0x2f743e286e3072a 0xd241fc841b0a06 0x1194239846108be) (w 0xb644c487d30aea 0x30543e580a704ea 0x65c0d182af0d1a 0x1f1c3df81850342)) (q (w 0x77c0ed81d10622 0x1db44bd87bd0f9a 0x34b22bac9510b12 0x348233fc5751342) (w 0x15d433f8bdd85b6 0x1ef44bd81db12a2 0x19fe5ee87bc8aeb 0x26843468c55186d))))) (q (q (q (q (w 0x77c0ed89510cfe 0x1f3a33fc97b0f7a 0x1524289854f0b06 0x1c7437086f709fe) (w 0x26243e9846f1a76 0x68c60a87cb05b2 0x254433f8185032e 0x1ef43e681db03a2)) (q (w 0x1f0c2c4876d12f6 0x267418345758aea 0x26243e284a5072e 0x1e4430685e90bd6) (w 0x3442183c7bd060a 0x1f04045874902aa 0xc143c8897b060e 0x1f5c3e743078f7a))) (q (q (w 0x68c3e587cd060e 0x76c0ff81f9044e 0xafc3de828b182a 0x160a183c31312f6) (w 0x1d2233fc17d18ae 0xcb43c8808b02aa 0x884027868d0222 0x17ac3e287cd057e)) (q (w 0x454346432d8f7a 0x1d240aa87910222 0xbcc19682290486 0xafc0d082ab055e) (w 0x25ec0ed817d060e 0x1ef42f587c50f9a 0x554691822682ab 0x25ec0ed867f0f9e)))) (q (q (q (w 0xdec09241558f7a 0x13fc28185490766 0x1b8437b81270922 0x1cd43968649022e) (w 0x54c17f84a50bfa 0x13c34681110f22 0x68415582f30202 0x80c1138229030a)) (q (w 0x1f2c4c481550a9e 0x1db4307860d0f8e 0x25ec0ed85e90626 0x17ac3e287cd060e) (w 0x174c21641258f7a 0xb9409287bd1a52 0x2e02092c97b02fa 0x13c4b8412788de))) (q (q (w 0x3bc34681df05e6 0x1c7436081270f86 0x34428880310b96 0x68c15e85090a1e) (w 0x1db415f87bd0c1a 0x77c33082f282ab 0x1ef415780ef0d1a 0x6145de432d985a)) (q (w 0x1f0c19682bd08c6 0x1ce42c783f912c2 0x17a44c487d10dc2 0xfe45d143b38f7a) (w 0xaf422f8349030a 0x11bc3e1832d08c2 0xecc38e85cd08ca 0x26ac0aa87cb1312))))))) (q (q (q (q (q (q (w 0x17ac3e884dd0f8a 0x305416c87d30bd2 0x17bc18381251a06 0xafc3de860d0f92) (w 0x1f42092c97b0eda 0x34ba0aacd370aea 0x89a092c7bd024a 0x25ec0e281bf02aa)) (q (w 0x30b46444125824a 0x496092895082ab 0x1dca183c02b197d 0x3d415b8cd504da) (w 0x16f2196c47b0bb6 0x1f021d9c26d04c6 0x31a4196442d87c6 0xcb63de812512a2))) (q (q (w 0xecc0be8d1d0569 0x29e42ed84390ee6 0x4943de87c9065a 0x25ea196cc6912a2) (w 0x34c458745758342 0x98c4bd8971044a 0x1ef41838575056a 0xcb41c48951024a)) (q (w 0x192662b82268aeb 0x25440928d2b0575 0x159c2c146618aea 0x98c6818c5713e6) (w 0x4943de87c9056e 0x454337467f92a2 0x3304695867e8cdf 0x15d433081c312f6)))) (q (q (q (w 0x2544092832d0ba2 0x127c54c87c0865b 0x133438187cd0f8a 0x16d42f589611312) (w 0x14c428885dd0f7a 0xcb42ef85270f96 0x15d63e18951024a 0x19863de87d705e5)) (q (w 0x275433082b10c91 0x25441058c1518ae 0x2bcc51983708cc3 0x16d42ba85eb05e6) (w 0x1ef413182930b76 0x177c29385310bba 0x1a344a88125065a 0x262438784fe8aeb))) (q (q (w 0xadc12b826d0fa2 0x15d43248661030a 0x17742cf85110f7a 0xcb42ef85270f96) (w 0x30ba2bac951024a 0x4942ba8661860e 0x494330457592a2 0x8bc511466192a2)) (q (w 0x20c64887c10e92 0x25c40d1806b199e 0x16f43e2833d0a72 0x1f543de85e90bd6) (w 0x198434687cf18d2 0x25443e6817d0aea 0x1774092832d0bbe 0x177233fc125065a))))) (q (q (q (q (w 0x30643e047d7824a 0xe1463083dd0f86 0x10942ef87c500ae 0xbcc3e88b3d1312) (w 0xa4c2dd85b50bd6 0x68c3e587d70b3e 0x30546908d03030a 0x15d4330868d0cfe)) (q (w 0x254409287bd0f92 0x89a2bac32d18d2 0x65c092832d1412 0xcb64bd857512a2) (w 0x183c2ee8c930bb5 0x1f2c3de85eb0f8a 0x254415a897b0346 0x14446464575824a))) (q (q (w 0x1dcc2c785df0e26 0x26242ba859f0526 0x1f444bd81a30f96 0x1f0c2f482f312c2) (w 0xadc0c280ef017a 0x31a4196826b056a 0xcb64a881250f7a 0x26244b086c3024d)) (q (w 0x3bc4d587cb0f86 0x1f143b681a301a2 0x17ac15a82b70fa2 0x1f4c09285e50bd2) (w 0x19863de895104d6 0x183c2528ac11381 0x1b0e19686608cff 0x9ac17980bd056d)))) (q (q (q (w 0x1b0e361897a8e27 0x1db23ebc0291a65 0x144c55f499d85ae 0x267446e49a18b42) (w 0x4944a882b5030a 0x23763de87d30bca 0x156434f8d1f0a99 0x27042fc8b01090e)) (q (w 0x168430686f9129a 0x2944281448787fe 0x121c38f86e30b9a 0x25843e1876d05ae) (w 0x18343e387bf07f2 0x6142f587c50f9a 0x16840928951056a 0xc4c3e885e50faa))) (q (q (w 0x121e3de85e91312 0x1e442c183031a61 0x27042fc84a50a9e 0x121c2c787390e5a) (w 0x26843e788dd0a32 0x25ec0d187cb1312 0xbc2d0868d0076 0x1f543e887c5030a)) (q (w 0xb9c15a82b70f9a 0xbd42f285e90bd6 0x254409287bd0c1a 0x1efe361832d0fa6) (w 0x8b413180290565 0x4943de81a10c92 0x1f12159c97b12a2 0x17ac08082ff0cfe)))))) (q (q (q (q (q (w 0x98c33782f30f22 0x17a43e8832d0fa6 0x1a343de89510f7e 0x1f0a33fc6c30566) (w 0xd3c15883491872 0x6143e082f30a06 0x315c324898d1482 0x25ec3df89510f7a)) (q (w 0x267636182b30d1a 0x1f5433f82ff090d 0x98c33787910bca 0xec28c89510f7a) (w 0x144c3e782b30d1a 0xace361832d0fa6 0x1c3a243c9ad0b21 0x2624179899d04ae))) (q (q (w 0xacc337cc571482 0x1f4c28987cf12f6 0x17a43e886c3065a 0x19ba159c7bd0f7e) (w 0x1efc2f487d10d86 0x2372337c97b0f7a 0x25443de866f04c6 0x2372337c2b3065a)) (q (w 0xc744cf467f865a 0x1f344d887d50aa2 0x1f4419687d30bca 0x95c3de89510bd2) (w 0xacc33787cf0cfe 0x89c0e4853c8567 0x15b44bd81a31246 0x137415987cb065a)))) (q (q (q (w 0xc763de89510bd2 0x68c32482630569 0x254409287bd12f6 0x192418e87ce8c93) (w 0x2a62159c2b30f96 0x34e4159431d8806 0x1ef419685e90fa2 0xad464b8d028567)) (q (w 0x163a196c1a1060e 0x25844c4859f191e 0x19843e187cb0aea 0xadc0aa81850346) (w 0xcb4346826b056a 0x254409287c90a22 0x1ef44bd81df03b6 0x10b2196c7d10566))) (q (q (w 0x1f144b18349069e 0x88c06885eb0f86 0xad415b8155030a 0x77c4a8812504d6) (w 0x10b615987bd0f9a 0x1a340d082ed0569 0xcb449187cb085a 0x1f440ef8951024a)) (q (w 0xacc3de897b09ba 0xace65b8584824b 0xad2196c0ef056d 0x17a4092442d8346) (w 0x14466241258f7a 0x184c39889c08aeb 0x198608d8a408c93 0x177a337c34f0f81))))) (q (q (q (q (w 0x33fa33fc5db0ee6 0xf62361c2d905b6 0xf72387c90f0d6e 0x1dda398c45d092a) (w 0x1efe3c587738bd2 0x23763bf84c30ed9 0x25463bd84c90ed9 0x1e0c006800f0ee1)) (q (w 0x1bc24b1c7830012 0x2284007800d0012 0x3c0048166933b 0x3400487e2933f) (w 0xc724d0c86b001e 0x149c575431d89b2 0x242f287de9363 0x223a4eac00f001a))) (q (q (w 0x17944224a0989b2 0x3a406c877c9447 0x18ce0c5863294a3 0x8a253cc0d108bd) (w 0x2afe002802b03ca 0x2b0626084c30f81 0x20fa575c1070f35 0x2c063bb87bd01b6)) (q (w 0x1e12587ca5116f1 0x30a44124b7981b2 0x340084ba39062 0x3c00486aa977b) (w 0x302a355c89d001a 0x2f343084bdd801e 0x20dc0c588b8979b 0x194626486509817)))) (q (q (q (w 0x2ec260cc0e9054d 0x30a610c8215007e 0xca221cc4390b85 0x53419345c3846e) (w 0xb640794c89858e 0x492646c00b000a 0xc6c0924c8f862a 0x13c427685d89927)) (q (w 0x1440248208996f 0xd3c1cb88b28093 0x231a104c3d707aa 0x1f2a65fc61d0c36) (w 0x2a9a667c785029a 0x185c6744aa78592 0x27da674c2ff094a 0xfbc54549f782fa))) (q (q (w 0xbe45504d118c2a 0x16b45a787189543 0x16241394d1f84fe 0x29c60d28a709a43) (w 0x14f20c9c01d0325 0x1f0a691c509192e 0x17cc2bb4d25961e 0x5343be4d298b96)) (q (w 0x34c604489989a5b 0x262a699c06b16a9 0x27dc0f24d358106 0x34ee37d85489a73) (w 0x306a69ec08d0451 0x9c0514d3f97be 0x3506047891a804f 0x34e26a1c3a30ff5)))))))) (q (q (q (q (q (q (q (w 0xf8269cc2271922 0x31d26a2c0850746 0x19642af4c758336 0x1966035822a8abf) (w 0x351e03581850449 0x2e526a4c0e50c3d 0x10ac2d74d4b8056 0x353629885848b5f)) (q (w 0x14926a7c6191a35 0x354627f850306f6 0x160c4ca83c1068d 0x352606f8d489aa7) (w 0x35562698aaf13e5 0x12d46abc9f309a5 0x16526adc4d11ab3 0x16422d7c5910b5e))) (q (q (w 0x1b740b784db0b4a 0x1ec03b862a9abb 0x15dc1bf85229abf 0x148e0f881f50af2) (w 0x209a6a9c4371aa5 0x35c3be4d61936e 0x16142b38b169ac7 0x31545d74b178b06)) (q (w 0x68c5d982b51922 0x31641448c5a98ab 0x359e26c85949acb 0x17725c7cc91171d) (w 0x2c942dc85390712 0x29ae0e68a6a9ad3 0x15826b5c1850a01 0x144c48244bb8976)))) (q (q (q (w 0x28f437c854c920b 0x1bd46a84d6d89b2 0x2ab26b8c62f1adf 0x5646ad4d73895a) (w 0x35de0cb82729aeb 0x133a699cd330a95 0x34b43e14d7993e6 0x1ebc2d087b29a5b)) (q (w 0x35f620189b89af7 0x2c8a130ca8d04c1 0x17d42e64a8d80e6 0x2b7a2fac71d064e) (w 0x231a6bfc303060a 0x19140874d81958a 0x8ac2654d838c4a 0x8bc03581850422))) (q (q (w 0x58405882609b0b 0x31460478c5084c3 0xcaa6c3c34907bd 0x362e1628d89847a) (w 0x1e7a180c68b0601 0x1f46c1468b85fe 0x7fc48f4d8380f2 0x23c1164d8d840a)) (q (w 0x36462018aec9b1f 0xeca297c52f0a19 0x93c2c243b38876 0x90c1144d938a66) (w 0x329c3dd4d9583b6 0x26f440a8774994f 0x10fc5878c98902b 0x36c03f813e9933))))) (q (q (q (q (w 0x91c0cb822a9b2f 0x366e11b87369b33 0x47a4cfc00d133d 0x2e026cec00f001a) (w 0x1aa41ac4d9f927e 0x62c1a788f09b43 0x2f764548bdc9b47 0xad202cc059074d)) (q (w 0xbfc46443a782ca 0x41c4494da58f5a 0x187c37e4da78f5a 0x36ae32a8b9a9b53) (w 0x17226d6c19f04e5 0xaea6d7c4e909ca 0x8641958185057e 0x36ce1cb87609b63))) (q (q (w 0x20a26dac5270bbd 0x1a726dbc87901d2 0x18d45cd4db98212 0x36f61bc83589b77) (w 0x2ef6004800f1779 0x48600280070241 0x3b21d3c169074d 0x8dc55340ed8c7a)) (q (w 0x7d4180463d8c36 0x366e30e8d9a83eb 0x43631286450219 0x3052322c9c90bbd) (w 0x21c24e4c3050606 0x21d26dfc86f0aa2 0x33726e0c8250592 0x1b626e1cadf0592)))) (q (q (q (w 0x1b660068009001e 0x34004800f0dad 0x371e03583de9b8b 0x1a726e4c185183d) (w 0x158c54143fd87fa 0x2e04098848e9b97 0xe6c2494dcd8806 0x7dc4cf4dcf8216)) (q (w 0x374e0c58cae9ba3 0x213a6d5cdab0da9 0x3756423884b1a36 0x2a926ebcb9b1081) (w 0x1fc3de4dab9b56 0x375c3cd4dd9907a 0x3400487ea9baf 0x36c3c64ddb801e))) (q (q (w 0x37164528dc49bbb 0x376a6efc34f1169 0xb643734ddb911a 0x1d763ae8bbc8dcf) (w 0x21da5dec0710ea5 0x10f40664de19b7e 0x20f2096c129025a 0x4fa21ecc931806)) (q (w 0xef42c14bbd977a 0x1182649ca951266 0x17c0514de396ee 0x3bc078816a80bf) (w 0x232450c88c49bcb 0x37a66ec82189bcf 0x378e1b38bcf1bc5 0x2a0458a8d431265)))))) (q (q (q (q (q (w 0xd9c5e78b7711fa 0x378a540c53d09e6 0xcc5e04b7789e6 0x2f062308a1b1622) (w 0x231a6a1c1791b59 0xd9c2304dad9bce 0x340048d049bc7 0x379e29585849a0b)) (q (w 0x28426f5ca311775 0x2102508c03108b2 0x37be3cd8ded820e 0x2fda6f8c0330355) (w 0x37ce46288bd1a12 0x1cea6fac9d10f0d 0x7242844df78aa2 0x1e9c36c4df9833e))) (q (q (w 0x1e9e2cc82bc8db3 0x32620e7c1cf0719 0x13145ff438d8532 0x309e2608c2697ff) (w 0x335264cc4c31b9d 0x2fc6204cd585b2 0x204618c88109883 0x2432644c3111911)) (q (w 0x186462f490d8c3a 0xb8e18982e298bf 0x332a6c5c3111b15 0x57c5934ccb89ca) (w 0x34360af8d0c964f 0x365a2afc4e70abd 0xc5c4a44d97898a 0x18f618b863c9293)))) (q (q (q (w 0x18ca25dc4e70975 0x12fc1044633862e 0x268e30989a28413 0x148a553c311154d) (w 0x5fc58b416d82da 0x2c5e2648c028a47 0x316a262c4c51b45 0x13043874c039326)) (q (w 0x316e4c98d648e1f 0x3732329c4c90ca5 0x2f43eb44bf897e 0x306618c8c188faf) (w 0x236a486c3131219 0x130463748db8632 0x31be18d8d968983 0x2a2a553c61b154d))) (q (q (w 0x32e46a94a8b8c2a 0x359612685229aa7 0x131258bc31b162d 0x37cc45a44c5862e) (w 0x3e44294d97918e 0x28026d1c32f10be 0x1e2446388831a12 0x18ec0168baa9403)) (q (w 0x18ee0fe899e805b 0x14fa5d5c1f703c5 0x1f2a29fc955135a 0x1c2c241466f8cde) (w 0x31fc41f4dcd89a6 0x2104252879a9b9f 0x23d450c8cc89bf7 0x1d1e0a587469bfb))))) (q (q (q (q (w 0x1db20a3c1471735 0x5143d64a2d945a 0x5143a34dff8f9e 0xd3c4474747945a) (w 0x3732700c4511702 0x317a573c4d315ce 0x28345734dcd8aa2 0x2b9e25584d0941b)) (q (w 0x1c1e62f870711c9 0x2d9a701c26b02d1 0x37f466b4b678006 0x11bc3c24dfd91ea) (w 0x16843c74e0590fe 0xace15985829c0f 0x17f42fc84a51af5 0x25b261fc5f9187e))) (q (q (w 0x1e3c43b8cbb00e6 0x35ee44487d50ed2 0x1a8a6fecdfd1b59 0x320c15943f387e6) (w 0x38260e18b8e9907 0x1e22705c5850566 0x845a64dff9bfe 0x11c5934b4d89fe)) (q (w 0x5bc1f883f29c1b 0xfce10f83e087e3 0xdf26bbc1791aed 0x70c540437d95c6) (w 0x2a0659a8bbb16ee 0x1e32571c5eb1b4d 0x320415e4145828a 0x32061b38dea96ef)))) (q (q (q (w 0x129c2548529068d 0x2d2620e8b489bd7 0x28b43c881510e91 0x27d428141518e8e) (w 0x11841fc83490b2a 0x61465749f588be 0x383e2f18840945b 0x267a708c26b0659)) (q (w 0x65c6484e1383b6 0x385e137832c9c2b 0x1a4a70cc0db0f11 0x3bc4f0469385ae) (w 0x31c5884e1b84d6 0x17944254e1d857a 0x388616b878a9c3f 0x10e2711c90b1219))) (q (q (w 0x21ca21cc59d0bc2 0x28741714e25869e 0x10c465e42e38626 0x233250ec425067a) (w 0x20c5c24cbd8bca 0x359e2018d669c4f 0x2e042288e25116d 0x287650e89d69c4b)) (q (w 0xd1a6c4c2d51b11 0x92470a4e299526 0xd0c1de89ec9c2b 0x38ae54b83dd0676) (w 0x38b61248197044d 0xcb2717c4d9108d 0x13043e044398872 0x13646714e318f9a))))))) (q (q (q (q (q (q (w 0xff620383fc9c67 0x117a71ac34907c5 0xa448d4e3788ca 0x142f385eb1622) (w 0x20fa71cc1a1000e 0x17ac71dc7bd098e 0x38fe01983e29c7b 0x39063e684c71101)) (q (w 0x1332721c39f13e5 0x10441b283470952 0x11ec22f8461196e 0x24ac1b2ce3d01e2) (w 0x1f1426488669c8b 0x11841b48ac19582 0xd9472280f108f6 0x39160e2825486cb))) (q (q (w 0x110622084451741 0x11161cf8b3707bd 0x13642a88ba90e49 0x22c467d851311ca) (w 0x227445088a9114a 0x182c4f78639115a 0xd94003844508ca 0xda423089d90bce)) (q (w 0x3502222ce3d01e2 0x1422286398342 0x1f24264886a888b 0x11842088b088e4b) (w 0x1db2584c9ef1486 0x1c1a59bc7cf0d26 0x30ec43b8551046e 0x2cdc264886f10e2)))) (q (q (q (w 0x1f2c264886c8e0f 0x11945238706966f 0x1c1c5e08a428e0f 0x2cdc1b2898301e2) (w 0x5343bd470792de 0x12a457087069487 0x178c22287251612 0x179c71e80f1000e)) (q (w 0x1f3c2648870888b 0x8b40e28e128e0f 0x17ac2224ba98456 0x27c424d8a44888b) (w 0x37a25e0ce3d01e2 0xb5c195868f0ce2 0x6746118585045e 0x183c3058b11030a))) (q (q (w 0x13440a18983000e 0x12a44a883650bce 0x38f439280f11612 0x17ac2228bc112de) (w 0x10645f043659c72 0xd940d38abd06da 0x111649583659c7a 0x1f2a338c4c31081)) (q (w 0x27c24b7c88f0986 0x1e9e22280f10f4e 0x2c2644c84c30fa9 0x27c43d3802b17a9) (w 0x1114078836908c2 0x2ee400389f1084a 0x111407883651582 0x1f24261888c86cb))))) (q (q (q (q (w 0x1e9e0038bac888b 0xae2016c0070059 0x2eec2cd850d18e6 0x1f54264887693e3) (w 0x1a3426187ea975b 0x224c26187ce8fd7 0x2f0622c83dc9773 0x1ef2611c05307c5)) (q (w 0x116c1ee46718ce2 0x19c26a0c45b1846 0x384e2f38de98bd2 0x1f2c3e889970f9d) (w 0x21fc26387ca9c73 0x220c26387ce9c8f 0x1c74224870c9c93 0x26ac22088e511da))) (q (q (w 0x131c28987d11312 0x293a220ce41130a 0x1724224c34907f2 0x1ce446f8a671786) (w 0x182c39687330dc2 0x2252263c51309b2 0x25bc4cb8e390986 0x130c3e6470d9772)) (q (w 0x131c38049859122 0x22c467d88ad149f 0x38e645288a91142 0x131c2fb4e41913a) (w 0x22a43058cfb115a 0x32da263c8b10aa2 0x13244394e4b88f6 0x1f34264886e9c9b)))) (q (q (q (w 0x393672687d09c9f 0x293a56ccad91679 0x24945e14a4f8b42 0x2d1a492c60b0bee) (w 0x130c3e84e5188f2 0x110441f4e53912a 0x17ac7098e471c92 0x30c47d44418bc6)) (q (w 0x13c38e8953138a 0x1154533849d0dc2 0xf845e083dd0692 0x23344f784d9073e) (w 0x178c1b288c31162 0x61447548fb88ca 0x30c15b82bd057e 0x115424e804f12a6))) (q (q (w 0xf845e083dd0692 0xd9430589ef073e 0x2b4c47648eb88ca 0x33ec26c89971c8f) (w 0x23ac67dc8a91142 0x144c23285e311f6 0x22b2475c5eb109e 0x23ac4f188b119f6)) (q (w 0x23ae23c84650bc6 0xafc0c288f30b99 0x254c06182b7057a 0xd2422a83db009e) (w 0xe7c1f083dd1782 0x11941b2860b13de 0x342446284d913c6 0x23ac45288c7117a)))))) (q (q (q (q (q (w 0x384c5e884790bc6 0x23ce26688eb8882 0x11741ae8e39068d 0x127c25484a7092e) (w 0x23ac70988f30bc6 0x20f2475cbd10882 0x11944768997079e 0x127c26685a109b2)) (q (w 0x39345d68983149e 0x23ac59b87071c9e 0x178c2f58e130882 0xf3c52d8e3c879f) (w 0x27cc65a89fc8883 0x32dc5e348eb92d2 0x1264475847b08ba 0x110425484a7092e))) (q (q (w 0xf3c2f18e1306ca 0x23ae2f18ad88883 0x133424bc4971915 0x2ff4475833d13fa) (w 0xf3c22089390e4a 0x27e21e7ce130bc6 0x387415b8185057e 0x144c5548425018e)) (q (w 0x1faa220c47508ca 0xd9448e846301de 0x2712475cac11256 0x299c370871d05ae) (w 0x11144f788eb0692 0x136422088dd08ca 0x25bc2f28e53130a 0x2f0c4c244419256)))) (q (q (q (w 0x13644c248f387f2 0x23cc475834911da 0x16842e4871d0e72 0x11944f784411612) (w 0x394c222892b0c16 0x19c2220c96f0a26 0x110426648eb8bca 0x11061e78bb91c26)) (q (w 0x24d45848a4f1309 0x2ee44b78441093e 0x2b047288e53088a 0x11061e78e131256) (w 0x256459e843b14b5 0x11044bf847b14b2 0x24ac56084451ca2 0x17621e7ce13079e))) (q (q (w 0x2c3459f44418c02 0x24ac547896913e6 0x178c54d8bef19de 0xf3c1b2892b151e) (w 0x11d423c8e2891e7 0x1fcc2768b5c91f7 0x27a41ae8cf68fe7 0x13b43fb491d868e)) (q (w 0x11ec47d47f79536 0x11746a087ea9273 0x25644ec835d01de 0x111447983cf1272) (w 0xf043fb495986ca 0x25a6715835d13da 0x278415e82211c15 0xf6c02789530186))))) (q (q (q (q (w 0x2f044f684550ace 0xd0c25483dd07c2 0x11ec23c87f70fe6 0x17ac47983cf06ca) (w 0x13b41a343db8bc6 0x129c24c8a9b13d2 0x178c1ed84cd0952 0x56a1edc8f3079e)) (q (w 0x28cc0428997825e 0x99c3f5830d019a 0x13441b285e904de 0x16844d78bf6861b) (w 0x182c12b830d1ca6 0xc3646e82d71612 0xaf40cb82210565 0xf845e0830d13c2))) (q (q (w 0xf041de83c5130a 0x27bc4bf89ed0ace 0x119423d847508f2 0x11144b788f3079e) (w 0xc361ed895906ca 0x214006824d00bd 0xb640ad87eb135f 0x117c2ee80ef070e)) (q (w 0x2a5c25e84330876 0x14c453e853309a6 0x11141b284cd1456 0x27e604e815a938b) (w 0x2cec53183e10b06 0x28ac2988a7d138a 0x256422288f312d2 0xc3426684d307b6)))) (q (q (q (w 0x179441f430d879e 0x13b4277857e879f 0x20f426487bc87b7 0x2b042f5830d11e7) (w 0x38f4495430d861a 0xf043018a9a92b3 0x2e940b58bba938b 0x2aea56cc36716e6)) (q (w 0x2aee26e816b1bca 0x2c36649809d1901 0x23f42688bbb0346 0x27bc4f3839f1576) (w 0x14c56c847b08f2 0x2f3c499836707c6 0x256418684f306ca 0xd962f588f2861b))) (q (q (w 0x37aa186c30d1582 0x29ac6a148f38956 0x1eec264882492b3 0x144428544c9861a) (w 0x132416689508a17 0x29ae1cf89ee92a3 0x26f42d080d911c5 0x21343de884f0eee)) (q (w 0xc34307860b1042 0x40403581430bd6 0x17ac2f1849d10a2 0x11541b283e109a2) (w 0xd941ed8a6b07ba 0x4e2471c47b08ca 0x1274393806b0202 0xb3406c85cf07c2)))))))))) (q (q (q (q (q (w 0x335c41a88cb14d6 0x2314454878b0fa2 0xd94186860f0c16 0x23b209cc47b08ca) (w 0x13642d083dd0692 0x2124427884b14d6 0x11942f58845108e 0x13741b28a810272)) (q (w 0x13440a188e308f6 0x4e62f585e310a2 0xd9409c849b16c1 0x4e626685eb1c76) (w 0x2a541de8b290b05 0xd964998bbb17a6 0xc343dd84c31051 0x13940c58d0c8937))) (q (q (w 0x140c2fc8547008e 0x2d442a4825909fa 0x13645fb83490a9e 0xd944b78e2b13da) (w 0x1b8437b8739129a 0xb342e6871d0e3e 0x1334232847911ba 0x2b04495830d0c16)) (q (w 0x25fc2d0849b088a 0x137409c89851ca6 0x2b04723870c8987 0x25bc26c8bb90b42) (w 0x130c5408a5d1ca6 0x26144bf8ac11256 0x89a261c4dd0272 0x130c58446e1845e)))) (q (q (q (w 0xa407944c38272 0x24ac52d84c28def 0x4e609c88eb0272 0xe3469244c38bce) (w 0x130c6f48138871b 0x2a541d08ad88273 0x249459b44c39266 0xfe42cf852d0aa2)) (q (w 0x31842ee85df0e0e 0x127c4a88983067e 0xafc5d68e4d0272 0xa9c28585ca8e1b) (w 0x1cd4399868911be 0x1c1c230870101a2 0x183c305852906c6 0x393c2648139093e))) (q (q (w 0x2a6a264cbad0b42 0x1c944f784ab1916 0x172a285c1390952 0x2f0c39c871d16d2) (w 0x293c383850b07f2 0x1684254849f0c16 0x2cdc09c84ab175a 0xd1c25584c91c9e)) (q (w 0x12a439289ef094e 0x14b424b44c98272 0x3934264898313fa 0xd1c727870d09ba) (w 0x12a439289ef094e 0x32a224bc1390956 0xf6c48e84c987b6 0x2272285c4a70952))))) (q (q (q (q (w 0xf7a263c8a1098e 0x117420d84950dee 0x182e1a3835d13b2 0x27ba383c4dd1501) (w 0x12a4255849f1c82 0x1324383847b0272 0x132609c849708f6 0x131a383c3670e61)) (q (w 0x1c1c30588a5196e 0x12ac24f830d0a16 0x125c26484a70952 0x125e71e85e70272) (w 0x2a5224ac49507bd 0x25a4253c9330776 0x1114560892b0272 0x293c4b744c7892e))) (q (q (w 0x13742638bb91502 0x394c4bf849f130a 0x2b0472889351612 0x125c09c84451256) (w 0x13261ae8934898f 0x131e24b8de9098d 0x23410f86b10fd5 0xa6c33882191592)) (q (w 0x18dc4d6845f17ee 0x1b8c1fc806b045e 0x2e841f085830dd6 0xeec1e0828909fa) (w 0x2bcc1a385bd0692 0x17742cf86070876 0x23fc24d860f057e 0x144472984d91582)))) (q (q (q (w 0x24ac263847b163e 0x4e424b8445126a 0xf044d982188a17 0x10cc1f0834700d6) (w 0xa9c068845f13f6 0x13fc37586370d12 0x2b0409c860f0316 0x131c23d849b088a)) (q (w 0x56a24dc4971256 0x25f42b585830496 0x29f409c893509a6 0x24ac263847b088a) (w 0x142c24d8ac9092e 0x26144b78e5309b2 0x24d458f8b950a22 0x23fc2618139088a))) (w 0x24ac56084c708f6 0x24dc30d092e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(18,13423141001),(19,7342596867239527432332),(22,8929206034601757237383),(36,584376614251204040031361687691),(44,130305953980587),(47,6494033116405420875912),(51,995390085313699978),(64,1582191371073917348503010435743750),(118,118477903405421912725274630),(123,14362787991),(124,12618090910408166268998),(134,163418362162067680691423887366),(137,86322065752154),(139,3383643),(144,119859250946183),(146,516126),(147,103367622207080622914215958),(150,56826155070416369027793036),(156,1802335),(162,1116958680500396061),(163,86441553689107622403383310),(168,10470162465),(170,64986515114354246910296094),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,911232676960712175905661231149),(183,14905419600110310195234),(184,92918531571846),(185,95117554827398),(186,99515601338502),(193,194621209362531),(195,2089335797133173826439968242941962),(200,10846928735012546469894),(201,10847144907794660253719),(202,10847144912192706764806),(204,792729753027223687),(212,819750800968704134),(213,1035923583082487942),(214,1035927981128999046),(217,7302553858654636807934968194465862),(224,1884387),(231,15637487750),(235,1342097980676988938),(236,1342130966025822218),(240,102266259734699),(241,95669055742090),(242,102266125508746),(246,123615100178952994481725446),(250,307042076660982369729160429596),(252,103915594293390),(260,100953791849970842697588750),(303,1378131176279400466),(304,34456821063449881121734662),(312,1089971177462849682),(313,8929061902373466046630),(334,168229104672791),(345,76171477306276163790143656),(367,16644513974),(369,4722789852024097996817),(384,307039355139001662269479469084),(387,101167351849095),(390,1499231),(398,284758551638698843234070356047),(406,968375087236792467),(412,277328795044833386145847509058),(415,9298280542513911234761),(427,12027664488512367419398),(428,12027736546106405347334),(429,12027736550504451858438),(434,72846304045476838572155062),(446,2329668603827925542803029412029136331589442111276283396130),(451,13356179593),(454,117659958435863),(457,2028466290842674116885172300431366),(462,12175328519691929477130),(467,828762946549137542),(473,9298262516566905512115),(481,102816552026166),(487,16980295766),(493,1974501),(504,18777373889420711654804180977653661713),(505,932356185419800747),(506,9298140864396686942298),(507,247613398288011824690650169360),(509,2028466291749516060052333485178886),(510,19109680895795185690677187267669344262),(517,12470404365078758055954),(518,12470512451469814947858),(519,12470512453668838203410),(528,65894353330339971014918343),(534,1040432681274720431),(540,5030639288877022623496438497558675),(542,510087515958978600590352048150),(544,1139547610493460696),(546,15369715807),(548,118203473354823),(579,1878064824006230066),(586,8154447284910385840270),(587,1794143),(589,133057081835615),(595,1040453024588947663),(604,9335151509361906786461),(605,307042983687456028022492430370),(607,7018560508610361091499881717309471),(608,12765628834750780792858),(609,8523377665534265516166),(610,316947410622438421332469669935),(611,2031711),(612,9335079443522538561735),(613,95663820357678),(621,194620672491619),(622,1982691),(623,1135043461982863572),(624,136355079839911),(656,13282160193960348811304),(657,1121528812594921645),(658,13282196226605859799080),(660,138554640228553),(663,1121523314097201318),(667,1117024664621465800),(668,1080992019110232232),(669,1117020816129196200),(670,9150666051479267508390),(671,69288605738238080202272175032671887442),(687,277331515939561726010775109666),(688,13429788193594314162220),(692,138554573168812),(693,138554371711148),(695,119861331747017),(698,13892935819),(707,132506721845357),(709,103367400792108542938767439),(713,1878064824006098994),(726,13724918087124272185396),(727,921139219441970303187357696050),(728,1139547611231748312),(735,1117027414004408500),(736,10551929453568162258970),(737,96718788444594050401951776),(762,68461732470946769442532983246464417824),(770,9335174027911947329752),(776,237503102304318),(783,14351864145614343323654),(784,113809588076679),(785,14499438098204019736582),(786,14647012050793696149510),(787,14315123789751604543522),(788,282280554021248159845097685010),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,1121529912375042229),(793,31435871654542306642878486),(794,3514655),(795,3547439),(796,7637789816663504404615),(797,1067478468093370536),(798,4464621024276342235168),(800,3514649),(801,3547417),(802,108208048306936699987705926),(803,3318043),(804,37783396492988639789695036),(805,3383583),(808,195616893917576365164294520846),(809,38688541092472550863355921),(810,3547423),(811,14499591230488700059682),(812,96768768655375),(813,14794739135668052885538),(814,3187043),(815,3187015),(816,8080516174183870578843),(817,3186983),(820,3186987),(823,1035941169831927838),(825,38689094494803009225408526),(827,1117010367546572857),(828,3186995),(831,9298280542513306992820),(832,3383607),(833,3449143),(834,316949224232528776009641082936),(835,2810167),(836,3547447),(837,927827293534535741),(838,80273610948638),(840,37783211921947516931080224),(841,36574175471422334178689049),(843,316941061880069820791631560718),(844,3547457),(845,316947410474810426097557692478),(846,2028448957264014187361744988487686),(847,14647165200672710262850),(848,3318087),(849,14942313105852063088706),(850,15052993570294320398402),(851,3318099),(853,1035926881885814886),(857,1508763056686776390),(858,38689574240771459292577806),(859,3514703),(860,9335092958170114023623),(861,16174678121),(862,1089951383434608754),(864,3383639),(865,1121521114201645228),(866,3449175),(868,3514711),(870,2842945),(871,170158963791684686690466828982687254134798),(873,3514715),(875,1080944184179867760),(876,810742502202245148),(877,1116972981198831736),(880,96218677297201),(882,38689094629935189986885658),(883,1139547609419407541),(888,80273610948714),(891,100065692762255),(892,3416427),(893,3481963),(896,114852565094406983399596124),(897,7896138818633998917771),(900,3481969),(901,1745056),(903,38688983890914605919617038),(904,3449203),(905,6936818046012461760659),(909,4722762847470307696671),(912,138554371571884),(913,3449191),(916,113813212414112),(917,1544791853705740358),(919,139104932888736),(923,4722789855323505426464),(925,38690238436163497690366014),(926,230906032537662),(927,233105055793214),(928,8892375604000712196296),(929,14497194187),(931,85771570913311),(934,13893189703),(935,1121528813870399686),(942,810742502202146832),(952,80273610948632),(953,1990680),(970,2596373760651725951946609912168479),(971,1121523863249158325),(979,8929206034605582499975),(987,100949254004974105169363023),(988,1117024664621359281),(991,933912),(1003,85222285762590),(1005,819735405792378934),(1007,102264380407942),(1009,927821796849270862),(1011,963869287847886934),(1015,7822338331537795268742),(1017,9298276038363789746376),(1019,9298276038363789754568),(1021,116009685147786),(1023,309521584107542002496432750654),(1025,1026919683100868776),(1027,1135006073687965820),(1029,972895730904776839),(1031,262473513392650549699564290058),(1032,86441664338046867269173273),(1033,1117010367546597430),(1034,16644489273),(1035,1135007172124975158),(1036,118211392684167),(1038,2535600816102142132265419658395682),(1039,11806479223652149010464),(1128,1094495120471548102),(1129,95667176218673),(1130,131949516423225),(1131,1612398074985767010),(1132,2629919),(1133,11437373169657520209951),(1135,3449209),(1136,316949224343213726457192120352),(1138,13872496542763753201752),(1139,227057741840446),(1140,38690090862203211029659704),(1143,3481959),(1144,316947410622438425180156444710),(1145,1085494519091929307),(1146,38690090808160015501213752),(1147,36574286196931022201487422),(1148,15200693644017212915768),(1149,76473708761179824573849815),(1150,74962256293719262832951494),(1151,118761685901447),(1152,96218677321870),(1153,37783101309060161110409278),(1154,316949224232528776009104212016),(1155,119860392173706),(1156,91277699689437103546294314),(1157,126451958202425),(1158,1441214006924009504),(1159,235304079048766),(1160,38689094494794762149904406),(1161,12483739711),(1162,108203104088588605979287631),(1163,8043712770668483002454),(1164,1396182408629731366),(1165,837765749099577482),(1167,1121528814205984944),(1168,16174096433),(1169,1044962122311065775),(1171,3481935),(1172,309521584070549409864685453341),(1173,14631485535),(1174,3121499),(1175,1134987379708313724),(1176,153825742750172195952898288667683769876514),(1177,127008023109834),(1178,139103523545288),(1179,3481903),(1180,9335137995266369200343),(1181,2629943),(1182,38687655585709916623675414),(1183,2810143),(1184,1906764406486890646808698917437462),(1185,316949224343168704206558650393),(1186,232749654376493142173167042574),(1187,118761684885527),(1188,38689426680315922522431502),(1189,1040432131183337622),(1190,3416445),(1191,14315123807345938333762),(1193,824241204979908742),(1194,3416411),(1195,27808651550416138681237526),(1196,8929264587446643253417),(1197,1139547611097399480),(1198,9298280537558256320614),(1199,9187528005075795230806),(1200,102810176348190),(1201,98967590600728),(1202,136905573990457),(1203,932353986194964614),(1205,38689574245281106435366974),(1206,217903743633626957657296543758),(1208,1040432130981970062),(1209,132505983885488),(1210,4612109390880442679325),(1211,114859759342597480827494432),(1212,138548934950973),(1213,1425471),(1216,13208413754460270542886),(1219,63228831621150),(1220,133047819984926),(1221,842269899086741643),(1222,932347939015483531),(1223,972895731307430035),(1224,38689094494794762149871630),(1225,16711983288),(1226,132505715417264),(1227,66497856779740531735527564),(1228,127007485706375),(1229,8486484158686758821927),(1230,98967590600810),(1231,1026919682631098536),(1232,927840490828922958),(1233,37783396497499936803749944),(1234,9298280542513307254996),(1235,2028404384168011861222355525255174),(1236,2170465435547780508135207559380998),(1237,1135043453391888414),(1238,3416435),(1239,596756015345034113181725843592),(1240,75264524642109965081100456),(1242,136346555850807),(1243,117653516001335),(1244,13651153631026661179442),(1245,2454431560583041301546289728946210),(1246,16643465271),(1247,66524279136286),(1248,14020088512500852293692),(1249,13208332681418425950255),(1250,132507057848541),(1251,132506990731465),(1252,851283145185796126),(1253,9298086821201158496334),(1254,131953073455153),(1255,131951059410991),(1256,14020088508102268911676),(1257,1026938926433665174),(1258,1139536062131306664),(1259,8486470663288824971398),(1260,118211393167510),(1261,14497259731),(1262,1745107),(1263,13577366650333239574576),(1264,8486326530506415587462),(1265,1026942225773961416),(1266,118211594215559),(1267,1026942225639629000),(1268,118211393175753),(1269,1080963428250878096),(1270,9150670557827942875336),(1271,125358889951436),(1272,330794342172799683370721218246018749218966),(1273,136904500256972),(1274,7505377983709173572520184189345890),(1275,16644513965),(1276,97317584863375),(1277,1026942225236975816),(1279,125359158419656),(1280,7626810007715158032282966800859192),(1281,930969599781064652067789275161),(1282,136903694680169),(1283,75264635363109006095352008),(1284,8486484121854260568154),(1285,1914089222441615402),(1286,1117012568718303392),(1287,14315123789751940145186),(1288,119310837670039),(1289,1094477526070509718),(1290,86441406115155582617075737),(1291,931027632500050764523706253337),(1292,37783396492988639521259576),(1293,1035943925054292115),(1294,599232500292500697545736077446),(1295,136903627784342),(1296,11806479191216153165853),(1297,2072805),(1298,13356005721448725102666),(1299,136905372786864),(1300,104576031414278396255133725),(1301,1135039612819636445),(1302,13208620921142909927527),(1303,1040449725517127830),(1304,932353986195153040),(1305,13892804747),(1306,2332702436106670082195404007612430),(1307,1085494518957400233),(1308,1035925232752582790),(1309,38689094494807957900247062),(1310,228707009282110),(1311,122407096840658888262115334),(1312,792729753094414482),(1313,113254932422687),(1314,13893189767),(1315,1802273),(1316,15975159621249294188566),(1317,136904768421977),(1318,8486475169637500305608),(1320,117651435413527),(1321,1035945575932575944),(1322,109413756493959),(1323,1121523865061089449),(1324,75264635363109006095343816),(1325,16711909591),(1326,1802329),(1327,8486331036855090659496),(1328,14497259677),(1329,15906570445),(1330,125359158263965),(1331,13208413754460270772294),(1332,1121523315976634537),(1334,1121523315976364201),(1335,8560329705974331457736),(1336,1040455772629491847),(1337,1121530463808970968),(1338,1080992019110232231),(1339,544757697290793402271590924428),(1340,118761685925911),(1341,9187514494833246453960),(1342,125358822719645),(1343,8486470664938361307336),(1344,74962330121229603585056975),(1345,136905372827879),(1346,316941062728683098577054122001),(1347,86441110967250403264249873),(1348,96718788214906620309930009),(1349,37783101309054662612598832),(1350,86441406191729420733243409),(1351,1035948325181448397),(1352,86441553801710807428620317),(1353,76473708761179824573751496),(1355,119860660633798),(1356,2170475350252355925755882562535503),(1357,138554640236748),(1358,1769565),(1359,13577380161132188794897),(1360,15089999657227509891106),(1361,9187573055923462799573),(1362,104576695564619044209549341),(1363,544987235649716256),(1364,119861331779735),(1365,1117012018962473160),(1366,14765236369),(1367,13758603409),(1368,95669055742095),(1369,153824247044126197521193770264095659122703),(1370,72846488039968136269070368),(1371,12507189738243388162054),(1372,9298280541963484430557),(1374,1040449725516931207),(1375,6862981525173181931655),(1376,14631419999),(1377,38690238436155800974508092),(1378,16174678125),(1379,8486466158039729242251),(1381,69521278372141448312742088),(1382,8486484176286797889736),(1383,100065692762251),(1384,14905419600110645796898),(1385,13892149319),(1386,2271889873848535090615370251567138),(1387,284758853980834210783664201807),(1388,8523368657784717525126),(1389,86441406115155032525709329),(1390,86749319432977108873510937),(1391,819754099772031030),(1392,73146875099735434166681735),(1393,8855279414280326471707),(1394,1666430276203339874),(1395,16980336800),(1396,75264524642109967228846280),(1397,837755298705039387),(1398,12765709898993713274909),(1399,15680817959912600256582),(1400,127558852821031),(1401,8929206035155875692742),(1402,1666456668710273139),(1403,1121523315976626377),(1404,132506990485703),(1405,103375480398456633684475911),(1406,12322848430735546228806),(1407,118207567044679),(1408,14362820631),(1409,13318999609771288756258),(1410,127008761258150),(1411,1040450275608019079),(1413,15200693611577592905760),(1414,4888632711090554974888707707117711),(1415,117659958239255),(1416,8929061901822569136274),(1417,12618090908207934595091),(1418,8929264583050610270409),(1419,4722722293080878473238),(1420,1121521666105204940),(1421,1121523315976560841),(1422,8560329705974532849870),(1423,76171514204269013838307544),(1424,623997044361412295409798979800),(1425,10551929453568162258958),(1426,1139547610493149365),(1427,30225064158939170161885194),(1428,100067437764751),(1429,38689906390261073732845630),(1430,2596381185873150654672487250575377),(1431,842273746773524627),(1432,968376736504135827),(1433,1612416766616059942),(1434,1044962122311327951),(1436,131949784834078),(1437,136903627743435),(1438,5111783787408652626005325860470984),(1439,1035947225669820618),(1440,13208386729564038815814),(1441,9187564044322335940742),(1442,13651153627726985224245),(1443,8929206035155875651785),(1444,8966158069548157690003),(1445,118210788769875),(1446,487301631484064890391735115939970007236679),(1447,15089945614031377539106),(1448,13208413748962376736809),(1449,29922832695026112912244742),(1450,13892698187),(1451,8855486620551492485288),(1452,972895731106373779),(1453,1094493471136735379),(1454,138554640236747),(1455,9187564043225576104141),(1457,132506721919145),(1458,981902930159960265),(1459,163424407602926079720237907974),(1461,13208332681419164295238),(1462,1040455772629557383),(1463,1044962121035997319),(1464,1089990971155439762),(1466,1040449725315375251),(1467,7969961814379671502983),(1468,1035883993079472151),(1469,1121530463137489065),(1470,130306021105862),(1471,7626978331288261530922523090657312),(1472,12618090910408166268950),(1473,9187568539678377894089),(1474,1085463728873414798),(1475,1085463729074946190),(1476,8966090515553747280019),(1477,932356186829086859),(1478,8486322025257252274310),(1479,837766299459616934),(1480,1044962122311000233),(1481,8117409665079062012051),(1483,1040428282691272873),(1484,132506990387373),(1485,86441553689108172293513230),(1486,113812742217863),(1487,118211392708743),(1489,827006212637382408263510179854),(1490,972895730300936330),(1491,139104395583661),(1492,68915671633582329186009230),(1493,97318457401482),(1495,98416425255046),(1496,16616688737389691836617105506075492358),(1497,1040432681274695830),(1498,788210208669253766),(1499,8523413684433464967302),(1501,1040455773166624934),(1502,5801229703863789675972701595099158),(1503,69823804979453883109982342),(1506,113812742193227),(1508,14698332214),(1509,12214550582),(1510,38689094494803559316799526),(1513,127008023109774),(1514,977399330801049742),(1515,13577348635934797389871),(1516,1876080),(1517,128107534688406),(1518,1089970077414260850),(1519,127008760782983),(1520,133056410730662),(1521,113812943519879),(1522,1135039611141693582),(1523,1121528813870399654),(1524,119852807692343),(1525,121510666264714),(1526,1859699),(1527,1049465171377447046),(1528,136903694917816),(1529,1035947225669755014),(1530,842269348727054478),(1532,136905372827849),(1533,113259361722383),(1535,12322888959833724805134),(1536,111225898279992691517685777),(1537,623997044361407791257462669479),(1538,12617969311018801094687),(1539,138554572284028),(1540,19948973322278186973741062),(1541,9150620988537844391975),(1542,102266662387880),(1543,102266796621887),(1544,8412526042313250930856),(1545,56826413423925238221193362),(1546,98967590600734),(1547,13614120508748389236750),(1548,11437373169657520111647),(1549,8523413693231168536710),(1550,101716571013289),(1551,127008760971335),(1552,9187568546825404866761),(1553,113813078196363),(1554,127558852501670),(1555,12322906976431257542726),(1556,27586958531725566733702461551460960173513735553030),(1557,73450730012249808406995078),(1558,968374537145409671),(1559,824254950485901447),(1560,75264155684704447117074579),(1561,9187577554024525258919),(1562,810743601982406719),(1563,842273747109200022),(1564,968382784086392978),(1565,9298248997517256466510),(1566,9298248963432396005392),(1567,63143441566232495411131400889119375420),(1568,6936818040514165268627),(1569,963870387493060671),(1570,56826413423925238221193367),(1571,8486321992267675230262),(1572,851283146326794409),(1573,1135028616763613340),(1574,1135026966354985116),(1575,68915671629080378624770198),(1576,1040445325188653191),(1577,1040455770549117063),(1578,1040432681274704047),(1579,1085466478122491934),(1580,9187577558973266985127),(1581,623997044361407791257462661287),(1582,932325396946477086),(1583,13577348635934797389872),(1585,1085466478122246174),(1586,12064621012759039246370),(1587,3825655838),(1588,2072606),(1589,981843547941068830),(1590,133056342810654),(1591,86441406191725022686732313),(1592,4908912642396202648349303235002568),(1593,131957033476281),(1594,1121523315976298665),(1595,9187528014429429596364),(1596,113813010899089),(1597,69521389070624137571532934),(1598,34760011924705551143452694),(1599,136351924822103),(1601,76171477306276164662591656),(1602,1134975281925840971),(1603,1103483076057931942),(1604,11806492700915456532505),(1605,8597218685024632193230),(1606,1121498024188764299),(1607,63),(1608,96768768655499),(1609,8892371094903123992752),(1610,1015838),(1611,128104850071694),(1612,12765628834200420605963),(1613,8597218683924583137414),(1614,981898531710288010),(1615,136905372336297),(1616,102258272624663),(1617,117659958689855),(1618,125358755643552),(1619,927841582420713487),(1621,132506721837201),(1622,37783211921947516662448157),(1623,13208386729564038815782),(1624,128106460790951),(1625,1067455378080784550),(1627,16711983320),(1628,16175112368),(1629,9298194954321929101383),(1630,133053457334386),(1631,16644964481),(1632,75264635363083714307678375),(1633,569518312424582741825109966982),(1634,113810930253963),(1635,75264635363083714307678358),(1636,9298276032309361516649),(1637,297137347494716228791800496162),(1638,1121530463808970936),(1639,15435874337),(1640,113811198763143),(1641,828762948898177171),(1642,1121523862846480534),(1643,9150675058121249792105),(1644,1117019159009247337),(1645,564555066033151200969620537478),(1646,1116991675178483832),(1647,9298122849998177460310),(1648,9298249001915302977622),(1649,13355924648408021327914),(1650,981870491076845706),(1651,7600851288121161212048),(1652,4612208486017445126173),(1653,7637744776267170939016),(1654,14698610891),(1656,13651113095330339184727),(1657,66526426882078),(1658,1026942225639727261),(1660,117661100073106),(1662,76171477310752275358351477),(1663,124806650757288),(1664,74962256293718160435437736),(1665,8412557571359201657000),(1666,1026919682631073959),(1667,8929151952371149840465),(1668,9298249016208954138736),(1669,8929206002164486258781),(1670,30225396227355194209665034),(1671,30225912776724953459679272),(1672,309519165923775795572653817873),(1673,9150404784419448447030),(1674,103367400738063698075312153),(1675,108203325485551235583762502),(1676,41875732793879927379801613684080050376),(1677,113643749955257346237980728),(1678,68915671629080378624761991),(1679,2434178864865948503441732438204450),(1680,6863017558368784269427),(1681,74962256293718159898493070),(1683,842269899086995622),(1684,62481180045575623294736281731837919280),(1685,1121515614361501830),(1686,14362001441),(1687,12550373406),(1688,127007485730951),(1689,13356375013869389955087),(1690,842269899086766219),(1691,1990686),(1692,9150422831807266676902),(1693,1914089222441812010),(1694,932341891634380939),(1695,8523413693231168536719),(1698,120410415964299),(1699,792729753093464079),(1700,117570471175457090184601610),(1701,1049465169229701263),(1702,136905372541104),(1703,13872496542763753201720),(1704,891425031574052344718489354278),(1705,132505983983792),(1706,1121521662279524497),(1707,136904500150432),(1708,1121521666373189789),(1709,136904499789981),(1710,549957784193497929607120731413282958934050),(1711,122406174417886809864421391),(1712,117659958689849),(1713,963817601337843719),(1714,1121528812594897041),(1715,111829881547431942942285874),(1716,626472924366146514227314466984),(1717,1612380482799722566),(1718,316947410622438425180424880170),(1719,1010267275345448851108805279782),(1720,487304290122605574901487157182466651111458),(1721,14698127505),(1722,136904499765393),(1723,8929061902373466005673),(1724,1121521666306441376),(1725,5111736737223424278288712071626784),(1726,111830250545370408986271794),(1727,6973711533059362496566),(1728,1116989472665108589),(1729,1825612478803387970104063732891663),(1730,423372453121941519),(1731,113813010628679),(1732,96718788480622846145724433),(1733,11806492698165737947153),(1734,1121528813870096557),(1735,932341341542989959),(1736,104576695600647841765384221),(1737,136905372278929),(1738,842269349196734606),(1739,916151800548492188689950965810),(1740,824254950418817166),(1741,4169387533112218869792),(1742,68916815309192502525001883),(1743,10588949062300115591190),(1744,14462706763836066160646),(1745,12618662935181008764995),(1746,1135039057962598461),(1747,8855419025868774957083),(1748,13466420430076284846086),(1749,2535566147130843135409465820684302),(1750,5111781311528573523746344162279480),(1751,1693423836756484184),(1752,53175245572228331539950776126208737294),(1753,648568379422629904),(1754,1121528813870317752),(1755,8043744286519219970071),(1756,136128068440738034159215693611858126782470),(1757,129660651740331165289259022),(1758,12027736552154121953286),(1759,1080977168656080974),(1760,1117005969499996217),(1761,9150404814659709632569),(1762,1080962878159519856),(1763,113813011087375),(1764,127008760193063),(1765,1139547611097522381),(1766,111225787635561995961163824),(1767,136353804664921),(1768,1026919682966642856),(1769,108203104088588605979025455),(1770,931005871798895159291025457208),(1771,708167595791297905581151739918),(1772,113262180294671),(1773,981883686357368922),(1774,1116958684124274711),(1775,8855473044873370263623),(1776,1135039061318017102),(1777,1040450275608486038),(1778,1022435325195247754),(1779,132506654736553),(1780,16309239903),(1782,981886975428763675),(1783,981886983817388059),(1784,1035937327380496551),(1785,916151800327122187177320833074),(1786,14020088508101262016536),(1787,316950433269073898224575283262),(1788,1040455771018895529),(1789,981886983818158173),(1790,343045836833112708383660386748562493915192),(1791,131951865233441),(1792,6937153602757642903437406078885910),(1793,842273747645841542),(1794,1035945570160394329),(1795,1134973634403524632),(1796,8597020504648110669993),(1798,30225912736189258144243752),(1799,16980066394),(1800,968376736571383955),(1802,1085468127255666827),(1803,1094492919300546707),(1804,1080925489058799639),(1805,69521167570066619963170950),(1806,8929174493463661822102),(1807,16980508784),(1808,133049028067385),(1809,96722551616441924534525984),(1810,6937183316948720518830955654995990),(1811,1085463728873414795),(1812,76473708761179824573808840),(1813,9150670554528602513606),(1814,1085468127255675049),(1815,1035930176594993251),(1816,12766074691113890070554),(1817,109412029908202684592807978),(1818,13892698183),(1819,118211594076249),(1823,113810661818503),(1825,9187505489833484738763),(1826,1080965627274166416),(1829,16711983319),(1832,1089990971021189321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546965,get4 s2546965 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546965 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126c285cd19140d 0x130c09c8445126a 0x2b04263847b11fe 0x125c6f484971256) (w 0x276447f80f28273 0xc3409c8b471712 0x24ac263847b1582 0x11bc3bd4139892e)) (q (w 0x111600283a8861b 0x5c60b281710a79 0x274224bc4651539 0xb744c9449b85fe) (w 0x2c72261c18102f6 0x15442a544c78a4e 0x181e24d88508b7b 0x182e3cd88491096))) (q (q (w 0x149c28481bd193d 0xb1c3bb460f9362 0x2a8c2098a7a8ce3 0x1374534441388f6) (w 0x1c1e0ef8b8c8d63 0x2142386c5eb1091 0x17ac42547258bd6 0x1cc645283468e4f)) (q (w 0x1e6a39cc2371095 0x239a3f5c77702a6 0x184c46448dd8272 0x32cc2c148e38c32) (w 0x1954408877691cf 0x1e6c55281070daa 0x210441e884910a2 0x17a42f087bd1042)))) (q (q (q (w 0x138415e48eb8272 0x138622f84610b32 0x14cc0068d6502b5 0xf6c51584130c62) (w 0x185446344138bc2 0x323c09d48ed8c26 0x17a43de84e101a2 0x3c45bb44e18272)) (q (w 0x104c52687df0b32 0x178451584e11572 0x17a44228b5b0286 0x45c32a872d0c16) (w 0x1e6c0838a290daa 0x1ef4420883d1092 0x312c2f4849f11d6 0x1e0a08bc4d30bc2))) (q (q (w 0x1da2209c82d01b2 0xb1c59644e180e6 0x1ddc3a9824101b2 0x166609c814302b2) (w 0x185c3a980d11509 0x50c0ac8bdb191e 0x21443de84d31456 0x1b5609c884514ca)) (q (w 0x1cc1f78c1713bd 0x4e40ac87530482 0xe5c36a884b09a6 0x210441e884910a2) (w 0x17a42f081170f7a 0x1f140a487a2822f 0x23ae0a6876a8dab 0xcaa48ec14d0f05))))) (q (q (q (q (w 0x1e6c16b8aa50d9a 0x299442787770fd6 0x8bc30b884508f6 0x21145158d530712) (w 0x20f44248841022e 0x323c3de85e110a2 0x24b455246cd8bd2 0x2144424879b0c16)) (q (w 0x127c3de86cd19ea 0x21042f08845022e 0x1dea08bc5e9107a 0x29ca305c87505ae) (w 0x62c33946cd8b6a 0x14cc52b46738272 0x24ae0a68744924b 0x624153492d829e))) (q (q (w 0x32dc50342cb8596 0x25a606c879892a3 0x23aa4b7c8e3119d 0xe5c51248eb8292) (w 0x25fe1178cb892fb 0xcaa4c1c2d70f05 0x25a43b54985902a 0x185c30d88ce92d3)) (q (w 0x1db40a987909367 0x21da503c8eb13fb 0x10cc53f468b8d16 0x293e0a487b29453) (w 0x25ba2e1c3130b85 0x185c44c48ed91da 0x1e7c57687c092df 0x1f3c6d386ce94af)))) (q (q (q (w 0x1d42367c139117a 0x2b0a534c75f0316 0x59c5204a6b8272 0x303253fc1150222) (w 0x14ba54ac24d049e 0x694287452f8336 0x4443f1436d86da 0x185c6034aa3822a)) (q (w 0x2b060ef81669577 0xa9c561c0d90f11 0x22d40c588329593 0x2cb621d89509613) (w 0x1cf259bc0730ea5 0x4e4553473d8272 0x1b9609c86e4954f 0xada5b0cc6b0f99))) (q (q (w 0x50c2694aa99552 0x29345148c7096d3 0x30ec43a4a29822e 0x299467a8b14949b) (w 0xa9c1178d4696e7 0x1954344832b027e 0x59a5bbc1390d32 0x2e5615e8c2d01de)) (q (w 0x4fa09dc1390275 0x4e4226413f8272 0x4f609c813c889b 0x12420a0c1390281) (w 0x4e424744918272 0x123609c848c891f 0x114a228c13908a1 0x4e422744538272)))))) (q (q (q (q (q (w 0x124e09c8492889f 0xf5a1eac13907a9 0x4e41e943d78272 0xf6609c83d887a7) (w 0x1a5a4c8c1391321 0x4e44ba46978272 0x251609c894492eb 0x28ea50cc1391431)) (q (w 0x4e44744a3b8272 0x1ffe09c87fe91d3 0x28f2308c1390c21 0x4e44874a3d8272) (w 0x1cfe09c873e921f 0x24424a1c1391285 0x4e457e49118272 0x132e09c84ca95fb))) (q (q (w 0x23c2481c1391205 0x4e459548f18272 0x23de09c88f69657 0x2e8a408c1391021) (w 0x4e439d4ba18272 0x192609c86488e77 0x2a2a5d1c1391a21 0x4e439b4a8b8272)) (q (w 0x2eb609c8d6c8e6f 0x25225dcc1391799 0x4e46c249498272 0x2a1609c8a849783) (w 0x366a31ec1390c79 0x4e46fe4bc38272 0x1a1609c8684978f 0x37da5e6c1391b59)))) (q (q (q (w 0x4e47004bcf8272 0x2ef609c8bbc97a3 0x10f247ac13911e9 0x4e429f443d8272) (w 0xb8e09c82e28a7f 0x24125fbc1391c49 0x4e44a049058272 0x25060148c2e8273)) (q (w 0x2b2a5fecdbb121d 0x301e2c18a53077a 0x233460bc5e51099 0x36c09c4c2f8c2e) (w 0x27fc51441398c1a 0x30ee36484509453 0xe36587838d0f75 0x1132587c6171111))) (q (q (w 0x1cae65d88bb0e56 0x11ec59f83db1c85 0x318630b88389897 0x22ea635c6170f1d) (w 0x2aa42ce4c718c2e 0x1ac1f18bfa9553 0x22c630b88b09903 0x32a62f4861710a1)) (q (w 0x1acc1ec4cb38bc2 0x185c43b46b3869e 0x32e630b87d4996b 0x2faa659ccb3185d) (w 0x2fae63d8a53000a 0x230a654cca9185d 0x27ec22e4cef8c2e 0x24fc2294cf787ba))))) (q (q (q (q (w 0x33ee4ff84cc927f 0x123a015c02b0359 0x8a2688c64d12aa 0x295a68cc2271a96) (w 0x219443b88670806 0xe5c104888094af 0x223c5ff88788413 0x2bae575813a9a4b)) (q (w 0x12f626689730979 0x4fa6a0c1851aa1 0xa40164d4380e6 0x2dce2568b72805b) (w 0x296a6a3c28f05b9 0x31542654d4b8956 0x170c19382bf045e 0x321c2ee4d6d8652))) (q (q (w 0xdac5f04c8785b2 0x2141f14d85834e 0x36b62f5884c9b37 0xcb26ddcd5309a5) (w 0x3bc4c7426584ca 0x202e078880a865b 0x177a4c7ca050aed 0xbfc3d74a0588b2)) (q (w 0x14e26f5c8cd1bd3 0x9043b24df797b6 0x1400580f49bfb 0x10a4059869c9c03) (w 0x740d88bb09c17 0x86410b80ab0086 0x195431b813f027a 0x106c5174bb184fa)))) (q (q (q (w 0x2e662b28b989c27 0x289a712c5b714e5 0x332a101ca830406 0x38e62bb8ccb8376) (w 0x1a641958bb10651 0x3f4054813a9763 0x18dc6d840a981a6 0x4040a04db18d32)) (q (w 0x38f632a86109c77 0x253451e4e418282 0x39263448c189c8f 0x1f42726c6990c21) (w 0x2f0a727c78b029a 0xe2c01c4bc38626 0x394e11787368717 0x11bc6478add1429))) (q (q (w 0x395617f85c295bb 0x395e32786831831 0x5a272cc15b09a1 0xf8a72dcd8f011a) (w 0x9ac0b24e5d8446 0x397e15d82b70342 0x322730c1a30a1d 0x1b92067c41f019e)) (q (w 0x100c2494e638806 0x399e26c88c09ccb 0x1e3a54cc4d91531 0x367c50a4e6981b6) (w 0x11943c7814d01b6 0x2d064778b409b3f 0x39ae29384dd1639 0x11ec232860d1af6))))))) (q (q (q (q (q (q (w 0xd24035896c9af7 0x235a4b6c3dd07c2 0x1ac36383e311de 0x257451a8b8109b2) (w 0x230c5ae896f0a22 0x36c6bd896d1c86 0x356c55781430faa 0x32a42c4856d0c1a)) (q (w 0x31ac23d8b0f08ca 0x2aec45889b313e6 0x25bc0838d9e92bb 0x32a4306896d1c86) (w 0x22c423d8b0f08ca 0x31ac4ae87b302a6 0x230a4b6ccb91366 0x22ec288872b09b2))) (q (q (w 0x25bc541857f0806 0x119465489e30782 0x27cc23d8b0f0902 0x25b455d88b11366) (w 0xf1c04f815a93c7 0x26cc4f984d10b06 0x25ba04fcabb1162 0x32a44618ad70e4a)) (q (w 0x11ec587809f0a9e 0x11944f188bb1366 0x39ac4ae896d196a 0x11ec55d8ca90b12) (w 0x158204fc96d1366 0x15340f7803f1b52 0x1b2437c8afb0a8e 0x101c37486e30d6e)))) (q (q (q (w 0x144439584fd0d66 0x32a446184d90afe 0x20141d584650ada 0x22ec1c88cb510c6) (w 0x27c1de8a831976 0x2c3c55d88b113e6 0x185c4b689b308f6 0x22c458f84cc813f)) (q (w 0x26cc6548589013e 0x16245908bea8d67 0x1acc29889ff1952 0x2aec26688b11366) (w 0x2a6467746b3813e 0x14c44ff896f0806 0x32d45878a2b0a22 0x2c84638849f0d66))) (q (q (w 0x32a42c488b1099a 0x1ace4d98abb013e 0x336a371c2190995 0x24ba392c00d0012) (w 0x2c8451488ff0c2e 0x32a42c4833f099a 0x26cc04f8abb1162 0xcb416c89af0d66)) (q (w 0x33dc1c38b1f0a66 0x134c0ad8b211452 0x29f4266843b0bba 0x1624359833f1162) (w 0x2aec4d9809f1952 0x1a41258cea8c2f 0x18cc0be8c8d0996 0x56c30b8c6105ba))))) (q (q (q (q (w 0x177406882bf070e 0xd04219843b08be 0x31c453e84d30c1a 0xd2458f85330a22) (w 0x22c45908a2919ee 0x32a42c486b3067e 0x27c2668abb1366 0x2cec4fc83e080d3)) (q (w 0x1a41c3c4bd068e 0x28a42698a7d13fe 0xcfc45884cd1642 0x27c65485890d66) (w 0xf1a034cabb1366 0x24d204fc3a10c02 0xf1e25584b316ca 0x12f603484cd07b6))) (q (q (w 0xf1e65b83c70999 0xf74029861d0dad 0x118406088ff07c6 0x32dc26684c908ba) (w 0x12f603484bd197e 0x12f2264cb9904a1 0x17845f0461788f6 0x16fc30446338442)) (q (w 0x9442f0817d1732 0x160c2bf852b0c66 0xd1c1b38bd30ac6 0x11e41ed8e29126a) (w 0x12f430b8cbf08ea 0x186c427447580d2 0x2be44e38e2a897b 0x133425583db126a)))) (q (q (q (w 0x13343018069197e 0xfcc0f1460380d2 0xfce0fb85750752 0x79230bc61d0e61) (w 0x3312319c5750bca 0x2312359c1e31562 0x1ae454b472b8c3a 0x1cc611384ca8d73)) (q (w 0x16142b185311599 0x1822458c583144e 0x149c2be85d317d6 0x18124aec8b10a62) (w 0x133449a8bf90a62 0x1a4301860587b6 0x1d0e3a183a88c07 0x2a5a4b6c61d1b89))) (q (q (w 0x2f124b7c5d9070a 0x387c03449af80d6 0x180e30189b38c3a 0x271e20185e10e55) (w 0x1a24f1c481197d 0x180c2b789f98bc6 0x1a42f284bc9533 0x294c6e583469563)) (q (w 0x180c54c83db08fe 0x2aee558806908ea 0x1a455d861d1c3d 0x14cc26486089577) (w 0x158c458857f0ba2 0x27e4301847500d2 0x22b45498aca8993 0x2a6423a8069197e)))))) (q (q (q (q (q (w 0x2b2e30d8abb13f2 0x1c944b1806b1469 0x1834634815b0612 0x9241e7814308ca) (w 0x180c4fc88b1048a 0x258e23a80691596 0x258c6ed830902b5 0x91412485d10c12)) (q (w 0x32cc45884c90afe 0x2a644f3847513f2 0x27cc1de80690e5e 0x387c55d8acb0c06) (w 0x18745ec861d00d2 0x180c23f8ab08613 0x180c23a84828993 0x212a23ac4c91532))) (q (q (w 0x18743d644c98c3a 0x27e630e889292c7 0x132254cc61d0f9d 0xc2430189f31b96) (w 0xc2603485e508ea 0x5ec0bf83db12d9 0x1e22184c3090302 0x178c4fc44758c3a)) (q (w 0x220a264c069020e 0x28d4395496d8c3a 0xe7c03589f90bc2 0x4e41a483dd07c6) (w 0x2a6423a84c912da 0x11ec4f98dcb12c6 0x133423280690c1a 0xc2426881590286)))) (q (q (q (w 0x2a3c4e389f88273 0x193c362844f00d2 0x13243068143142a 0x11fc30b815912c6) (w 0x2a6423a80db0902 0x119423d896d0612 0xd0c259872f0272 0x1a44f1847f0c2e)) (q (w 0x25bc49a4475997e 0x133465b86010966 0x1a42f18cbf08ea 0x2fcc2228b3e88eb) (w 0x2baa222ca971632 0x114436588410caa 0xc45888c69071a 0xd245f98df1000e))) (q (q (w 0x93c125809d07c6 0x183449c883f180e 0x15bc23285e10bca 0xf6c03485e30c06) (w 0x13440ac814308ea 0x4e425e424f8612 0xf6c03485e5049e 0x180c2b7893508ea)) (q (w 0x1a42f1847507b6 0x93e36984c08273 0x162c2a78aef0d8d 0xc2626c834f15ae) (w 0x2ac223ac6fd0ac1 0xc2442444bd93e6 0x34415b88288993 0x1b241918451058e))))) (q (q (q (q (w 0x13f437586e90d32 0x1324448877f09b2 0xa1c17a860d069e 0x376a143c139107a) (w 0xa1c4d0899d0612 0x175c3048b99108e 0x8bc28881c90ba2 0x1cbc2c1857f0286)) (q (w 0x12f426384b30ac6 0x178c1ed883f09ba 0x30bc558847b0bca 0x1784232813900d2) (w 0x31ba09cc9b300d2 0x5642674287829a 0xc8e2ff85d88613 0x26cc09c860500d1))) (q (q (w 0x16c435840699562 0x12dc26641398a66 0x13262f2883c897b 0x242b18b1b0fdd) (w 0x2a0c67f800f001a 0x13c42dc84c90406 0x13c65398e250272 0x15fa2c5c8dd1615)) (q (w 0x2b4c2a343238646 0x28f439186f909fa 0x13646088c350e7a 0x267435585e117ba) (w 0x1a42a785650afa 0xc8c299851107b6 0x14cc1ed89d48b63 0x24d430445ff8646)))) (q (q (q (w 0xd1a2e9c5310ba6 0x177204fc5b7013e 0x160c100809f0ba6 0x16c42ff8b9902e6) (w 0x27e1ed83230a62 0x9cc50d8b5912b9 0x28e42f085e50bc6 0x14cc16e42738b06)) (q (w 0x91404f827312b6 0x160c2ff8b990646 0x2fac266409f8b62 0xc8c29885e304e7) (w 0x123a04fc09f11fe 0x1ac4c842dd8806 0x178c1e3895c891f 0x27c2dc85dd0516))) (q (q (w 0x100c229409f8646 0x27e278809e8647 0xc9a1e3caeb1081 0x55c17144f19c9a) (w 0x16c6388873c85c7 0x24f2264c09f0991 0x30622dbc0d9029a 0xb2460c45b99276)) (q (w 0x17fe06d877a8ba7 0x180623780db089d 0x202301c14d1429 0x42c08483550482) (w 0x114c09f890d0656 0x181606d814d0c06 0x17e2306c6c908a5 0x3a448846179c8e)))))))) (q (q (q (q (q (q (q (w 0x1b1e11b858a8d63 0x28f2104c20907a9 0x32646dc45938b26 0x255425184a10926) (w 0x28f44b583510696 0x2caa1a5c3970f2a 0x1532374c4e909c6 0xd2a375c15f02c6)) (q (w 0x100c3ca86e9065e 0xe5c51e86f90dd6 0xd2e03f8140865f 0x124c0a083d108a5) (w 0x1bae08388108dd3 0x1cfa395c9270e7d 0x243444147ef9416 0x1e5e14587969273))) (q (q (w 0x24ee0bc817d04a5 0x24f62ec8d470bbd 0x185a4adc6fb0e7d 0x162a30bc5510c2a) (w 0x38342a4495d936e 0x2f041534963944a 0x209c696895c92db 0x8a4015822692bb)) (q (w 0x2576621895c8057 0x18a24b7c0c704e1 0xa9c17c89b3815a 0x1a6434483270546) (w 0x162c308823f0476 0xa9c13c89b2936f 0x1a6434483270546 0x162c308823f0476)))) (q (q (q (w 0x271e13c86289367 0xa9a4eac1a51b1d 0x35843088689071a 0x278e41380691946) (w 0x2c451f803d021d 0x4fc15289110032 0x5bc32387c3071a 0xb1c1938a2105f2)) (q (w 0x214c3f2887b0efa 0x18d44f188271a5a 0x1a43088689121e 0x2a2411d823f1946) (w 0x1a44138d2d0efa 0xf3c444868f1946 0x43e0348ca311ba 0x1f0a323c1b915a9))) (q (q (w 0x1614034822f0b6e 0x149c284877d030a 0x2ca41f045b7910e 0x16dc41349e396ba) (w 0x2a9a2dbc10f1106 0x209c4fccd2d045e 0x19dc46e88f89417 0x144433bc5c51946)) (q (w 0x338450588f98b0a 0x43c44185b70c26 0x220a2dbc3cf1112 0x2224309810f11f2) (w 0x23e61e7882713f2 0x1bd44fcc29b1aa1 0x1c441628aa10b22 0x1cf42c5873711de))))) (q (q (q (q (w 0x21ec44084d90e7e 0x282e43f8d2d0fca 0x327c0154a1b845e 0x1f0a51cc10f1106) (w 0x16445e082a1027e 0x1954477871109fe 0x184439f873d0a22 0x22042c28a0b09b2)) (q (w 0x34b40348ca31436 0x43c4418885104e 0x16dc43f83cf1112 0x2b142a448f991f2) (w 0x220426c873f0df6 0x43c4418a3903a2 0x221c651806910fe 0x1522505c8890b42))) (q (q (w 0xb142f985471a1e 0x1cfc2c587370df6 0x282c117888109b2 0x23e42d480691946) (w 0xf3c44485b710fe 0x22144138d2d10f6 0x23822dbc4dd0416 0x160c2bf822f0a22)) (q (w 0x23a616688e891c3 0x19da47cc5b712b9 0x257c443467799c2 0x209c28886771ba6) (w 0x23bc4068885021e 0x16de2db8c430e7e 0x16dc2c2822f11f1 0x43c4418881079e)))) (q (q (q (w 0x16de46e871c821f 0x20fc2f48069021d 0x19de1cb87ee821f 0x30423f7ce3d0279) (w 0x124a406c3050606 0x20c4413c403072e 0x1f4247cc829104a 0x1f043e287cd104e)) (q (w 0x257e1dd83dc92bb 0x285a3dbc72b0f6d 0x1a92505c68f0e3a 0x133250dc3eb07ce) (w 0x90439b4a3993de 0x2a6661d890e9513 0xa044d34ab1869e 0x3f40db801503e2))) (q (q (w 0x4fc07f832b0152 0x6de2d0873a8153 0xf841f1838313cd 0x269e571884a8707) (w 0x2aee52d847b1451 0x6fc04d8023006d 0x177c1c7850d07c6 0x1204296835f09a6)) (q (w 0xde26c8b2a8047 0x340c6e2828b056d 0x365a04dc197114a 0xafc15b825718b6) (w 0x18443888699064e 0x37fc64782f50e7a 0x26c18280690bd2 0x220a04dc5e50346)))))) (q (q (q (q (q (w 0x11bc391871113ea 0x2f343c4873d08ca 0xb6415f88c711da 0x22946818dc5056e) (w 0x23b42d841bf918a 0x95c1558c5b1b2e 0x323c0df81db05e6 0x17a446288bd09b2)) (q (w 0x68c45a85e5032e 0x2d2c441409b8136 0x23c473186e50692 0x44408a86d6837f) (w 0x22f425281be871f 0x61408d80691126 0x1eb408088c9116a 0x23140d0809b071e))) (q (q (w 0x14b62f285e90346 0x8bc121874712e9 0x13c0ed87ad0452 0x1794464852d0dae) (w 0x68404d838f0f9e 0x22f403481be8a5b 0x224c2f484a5118a 0x40446488b5023a)) (q (w 0x231c6848cac837f 0xafc16c8dff0bd2 0x129472f87ad1192 0x6fc36b811b1126) (w 0x68c0c2852d1b8a 0x1eb42f288c9032e 0x323c0d0809b071e 0x37120dfc2bb0137)))) (q (q (q (w 0xa2c1138c1d03fe 0x1d8c0a7858a8a5b 0x8b41138083045e 0x77c0df87cf057e) (w 0x16c664780690136 0x89c3a3c22f0b15 0x53c15f8069191e 0x2ea404387630f9e)) (q (w 0x22940df82630136 0x27d62d8826b0dae 0x164414183b10975 0xc9c2a4854d0bde) (w 0x1bec11c8df309b2 0x162c45a87110d32 0x6bc39e86110e7e 0x22f426e8d0317be))) (q (q (w 0x53c4fa81d103b6 0x2ea404387630f9e 0x323c46288a50ff2 0x9ac36b826304ae) (w 0x6fc15f80690b62 0x16c604d8a13118e 0x27d2509cbdf12e1 0x16c416d8dc503b6)) (q (w 0x26c15e8263037e 0x2a605483268137 0xf432086350d1e 0x264448788dd1222) (w 0x21743e78c8f029a 0x6fe03488a30ff2 0x220c11281df1729 0x5344c8846f00d6))))) (q (q (q (q (w 0x3443e78c8f037e 0x26c15682af057e 0x1e244638069038a 0x20c12a45b19b8a) (w 0x19060ef8c91045a 0x1f3c647814d1321 0x1ac034878901a2 0x5e432049f58136)) (q (w 0x220c23781be8c83 0x27d4320822d172a 0xafc06888c70b62 0x1e2404d82ad055e) (w 0xb6416d8dc48b63 0x13c67245b18b62 0x14b44a082f3071e 0xabc45285eb1752))) (q (q (w 0x76c0be809b055a 0x524488452d8b62 0x16c63e78069191e 0xbcc080838f0f5a) (w 0x2504068822d0562 0x53c542438f8136 0x21c43b187cf191e 0x1b5c1c7808d0106)) (q (w 0x250429680d10e26 0x369c2d8438f8136 0x229440687cf0f5a 0x19222d8c09b01a2) (w 0x1eb42528641991e 0x16c40ff8dc50606 0xbd417382b5032e 0x23b44628893071e)))) (q (q (q (w 0x17942f485eb1192 0x1e222d8c8c70a5a 0xb5c0df4acb829a 0x6fe3c4888308de) (w 0x34415a8baf01e2 0x26c29681df118e 0x38440df4acd8b62 0x34456681a10dae)) (q (w 0x26c29681df118e 0xcbc44941bf8b62 0x1c8c23286448b63 0xd3c26c873d1562) (w 0x325c2f2867e8c8b 0x76c15a8d0304c6 0x22944a0802f0052 0x25060df852d0136))) (q (q (w 0x2cac20185eb1125 0x330445a859f09b2 0x25045d782b50346 0x23140df852d0136) (w 0x1b5a4a0c8bd0bd2 0x220a566c0ef01e2 0x323c04d8acd1282 0xa4c660494180d2)) (q (w 0x1a46478a3c95a7 0x323c0a7899095ab 0x20c3b187cf00d2 0x3440ef822d00d6) (w 0x250204dc9410136 0x37124c5c9f51316 0x14b44c581ff15a6 0xe3c04d8197037e))))))) (q (q (q (q (q (q (w 0x26e4a081df00d2 0x1eaa0dfc14912e9 0x15321c7c8c3094a 0x5243d5452d92b6) (w 0x11446db87c49283 0xb24427495b81f2 0x27d6034858a9317 0x393c5914ad3991e)) (q (w 0x184256bc8350fa2 0x15942c14a499492 0x2bbe11b821495c7 0xea257dc249172d) (w 0x151c42d4b0b8bc6 0x1e2a587c331066a 0x10bc2d64b4b858e 0x2d665a5858a8b5b))) (q (q (w 0xf6218cc3190249 0x9144014b9980fe 0x98c71682271753 0x2fae176822c97b3) (w 0x1f0c3e586450f99 0x191664780690fa2 0x1912367c6cf1125 0x2192322c069162e)) (q (w 0x21cc437886d1ace 0x8dc4ef4bf990ce 0x1c441f18bf8983b 0x137428786450e7a) (w 0x35e2322cc8f00d2 0x30be5328aaf02b2 0x1f3c3ea8b390aed 0xc8e1a78322986b)))) (q (q (q (w 0x7ee05181fb03c5 0x30ee0a18d5b140d 0x17ac5f584cb0c8a 0xc1c15880d104ae) (w 0xab44c9803101e2 0x9b61368e03191e 0x243a322c2370f9d 0x219a5f5c0690626)) (q (w 0x2f0c40d4c4397a2 0x1092630ce4f118a 0x11ec2ee4c69886a 0x31be6d2832898d7) (w 0x31c60028a5b01e9 0x21c2646c2371191 0xecc6384c97846e 0x9b40028d2b0bba))) (q (q (w 0x9b62f282ad04d6 0xab65b88c690bb9 0x1f2c4c4848715a9 0x1c1461a43b38fa2) (w 0x356a243c8dd1322 0x1b3a4c4c1590f92 0x23243d687cf00fe 0x4ec3e746cf90e2)) (q (w 0x31a634c8655121a 0x332a1ebc3ef07ad 0x1b84265437f86fe 0x3332370cc1d13be) (w 0x18c24efc2d90b6a 0xb6413385b51552 0xc6618c8e408b6b 0x2fca318c0dd08a1))))) (q (q (q (q (w 0x65c5c74aa988b2 0x241c5ab4c719822 0x15bc49a4a7594ea 0xf6c2698ae709a2) (w 0x2d5e13682ba95cf 0x32661a389950999 0xb6c5abcb570569 0x2c6404f419d833a)) (q (w 0x13bc31d4ca38792 0x32a66cd89668c77 0x170a656c0071c35 0xc5c48445c38c3a) (w 0x180e18a86029213 0x280a65ac61d1ca9 0xc4c5774a038c26 0x32e630d8d8895df))) (q (q (w 0x27b2515c3db1455 0x2b1c52949ed87b6 0x2c7e65b8b1e958f 0x6fa18dc31b1779) (w 0x139432341bf862a 0x2ef60028ca88c8f 0x2f3a476c8ed1401 0x18644824a018c2a)) (q (w 0x187630e8d6c920b 0x256a5e7c3331c15 0xccc1fe495b887e 0x31be0348c6e87fb) (w 0x30fa59eccb71679 0x27c45174c3f8c26 0x142e65b850a93e3 0x2f1a654c6191a51)))) (q (q (q (w 0xc445bb48e391c6 0x2ec618a8bb096ef 0x23825e3c3131b61 0xc54302461b8c36) (w 0x238603483288c0b 0xc5409f864b0d1e 0x2aa60188aa8862b 0x19ca342c6190d09)) (q (w 0x184c0db4317862e 0x19ce16c8d68836f 0x238a4f8c36713e1 0x1fc26548e38b8a) (w 0x26fe4df87ba997f 0x160a32cc22f0cb1 0x178460b4cc183fa 0x8261048d24998b))) (q (q (w 0x1f52665c18516ad 0x1cac10444e189c2 0x3c407781728413 0x50c0958a06999b) (w 0x1dfc06c88288257 0x196032812e99b7 0x33863bb82d7109d 0x6a60d481bd1bcd)) (q (w 0x2e465c881c9172d 0x24a672c5050bbd 0x2262675c0070016 0x323c39b4c85990a) (w 0x33de4df87d299df 0x231a4c5c98b1041 0x1f4a687c8330592 0x1d22692c7cb1a36)))))) (q (q (q (q (q (w 0x21c2694c7cf0482 0x2142695c7cf00fe 0x23226a3c79b05fe 0x2ea26b0c78f1416) (w 0x396c1164ba98492 0x35b632f86ec9ad3 0x35e64f684790999 0x1a1e154868708a5)) (q (w 0x21c2685cd0b1199 0x3a43e54d7b9bbe 0x10dc3a04d89905e 0x2cb621b8b2c8e83) (w 0x327a6cfc03d0151 0x14446b54da58492 0x36a64e687369ad7 0x17f44bb81f30c4d))) (q (q (w 0x25de1948327036a 0x36c63b682d70fa5 0x308e1ae8c2313d1 0x1f4c23282d71431) (w 0x1f44092898909a6 0x1db40a18a070bd2 0x2abc65249899a5e 0x34be69b87d0994b)) (q (w 0x15fa67dcc4b19f5 0x17542ce49c5938a 0x10e45ad826f1c2e 0x9bc20e8b490382) (w 0x34a439b441d96b6 0x1e445038a208873 0x1d0459045d5824a 0xb5c2ea47418a4e)))) (q (q (q (w 0x270439a86990eda 0x1cb424d45d585fe 0x4943e6873591ba 0x18545328791093e) (w 0x1f2449a87d50f9e 0x1f4409286488c2b 0x34dc3a087d3093e 0x1f2449a87d50c2a)) (q (w 0x270620189428c2b 0x24d43ea82ff0c29 0x18563e48a650f22 0x1f5424f85d50fa5) (w 0x1f245328791126a 0x167c53545d58fa2 0xbfc034849f024a 0x24d43ea8a650f22))) (q (q (w 0x2cfc3e04a6b8f92 0x11ec4f387c30d36 0x27fc3e2812508ca 0x1f4430a87cb0f92) (w 0x11ec26946158baa 0x1a430a84d293cf 0x1a644b28a2096b7 0x2d6c0a189658c22)) (q (w 0x17540348a6b0c2a 0x1e4449a87d5024a 0x114a092c7c914ca 0x3ee20180f901f6) (w 0x17560348c8f1309 0x185603486110d32 0x200443089311181 0x139428985170a2a))))) (q (q (q (q (w 0x31da2bdc57b0af2 0x133425984af02fe 0x179454b883c9263 0x261626684ab0966) (w 0x30043af824312f5 0x22d4034822f147a 0x123436889550e12 0x14444c28397063a)) (q (w 0x24c449a83850a62 0x100c0bf84cd093e 0x1b462f28848863b 0x1794420431d863a) (w 0x331426684ab063a 0xc7457983ce863b 0x12bc0bf8935070a 0x110426684ab0bc2))) (q (q (w 0xe5c1ea431d899a 0x11061a78d16879f 0x24d2257c1490655 0x344409d4931908a) (w 0x2094543875092f7 0x244448780e90c6a 0x29ae2378a0a930b 0x1d6226dc4db1655)) (q (w 0x53c5d84b5b829e 0x217403489cf0ec6 0x10e242ec7f91146 0x343a21ccc8f00d2) (w 0x300603483270b86 0x1e6263bc6fb0a8d 0x2a7a688cb9b1646 0x359c45a4a9f87de)))) (q (q (q (w 0x220c4628893117a 0x21e4220888e9a2f 0x1f4a43cc8971122 0x14c56c4cf399e6) (w 0x2b6647f893307c6 0x3225a6cb4d09f9 0x54c3c64d3781ee 0x36e62f3811682a7)) (q (w 0x2ac2615c0071855 0xb5c3b54ddf81ba 0x37ce2c4833e9be3 0x382e1d683b70a8d) (w 0x6c60dd81b109fd 0x20c270bce2f1091 0x1bd42924c47988e 0x389635b83d89c37))) (q (q (w 0x2922336c66d03b1 0xd4c34e4a49830a 0x10241ff8ce30086 0x13041ec8e0b06ee) (w 0xe5c1e7896b09b2 0x1b4c39f86fb124e 0x340c15e43cf921e 0x1d8c0a787ce9c53)) (q (w 0x1c2e0ac870a9c5f 0x22ea46bc51111ad 0x1c45d84e3d8aa2 0x217c3e887651c83) (w 0x390611a8e409c8f 0x1e1a726c2d70d09 0x395644087cd0c06 0x1ea20fdcbab03f5))))))))) (q (q (q (q (q (q (q (q (w 0xfd25d5c8bb05fe 0xfd62ca85910806 0x2a5a6c2c5e91b09 0x14e41b0c33b06c2) (w 0x396c29882729cb7 0x36140e685eb0bae 0x14ec4838a4484e7 0x36142f5800504e6)) (q (w 0x159c1d44273839a 0x241e0028a450b06 0x140ce8a7516ad 0x29d41b0853694eb) (w 0x2d5c1838e3e86c3 0x1fc444d8e408a6f 0x21ea42cc75f10b2 0x138c44588a719e2))) (q (q (w 0x724603487b89d2 0xd8429b8c9d0a76 0x17ac13980051b0a 0x1da2139c273060e) (w 0xc1e3ac87671afa 0x34921b0cb5b0f89 0x144c65445379356 0x53c3b3875f0ed2)) (q (w 0x18143c1488b8a6e 0x356c3f688570f92 0xafc03483c9199e 0x179444547ed8286) (w 0x5441b084030fda 0x34b472783251c5e 0x1b2434c87050e3a 0x184446e858b0c6a)))) (q (q (q (w 0x1a464789cf121e 0xafc6c285eb0bd2 0x8ac0ed8e448fdb 0x132c04781a11b1e) (w 0x393a3f6cc8f0fda 0x1a642c583251116 0x237438e87050c22 0x23346e688be864b)) (q (w 0xf8a42bc8b71196 0x222e3f6808f14aa 0x214c3f28e410f85 0x184426587571a5a) (w 0x222c51e89ad10f6 0x17a42f58069191e 0x1d7c6b3876090a7 0x29d40a78c6c94eb))) (q (q (w 0xd861b084030b2a 0x1f2c3e28d670f99 0x216c3fa8bb096b7 0x216453a8d6700e2) (w 0x2154720875890b3 0xd845ad88590fd2 0x2734265885300d2 0x28f44d6887b0c22)) (q (w 0x36140348c8f1116 0x391a1b0c5e90bd6 0x132c1b087fd1c9e 0x26b443d8611139a) (w 0x1a4647888b147a 0xad21b0c5eb0bd2 0xd8412b82b7005e 0x1c43e743618fda))))) (q (q (q (q (w 0xef41d447e98ec6 0x14522857f0fdb 0x9ce1b082730bd6 0xaec15e81cd1a05) (w 0x388c45a436189da 0x179447648539172 0x237438e82d70d26 0x1a4308869910a6)) (q (w 0x34543e94693991e 0x221c46588970f1a 0xedc2d183f690b3 0x24145eb88e5069a) (w 0x1e24445c0f9046e 0x1dfc3be87790f16 0x1b2404a88590d26 0x237438e870517d6))) (q (q (w 0x9cc51e89ad10f6 0x17ac308869910a6 0x1a4e1e48c8f00d2 0x24145eb83b707ed) (w 0x1e242358467046e 0xede647877d0ef2 0xedc23782d71271 0x2d9c27d859487ef)) (q (w 0x3ec01e81091852 0x180c5d8827d05a6 0x100c11b8bc3121a 0x20043c688c70fa6) (w 0x221c43088cb112e 0xa64429869307ee 0x1b2431a80950026 0x184431b869917d6)))) (q (q (q (w 0x26b443d88dd0e0a 0x1a41e48c8f147a 0x1f4a07dc2730bd6 0x1f3a1fbc78d029a) (w 0x53423782d70d0a 0x1e241db888a89f7 0xfdc27d877f0ef2 0x3ec6968e4f199e)) (q (w 0x1c1438e89ad10f6 0x2fac46e8a3d0d92 0x132c139809500d2 0x17ac2f483c9191e) (w 0x2f8c3f689ec812b 0x2242f58005148a 0x2244cc809504e6 0xd0c714409584e6))) (q (q (w 0x36646c783f319a2 0x2246ca81a10456 0x25413985eb0113 0x9cc52a8b9c812b) (w 0x50c6aa8a0681f7 0xfce1268906876f 0x97c05880d518d1 0x345c13c8a0f0cf2)) (q (w 0x21ec30884f10532 0x1fe44418a3d135a 0x1e24034858b046e 0xfcc2f4858b046e) (w 0x3ec15f82d90012 0x132c0ce85eb00d2 0x9cc04a83b7191e 0x3ee2f484dc81ab)))))) (q (q (q (q (q (w 0x345206acd8501a9 0x1b2465b87c908ca 0x1e0c2f48bdd17d6 0x6040bf887d111a) (w 0x17ac64784cb01aa 0x9cc0448095033a 0xeec52240898bd6 0x3567208610812b)) (q (w 0x9ce03487390b15 0x2dba1dbc489089d 0x1b2422743f38a4e 0x2db42f384dc89f7) (w 0x2c1c4f887a68d27 0x2db40d380051bca 0x4bc17a8da88fdb 0x331c15c8267019a))) (q (q (w 0x2240908069191e 0x25423f86930fda 0x31cc394815b0286 0x34c42e8800707e6) (w 0x69c4f98a45077e 0xa45b784ed06d6 0x25454b41219332 0x1a4c1b58121099a)) (q (w 0x2b82090cb6d09ba 0x35d418d41a7800e 0x2fac48886351bde 0x1431c431b80d2) (w 0x2c0418d87bc86d7 0x323c1b584cb108a 0x202a1dfc8451876 0xefe1df83f388f6)))) (q (q (q (w 0x2241df84991489 0x2a3c4f9449987e6 0xefc24c84cd108a 0x4861f980890242) (w 0x1842014c0290c41 0xfce03483bf991e 0x1266002808d0e0d 0x6840ed8245044d)) (q (w 0x1842ba805a8c43 0x1860428a330742 0x348a31cc17913d5 0x14f2349cbdf034a) (w 0x17d20e6c509039a 0x17d636586c10d32 0xb4416a85c706f9 0x171e5e3861086fb))) (q (q (w 0x147c40e82791ab9 0x168430c85cb1a36 0x156c351837d0aba 0x6dc382872d0e22) (w 0x1e9446e873d0c92 0x280430c879d0f26 0x37c42e6437d8b42 0x18642db85a10c32)) (q (w 0x11cc3b5451f8f62 0xdf4238876a8abb 0x147c46e871d0aba 0x119454e87b10c32) (w 0xdf63d88df11432 0x2f9a238c2410ec1 0x1e3228fcd0519fe 0x129c08b455d81b2))))) (q (q (q (q (w 0x14cc5b185de8b6f 0xc461b8b108c93 0x13745f08c1b000e 0x1b742d384da8e0f) (w 0xe641cb862b0726 0x136e508893c8733 0x1fd23c9c0c513ad 0x1e760af816319c6)) (q (w 0x25843e889ab0a7d 0x14fe2f485ef0f9a 0x1e965dd83671cb9 0x1b6a3f6ccc11a31) (w 0x564652481d811a 0x216625b84d090a7 0x20d40c282c9136d 0x335c40d89230a12))) (q (q (w 0x2a2c48182370a22 0x232c26e88a70ffa 0x23964548d5a9117 0x1a8c51f84a10981) (w 0xd441a781830dba 0xd46453885f0ffa 0x22121fdc3fb0f29 0xf341fd86a390a6)) (q (w 0x229c3fe807900fa 0x22a41f583e7072e 0x2a943d783c91a0e 0x32cc647890f0da6) (w 0x1a8a1e6c8cd118a 0x1ebc1e683d906a2 0x1b4c35b88a9154a 0x1bec4be8397121e)))) (q (q (q (w 0x23346598c8f0e7e 0xf2468383eb07ce 0xd462b687d1118a 0xeda1e6c1591bf9) (w 0xb5c56e80db0bea 0x289c64988cb110a 0x232a1dbc4850fa2 0x301c46e8a5b1416)) (q (w 0x13342328995076e 0x121424f88cd1966 0x21cc03986b4876f 0x8bc3e88cb3076e) (w 0x42c1f6869c876f 0x225425184a1076e 0x2ac06b884d0bd6 0x1f443b28a85150e))) (q (q (w 0x229c42f87fd02b2 0x32cc48786350286 0x36c55843b7919a 0x289c2328885116e) (w 0x1e2c3e884cd14b6 0x1ebc51082d71196 0x50c462849f076e 0x23343088699045e)) (q (w 0x355a1dbc78b1966 0x34ca1fdc4d10952 0x12a639f89910df6 0x7ac4268ccb0429) (w 0x8c439b881b191e 0x323c39f89371036 0xb4c2c5421580d2 0x36ec26845f58466))))))) (q (q (q (q (q (q (w 0x213417f8cbc8d47 0xbdc27846dd8f5e 0x41430f8a0f059e 0x35c44288530f5e) (w 0xa1c5d8813d01a6 0x323c454807f162e 0x1f4472087650caa 0xefc3fe885f114e)) (q (w 0x206c3c58e4f00d2 0x2d5c068831a820b 0x289c5a18cfb0576 0x232c09085851a9a) (w 0xafc16b8835045e 0xc9c6448c610e6e 0x21cc34c8c8f1152 0x1a41df87d1020a))) (q (q (w 0xc6e40d878b1c9e 0x24440818d750f5d 0x1ec313861f01a6 0x232c5d8821500ee) (w 0xb5c167831f106a 0x17d445482bf058e 0x1f447208765191e 0xefc3fe885f114e)) (q (w 0x206c3c58e4f00d2 0x83c25442158636 0x214c36e45f59322 0x153c2fa80db110a) (w 0x162c462822f0b06 0x21cc18d82150d8e 0x1f447208765020a 0x1e2c72788bf077e)))) (q (q (q (w 0x22a4453885f0ffa 0x416034881b191e 0x42448880af0925 0x98210ac90f0da6) (w 0xa9401e8281002a 0x2b5c2e080fd01fe 0x217c32a86430d12 0x20d40748e4f191e)) (q (w 0xca200ac46f0fa2 0xbc5d782f305ea 0x1ac114822d045e 0x24444c8868f0202) (w 0x3440828c8f11ba 0x3f610e8584805f 0x4043e88cb31221 0x3fe0688e4f191e))) (q (q (w 0x21cc140cd430fa1 0x323c69a8d3d0eca 0x20d218dc10503be 0x323c12b82b10552) (w 0x1cda1dfc18501a2 0x8b41df82f305ea 0x8bc3e8899100d6 0x184431a86890636)) (q (w 0x77c0688c8f121e 0x393c07f8cb3020a 0x32cc01787d081ff 0x120a017c0ff1c9e) (w 0x133455484590a4e 0xea45ae83410776 0x152a18dcc9d07c2 0xc6c462855116aa))))) (q (q (q (q (w 0x74407f88bf07c6 0x1bec2f588cd005e 0x323c2f28cb30e7e 0x92c140876481ff) (w 0x153c2a888c50b06 0x41407f88730cee 0x74445f80d11c9e 0x17ac44a88cd005e)) (q (w 0x1794659890f0c6a 0x26443e8402f991e 0x323c659802f00d6 0x20d2017c0d11c9e) (w 0x8bc19440ff98aa 0xc6e23786308503 0xa02194c38309a5 0x5dc7044281991e))) (q (q (w 0x101407086e88707 0x1016142894a877f 0x2a8430b827f09e1 0x68c59745f5969e) (w 0x8ac65883e28c63 0x1ba60358ad68dbb 0xc523cac6dd0b09 0x11ec6da431580d6)) (q (w 0x162c15f8e211196 0x22147278c8f00d2 0x6f4286481b845e 0xfac71c41bd8392) (w 0x1c1417c82fd1c42 0x1cdc2c58a8b0aa2 0x323c3fe88bf11ba 0x8bc43984f31c9e)))) (q (q (q (w 0x206c65988cd118a 0x11ec3dc850c91db 0xd9c5e98de30442 0x414426802f11da) (w 0x143660b881b110a 0x23d415f82cd01fd 0x1e2c2c288cb0a22 0x1434647846508f6)) (q (w 0x133408288851966 0x117c017884c81ff 0x354c58a83470866 0x22a407f88f312e6) (w 0x37a207fc50d110a 0x28f44a689d116e6 0x323c454849f117e 0x305c65988cd110a))) (q (q (w 0x21ca286c0ff118a 0x378c45f83f912d6 0x323c426802f08be 0x342c44a8cb3110a) (w 0x341a3dccdad182e 0x296c540888b0612 0x22147278c8f09ba 0x231460b8cb3119a)) (q (w 0x22fc3dc850d01fe 0x222c1a888728613 0x323c26e88bf1502 0x305c65988cd1c9e) (w 0xc2423d80ff118a 0x21342f58895110a 0x1a3c5bf862881ff 0x192c11e823911be)))))) (q (q (q (q (q (w 0x251434b87650c9e 0xb24035808b0dd2 0x18c441a86dd01d2 0x263428886bd014e) (w 0x229c3fe858518a2 0xbc0348e4f191e 0x3fc51388cb109a 0x25b45534239820a)) (q (w 0x20d456b80e90592 0x1a2432a80ff1c9e 0x8f664780690c22 0x8f40d18707044d) (w 0x41451388cb0472 0xd8211cc0ff087e 0x8f60d189231a4e 0x8ac0c28b4b1365))) (q (q (w 0x8f441a8ad700d6 0x8e446286110caa 0x229c3fe884d005e 0x3fc0828e4f191e) (w 0x3fe3e8806909ba 0x2d2c0178bb31069 0x323c2c5884d057e 0x3fc1178e4f020a)) (q (w 0x29946f540ff80d2 0x2d6211cc8a9126a 0x8f67278c8f00d2 0x2b12184cddf10e5) (w 0x8e446685fd0502 0x393c454849f126a 0x294c184428180d2 0x282c465847b110a)))) (q (q (q (w 0x7442a583910f16 0x16142c18d190a9e 0x1334232823d045e 0x1a3c39686fb0502) (w 0x323c03488dd0e7e 0xa6407f88b71c9e 0x1cd2184c105117e 0xd463d788cd1966)) (q (w 0x133453e849f126a 0x231445f8c8f1152 0x29941a8450d8612 0x323c454849f126a) (w 0xd4618488c5117e 0x204409f82c71b3d 0x1ebc3e8878b01b2 0x1a3c31f8655079a))) (q (q (w 0x1a446e8611047a 0x1434232835109a2 0x323c453885f0ffa 0x8f618488c51c9e) (w 0x239444280151195 0x28843d7885302b2 0xb1c2788c17119a 0xa6472788a90f16)) (q (w 0x323c46e868f0c22 0x1d941208b58802b 0x566478e4f002a 0x2a9c11787ed0565) (w 0x2a6c29885351196 0x41400a88c5182e 0xcec14c80ff1c9e 0x1e2a00accb3047a))))) (q (q (q (q (w 0x393c64784651416 0x232c726878a847b 0x22dc64788a913e6 0x238a184c46501fe) (w 0x119460b88cb1c42 0x185a1a8cc8f01fe 0xc7c38c89d10b5a 0x393c45387fd0bea)) (q (w 0x23743968c17119a 0x19fa286cc8f00d2 0x2134288802f19aa 0xb3c169850d0aee) (w 0x1a446e8705057e 0x15446478015106a 0x14362e28c17119a 0xcac51083cd0f5d))) (q (q (w 0x22fc1a8878b0a1a 0x323c46288dd0d1e 0x305c46680691c9e 0xbc2eb8c4e86a3) (w 0x8bc42685850a46 0x393c64788a90b16 0x369400a883500d2 0x21ca1e6c47f020a)) (q (w 0xef42fe8b3f076e 0x8bc18f85830a9e 0x15b460b88cd01fe 0x1a446e872d079a) (w 0x27cc23d88bf191e 0xede26883511152 0x454031826314ed 0x397c3d782b70016)))) (q (q (q (w 0x213417a82ff005e 0xf3415f83b70e6e 0x323c45489f308fe 0x20d40348e4f020a) (w 0xd4460b88cd002a 0x8f41a8401589a2 0x237400a88cb09a2 0x8f200ac069191e)) (q (w 0x1a464788cb11ba 0x120411c873680c7 0x323c6a9822f00c6 0x18e00a80691c9e) (w 0x1cb411c89d1117d 0x231418488dd0676 0x323c00a849f00c6 0x5660b88cd00d2))) (q (q (w 0x21340178bdb1535 0x1a3c140833b182e 0x323c03488dd0e5a 0x2c7a017c015099a) (w 0x1e2c53588cb0a62 0x1334140802f110a 0x323c46e868f0e5a 0x5460b80691c9e)) (q (w 0x215c2a8898e805f 0x393c2c582bf117e 0x1c1400a8c17119a 0x3fc01788c511ba) (w 0x1eba031cc8f00d2 0x134c24f81590936 0x305c46688bf099a 0x1a446e872d002a)))))))) (q (q (q (q (q (q (w 0x18c1208765191e 0x350a00ac02f118a 0x99c5d4402f8296 0x1652031c42d18aa) (w 0x187c34f825b0802 0x158425d86fd0dfe 0x6c0f981b90ae2 0x86c5dc837b0082)) (q (w 0x23bc3088637195e 0xec451e89ad0e7e 0x299a07fc4d90a5a 0x186439f88ef0e9a) (w 0x11ec3c6877b191e 0x9f40f589ba820b 0x1bec2e485f90a92 0x1cfc214871d0e5a))) (q (q (w 0x28640db8b2b11ba 0x1e3c2a785a10c26 0x1de43b78a9313da 0x13643c683ab0f06) (w 0x83439841f38f0a 0x6141bb857b045e 0x299c2a381d103de 0x1bec5a6852d09fe)) (q (w 0x168c1c8870511de 0x41446e873f0b4a 0x1e2430c851311ee 0x1dcc00a84d903e6) (w 0x119421f87810f0a 0xeac23d878d08f2 0x1e1c3c18c8f13de 0x132c03485c6820b)))) (q (q (q (w 0x884077822f0286 0x1dc464984d11652 0x13740168a811776 0xe84647847b0b12) (w 0xe7c5e9806b0776 0x27bc3bd81051266 0x1e3a082c7bf0f06 0x2e643b641f38bc2)) (q (w 0x132c49188148473 0x144428383490472 0x1cfc38e89270b92 0x2864309839711ba) (w 0x13743c7877f0b42 0x17a42f285eb002a 0x1e1c23d878d08ca 0x5211ccc8f020a))) (q (q (w 0x8e43bb423d8bce 0x96e2d086168473 0x16ac3528b4f18bd 0x23dc1f5870504fe) (w 0x154448188dd11ea 0x11943c087790ede 0x1e1c3c189ef0756 0x1e342898619020a)) (q (w 0x7cc11c878508f6 0x1e3a0f9cc8f0f12 0x323c47b85a10bca 0x11ec3c6878908ca) (w 0x8e43c281f3002a 0x8e447d41f38eee 0x99e3c181f308f6 0x153c26c839718ed))))) (q (q (q (q (w 0x27b400a877f0e7e 0x1e142f485eb191e 0x1e343c786130f0e 0x7cc11c810508f2) (w 0x41623d82670eee 0x16840f9c5e90029 0x17a457942398f1a 0x299425684b115f2)) (q (w 0x17ec2a782ff0ed6 0x4143c1849f0bee 0x1cb4266878f0c26 0x184c11c810511ba) (w 0x8e6647878f0f1a 0x99e5c48c230ee1 0x1dda13fc22f0b09 0xa0652d82398472))) (q (q (w 0xa045148db9067d 0xa0611c81050f06 0x2592133c267067d 0x50c2668c8f0876) (w 0xe1c08284d300d2 0x99c67d8a650ed6 0xa0426684d311fe 0x1e3c08287830472)) (q (w 0x99e1b38ad88473 0x2bca140c8d10b6d 0x1174219828111e6 0x153c0db4281899a) (w 0x50c11789288613 0xc242c1433f991e 0x54590878d067e 0x1dac3bf85b7191e)))) (q (q (q (w 0xa041b18a6513fe 0x1e0c26684d3093e 0x8e608282390f1e 0x1dda140c72b184d) (w 0x133a11cc2390bca 0xc260a18a07096e 0x1e2456a894d1be9 0xcfe3c7849f0472)) (q (w 0x1e1c1a8c4d912f9 0x1e143bd8ad50df2 0x1dcc00a8b73168e 0x1dac2568a650efe) (w 0x1e0c3c7833f05fe 0x179411c8789020a 0x41426642398eee 0x1cc41241058472))) (q (q (w 0x12ac35c42398ea2 0x1dfc2378896867f 0xd8e22884530806 0x17b21c3c3891389) (w 0x364082439f8b12 0xf361a48bc4876f 0x100629d83851c55 0xd8a219c4030d0d)) (q (w 0xedc528443b8d8a 0x11ec5c0810e88a3 0x1794707447988ca 0x1b6c02b8b8a8937) (w 0x1b6a258cb7506ce 0x12ee598822d03be 0x14361a488f11181 0x14d603480c508c6)))))) (q (q (q (q (q (w 0x1b6c02b850d1715 0x5425d81850a6a 0x12c445c8c8f0bd2 0x1ac3f744b180d2) (w 0x12ee0348c8f045a 0xf8c64e84b106e5 0x18d409e806b171a 0x1c6478101121e)) (q (w 0x1f4c08d80bd0016 0x1ec2258c06909e6 0x1f4c2588145828a 0x1ac441b44b18222) (w 0x22e45ba894b110e 0x4443e981450962 0x323c08080bd0186 0x28cc36d40c380d2))) (q (q (w 0x26443e944b193aa 0x14360348c8f00d6 0xbd42868e530451 0x2e2a286c069191e) (w 0x6c4686854d0722 0x230447884d90692 0x1bec38986db0076 0x1cfc15f827d11de)) (q (w 0x68445c858b0e6e 0x8b44b8822f030a 0x323c10588ab0452 0x1a428685e9002a) (w 0x30c13582f28a6b 0x14d4046808f0db6 0x323c24745358a1a 0x10cc443448f80d2)))) (q (q (q (w 0xf8c0c28a2f0692 0x1f4c247822d171a 0x20dc64780c7017e 0x95c2f480150a6a) (w 0x14342f5889705e6 0x10cc5248d688867 0x95c29a8837191e 0x10ce034850d05e6)) (q (w 0x14360478e3f1b1d 0x1a430844338866 0x290411083e28a77 0x2e3421980330186) (w 0x290429a82210962 0x8b2258c4330186 0x30c2588d8f103a 0x2c9c2a444338866))) (q (q (w 0x9f42a882fd09b2 0x225c460810b0df6 0x12ec39f8737119e 0x22ac2f285eb064a) (w 0x540d78c8f0416 0x1f4c0a7822f0bd2 0x22e4480808b0ece 0x1a41138249118e)) (q (w 0xc9611381c9184a 0xf720a5c14b0f19 0xd2437d8a250722 0x231c26c88f10e7e) (w 0x179446785851182 0x66c11081c31172 0x17a400a8325030a 0xc960348c8f1202))))) (q (q (q (q (w 0x53c6c583f10dc1 0x1d9c2d385a903ce 0x22c2c88cdd118e 0x6b412b82691752) (w 0xbcc41b802b171a 0x200445588610e26 0x233c0038325115a 0x5426c84f30bca)) (q (w 0x184434c80c30bd2 0x2374382873d0e22 0xfc60348c8f1182 0x1ec439b822f1019) (w 0x22c3b38147029e 0x17ac44b88ad00d6 0xbd464786110caa 0x9941b9414780d2))) (q (q (w 0x2e341f18c9d19ba 0x13cc1f8814703f2 0x17ac0058007064a 0x514074843287e3) (w 0x33741b38303110e 0x51619281f907c6 0x1d9c0a7855d0865 0x10b441b81450116)) (q (w 0x5161f888b905ce 0x221c07483f70865 0x20dc5d780c7145e 0x22e40a2871305e6) (w 0x30c005800707e2 0x9ac13482e0828b 0x33740a381f885c3 0x51417082f30516)))) (q (q (q (w 0x30e3e980c3064a 0x23c20a2c50d0db5 0x23464788b91c6a 0x125c246414780d2) (w 0x243c36486d3089a 0x221c20183e10722 0x51c1f1834906ce 0x514046822d030a)) (q (w 0x17a444b80151182 0x1a464780c30bd6 0x230435a88968187 0x17c4595414580d2) (w 0x1cfc37d854712d6 0x51e0348397191e 0xd4c34f8b6b0501 0x14b40eb8c090cd6))) (q (q (w 0x1a439e8723072e 0x130424f8d7883af 0xffc44381d70086 0x15640a384090806) (w 0x151c463854f0aae 0x14b436986fb06a2 0x323c1cb890f0e7e 0x17ac26c88cf112e)) (w 0x17a400a88c10bca 0x82c45588611172 0xb8603480c310ea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(10,1982578),(17,136904701501641),(18,13423141001),(19,7342596867239527432332),(20,13892771975),(21,8486322025807343861928),(22,1089990971020664967),(23,86441110967249853105750033),(27,38689906390266022139150398),(36,584376614251204040031361687691),(44,130305953980587),(47,6494033116405420875912),(48,113813211979915),(49,73451135912689120964960431),(50,66497856833785376934101137),(51,995390085313699978),(52,129),(64,1582191371073917348503010435743750),(68,963884132261617799),(74,121509928083591),(77,1080966727188471920),(79,9335174030109896728654),(84,1961808328493801414585879240296937716340939992053670133770),(97,9150517408498885935224),(103,40213568967689717743704510118698860691),(106,2596396037224834521914625688330257),(118,118477903405421912725274630),(123,14362787991),(124,12618090910408166268998),(125,1859771),(126,1085495065290563751),(127,95792299224248597953014906984616354941461959855620130),(130,1761304),(134,163418362162067680691423887366),(135,14362787926),(137,86322065752154),(139,1094496220117393614),(144,136903090692231),(146,133055739658270),(147,103367622207080622914215958),(149,990895282450497569),(150,56826155070416369027793036),(156,9335174030110903435433),(157,10551816850933027127318),(158,10551816850933027127310),(159,10551816850933027094542),(160,10551816850382935736334),(162,74961444136999087247966222),(163,37783175096033157212422223),(165,1116958680500396049),(168,10470162465),(169,136347495178269),(170,64986515114354246910296094),(178,91819019944070),(179,94018043199622),(180,98416089710726),(181,124804368777350),(182,911232676960712175905661231149),(183,14905419600110310195234),(184,74962256293718157952106630),(185,95117554827398),(186,99515601338502),(193,194621209362531),(195,2089335797133173826439968242941962),(200,10846928735012546469894),(201,10847144907794660253719),(202,10847144912192706764806),(204,792729753027223687),(206,1121499123834757255),(211,8929061901823173116039),(212,8892371075109162901638),(213,1035923583082487942),(214,1035927981128999046),(216,1612345298024603689),(217,7302553858654636807934968194465862),(219,4612231017211466842174),(222,127006882013353),(223,68722698215453),(224,1884387),(230,9150666051479267647654),(231,15637487750),(235,80076315231497168894443141128726044007945438394204170),(236,1342130966025822218),(240,102266259734699),(241,95669055742090),(242,102266125508746),(246,123615100178952994481725446),(249,1532018),(250,307042076660982369729160429596),(252,103915594293390),(253,6420237132911327920264),(257,136905372786861),(260,569518312424226892029377363982),(266,38688983868390008162607123),(284,7600878292668978028559),(286,1794162),(295,15827788350986566361114),(301,37783396492999086156791868),(303,1378131176279400466),(304,34456821063449881121734662),(306,968375087236817043),(307,127008090284239),(310,1121499123834839191),(312,1089971177462849682),(313,8855274858999894630432),(319,16175136817),(320,38689574240771459292643390),(323,10551929466763308425241),(334,168229104672791),(342,9187568539678109270162),(345,76171477306276163790143656),(357,93696215596104448922165270),(366,12765664863547799822362),(367,16644513974),(368,9150620991290315456632),(369,576491541783322641),(384,307039355139001662269479469084),(387,7505115550092362133623752429551632),(388,16980312097),(390,927808049665204302),(394,5276039047449000796182),(395,4722830383870988599310),(396,4722614197893325832206),(397,12618117929805699014681),(398,1139547609419358381),(401,103367400792108542871592982),(404,1026942224968188046),(406,972895731307700371),(407,2596457949037800486361735711146015),(412,277328795044833386145847509058),(415,9335092958170114023628),(421,86441110967258649601458198),(424,896306371617738378730550288463),(427,12027664488512367419398),(428,12027736546106405347334),(429,12027736550504451858438),(432,8597025012095827361942),(433,103372308143959300899389462),(434,72846304045476838572155062),(437,932347389729431687),(438,1040455773166362759),(446,74959156763271189135605788),(447,297137347494756763937762803746),(449,1049440979571302569),(451,132505983983817),(453,119308287025286),(454,14362787863),(455,1134992875118633051),(457,2028466290842674116885172300431366),(460,784731263533804765715296900280098699970176498154965450758),(462,12175328519691929477130),(463,138553096355955),(467,828762946549137542),(473,1089997561445892126),(475,118201191227415),(479,57496048109911269118097682656053641235),(481,102816552026166),(483,708167595791297905581151739926),(486,113808983547975),(487,1427404240375257292179721552501433272480579598),(489,1504246261309063238),(490,1504246261309063182),(491,12322933991431280402446),(492,1504245711217672206),(493,1974501),(505,432),(506,916151799441142539984130727986),(507,16643981345),(509,136904500273312),(510,2332724718724998253256490438705158),(512,74962293196215708481609896),(514,8523229028602338467990),(517,12470404365078758055954),(518,12470512451469814947858),(519,12470512453668838203410),(521,125906295447575),(526,1094492920844050579),(528,65894353330339971014918343),(534,1040432681274720431),(540,1080943079432912926),(541,127248593081348227099836438),(542,62266542475435415424983062),(544,886401642377635721902182555727),(546,75264118800225148891422924),(548,118203473354823),(551,1540279456911474710),(552,3691241495),(553,1540278906820018198),(568,79172421369905),(570,14315231909132372639788),(572,103372345032980684209872918),(579,5111761470028541359051691404738574),(582,1558296054712647754),(583,78617229123606),(584,1558296054712582170),(585,1558295504352788506),(586,8154447284910385840270),(588,8486434621845811880075),(589,2072666),(595,1040453024588947663),(596,4198775733250897847180485542010902),(599,96718788214907170065735709),(604,9335151509361906786461),(606,16980312221),(607,7018560508610361091499881717309471),(608,12765628834750780792858),(609,16711983286),(610,316947410622438421332469669935),(611,75264524642109967430238414),(612,1139547611097399374),(613,11677450286),(621,75264192488111804217884823),(622,1982691),(623,1135043461982863572),(624,1134986279256711183),(632,576494841190875168),(637,1932092624492707862),(645,623997044361407791259945992392),(655,75264524642111064458494120),(656,13282160193960348811304),(657,1121528812594921645),(658,13282196226605859799080),(660,138554640228553),(662,4722848421910810181674),(663,1121523314097250473),(667,7626810007714714805967612673458206),(668,1080992019110232232),(669,3539006),(670,9150666051479267508390),(671,8458378879504237111869674378420254),(686,1116958681976791063),(687,277331515939561726010775109666),(692,138554573168812),(693,138554371711148),(695,119861331747017),(698,13892935819),(707,132506721845357),(713,4722888963653842223154),(716,460562359671255113111567786015),(727,921139219441970303187357696050),(728,326707296303444012920361277736956966977567),(730,9187573047676252905653),(731,1094501717876883671),(732,11843201539279130247199),(734,13356005721448724906026),(735,1117027414004408500),(736,10551929453568162258970),(737,1441214007192444960),(745,11437526309087280939039),(746,1441288232414609440),(767,927789357228875799),(768,12618117929806504124441),(769,1288077324264357913),(770,2096693378458565422175678352261156432077299284474627088409),(771,114857250860134581490384925),(773,136353266909241),(774,1932092074401251350),(775,9187564043226314096814),(778,1116992767307153440),(779,4612208498113751007292),(781,72846488039983529431859232),(782,96722588789153246166351904),(783,14351864145614343323654),(784,8892172917275381571719),(785,14499438098204019736582),(786,14647012050793696149510),(787,14315123789751604543522),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,8523238035801190350995),(793,139102113857707),(794,3514655),(795,3547439),(796,131953543487632),(797,130304208887976),(798,544997681010171936),(800,563016481593065532),(801,3547417),(802,131944684052510),(803,277330306866150144393750085666),(804,136905372663977),(805,3383583),(808,195616893917576365164294520846),(809,38688541092472550863355921),(810,3547423),(811,14499591230488700059682),(812,96218407903247),(813,14794739135668052885538),(814,3187043),(815,3187015),(816,8080516174183870578843),(817,3186983),(820,3186987),(822,1819512526527094794),(823,1035941169831927838),(824,12482715703),(825,76473745650164369345388712),(827,38689611206323248063561770),(828,3186995),(831,9298280542513306992820),(832,3383607),(833,3449143),(834,4464621029226359275576),(836,3547447),(837,1135020366264647741),(838,80273610948638),(840,37783211921947516931080224),(841,9150666051479267565703),(843,38687692479194765440761870),(844,3547457),(845,316947410474810426097557692478),(846,2028448957264014187361744988487686),(848,3318087),(849,16174678176),(850,15052993570294320398402),(851,3318099),(853,1035926881885814886),(857,113811131826347),(859,3514703),(861,16174678121),(864,3383639),(865,1121521114201645228),(866,3449175),(867,4722875423716157022240),(868,3514711),(870,9187573055923462799541),(871,5111761497233135859545435942543392),(872,2072682),(873,3514715),(874,119857237147681),(875,1080944184179867760),(876,810742502202245148),(877,1116972981198831736),(881,11142617080943813640206),(882,4722780864068645797914),(883,1139547609419407541),(885,10551947467966604615705),(888,80273610948714),(891,100065692762255),(892,3416427),(893,3481963),(896,114852565094406983399596124),(897,7896138818633998917771),(899,73148535446330701119840422),(900,3481969),(901,14295474321),(902,1794154),(903,38688983890914605919617038),(904,3449203),(905,6936818046012461760659),(909,4722762847470307696671),(912,138554371571884),(913,3449191),(914,8412526041763293757582),(915,16107921520),(916,113813212414112),(919,139104932888736),(923,576494841190809632),(924,131953877983279),(925,4722929496601989447742),(926,28186771518),(927,28455206974),(928,623997044361412295409798979784),(929,119861264605322),(931,797207506949963808),(935,1121528813870399686),(942,810742502202146832),(952,80273610948632),(969,69521167655619618109808774),(970,8892262988718240293006),(971,136904768463029),(974,199017712181283),(978,8523413693780991533227),(979,8929206034605582499975),(987,316944992623171196288982704190),(1003,85222285762590),(1005,819735405792378934),(1007,102264380407942),(1009,927821796849270862),(1011,963869287847886934),(1012,1080943082922696719),(1013,12483526689),(1015,4722645723640808816654),(1017,9298276038363789746376),(1019,9298276038363789754568),(1021,116009685147786),(1023,37783396497502685851615294),(1025,1026919683100868776),(1027,1135006073687965820),(1029,972895730905047175),(1030,68915745429563624255717533),(1031,262473513392650549699564290058),(1033,1117010367546597430),(1034,16644489273),(1035,1135007172124975158),(1036,118211392684167),(1039,11806479223652149010464),(1043,104576326629737570555781146),(1065,125358755258513),(1068,16979853469),(1070,130875075059018910893596686),(1084,7261716725888061932480330596040783),(1085,1666464917665529957),(1112,76473745654661373983580336),(1129,95667176218673),(1130,131949516423225),(1131,1612416773058781282),(1132,2629919),(1133,11437373169657520209951),(1134,27717009470),(1135,3449209),(1136,1441185969645944864),(1137,623994928667391393435467890744),(1139,1085469776590266534),(1140,38690090862199910749888537),(1141,10469253151),(1143,3481959),(1144,38689869460746876463071270),(1146,4722911475605067776056),(1148,856720401243530424248489656346),(1150,74962256293719262832951494),(1152,96218677321870),(1153,4612194984016132833342),(1156,11142297321521979711530),(1157,126451958202425),(1158,1441214006924009504),(1159,28723642430),(1160,4722645723640808816662),(1161,12483739711),(1162,108203104088588605979287631),(1163,8043712770668483002454),(1164,1396182408629731366),(1165,837765749099577482),(1166,15368200223),(1167,1121528814205984944),(1168,16174096433),(1169,1044962122311065775),(1170,1121528812863414441),(1171,3481935),(1172,309521584070549409864685453341),(1173,79167052046352),(1174,9663946783),(1175,1134987379708313724),(1176,139103053611194),(1178,139103523545288),(1179,3481903),(1181,131953543487662),(1182,1121523865061081256),(1183,1292580927314640918),(1184,85769020776479),(1185,38690090862199362336251929),(1186,16926990841650492131688462),(1187,118761684885527),(1188,4722830383871055749134),(1189,1040432131183337622),(1190,3416445),(1191,14315123807345938333762),(1192,9187577558973267247304),(1193,824241204979908742),(1194,3416411),(1195,27808651550416138681237526),(1196,8929264587446643253417),(1197,103371201177185291808202822),(1198,104581012602695073338212378),(1199,121509928083654),(1201,492749638781132747009060418479361062436904),(1203,932353986194964614),(1204,819740896169000983),(1205,38689574245281106435366974),(1207,1089987120515678387),(1208,1040432130981970062),(1210,562984041503260701),(1211,528181378281784302400333540720120393121824),(1212,138548934950973),(1213,227808473316451472254693490710),(1214,109412398870107956041179215),(1215,16175112241),(1216,13208413754460270542886),(1217,15368921145),(1218,4178627032052596250209971570204698),(1219,63228831621150),(1220,102814068252702),(1221,136351925583929),(1222,932347939015483531),(1224,4722645723640808783886),(1225,16711983288),(1227,66497856779740531735527564),(1229,8486484158686758821927),(1230,98967590600810),(1231,1026919682631098536),(1232,927840490828922958),(1233,37783396497499936803749944),(1234,9298280542513307254996),(1235,1080949679992332315),(1236,2170465435547780508135207559380998),(1237,1135043453391888414),(1238,3416435),(1239,113812741644303),(1240,75264524642109965081100456),(1241,21269960407058144568524047765939175456),(1242,136346555850807),(1244,13651153631026661179442),(1245,2454431560583041301546289728946210),(1246,16643465271),(1247,100063678767134),(1248,316949224343263281998092230681),(1249,13208332681418425950255),(1250,16175136989),(1251,282280554353289553171869614098),(1252,851283145185796126),(1253,9298086821201158496334),(1255,131951059410991),(1256,14020088508102268911676),(1257,1026938926433665174),(1258,1040445325121503367),(1260,118211393167510),(1261,14497259731),(1262,1745107),(1263,9187573055923462529205),(1264,8486326530506415587462),(1265,76171219011314091229061287),(1266,118211594215559),(1267,16711868576),(1268,118211393175753),(1270,1117025214578606280),(1271,125358889951436),(1273,136904500256972),(1274,34088618950688),(1275,16644513965),(1276,59822521210098784730594229708680224808),(1277,1026942225236975816),(1278,10469253150),(1279,125359158419656),(1281,113643639274792352479641625),(1282,9187523502031762817175),(1283,1277985),(1284,8486484121854260568154),(1285,124528251295934270583078937),(1286,1117012568718303392),(1287,14315123789751940145186),(1288,119310837670039),(1289,8523413676186657964167),(1290,86441406115155582617075737),(1291,931027632500050764523706253337),(1292,4612231017210124419128),(1293,123314603015258981840576578),(1294,599232500292500697545736077446),(1295,136903627784342),(1296,11806479191216153165853),(1297,2072805),(1298,13356005721448725102666),(1299,136905372786864),(1301,138554640236765),(1302,13208620921142909927527),(1303,1040449725517127830),(1304,932353986195153040),(1305,13892804747),(1306,2332702436106670082195404007612430),(1307,1085494518957400233),(1308,125359091278028),(1309,4722645736836559159318),(1310,27918336062),(1311,122407096840658888262115334),(1312,792729753094414482),(1313,113254932422687),(1314,13893189767),(1315,1802273),(1317,136904768421977),(1318,9298276038911934242894),(1319,1134992876326101023),(1321,1035945575932575944),(1323,856730677555863171585989828686),(1324,75264635363109006095343816),(1325,16711909591),(1326,1802329),(1327,8486331036855090659496),(1328,14497259677),(1329,15906570445),(1330,125359158263965),(1331,13208413754460270772294),(1332,8486322008206566809616),(1333,124528251295933720827265049),(1334,1121523315976364201),(1335,8560329705974331457736),(1336,1040455772629491847),(1337,1121530463808970968),(1340,118761685925911),(1341,9187514494833246453960),(1342,125358822719645),(1343,6899875013319594303622),(1344,74962330121229603585056975),(1345,136905372827879),(1346,38688541092472550863323153),(1347,86441110967250403264249873),(1348,4722875423716425334801),(1350,86441406191729420733243409),(1351,1035948325181448397),(1352,86441553801710807428620317),(1354,1085469776858718353),(1355,119860660633798),(1356,4722762847470307754006),(1357,138554640236748),(1359,13577380161132188786705),(1360,15089999657227509891106),(1361,7600900817820719300686),(1362,104576695564619044209549341),(1363,66524144861216),(1364,126458401448087),(1365,1117012018962473160),(1366,14765236369),(1367,13758603409),(1368,38689426653311919024750614),(1369,153824247044126197521193770264095659122703),(1370,72846488039968136269070368),(1371,12507189738243388162054),(1372,9298280541963484430557),(1373,9187514501980407578824),(1374,1040449725516931207),(1375,6862981525173181931655),(1376,842269349062525062),(1377,1080925486911315991),(1379,1035945575932559499),(1380,767595364038462574665792798751),(1381,131948911796255),(1382,8855405529915917942896),(1383,100065692762251),(1384,14905419600110645796898),(1385,3758489632),(1386,416),(1389,86441406115155032525709329),(1391,819754099772031030),(1393,139104395591853),(1394,1666430276203339874),(1395,139104395845792),(1396,75264524642109967228846280),(1397,708157923277643610149401911318),(1398,12765709898993713274909),(1399,1360149213027319846),(1400,127558852821031),(1401,8929206035155875692742),(1402,1666456668710273139),(1403,1121523315976626377),(1405,1085494515534741673),(1406,1504253408134668358),(1407,118207567044679),(1408,14362820631),(1409,13318999609771288756258),(1410,127008761258150),(1412,8855473083357954695207),(1413,139101912785034),(1414,4888632711090554974888707707117711),(1415,24294293571),(1416,8929061901822569136274),(1417,12618090908207934595091),(1419,4722722293080878473238),(1420,1121521666105204940),(1421,1121523315976560841),(1422,8560329705974532849870),(1423,9298280542513307295960),(1424,623997044361412295409798979800),(1425,10551929453568162258958),(1426,1139547610493149365),(1427,30225064158939170161885194),(1429,4722888963654916128830),(1430,9187559539076595622088),(1431,842273746773524627),(1432,968376736504135827),(1433,1612416766616059942),(1434,1044962122311327951),(1435,837748700829966351),(1436,131949784834078),(1437,136903627743435),(1438,623997044361407791259610415304),(1439,1035947225669820618),(1440,15680250435441118732358),(1441,9187564044322335940742),(1442,13651153627726985224245),(1444,8966158069548157690003),(1446,59485062437019639940397353020015870024),(1447,15089945614031377539106),(1448,13208413748962376736809),(1449,29922832695026112912244742),(1451,1121499123901980838),(1453,111834124798475051578310686),(1454,138554640236747),(1455,9187564043225576104141),(1456,119852069642270),(1458,981902930159960265),(1459,163424407602926079720237907974),(1460,1769505),(1462,1040455772629557383),(1464,1089990971155439762),(1465,8929264588548503953565),(1466,1040449725315375251),(1467,8782716688778993129001801920798742),(1468,1035883993079472151),(1469,1121530463137489065),(1470,130306021105862),(1472,12618090910408166268950),(1473,9187568539678377894089),(1474,1085463728873414798),(1475,1085463729074946190),(1477,932356186829086859),(1478,8486322025257252274310),(1479,837766299459616934),(1480,1040455770481967273),(1481,8117409665079062012051),(1482,64986515114354248252702858),(1483,1040428282691272873),(1484,12322780866295170981919),(1485,86441553689108172293513230),(1487,118211392708743),(1488,100952906816085069752877070),(1489,37783101309046415067316241),(1490,972895730300936330),(1491,139104395583661),(1492,8892357563211104788655),(1493,1135033560404377661),(1494,38689869460746876731506730),(1495,98416425255046),(1496,71947061667895795938931637699494535182),(1497,1040432681274695830),(1498,788210208669253766),(1499,8523413684433464967302),(1500,4722645732437975711782),(1501,1040455773166624934),(1502,113812742455435),(1503,69823804979453883109982342),(1504,34088149114895),(1505,62126433886240),(1506,113812742193227),(1507,1072111387911986396603986739214),(1508,14698332214),(1509,12214550582),(1510,623996742129952822722539536440),(1511,2028471242300489109506482273075206),(1512,846820508149126327687409426454),(1513,127008023109774),(1514,977399330801049742),(1515,13577348635934797389871),(1516,596756014607177867081553363110),(1519,127008760782983),(1522,1135039611141693582),(1523,1121528813870399654),(1524,119852807692343),(1525,3506223),(1526,1859699),(1527,1049465171377447046),(1528,136903694917816),(1529,1035947225669755014),(1530,842269348727054478),(1531,846824135369716858559388114966),(1532,916148777569752264777151397938),(1533,113259361722383),(1534,38688983814330319892619278),(1535,12322888959833724805134),(1536,792356587398716327545924870176),(1537,623997044361407791257462669479),(1538,12617969311018801094687),(1539,72846267115957694573904048),(1540,19948973322278186973741062),(1541,9150620988537844391975),(1542,102266662387880),(1543,102266796621887),(1544,8412526042313250930856),(1545,56826413423925238221193362),(1546,98967590600734),(1548,11437373169657520111647),(1549,8523413693231168536710),(1550,13577366650333239574575),(1551,127008760971335),(1552,9187568546825404866761),(1554,127558852501670),(1556,27586958531725566733702461551460960173513735553030),(1557,8966153565948462940307),(1558,968374537145409671),(1559,1121521664963879057),(1560,75264155684704447117074579),(1561,9187577554024525258919),(1562,111230473644493319979794462),(1564,968382784086392978),(1566,9298248963432396005392),(1567,7707939644315490162489976549113916),(1568,6936818040514165268627),(1569,6937153602761000305435512970862614),(1570,56826413423925238221193367),(1571,1035927977571672118),(1572,851283146326794409),(1573,9187564042676088807631),(1574,1135026966354985116),(1577,1040455770549117063),(1578,1040432681274704047),(1579,1085466478122491934),(1580,9187577558973266985127),(1581,623997044361407791257462661287),(1582,932325396946477086),(1583,13577348635934797389872),(1585,1085466478122246174),(1586,12064621012759039246370),(1587,3825655838),(1589,136905573982392),(1591,792357796324418876072712863776),(1592,68915634731086982579347628),(1593,131957033476281),(1594,1121523315976298665),(1596,113813010899089),(1597,69521389070624137571532934),(1598,34760011924705551143452694),(1599,136351924822103),(1600,108861315211279),(1601,76171477306276164662591656),(1602,1135026961186938955),(1603,1121515066753458342),(1605,8597218685024632193230),(1606,1135039055814598703),(1607,63),(1608,96768768655499),(1609,8892371094903123992752),(1610,1015838),(1611,1080977165501472815),(1612,8892357585203552157872),(1613,8597218683924583137414),(1614,981898531710288010),(1615,136905372336297),(1616,102258272624663),(1617,76473745654666871608828108),(1619,927841582420713487),(1621,132506721837201),(1622,8486470650642897944723),(1623,13208386729564038815782),(1626,11806479219253095694365),(1627,16711983320),(1628,11806461176816637050897),(1629,9298194954321929101383),(1631,783669770032766991),(1633,569518312424582741825109966982),(1634,2072690),(1636,9298276032309361516649),(1638,968374536809668746),(1639,15435874337),(1641,828762948898177171),(1642,1121523862846480534),(1644,1117019159009247337),(1645,981884780364947479),(1647,9298122849998177460310),(1648,16644522041),(1649,13355924648408021327914),(1650,9187518998981891260583),(1651,7600851288121161212048),(1652,4612208486017445126173),(1653,113259563843727),(1654,14698610891),(1655,70372771102752),(1657,136345415245854),(1658,1026942225639727261),(1659,136351656124446),(1660,117661100073106),(1661,75264524637607467448656072),(1662,76171477310752275358351477),(1664,74962256293718160435437736),(1665,8412557571359201657000),(1666,1026919682631073959),(1668,9298249016208954138736),(1670,30225396227355194209665034),(1671,1117024661197946937),(1672,5801219803970142283908184690384910),(1673,9150404784419448447030),(1675,916148777938741191646431281202),(1676,8597218666330316988586),(1678,68915671629080378624761991),(1679,2434178864865948503441732438204450),(1680,6863017558368784269427),(1684,131951059410974),(1685,1080977167783157775),(1686,14362001441),(1687,933918),(1688,127007485730951),(1690,842269899086766219),(1691,64685279801646617910739091),(1692,9150422831807266676902),(1693,1914089222441812010),(1694,932341891634380939),(1695,8523413693231168536719),(1696,891425033308082321392344514600),(1697,86441110967250403264217105),(1698,120410415964299),(1699,138550948626493),(1700,117570471175457090184601610),(1701,139104932815063),(1702,136905372541104),(1703,13872496542763753201720),(1704,891425031574052344718489354278),(1705,132505983983792),(1708,1121521666373189789),(1709,136904499789981),(1711,122406174417886809864421391),(1712,1020138759273126595568322723872),(1713,963817601337843719),(1714,1121528812594897041),(1715,111829881547431942942285874),(1716,7637758287067730985106),(1717,1612416770911297606),(1718,2957639),(1719,1010267275345448851108805279782),(1720,487304290122605574901487157182466651111458),(1721,14698127505),(1722,136904499765393),(1723,8929061902373466005673),(1724,9150670557827942809815),(1725,8855473096552094556231),(1727,6973711533059362496566),(1728,1116989472665108589),(1729,1825612478803387970104063732891663),(1731,113813010628679),(1732,1035927976699158551),(1733,11806492698165737947153),(1734,1121528813870096557),(1735,932341341542989959),(1736,104576695600647841765384221),(1737,136905372278929),(1738,842269349196734606),(1739,916151800548492188689950965810),(1741,113812742217867),(1742,68916815309192502525001883),(1744,14462706763836066160646),(1745,12618662935181008764995),(1746,136905372328105),(1747,8855419025868774957083),(1749,2535566147130843135409465820684302),(1751,1693423836756484184),(1752,16643465246),(1753,648568379422629904),(1754,1121528813870317752),(1755,8043744286519219970071),(1758,12027736552154121953286),(1759,1080977168656080974),(1760,1117005969499996217),(1761,9150404814659709632569),(1762,1080962878159519856),(1763,113813011087375),(1764,127008760193063),(1765,1139547611097522381),(1767,136353804664921),(1768,1026919682966642856),(1769,108203104088588605979025455),(1770,931005871798895159291025457208),(1771,708167595791297905581151739918),(1772,113262180294671),(1773,981883686357368922),(1774,1116958684124274711),(1776,1135039061318017102),(1778,1022435325195247754),(1779,132506654736553),(1782,981886975428763675),(1783,981886983817388059),(1785,9298280541962477576307),(1787,8855486620552029077654),(1788,1040455771018895529),(1789,981886983818158173),(1791,131951865233441),(1792,14362534027),(1793,842273747645841542),(1794,1035945570160394329),(1795,1134973634403524632),(1797,1630361895557537869),(1798,30225912736189258144243752),(1800,968376736571383955),(1801,8523382168583599734931),(1802,1085468127255666827),(1803,126456320385123),(1804,1080925489058799639),(1805,15053083657681976754216),(1806,8929174493463661822102),(1807,16980508784),(1810,1932087675817869326),(1811,1085463728873414795),(1813,9150670554528602513606),(1814,1085468127255675049),(1816,12766074691113890070554),(1817,109412029908202684592807978),(1818,13892698183),(1819,118211594076249),(1821,10552235702191046967310),(1822,9298194903193631940710),(1823,113810661818503),(1824,8782600301256811023190869342937105),(1825,9187505489833484738763),(1828,15975272211790069809183),(1829,16711983319),(1832,1089990971021189321),(1834,157244524937242),(1835,10588822942266880737311),(1836,14765228176),(1839,6899911046515867697290),(1840,1040455772025577647),(1841,38689869393186286123597850),(1842,12765664862997775466522),(1843,1116958686003912803),(1844,1134975281657012247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546965 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51433b83ef1b01 0xc9603488c1112e 0xfc604380830db5 0x25ac45c842f006d) (w 0x5426e83ff1cc2 0x253c22888370bd2 0xd2400f810b0c3e 0x249c31a83d9150e)) (q (w 0x2a1410a83ed07d2 0x21840a2873f121e 0x225c1cb88011156 0x1ac0a580691182) (w 0x17ac43a87d3191e 0xf3c6158014806f 0x112c443835b09e6 0x2004455886112d6))) (q (q (w 0x249c1ec801f01a2 0x1a443a83970e7e 0x128442c88ce87d3 0x1ab41f483b5129e) (w 0x1ec430f862d02b2 0x2e6c1bb801f0216 0x249c31a83d9027a 0x51439f890f1322)) (q (w 0xe5c40088ab10c2 0x1d9c43a88c1112e 0xfc41fb8069014e 0x1ac2f580370ece) (w 0x20da01bc7d3191e 0x37744438b310aba 0x1b6c06182230fa6 0x51601b808d011e)))) (q (q (q (w 0x26443b3814b0fa5 0x22c0a280690fa6 0x5160358c8f006e 0x32c09480671725) (w 0x5440be81110606 0x34a456940678286 0xcfa0a5ccf70253 0x1b3428f433f8966)) (q (w 0x1fc3f743b58406 0x53c3af43e980d2 0xfc6034890e87db 0x1f3c45e85b11191) (w 0x2a12219c069191e 0x24ac3a4444d80d2 0x55c0a7876c892f 0x1a43294157892e))) (q (q (w 0x12c62018ce8892f 0x2caa25dccd91179 0x137603484030b42 0x1a4251855b0e75) (w 0xefe08483be8a1b 0x14d64258a67108d 0x522adc6010f11 0x167400a44198832)) (q (w 0x137e2c484de8abb 0x522b0c59b0029 0x1a419545718b2e 0x9c62c482708657) (w 0x1732212c5890849 0x1a42e7457b80d2 0x165e03485c88b17 0x522cdc0690b95))))) (q (q (q (q (w 0x162420f4417882e 0x108e2c48422883f 0x17da2bcc0690af1 0x1a42bb459d80d2) (w 0x168e03485f88aef 0x522d5c0690bf5 0x9bc00a45ad8b66 0xc9e034832684df)) (q (w 0x1a5a2d8c0691321 0x16242df45b380d2 0x171e2c489a48b7f 0x1c6a2e4c0691475) (w 0x162457945cb80d2 0x173e03488dc8b9b 0x28f22f0c0690e79 0x1a439f45e780d2))) (q (q (w 0x17b603489428bd3 0x2c822fac0691221 0x162461045f78b12 0x17ee034869a8bf3) (w 0x2c422fec5891705 0x162459e46018b12 0x184e2c48b1e8c23 0x300a30cc06911e1)) (q (w 0x1a459546298b12 0x194e2c48c3c8c7f 0x33f2343c5891a11 0x1a438746978b12) (w 0x1a7e03487368d37 0x5b2358c58918b5 0x1a45d6416d80d2 0x1ae60348bb88d6b)))) (q (q (q (w 0x252235ec0691b5d 0x1a458b46cd80d2 0x1b760348d8a8db7 0x3752262c0690989) (w 0x162447146e180d2 0x1bf62c48bcc8dd3 0x30fa37fc5891501 0x16246cb470f8b12)) (q (w 0x1c6e2c48da28e33 0x10f2395c06911e9 0x16246bb443d80d2 0x1cd62c48e508e63) (w 0xb239bc58917ed 0x162470e402d8b12 0x1cf62c487a68e77 0x256239fc5891439))) (q (q (w 0x45c00a474d8b12 0xc5e0348316822f 0x1b923b2c06916ed 0x162428546e580d2) (w 0x1dbe2c48a4c8a17 0x2ec22ccc0690b31 0x1a4731477380d2 0x1e060348bc68ef3)) (q (w 0x33a171c06905c5 0x1a44d940cf8b12 0x2a603480a88f17 0x18123c6c0691561) (w 0x1a4197460580d2 0x1e9e0348bfc865f 0x19da296c0690a59 0x16244ae467780d2)))))) (q (q (q (q (q (w 0x1ede03487b68f5f 0x2a6218cc0690631 0x277c00a47b980d2 0x19fe2c4867e8f7f) (w 0x2fe2156c5890559 0x1a424347d18b12 0x1fb60348c34890f 0xeca3f7c58916e1)) (q (w 0x1a42c943b38b12 0x16d62da80148b27 0x345a3fecb490029 0x1a410448118b12) (w 0x206e03489848413 0x2a22257c069095d 0x1a4278481d80d2 0x20d60348a9e89e3))) (q (q (w 0x33ba426c06911d1 0x1a44e0485780d2 0x4962c4812490bf 0x25da20ec41d0029) (w 0x16dc00a486180d2 0x1d1e03487468b6f 0x1d0206ac06901a9 0x1a436347418b12)) (q (w 0xf3e03483ce8d8f 0x69a439c58910f5 0x1a429b41a78b12 0x14fe034853e8a6f) (w 0xe6243dc0691c81 0x16244b7439980d2 0x1c1e2c48706910b 0x852254c0690951)))) (q (q (q (w 0x16245b9421580d2 0x18e03180148b13 0xa0207fc06901fd 0xed400a406980d2) (w 0xa0646986e2802b 0x1cb21dac9dd0849 0x93c1f844258b9e 0x166a127cc8f094a)) (q (w 0xb1c27846e38b42 0x22562e7871c9117 0x1c1a453c4650e55 0x136469d47078346) (w 0x21b443788a98bd2 0x28242a448b7991e 0x22fe2f486fb0cee 0x22fa462c46514c5))) (q (q (w 0x7442a788bf991e 0x1bec70b85489197 0x232c2f58c8f0bd2 0x74445b81d10a9e) (w 0xb5c2cd48cb8a9e 0xbf417c89bb020a 0x16840db85a30942 0x153c2778abb1182)) (q (w 0x230c45987f510b6 0x1cb42f088df1122 0x17ac2f28c8f0b9e 0x1334232884c89df) (w 0x230c64785a1020a 0x232c277485b8bca 0x179439083ab0676 0x23142fd43ab83fa))))) (q (q (q (q (w 0x323c44883ab1102 0x7f42f285eb0e42 0x22cc2a781d1116e 0xd0421143ab9196) (w 0x178c2b58721093a 0x108e02a800b03fa 0xeae46583ab1091 0x18ec2be8c871a01)) (q (w 0x1d34115860108b2 0x2fb40d189231cc2 0x7f40f080510016 0x230442d8c1a88b3) (w 0x2fb4418860f0352 0x1f3409586da893b 0xaf415a80d1051a 0x18dc29d412b90de))) (q (q (w 0x6143e6807f0436 0x127451b863b0256 0xba417681df0996 0xe7c2b58569191e) (w 0x74400280550da2 0x21bc1d58bed03fa 0x68c5ca87068257 0x13be065812e893b)) (q (w 0x59c16489a312f2 0x230431d8c530b42 0x2f9c288852b0afa 0xbc45f6854f0a12) (w 0x230c2b4856b05d2 0x20c42f28721078a 0x78c0f282ed093a 0x1b461d5812b03fa)))) (q (q (q (w 0x1ccc46f82c90b35 0x1684277838f0b3a 0x161431d88c10a22 0x66c0d28165144e) (w 0x127441886d1043a 0x1c842b488c3078a 0xbc417482ed0ad6 0x4ac0f281e30bca)) (q (w 0xeac0fe854f1122 0x874513412b8e1a 0x22542cd46d197ce 0x3f607e85088e0f) (w 0x213c2d0898b0e0d 0x3f428888511226 0x15a421184590da2 0xeac5f68059073e))) (q (q (w 0x210202cc1fd03c2 0x244c211c83d0cee 0xeac0e8854f0346 0x178c0fe81e10256) (w 0x178c21141e180b2 0x78460d84591226 0xeac5f681d10a9e 0x16602c80050256)) (q (w 0x1d9a095c02717f5 0x11943958875064a 0x9c0958815099a 0x15f464784cb0bd6) (w 0x2edc28485110a56 0x2fb40e8860f0352 0x14402580050756 0x17942b4856b03be))))))) (q (q (q (q (q (q (w 0x1ae2095c1fd00b2 0x8bc2be8c25030a 0x323c0ad84cb0146 0x77c028804b03a2) (w 0x15ac266838b09a2 0xeac5f6812b146e 0x1642f280050ad2 0x323c26541a983fa)) (q (w 0x86c2828c8083c3 0x8bc31b85850146 0xc4c0c286b90a76 0xa3401c82b503c2) (w 0x28dc31d81a9025e 0x1c842b4833b0256 0xba417681df0ad6 0x12c02880590bca))) (q (q (w 0x7f40e8800500aa 0x3962025c3ab17da 0x38dc2c540518146 0x14411180371836) (w 0x205414b80bb016e 0x314c17682df0072 0x237c17882e909de 0xd0426f833b0bc2)) (q (w 0x1444176849d0da2 0x18ec2be8c5302ce 0x2fb40f180fd0a56 0x1c841e285690756) (w 0x12c0f285e50ad6 0x212201bcc8f03fa 0x323c0e8854f0846 0xde01b81f3047a)))) (q (q (q (w 0x12e3df81c10b69 0x224448b8b410bd1 0x1f2a028c349191e 0x1eaa02ac7a91736) (w 0x13f426c89870f4e 0x17a432a88ef00aa 0x13bc03380558a76 0x15ac6478da50c76)) (q (w 0x22c0358349078a 0x14417482f102ce 0xcec5228373087e 0xf8410f85850a22) (w 0x7942f581f303c6 0x1c841de83dd0aea 0x229a02cc03703fa 0x2ec05b845f102a))) (q (q (w 0x5145238055025e 0x10fc5ca805100b2 0xcec2b58c8f06e6 0x1ac1ee8349078a) (w 0xbc452281670446 0xbb417481f30bd6 0x87c2c2851103ca 0x15d40f183bd07c2)) (q (w 0x1460fe80370e42 0x1e84068894b1a21 0x3e202acb9b027e 0x12942ce405994ba) (w 0x1643d0888919be 0x1934327894d0d8a 0x29742cb405580aa 0x1f0c252853f0e3e))))) (q (q (q (q (w 0x1543ea89ab0f22 0x252c6db405583e6 0x10ec32740fd81a2 0x245c3e280fd027e) (w 0x18ec277806700aa 0x1e943688de7028a 0x2fb4288805109e6 0x7cc17482ed0b0a)) (q (w 0x87c0b382f10bd6 0x78c1a4806b0116 0xf741f08a4503ca 0x1c841de83c50aea) (w 0x323c0fe854f0ad6 0x18644234051806e 0x18cc02840559092 0x15a2028c03703fa))) (q (q (w 0x7f401b80510c66 0x3f62898cae80a3 0x4ae2bc837f0aed 0x19ca0d4c1c90705) (w 0x323c1f841c982f2 0x3e40f2c6c903c7 0x11945f6850f0692 0x126c2f2883f198a)) (q (w 0xe240d4853883fb 0x323c31f41a98bca 0x167c2018e1705bf 0x2082192ccc50bca) (w 0xdfe42488471ba6 0x348460785e10e46 0x6a429c880902f2 0xc942ed85110712)))) (q (q (q (w 0x179441f849b03fa 0x30143de41a9998a 0xfc436484031042 0x179441f84650936) (w 0x36c5ad41fd998a 0xaf412b85e30f0a 0x2d6a192ccc501a2 0x13642fd87870c0a)) (q (w 0x16540b185e3064a 0x113c06882bd04ae 0x95c4088cc50806 0x113c06881fd057a) (w 0x1b2438886990e36 0xfc42f0853b0c6a 0x20fc20184650bc6 0x142415f849b0bca))) (q (q (w 0x33145f681a918e6 0x1c542d741a9991e 0x6a623d81a883fb 0x323c23288151431) (w 0x208423d83c3106e 0xe0e0e8852c864b 0xfc43648b811795 0xc940878c8f08ca)) (q (w 0x1782192c325071a 0xeae5c0838b8d8a 0xc941e1c1f31041 0x1eec0a687748877) (w 0x10ec0ac84d288b3 0xe3403585b08877 0x323c1d581f2893b 0x204c087838d1042)))))) (q (q (q (q (q (w 0xc940f944df9796 0x12d45b244ef899a 0x2f2441084ef14ca 0x134a26fc82d09be) (w 0x15444b144ef864a 0x238417e8831188e 0x90419582d3059e 0x5643ba875101aa)) (q (w 0x17a434786fb09de 0x1f6441588390b9e 0x323c3dd84591046 0xb4e19284bd1066) (w 0x13be1e480731741 0x20944f4849d07c1 0x1adc3dd845909de 0x2d941d2449d87e2))) (q (q (w 0xe442468403021e 0x15640eb43a59052 0x27a47058547104a 0xffc0878831188e) (w 0x1244246810b0806 0x1164411882b042a 0x1bec1f886d3105e 0xe5c41843ff8bd2)) (q (w 0x11a451a4491904a 0xf8419c810f00d6 0xeb424883c913d2 0x1b4c1d2849d07fe) (w 0x1f6441583f101aa 0x15b43dd84591046 0x20a41ba87750ea2 0x127c53284b5095a)))) (q (q (q (w 0x20b425e8839099a 0xb4c21d8325191e 0xe342c484cc85a7 0x20b421d87511a86) (w 0xb4c19287bb08b2 0x323c1f88635104a 0x29f401184de8673 0xce41698325105a)) (q (w 0xce6256811685a7 0x1ec21bac2d30785 0x2714304415382a6 0x159425c830b0712) (w 0xd1a185c17d0b7e 0x5fc21b84b3070e 0x1604288872a870f 0x54c1c3860903fe))) (q (q (w 0x2da423285bf0616 0x3314188856502fa 0x50c3974153937a 0x26c20a9c17f02a6) (w 0xc2e0bb891f048a 0x213a1c3c4030b25 0x54c571822f154e 0x77469e43898bca)) (q (w 0x1bd44fc85ae874b 0xb1432d862f0e2a 0x1d1c2c143c38582 0x178439187110786) (w 0x210c3ee88471c2e 0x2fb41c485c50616 0x17bc2b685e5198a 0x54c2b281e70532))))) (q (q (q (q (w 0x8cc6b841538622 0xc4616387848617 0x64e15281930545 0x17b21c4c431083d) (w 0x3443c043ff8b42 0x29cc147851e8863 0xa3e12482451b6a 0xc9a09cc1391279)) (q (w 0x18341f844378592 0x12461cb88968877 0x127657484c71be5 0x274216ec4a505b9) (w 0xeac4464425884a 0x12d62a888a88967 0x12e611b897f1149 0x7ca25ec1f31089))) (q (q (w 0x1f9c06d88450966 0x32dc725878308ca 0x5fc0bd8c15191e 0x136426e44b38302) (w 0x6042f288a1100e 0x323c0f9817f02f6 0x1aac25988ad111a 0x5ec0c0817f0fce)) (q (w 0x260c2c544c7908a 0x299c1a485cd08ca 0xd1428988a109b2 0x237c26384b3115a) (w 0x21140f985e10e46 0x6040bd817f0d56 0x247460a4345991e 0x131e0c0817f02f6)))) (q (q (q (w 0x25fc26389830655 0x14ec34c8345114a 0xd1664784b3115a 0x13ac03f8af10431) (w 0x94c01344b389da 0xea2013c17f02f6 0xf843ae8027009a 0x61410c806b00e2)) (q (w 0x12cc43585090a0e 0x12e41ed85e9126e 0x30541a289230996 0x5ec276834309d6) (w 0x9e647817f0302 0x392c6e18413054d 0x323c0bf818102f6 0x264c6e1404d905a))) (q (q (w 0x5fc0bd8181057e 0xd0e34483f284a7 0x20b44bf84c7154d 0x21f21a2c4c3115a) (w 0x94c1a18c19009a 0x2272026c027105a 0x12f434b8d4f0a12 0x5ec12984ed09d6)) (q (w 0x1340c2817f0302 0x22b464785e111be 0x9c1a288a50986 0x21142f587c91446) (w 0x1360c28c18804f 0x69a0bdc2bf1a41 0x3c439e417f81e2 0x34471d87d68303)))))))) (q (q (q (q (q (q (q (w 0x48467941a780d6 0xe2c22742538d1a 0x3446478e0104a6 0x94e3e180c107f2) (w 0x34bc2e683a307b9 0x115c405868d08b6 0x115c4ed80c104a6 0x323c2d8425384a6)) (q (w 0x115c0688b690687 0x16ca1a2c06b04a6 0xe9c11382bf045e 0xd161a283e48717) (w 0x1fec0b3838b0121 0x55c1f1806b00a6 0x202c12980c101a2 0xf8a029c34508ae))) (q (q (w 0x3443b8814d091e 0x115c40582530182 0x2446cd80528123 0x30401480f480a7) (w 0x1332029c0530053 0x116c67c4091892a 0xf8a029c0c100a6 0x1d0c1ef40f580d6)) (q (w 0x14c06086f70122 0xa6014845b08ae 0x2463e78cf70d8d 0x3040298acf0051) (w 0x14e0e0855c8053 0xaca060c02710a5 0xd1a0b3c5830ace 0x9c49a4253804e)))) (q (q (q (w 0xd1e01389d2868b 0x23f21c5c02713dd 0x9c52c43db804e 0x104e01389f287cb) (w 0x3a22bc0271571 0x9c006400f804e 0x260138008801b 0x2c62247c0270bed)) (q (w 0x9c53e4495804e 0x12e601388028967 0x304225ec02713f5 0x9c68144c3804e) (w 0x137e0138d1c898f 0x3562024c0270091 0x9c6ad44eb804e 0x13be0138d9c89db))) (q (q (w 0x390a295c027133d 0x9c4ff4539804e 0x15760138cf48a7f 0x1c922b4c02714c9) (w 0x9c222456b804e 0x15d6013880c888b 0x2aea2bcc0271ba1 0x9c6ba4581804e)) (q (w 0x16d60138c2e8b17 0x34122dfc02718e1 0x9c5ec45ed804e 0x18160138ca28bef) (w 0x2ea2306c02719f5 0x9c1944633804e 0x193e01387408653 0xfea28fc0270a3d))))) (q (q (q (q (w 0x9c64c43fb804e 0x162601385888ce7 0x52031c02700c5 0x9c19f4015804e) (w 0x1a5e0138a38867f 0x103a013c027051d 0x10ec21380b3156e 0xf403e834f0f1a)) (q (w 0x347a147c5b10bea 0x1094278869f085e 0x137c5ab440f8c2e 0x99a213c17d05b2) (w 0x27d2217cb5f092a 0x11ec1334495829e 0x185e0f9883a89bf 0x19541958659027d))) (q (q (w 0x17c458746598d32 0x18fc4aa86f9091a 0xccc19a83310bce 0x218c2f58855191e) (w 0xcc630b883b0bca 0x676213819d0a55 0x4f2199c4550841 0x219219ac0790216)) (q (w 0x1252210c77b0c06 0x236419544278482 0x7fc12a4495827a 0x1a345da8cbe8be3) (w 0x384a301c06b0fc6 0x1a3c600461781de 0x16c2189c3130b9e 0x189a2d8c8331586)))) (q (q (q (w 0xa9c1518d4904f2 0x8cc2d8821100ee 0xc4c55386830462 0x20cc3fc88a30bc2) (w 0x16c61988d0f118e 0xa0e13c8283070d 0x564276855b118d 0x122c1c182f28ab7)) (q (w 0x4042c8858f04ae 0x2b221c1c5e7135a 0x13fc28885db057e 0x178439186831066) (w 0x172c23d810e8917 0x144427c85d908ca 0x3a41d544f99066 0x1766232847b1106))) (q (q (w 0x173454b8d7b1105 0x17644a8833b067a 0x122c27c84fd0692 0x20cc24285a1118e) (w 0x1c8c45a88bd09b2 0x165a245c59f0bc2 0x13e628c84fd06f2 0xf6404b80990655)) (q (w 0x17a4493839700d2 0x1a6647853b0d32 0x124c01e8afd0d39 0x119c1c9869b091a) (w 0x323c198840308d6 0x26632a83f2812f 0x27821c9ccd31a41 0x323c2e7446b8416)))))) (q (q (q (q (q (w 0x146637a8520891b 0x1bf2290cc8f0b91 0x222a29dcc8f1a1e 0x136445e45c9991e) (w 0x17662f288c88b9f 0x17222f3c1f31095 0x2c8a31fc14d05ea 0x1a76647843711b2)) (q (w 0x1d8a34fcacb0f9d 0xfc406a86c90ab6 0x224c45187f90806 0x1c9c425809b0996) (w 0xcc464787cf0bce 0x2e4c27682e487e3 0x56417187628ab7 0x162415f87890ab6))) (q (q (w 0x2cc44f08e11033e 0x132c1f88883159a 0x1c425826b0136 0x2b2c64785e70016) (w 0x157426842e38f9e 0x13ac46343f189a6 0x20cc25b88c907fe 0x220c201878905c6)) (q (w 0x1c9c44985e707e2 0x18fc1c143f189a2 0x22d424584d90bea 0x22f4226887104ce) (w 0x20cc39388931096 0x14ea1c1cc8f0f9e 0x23241c1846508f6 0x212c0ac87630bca)))) (q (q (q (w 0x11441f881430f12 0x1f3c2f382e31066 0x195432180a88707 0x28d4365806d0d32) (w 0x2a61988c8f1702 0x253c251839518f9 0x1bc1f1861f0692 0x42c43888bd00d6)) (q (w 0x29c56d802f1646 0x1c9c44988a30ff2 0x26464783310f9e 0xb1c054846d08d2) (w 0xfc40a181590ec6 0x179c171883308a2 0x228c39388930f9e 0xe0c44187890ff2))) (q (q (w 0x17d2017c84b0bb2 0x1c9c3e7802f1b4e 0x11440178dff191e 0x30c437f40a98f9e) (w 0x132c6568bed0d9e 0x37fc393809b1c22 0x2a4419884b191e 0x38644bd42e3805e)) (q (w 0x129417188830806 0x369c3d688931192 0xbc6ff87270f9e 0x1ca2017ce1f191e) (w 0x323c2fa42e38692 0x179a1cac4510707 0x323c10c402f805e 0x85e64782168433))))) (q (q (q (q (w 0xcaa10dcc8f0435 0x323c470432b991e 0x4ee647813a87e3 0x4f209fcc8f027d) (w 0x323c0a0413d991e 0xa9664782a48283 0xc9a153cc8f054d 0x323c1514327991e)) (q (w 0xaa664782a88547 0x26a21ffcc8f12e9 0x323c50a44698662 0x128e6478a208917) (w 0x285a265cc8f1431 0x323c3ff453b991e 0x162664789288ab7 0x17a22eccc8f0bc1))) (q (q (w 0x323c55a45e1991e 0x17a619886248bcf 0x18aa001c3310005 0xcc431645f58662) (w 0x18ae198894e8c4b 0x187a316c3310d49 0xcc4311461f8662 0x18fe64786908c47)) (q (w 0x28fa2fdcc8f0bf5 0x323c40f46438662 0x1a961988c088d23 0x240a0c3c331030d) (w 0x323c30c46cb991e 0x7b619881ec8c33 0x1b3e64783311851 0x2e8a328cc8f0ca1)))) (q (q (q (w 0x323c34d46d1991e 0x1bde1988d5e8d37 0x125a383c3311a91 0x323c35a4497991e) (w 0x1ae664786b88d6b 0x982386cc8f1781 0xcc46c142618662 0x1136647844c8e2b)) (q (w 0x1ba2086c3310219 0x323c34246e9991e 0x1bf664786fc8d0b 0x1b9238dcc8f0e55) (w 0x323c16546e5991e 0x1c7e19887728597 0xf1a390cc8f15d5 0x323c3bc43c7991e))) (q (q (w 0x1cae6478d428e4b 0x186a30ecc8f0c39 0x323c3c5461b991e 0x1cce6478a0a8e5f) (w 0x32e20dbcc8f036d 0x323c3c6473d991e 0xcbe647832e8e83 0x286a3a3cc8f0f4d)) (q (w 0x323c296475d8662 0x19de64786768a5b 0x1ee23b8cc8f0f6d 0xcc40404773991e) (w 0x1dd66478daa8103 0x164a243cc8f090d 0x323c6374593991e 0x82664782088ef3))))))) (q (q (q (q (q (q (w 0x35823c1cc8f1035 0x323c2574789991e 0x1e2e647881c895f 0x2132278cc8f09e1) (w 0x323c6eb478d991e 0x1e9664788608f43 0x356647833101a9 0xf3a363cc8f0d8d)) (q (w 0xdf21e7cc8f0662 0xcc443d437d991e 0xcc464783988f4f 0x1ede1988b668733) (w 0x852254cc8f0951 0x323c2864215991e 0xcc464780fe8a1b 0xfa664783e881ff))) (q (q (w 0x75e1988c8f03ad 0xa0226ecc8f09b9 0x323c1df4281991e 0x96e647825a877f) (w 0x2423dccc8f14d5 0x323c30a4091991e 0x10de64784368c2b 0x69a25acc8f0969)) (q (w 0x323c21d41a7991e 0xeae64783aa8877 0x10921a5cc8f0695 0x323c4544425991e) (w 0x15664780548f93 0x64a211cc8f0845 0x323c1394193991e 0xcc4647828e84e7)))) (q (q (q (w 0xcc6647840e851f 0xcd2207cc8f0cb1 0x323c2134335991e 0x12566478494884f) (w 0x16c2301cc8f0c05 0x323c1c345b1991e 0xa0e6478282870f 0x2c241f98689054d)) (q (w 0x1a3a32cc83303c2 0x2afc5c747e3891a 0x1c3e2f7870e8fcf 0xcaa033c00b00cd) (w 0x1fbc51747fb857e 0x53c3de47ff84ce 0x78406a87bc9007 0x200e40187dd1086))) (q (q (w 0x1d4a404c08d07c1 0xe8c4048d451006 0x8bc42b43a38bd6 0x335416c8a049007) (w 0x202e0c280549013 0x2036074893f0b81 0x16e0ee820100b5 0x7763ea8cb50f21)) (q (w 0xd0a408c54b1165 0x206e035881381d2 0xaa240ec38d0705 0x1444516481f84ba) (w 0x4fa411c5df0726 0x20ee035882d81a2 0x1a163428aff1301 0x338c2a381ef0d49))))) (q (q (q (q (w 0x158455e41ef872e 0x246c0f041c18382 0x8d403a82168ac3 0x32bc47785e0908b) (w 0x78c2c684fa909b 0xb3406e878d0a42 0x15ec2c682a481bb 0xca426842cd8592)) (q (w 0x13ee0f988508653 0x189a2c6c2870eed 0x215c56982fd05aa 0x1e36246868f0d22) (w 0x1ef2429c14d0eed 0xa1a2c6c83d0b1a 0x21dc3ea878f0132 0x211c58083228133))) (q (q (w 0x1c52143c841107a 0x2156191834f1626 0x189a42dc8530f79 0xe2406448618c3e) (w 0x219624f872490c7 0x1f22435c5510ced 0x38940f140ff81fe 0xafc569487b869e)) (q (w 0x10162028bb290fb 0xcd41a1807d0f6d 0xc9a445c1e30c6a 0xb3e12f82cf04f2) (w 0xf62446cc5503c1 0x3b244ac07d06a6 0x1c7c1f940ed8c46 0xfcc34482a8913b)))) (q (q (q (w 0x1aa631186a89143 0xdf63d9837d0f59 0x55a3d9c1850551 0x1f3a452ca070182) (w 0x7142bc48a78a6e 0xe20e2c22b045a 0x28605080a5038e 0x1b5a0e3ca4f0fa9)) (q (w 0x53c00840a98152 0x8940f040118d1a 0x14e2d68052844b 0x27641ae802908b9) (w 0xd7604581e08053 0xf5e1eb8db307b1 0x78222ec5a10b2d 0x92c0f045799c4e))) (q (q (w 0x29649d80a48b5b 0x118a454c2371139 0x1b92456c46117aa 0xe72372c383128e) (w 0xd621cec5e90d5e 0xe0a1acc62b0cbe 0x6c30c462b8212 0x11429640198032)) (q (w 0x3a4154465f8086 0x23163218ad08d5f 0x782122c24503c1 0x18840f041db83b6) (w 0x14be29781e08c43 0xcaa465cb81112d 0x1a4c0f048cd845e 0x23461178b8e8d27)))))) (q (q (q (q (q (w 0x1f4c467832f10e9 0x113a469c8971182 0x237c34186c5059a 0x113e32f813c859b) (w 0x78246cc3ab1885 0x36940f048dd970e 0x199e2fa866691bf 0xb3636282cd1195)) (q (w 0x1d7a362c74d1a01 0x109a465c82f151a 0x283c3c648e1857e 0x7844e7871e91c7) (w 0x100c0a348e587e6 0x261c3e287d50f9a 0xcbc41441478f86 0x188c6d048e99062))) (q (q (w 0xeac21d801b06f2 0x20a46c887988c47 0x219426a48ed86ea 0x3e421d84650262) (w 0x100c0f186c90286 0x57c0ae821a81f3 0x21961ba879889ab 0x2eca478c5c111f1)) (q (w 0x395c59148f3838a 0x8a611481e091eb 0x15a239cc7390431 0x1af445548f78a62) (w 0x68c20288f28d7b 0x23ce6a384f0880b 0x4f4068806b0809 0x23e60f186350706)))) (q (q (q (w 0x11a447dc01f0d35 0x3034211839704ea 0x379c2a785651092 0x108e42183c90b06) (w 0x103a47ec2d70209 0xd2434d8ce1026e 0xfcc0d188f91cc2 0x23fe060883e8d37)) (q (w 0x1ddc22681270ea6 0x1144390444d88a2 0xe5c34d8821089a 0x1b2431a8bed1092) (w 0x108a226c84f03c6 0x1c7c1198109045e 0x78403f83e90db6 0xfcc3ee8843089a))) (q (q (w 0xbf423986468847 0x13c456984cb0b36 0x1c743ee877719c2 0x1a4442785a1091a) (w 0x1a642118851089b 0x15b4279884f07e6 0x127c23284be8847 0x134426989550d92)) (q (w 0x22946968ad503c6 0x108e21184738286 0x12fe0d18d3900c5 0xe0c290807d04c1) (w 0x12fc41084510686 0x1a446708ad3045e 0xfcc34c8cc510a2 0x213c0f18635066a))))) (q (q (q (q (w 0x1d4c0608b00897f 0x1fc36d80d50f42 0x18d442184bf03c2 0x2b5437c879d03c6) (w 0x14a42b444238846 0x50c50384d1096e 0x5343bf44238846 0x108e2118840897f)) (q (w 0x20f2300cceb0c01 0x1ccc3bb44238846 0x1a6e427848d0c8f 0x1a6a481cb0d17a5) (w 0x108c19f84cd08ca 0x240c25384d0867f 0xcfe19f839e894f 0x213c4c584cb10a1))) (q (q (w 0x240e3dc87768d37 0x1b4037827904c1 0x13c41a183830a42 0x24164af8a9680df) (w 0xdac3ef808d07c5 0x2e7c6cd87de920f 0x6f44fb8250921f 0x28c46f281c10572)) (q (w 0x129c6498bbd12ce 0xd9c3fe8907121e 0x5a20dec33f0846 0x8bc4a58c9104de) (w 0x1a64207832b01a2 0x123448141698346 0x6f642781bd107e 0x1a5c1ee83bd0bcd)))) (q (q (q (w 0x16dc232884f1316 0x108c19f826706ce 0x11942f341c1837a 0xf7454b84cd077a) (w 0x1b0418d42b9920a 0xae41a487770f72 0x108c42788211316 0x1e3a0dec1bd107e)) (q (w 0x7040de431b8f72 0x23e40f041bd90a6 0x1c1c31341c187d2 0xef60de884a867f) (w 0x1cf441a82d103e9 0x7d62468705084e 0x7d43a9815910b1 0x1f744218def1bda))) (q (q (w 0x1b120fac5ef1096 0x222c0f0859109ae 0x70408482990db6 0x1b1457a894a87bb) (w 0x34409b88a903c2 0x21442d0869107ba 0x26b430e81c103ea 0x212c1f98ad50d32)) (q (w 0x210c3ee883d109e 0x23fc39043dd837a 0x49e3bb8451024e 0x109c31a86c90ea6) (w 0x20844c5884b03c6 0x21040de83dd109e 0x315431c8d2087bb 0x109c0f082bf0346))))))))) (q (q (q (q (q (q (q (q (w 0x1f74421875301aa 0x2fb436244239096 0x78467086c6894f 0x6f442584a709af) (w 0x37bc24f8aac894f 0x100c074880d12ae 0x2f4c1c88349107e 0x1d4c0458c7907c6)) (q (w 0x262c31e81e1084e 0x129c1de884f1042 0xd621eec84107ba 0x5041bc801b08ce) (w 0x19541a5843b0756 0x1b4c24983af07e6 0x506392840303c6 0x1e321a5c85307b9))) (q (q (w 0x60c36f865d169e 0x7d44288a250d22 0x210c424861d072e 0x1a6427981c10f3a) (w 0x213c37c883d07e6 0xd2c0de83bd15aa 0x39433341f59082 0x8544e385210326)) (q (w 0x18f41cb823b047e 0x262c4248aa7086e 0x1a64421884f1042 0xfcc32a83350d12) (w 0x20f456a86f90f3a 0x13cc1de81f51082 0x34425441938696 0x21445d98d0d0aa2)))) (q (q (q (w 0x331415f82d105aa 0xdac47c81690216 0x187442488430416 0x213c26b83f30d32) (w 0x6f41a581931096 0x1394273857683eb 0x7d60fa884086b3 0x85441f89c711b5)) (q (w 0x31e4045839117a6 0x1a2411d823f0ea6 0x2a9c278842703c2 0x262c425863d07e6) (w 0x210c3ee884f1042 0x7d40c9834b037a 0x10120c9c8531082 0x86a0dec1a30c02))) (q (q (w 0x13c20fac1950086 0x97438a434b902a 0x213c320885086f3 0x39840f043af9a8e) (w 0xf762f18192877b 0x21441f986990899 0x178c2b684f3109e 0x116e22d873a889b)) (q (w 0x592226c44d0325 0x2db41d18bbb0c2e 0xe4e1c983a688cf 0x39409f44a78346) (w 0x57457787f88953 0x127c25683ae89af 0x119429d43af8326 0x1c743478105099a))))) (q (q (q (q (w 0xb5c703453b891a 0x29742dbc71b0b2e 0x29bc288848d0e3a 0xf7429483af0a76) (w 0x22a21d7cbed109e 0x3764454453b80fe 0x179e42187dd1096 0x2fb41d786c503c2)) (q (w 0x13321d7c193047a 0x14a429f44838906 0x8dc10c4601948e 0xfcc31b884b1bb2) (w 0x6143a6853c8c2f 0x2fb436281e10c2e 0xebc0c985e30c02 0x1e221d7c193047a))) (q (q (w 0x15b454d851108ba 0x1234427871d08ca 0x119c29f84cd1556 0xebc5f683dd0a52) (w 0x35cc21143af8326 0x1c9c1ee8bc31a8e 0x2fb436281e10326 0x12b426843af875e)) (q (w 0x64c1d7814311d6 0xd2c1d7c193047a 0x20f21a5c3dd1a8e 0xd0c1c187dd06f2) (w 0x205422881230a42 0x64c242834b05a6 0xb4e0c9823d075e 0x1bfc41f8c7f0d35)))) (q (q (q (w 0xebc2268bed05a6 0x2c404042d387ba 0xb4c11e4081807a 0x22da0c9c8530326) (w 0x119439942d3917e 0x1c3443e82ba8697 0x22b41a48981030a 0xaee03585d90e46)) (q (w 0x151a1bccc6506ad 0x153c28d87c91c1a 0x2e3c0c28583195e 0xebe10588491086) (w 0x1764391879b05ee 0x338456981f1045e 0x16fc13a83ae87bb 0xc0413c8520875f))) (q (q (w 0xebc4108b5108a2 0x1c8c5d383dd0246 0x211c3ee88430bb2 0x2b4c0f8822f1c2e) (w 0x8343e443af99c2 0x160c288854f109a 0x7841eec22f0b0a 0x21246708ad3075e)) (q (w 0x338427843af908e 0x2b5437c884f075e 0x6421d7c8510326 0x178c3328841024e) (w 0x8fc2d287530cae 0x2b4c37084270476 0x14d40108ce104e6 0x212c4248e1701fa)))))) (q (q (q (q (q (w 0x213c42187dd108e 0x18d4246871d075e 0x176439181e30d92 0x166a010c8510326) (w 0x1c746708ad31242 0x213c010848d0b42 0x1c74670859a824f 0x211c425848d0a26)) (q (w 0x64c093884f0b42 0x8b40f040218042 0x15a42ae8028824f 0x6260c489188053) (w 0x6460108cc510a1 0x8b620686250d7d 0x7821b5c36b03c1 0x18d409e4087810e))) (q (q (w 0x13342328646875f 0x8fc593440d891a 0x154462f86770476 0x45c206884b0bce) (w 0x212442388430792 0x123434786910e0a 0x1136420810b109e 0x317c12080c10ea5)) (q (w 0xa4206884b0aa2 0x213c6f7844d107a 0x12343828849108e 0x124c250822c8053) (w 0x1e41cb84c1042a 0x18d409e80170da6 0xf8203cc38303c6 0xaec425422d8fe6)))) (q (q (q (w 0x1e441e89d9045a 0xe0c09e80d100d6 0x21240f186350052 0x1f7442788471082) (w 0x840c885ef0326 0x31fc3a04029887e 0x1e61cb887b026e 0x1d4c2a5839118f1)) (q (w 0x8ec11f8241164e 0x15445eb8c5f03c2 0x1e441e89031096 0x210442187050216) (w 0x1234347884f0d22 0xaee245877680f3 0xaea116cbe50459 0x20fc423884900f2))) (q (q (w 0x2b5437c81e30c6a 0xa60c881930052 0x1e616589c70549 0x1c1c13081890c4d) (w 0x42c084807901ca 0x1e4650838280f3 0x262c348843705fa 0x213c42388411042)) (q (w 0x176434188430fba 0x6440c9848d0d1e 0x8411e80210052 0x187c568878c8043) (w 0x1a3c34880770dee 0x1141ce4029891a 0x1e65ff83d9075a 0x42608282d709e1))))) (q (q (q (q (w 0x62627484e70b45 0x25a0c8c24b0b05 0xd3c1df832301ce 0x1b2435b86350bf6) (w 0x225a04bc1e30da6 0x3e215dc8b90646 0x22e444b8875069e 0x8207cc8a51a5a)) (q (w 0x2acc1e9402190a6 0xb2e1a7849310f6 0x521cec14310b1 0x135438f40158c92) (w 0x2fb449143ad8c6e 0x34fc0e28d2087b3 0x103637381a317da 0x34466688d10b65))) (q (q (w 0xafc035808308be 0x34840e2850f08b6 0xcaa226c1a317da 0x1f409f445d847e) (w 0x1176162845c890b 0x992245c07d0951 0x1442c1426585b2 0x193c23e848e8953)) (q (w 0x116e22d850e891f 0x6142c285111099 0x92c3ef88491922 0x11f46f9424b82fe) (w 0x12b616d873088fb 0x1dda28dc5ff0685 0xc3443a453581ba 0x160c5be8a96861b)))) (q (q (q (w 0x22e04587948abb 0x17ee02a83491159 0x39406f86a906ad 0x12d407f45ff81d2) (w 0x97412c84688c03 0x1a0c1a182a900f6 0x9dc13046178bb2 0x18041aa846884c3)) (q (w 0x15428b825d04b2 0x210c0c5837f0552 0x212441088470fba 0x18062ec87230d06) (w 0x1ec1548261054d 0x19b2130c03d0316 0x1b3402181e90bea 0x37c0728137062e))) (q (q (w 0x4ec130813e83d3 0x37209dc6550d12 0xfbc36540dd88de 0x986428883d0ea6) (w 0x25f427a83ef07a5 0x21241308753072e 0x212c4288841107a 0x13342988a2a84c3)) (q (w 0x213a1e9cc4b0c1a 0x5c2237cdcf0a6a 0x65c0f0416b82d6 0x65e0d081e082e3) (w 0x782047c08f03c1 0x89c0f041a1834a 0x89e11581e0834b 0x942115c24903c1))))))) (q (q (q (q (q (q (w 0x77c0f042498416 0x68e0d181e083bf 0x782111c22303c1 0x2340f042218442) (w 0x87e10f81e0811b 0x782041c08303c1 0x91c0f0419b8336 0x90e12181e0848f)) (q (w 0x259a10ec21d03c1 0x26340f042518416 0x6ae10581aa89eb 0x78229ac70303c1) (w 0x24040f041f983f2 0x19265c681e08c8f 0x2eda32ecbb503c1 0x82c5df46658416))) (q (q (w 0x19b65cb81e08ccf 0x78234bcbf503c1 0x29040f0469b98ae 0x1b0661681e08d7f) (w 0x782261c4c303c1 0x31240f046c598f2 0x1b861058b428d97 0x3102373cb8503c1)) (q (w 0x25c40f047038416 0x1c5649181e08e1b 0x297a38dc7e703c1 0x5540f047218416) (w 0x198633081e082ab 0x782398cd8f03c1 0x34040f047339b2a 0x1d361058cac8e7b)))) (q (q (q (w 0x7823c4cb8b03c1 0x38540f0478d9c5a 0x183e105860e8f1f 0x7823caca7f03c1) (w 0x239c0f047658eca 0x1fce65581e08fcf 0x7823fecc7503c1 0x2e540f0436d86da)) (q (w 0x213e68c81e0901b 0x782359c20b0d65 0x15ac0f048539cbe 0x15d62ba81e08ad7) (w 0x78242cc94b03c1 0x284c0f0409b8136 0xae01581e090f7 0x78243ecafb03c1))) (q (q (w 0x16fc0f0488b93aa 0x10b621681e08b7f 0x7822fbc5f703c1 0x35a40f048ad9a6a) (w 0x18ce31981e091a3 0x7820ccc19903c1 0x314c0f048e79722 0x126624c81e091f3)) (q (w 0x7820fdc20b03f5 0xb840f046318c62 0x5160a281e085c3 0x782061c0c303c1) (w 0x82c140406380c6 0x23fe56081e08503 0x782013c02703c1 0xe940f0490194e2))))) (q (q (q (q (w 0x240e5c781e0874b 0x1962207c40f03c1 0x16c0f046598416 0x239610588e480b7) (w 0x2920e2c1c503c1 0xf640f040a58416 0xf6622681e08417 0x782045c08b03c1)) (q (w 0x12b40f041bd837a 0x103620681e0889b 0x7820b4c16903c1 0x10140f044ad99ce) (w 0x129e25381e0880b 0x782125c24b03c1 0x6440f0417f82fe 0x7864528d2c8323))) (q (q (w 0x109242fc85f0ed9 0x843de4425894a 0x241e1178226920b 0x49a487c2f510ad) (w 0x63c0404911830a 0x109c2e08b2311b6 0x19543de88471096 0x1cbc0ae83f30d12)) (q (w 0x2063ee88431096 0x57627484e30b21 0x104c0ab8aaf140d 0xb1c21344e98612) (w 0x162c397c7530eee 0x351c2e487769227 0x10d430849178b32 0x1faa21aca1f07ca)))) (q (q (q (w 0x291a3f5c14309da 0x281c275c14309d6 0xb1c06c840e9237 0x22e2d6808a923b) (w 0x23de0ad88f71279 0x133248fc2370aed 0xd2421d4345868a 0xa8403585fa9243)) (q (w 0xe0c09e810f01a2 0xfcc32a82990b82 0x17ee17c8d0c8543 0x215c160823b164d) (w 0x289402385fb09e2 0x11742f18851096a 0x211c70b88491096 0x1be4246868f1086))) (q (q (w 0x173c45a492395aa 0x43c2fe83e48b9f 0xf962c88d670b3e 0xf9415089131bdd) (w 0x176438882990042 0x212c4248e17108e 0xa8649187bd1082 0x127c2b9890f0c11)) (q (w 0x197c01f84c107aa 0x10ac204859f03ae 0x1b4c35b85950b22 0x38cc2ec871103c6) (w 0x151c2a985550a9e 0x75e56a86f9072e 0x124c1ea84290eb9 0x18bc32f803f0982)))))) (q (q (q (q (q (w 0x15540eb8259164e 0x20f471983970a8e 0x78c36986b70542 0x210c3ee8ad50df2) (w 0x21044248e17108e 0x1a3c425845d1246 0x1e2c3a941d7891a 0x11c41e86c50bf6)) (q (w 0x12d451283510722 0x210422e81d710a2 0x211c70b88491096 0x1be4246868f1086) (w 0x11ba023c92315aa 0x75e0f088a50fd6 0x13b44a04047808e 0x7f2150c1430f9a))) (q (q (w 0x64234865b04ba 0xb0439c8aef03d6 0x62c28985170b86 0xdfc424884b04e6) (w 0x1f7442188471c2e 0x18dc246868f0532 0x1764388872307e6 0xb7a0fec5ef008e)) (q (w 0x112c234859504f6 0x145c07580e315de 0x212c300818b1386 0x211c70b837f1092) (w 0xfcc31b82991086 0x11c2ec87110e46 0x20f20fec1fd03c2 0xe441e8806b07be)))) (q (q (q (w 0x270c51287390692 0x212442588510316 0xfcc31b88471c2e 0x2b5437c85d90e46) (w 0x1ef2023c1fd008e 0x126a0c9c0470326 0x16643bb879b0dd6 0x133c41e884b0f7a)) (q (w 0x2bdc26f893108f6 0x11c1f9865517da 0x18ac31141fd8326 0x13cc1e4849b0806) (w 0x8ec430427b8fba 0x236c569825d04b2 0x20f42458777058e 0x2c8c2e0803d04f6))) (q (q (w 0x1a2432a804701d2 0x117442187dd07e6 0x43c246868f1096 0x75c0fe87bd0532) (w 0x20f448b89e6808f 0x1d4a0ebc02109be 0x19c421388f30b16 0x11c3de884b0042)) (q (w 0x11c3f58192808f 0x64e0af84d6808f 0x7f62a882fd0255 0x1cba13dc0471989) (w 0x202163c84b0182 0xb1c08783c90ce2 0x17141988d470f7a 0x214448288430fba))))) (q (q (q (q (w 0x9ec02388491096 0xe5c14740818532 0x2c9c2a58081107a 0x3a459185c1007a) (w 0x154442382c7021e 0x2b5437c81e30c6a 0xa64246868f08ba 0xcc417e8d4705f2)) (q (w 0x210c3ee89050b8a 0x214442480471096 0x17ea040c7bd04f6 0x28942a485c1008a) (w 0x13cc0eb8183021e 0x18d42a887bd0102 0xa6456a86f903c6 0x17141988aa10dbe))) (q (q (w 0x210c4248047120a 0x1234347845d0fba 0x11613d88511096 0x18dc03d80df0d9d) (w 0x62c09d82c1058a 0x1b1c5e183f31152 0x8dc42187dd108e 0xbf4382812a8103)) (q (w 0x1b1c5e1848d0582 0x13cc09dc63d046e 0x60c04087bc8307 0x11413d88510aa2) (w 0x212c42487dd008e 0x11e59684ce808b 0xf52022c85b0089 0x20d403a83ef0a86)))) (q (q (q (w 0xd7c1294075908a 0x60e34788cc8103 0x6bc0ebc2590601 0x1c6c0c281ad0546) (w 0x2b4c11781f11206 0x54c2f7829909e2 0x1a2402288430fba 0x2c0c292427b87e6)) (q (w 0x32bc0d7837b051f 0x1c6c0c281ad00aa 0xbec17b822f1206 0x54c2b684f115a6) (w 0x212442187dd0b8a 0x33142ec8723108e 0x15614c8045120a 0xa8c0f8823303ad))) (q (q (w 0xfcc34484f115a6 0x74c1188908835b 0x6b417b830a83af 0x385c1e184f115a6) (w 0x17142f780450ada 0x1c8c0c588430fba 0x18dc0eb85d90e22 0x2124423890507e6)) (q (w 0x6b402a827a835b 0x4e202accc50ce2 0x1542938dcb0826 0x15648280450532) (w 0x15602a84e91209 0xfcc32a806d089d 0x1c1c12e852080db 0x1bd46a8818f0bea)))))))) (q (q (q (q (q (q (q (w 0xbf4550816f0c4e 0x1234347832705f2 0xc2a09cc5d90e46 0x1a3c1938ad305f2) (w 0x63e2ec8723091a 0x4e20d6c2c51ae1 0x5643a986dd00da 0x15b41938d4709da)) (q (w 0x1f74246868f008a 0x15442888491086 0x1ef433880210b8a 0x1b642d88471c2e) (w 0xaa09cc2450a45 0x1d4a015c8df0952 0x13b40ac845100de 0x1a3c03683271a8e))) (q (q (w 0x19c40108055091a 0x2ccc5ae406d8f7a 0x1be1f183e10692 0x1a8a036c85b00d9) (w 0x2a8428c427b8b5a 0x8bc3388ad2858f 0x1140368905144e 0x50c22b84d085f7)) (q (w 0x1b402a890505f6 0x278c5134045808a 0x9c51340558a4e 0x9e5f6849d08f6) (w 0x4a2036c0451041 0xe942df42fb857e 0x1014700856086ff 0xe960d18bed1776)))) (q (q (q (w 0x11ec2fe832d0c21 0xd746d88128865b 0x1c8c27e834907c6 0x1f3c2ec851309b2) (w 0x843e987cd0f96 0x2c2c18e837e8787 0x2cec1b9431d8826 0xf8c1f0831d0676)) (q (w 0xc761b581c90ad6 0xcee077841b143d 0xe7c1f0853919d9 0x2c0218ec44d063a) (w 0xd0c3cd84b714b6 0xd121b9c7bd0e8e 0x126a1a2c47b0bfa 0xf0c18e806b06e6))) (q (q (w 0x2343ef437380da 0x1d4c470882287bf 0x1c8c42488470f7a 0xcec54784130bb2) (w 0xdcc1cf872707be 0xdac1e1831d06ba 0x11ec5f9431d80da 0xafc28885df07c6)) (q (w 0x1d4c12084270aee 0xcc42a88d470b16 0x212442587bd10a2 0x1c142e287dd1086) (w 0x330c1f14373891a 0x33141b583728787 0xdce036831d120a 0x2341b5841d0fbd))))) (q (q (q (q (w 0x1ef4580834287bf 0xdcc03583df07cb 0x1fb218ec06d063a 0x144c0a88d29073a) (w 0xd7419443738f9e 0x1f2c246870506e6 0x50c48d80210fa6 0x56c2694021863a)) (q (w 0x23425385d70966 0x2fb41d2871506ba 0x2414011806d06d6 0xc7c09540238042) (w 0x5a438282fd05f2 0xfcc24685510662 0x212442587bd10a2 0x331427987dd1086))) (q (q (w 0x8448285c50046 0x8642d806d06d6 0xf8a011c4b302b5 0x254a0b4c36b17e6) (w 0x2aa42b583a104ca 0x11dc1f1813907c2 0xdac01081690c0a 0x8842eb839282d3)) (q (w 0x22c456385630afe 0x15bc1a2844502d2 0xdac1e4809f0bc6 0x1b4482844d0042) (w 0x5a41e9839e82d3 0xdfa0b4c021120a 0x843c7800d048a 0x14e20b8052863b)))) (q (q (q (w 0x14c09c88df001d 0x1f7c11e804b04de 0x48411e804b063a 0x1b40108169120a) (w 0x24145f68be680a7 0x1b402981a30042 0x2f9c10186c28273 0x68c09c8063120a)) (q (w 0x86010806d00a6 0x215c3a9858b1a8d 0x14e11b83f30f4e 0x1f74421884b0f7a) (w 0x82031c021120a 0x210c3ee890500a6 0x36c1e340539096 0x108c3bb86350b16))) (q (q (w 0x20fc03687bd03c6 0x16ba06dc90509be 0x1dc37b87b70e2e 0x1ec234413980f6) (w 0x22a40d884b5014e 0x211c70b88510fbe 0x176439188431092 0x843638bc304fa)) (q (w 0x841f986370326 0x48439385e30f7a 0x5a61d1806d120a 0x18ac20480ad0b29) (w 0x22a44d6827d0272 0x9cc4208ad51786 0x210c42587bd1c2e 0x24142e280450fba)))))) (q (q (q (q (q (w 0x5a60b485ef0042 0x2020fec27d03f9 0x36a030c3e300c2 0x18e03181690bc6) (w 0x1ef40318cc500a5 0x80c2f6405390b6 0x2c945f68be714da 0x1ac1d640638a4e)) (q (w 0x16145ae822f07c2 0x206010884307e6 0x37ca06dcb5d07c1 0xf24625860d0992) (w 0x92604e824882d3 0x2d745f68df907c2 0x149c1018a2700c6 0x942137c3fb02d2))) (q (q (w 0x22c45f983e3013a 0xf2404f8ae7068a 0xf741ff879a813f 0x35429887530b6a) (w 0x212442388510102 0x9bc04f87dd1086 0x2414036812100a6 0x924268409f8042)) (q (w 0x28ac5f68df907c2 0x80c513806316ba 0x84036809f0a4e 0x1b92031c053120a) (w 0x37ec6f78c0708fe 0x30342da8a951aca 0x35429985310ea6 0x1b427d804b0102)))) (q (q (q (w 0xf4c42088430fba 0x840318cc5120a 0x15c45bd402180a6 0x80c3df851f146e) (w 0x241403680630042 0x241448d87bd00a6 0x117c5d781548043 0x12e0d1817f08b6)) (q (w 0x156a029c0211079 0x11043b788771b7e 0x18e2f088ef0a26 0x206433830d0e6d) (w 0xd3c15d8e0517a1 0x171a040c3630102 0x287c6fb84111a96 0x12ac303409f88f6))) (q (q (w 0x3043cd8a5b093e 0x20f439587531092 0x1cb41f986550f7a 0x113404f80d1091a) (w 0x27e010890500da 0x5563e6872b0ec1 0x202a0bfc0c10ebd 0x287c230873b0692)) (q (w 0x926482806d08f6 0x171a128c3c70f79 0x94453083b51916 0x942137c02108f6) (w 0x3bc1378a5b096e 0xfcc32a824901a2 0x27e04f890500da 0x2bf46a387a510a1))))) (q (q (q (q (w 0xff4091861f0bc6 0x215401e807d08da 0xe0c1a187410876 0xd3c5898b010eee) (w 0x1f7442187bd107a 0x1784493883f0042 0x123439683f30d32 0x211c04f81e30d92)) (q (w 0x1b24143883e8493 0x92404f802103c6 0x92611e809f9096 0x27c010811714b5) (w 0xf9c16542518492 0x162c1cb87711bde 0x1ef441e88411092 0x249c01087dd1086))) (q (q (w 0x20fc0f186d30bc2 0x984124890504a2 0x178449386fb198a 0x212c04f82490042) (w 0x179c3de409f908e 0x27e04f82498042 0xf6402580830389 0x2fb4643840d1a42)) (q (w 0x162c6a38cc50352 0x12e04f81a30042 0x8bc31c817b15a5 0x68c01081bd095a) (w 0x1b420bdc09f00da 0x1d4c42888490482 0x5ec6628021107a 0x1234347861d0096)))) (q (q (q (w 0x212c04f890500da 0x55a025c85b0492 0x45c266409f84f6 0x5ee2988612822f) (w 0x296c2c08339096e 0x6a623d804b0042 0xfec19d824b02b5 0x7ba0dec9050096)) (q (w 0xf1c19a807d01a6 0x385c0de88410f42 0x1b408288471092 0x2b5437c83f30caa) (w 0x34e48280530352 0x84069823d022d 0xf92069c90508f6 0x35ac3f34117966e))) (q (q (w 0x16b44238585069e 0x14c2f088ef022e 0x34e069804b107e 0x13342c084ab02f5) (w 0x45e23d804b0042 0x14c03f81a90f41 0x24140698beb0c6a 0x14c08b841880a7)) (q (w 0x241421e80d1143e 0x1632029c02101a6 0x34c08bcbeb0c6a 0x14e029883f0042) (w 0x20fc010c021022d 0x14e02987bc81a7 0x12c293820b00d9 0x2a0c2b2851e822f))))))) (q (q (q (q (q (q (w 0x2c946e58413124a 0x123c52d417b8a4e 0x2414029806d02f6 0x241408b80d30096) (w 0x1efc1ba406d80a6 0x1fcc46f815b0a3e 0x13441018527008a 0x542098a830782)) (q (w 0x20fc01089050096 0x2414036801508f6 0x241448d804b00a6 0x78c36488d8802b) (w 0x230c65d86188043 0x179400a40459176 0x14e11786148097 0x233a036c5eb0029))) (q (q (w 0x1b8a069c8b9096a 0x230446184bb136a 0x45e246871d1062 0x20e2069c0d3118d) (w 0x1f520bdc25b086e 0x98c00a41a9896a 0x82e1348014837b 0x5211ec3030029)) (q (w 0x47400a424985de 0x46e08d8014823b 0x5208cc1190029 0x45400a424b85d6) (w 0x9461788014822b 0x52088c1110029 0x7cc00a426185e6 0x98e174801483e7)))) (q (q (q (w 0x520edc1db0029 0xbb400a41df83be 0x9ae135801484d3 0x52137c2e70029) (w 0x13d400a4273860a 0xaee5978014850f 0x52165c6970029 0x311400a42e79872)) (q (w 0xbae609801485d3 0x52176cc250029 0x131c00a42ef8d96 0xbce381801485e3) (w 0x52181c7130029 0x198400a40fb81f6 0xc363998014860b 0x5218ec9c90029))) (q (q (w 0x384400a43318e9a 0xcee55180148673 0x521a2c7950029 0x214c00a436b9662) (w 0xe4e2ba801486ff 0x521cecd7f0029 0x2d5c00a409b8136 0x9b61368014873f)) (q (w 0x521d2c5f70029 0x262400a43c7915a 0xd861b0801487a7 0x521ecc4990029) (w 0x188400a40898112 0xf96318801487bf 0x52170c2e10029 0x19c00a4145828a))))) (q (q (q (q (w 0x30e061801480cf 0x521f3c8ff0029 0x67400a43fb9c06 0x676323856a802b) (w 0x2b40578c470b29 0x16f4467440581be 0x91c0cc44099182 0x22404788188333)) (q (w 0x21c09e8128881b 0x21e1f9865500d6 0x4a616d8171073d 0x163a208c6b1073d) (w 0x105e62388391a26 0x125220cce671171 0x2b7c035841b8592 0x8ac117819d0d36))) (q (q (w 0x2e943f789e4883b 0x1c01682270066 0x5ec21b88328067 0x3f448c882e82f7) (w 0x20bc25a88388847 0x10f611781a48857 0x102443a84911181 0x111616484f08883)) (q (w 0x22d44498e3310e1 0x113655387ba8897 0x113e43388791125 0x1bb40d944578806) (w 0x7ba0d9c7070bfe 0x378445b4215842a 0x11b6427858488b7 0x1bd207ac34901e9)))) (q (q (q (w 0x136410a41ed83da 0x1bec45d88c3190a 0xfcc32a83350bc2 0xcc11582f0842b) (w 0x161ef80050d82 0xce08a811102e9 0x28cc1308c9b0f2d 0x15ac1e182f103be)) (q (w 0x484094835d061a 0x11be1ae830c87bf 0xd740c880510451 0xb641cf41918b5a) (w 0x4a40ed82230a56 0x36c46b83e288ef 0xf9a24cc4d9091f 0x7ba00ac1db002a))) (q (q (w 0x7be1cb84d9112a 0x26fc453449b866a 0x20bc4c08836894f 0x4fc3a38cda8957) (w 0x1f32256c1e30c6a 0xf820d4c7cb0352 0x12de5ea84cd097a 0x223c44c84b51121)) (q (w 0x1ac59184168977 0x18d408783c30806 0x12f62ec871103c6 0xb245d5842702fd) (w 0x178447784ab01fa 0x6144838aa682ff 0x5ec1f1834902fe 0x10ac246868f01a6)))))) (w 0x4fa0bfc1d1022e 0x10ac0bf806b08a2 0xbc0f18635022e 0x17f83a2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1805962143481282566),(2,72845824380572079399788590),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413281),(10,1121496924006006830),(12,517972787932028935),(16,69521278336062065973321750),(17,118760678891664),(18,13423141001),(19,76171514199764862977859630),(20,20771641853303566356222539050877313030),(21,9187564042673605443630),(22,981902925864427635),(23,16107331696),(25,99516339675270),(27,15906488491),(34,76170813065805245077708838),(35,75264487744112722557075616),(36,71333560143779537324466315),(37,253),(38,11437733474670207229983),(40,1941675),(41,136351657107488),(42,76171514199764863045517479),(44,12618563801563381030982),(45,61057284817148273964965934),(47,6494033116405420875912),(48,8523350638984000815243),(49,41875712499080038612057788595674341463),(50,66497856833785376934101137),(51,99515668496417),(52,3948013102775342137361),(54,219),(55,108208159100003779930284070),(58,911224825362320089969479507985),(60,3724368744993824620565539639631362904876498950),(64,6937198172229635205747202488721430),(65,79724190720046),(67,72540825553699570521997338),(68,117661637206151),(69,1085481321864765486),(70,113809051181102),(71,113809051148334),(72,9150666024529219026974),(74,121509928083591),(75,2454456319384417372527687511588895),(76,1135020364117237807),(77,131953677172782),(79,132501888942113),(80,7379418285148323545222),(82,72542227618888097842954287),(84,1080939785864740919),(96,14429692049),(97,1117006518450847790),(103,36225803845735123880726898429438091379),(105,623996742056120814831286444074),(106,3689560502618242146321),(109,1135039612819464334),(110,544998782669348889),(118,212942008510136900825406062598),(122,13892116495),(123,14362787991),(124,614087780763884681166529503263),(125,227),(126,108203325485551235583762470),(127,20605366676720917908702815054700265506),(130,1761304),(132,118205620650016),(134,10276976397484404739489798),(135,14362787926),(136,10537361555),(137,86322065752154),(138,10537361547),(139,76171477301772564564959338),(140,14698127515),(141,14698111123),(142,14698111115),(144,136903090692231),(146,121509457584158),(147,93469629595694),(148,136901479964718),(149,61146921975065661993044060364001869858),(150,56826155070416369027793036),(156,4125806661722910723192713867073495789887176719),(157,309519165960705299321945604128),(158,1288047087694594062),(159,1288047087694561294),(160,20106906165921267037176037952750567446),(162,136349039394862),(163,76170370379971324459737118),(165,9150666024535728586782),(168,10470162465),(169,139104395567159),(170,10552186186787623010326),(171,1179681),(174,203417369485362),(178,91819019944070),(179,76171477306276165736333480),(180,9187564042676088725619),(181,9150666051473898553478),(182,111234457600773039487164461),(183,14905419600110310195234),(184,100616656707630),(185,95117554827398),(186,99515601338502),(189,6490995067490598704041034340859936),(191,23021416407075630669187954774340403157561831063583),(192,8043748803868984664179),(193,226511274049568),(195,255045873156951779398740230154),(196,208915598712892),(199,1393959929055567273604071760462698278040125472),(200,132505043869742),(201,166042362306595),(202,10847144912192706764806),(203,100616522227758),(204,92918464438318),(205,127004935774254),(206,810742502336348206),(208,127004801294382),(209,127005875298350),(210,96768433111086),(211,157240565883023),(212,9298194904293411471390),(213,1035920284480225327),(214,3991996744684384869592982976155753736374108194),(216,1612345298024603689),(217,32702437332454480851705722888155690388986840408074),(219,563016481593196636),(222,12282405043),(223,68722698215453),(224,8523219964218478682138),(226,833264898251276334),(227,138548935098401),(228,9335174029561080242357),(230,9150666051479267647654),(231,15637487750),(235,11142315362309238022189),(236,1342130966025822218),(237,11611234350),(238,96723363430807151021654046),(239,11476754478),(240,704545),(241,428),(242,343),(244,262474420197709230964178378775),(246,13318702360650003472390),(247,492784364903084970054206853946507182358538),(249,114),(250,50184320121860138040179832348880232454),(252,103915459821614),(253,6309439573229223084079),(254,61147023404446352143336129904047947810),(257,136905372786861),(260,8486484176278274039822),(261,12148170899),(266,343042845583057124988209492624546568855558),(267,1360113478899417102),(268,1360113478899384334),(269,1360112928808026126),(270,97318256042030),(271,97318255845422),(272,97317987409966),(273,94019452526638),(274,792727004046802990),(275,96768164479022),(276,96768432914478),(277,132503030800430),(278,9298276038363789779086),(284,7600878292668978028559),(286,12685058205),(289,97318390079534),(290,132503030833198),(291,97318121644078),(292,1466523),(293,1548443),(295,4612167953620597448730),(296,1400987),(297,14228750536),(301,4612231017211802509372),(303,1378131176279400466),(304,103366039781530),(305,1548459),(306,1121514516997644435),(307,127008090284239),(308,1466539),(309,12282388627),(310,136901480046743),(311,1548467),(312,819754100241612915),(313,12684992669),(317,132501889753134),(319,16175136817),(320,11142482000992471924750),(321,517963990765641781),(323,113811265773614),(327,2434166482744992814041768730624034),(334,168229104672791),(336,16710975521),(337,1396146674501828646),(338,1396146674501828630),(339,1396146674501730326),(340,1396146124410372118),(342,9187460449436949430387),(345,76171477306276163790143656),(348,72845824344551527778025504),(349,100616455241875),(355,2535578530763325079249585648762914),(357,91269868142638),(358,1042420474522404676952757035030),(359,96725355219765863794286610),(361,69521278336062067315662890),(366,104576695600647841765367834),(367,63779392733266),(368,1117019162834567214),(369,113813212102727),(371,118210788769938),(372,6936795525814429106327),(373,6936795525814429106322),(374,15571148966),(375,103916265349166),(376,100617327837352),(377,846771298080284719),(381,1080965625058426910),(384,307039355139001662269479469084),(385,846777897297723539),(386,986385086827159598),(387,7505115550092362133623752429551632),(388,16980312097),(389,3991996744684384869592982791661288652735299618),(390,95117487751214),(392,126450682765367),(393,9150666024530091565088),(394,5276039047449000796182),(395,463901001343385614),(396,247715023680618510),(397,124528657664755642646847520),(398,103915124400158),(401,103367400792108542871592982),(402,119309226369078),(403,175925887434784),(404,13892845710),(405,175925618933792),(406,41875732781496899397764662262511067251),(407,37783175096029308653264927),(408,1035946124077326383),(409,65894464010804413272228039),(410,10551947481160811274251),(412,118209849516179),(413,927827845304074318),(415,2028377149487147582856308617043978),(417,17594266599438),(418,792719856482959406),(419,118211393192086),(421,15201202603551998869529),(424,896306371617738378730550288463),(427,12027664488512367419398),(428,202317723639856),(429,12027736550504451858438),(430,113809185431598),(432,1049439330035351702),(433,103372308143959300899389462),(434,72846304045476838572155062),(437,118209782268051),(438,1040455773166034990),(441,111230030490286138365059102),(442,12215099446),(444,16617094427677771867898303765843034118),(446,9298276037809067155484),(447,828762946817572910),(449,17594266632214),(451,522480784801194034),(452,981904030141407347),(453,14564384972),(454,14362787863),(455,1134992875118633051),(457,851277097871843374),(458,30238717501466),(460,1393953121746632990587091135090559083788517382),(462,851280396406726710),(463,136901547188390),(465,14698537099),(466,8892154900677513232430),(467,828762946549137542),(469,517963990832963606),(470,130869909538296972857040910),(471,1932061834408574990),(473,1035891693687554078),(474,119860928594035),(475,118201191227415),(478,1040455772025577518),(479,856757880895007686586643243027),(481,69521278372141444151459974),(483,96766755168302),(486,113808983547975),(487,2332742054721878788405404268511246),(489,9731055646),(490,1504246261309063182),(491,100950619109071555412934670),(492,1035941725963640878),(493,9150666051479267770566),(494,8891848616315936186415),(495,616563660842491518346666844206),(498,1040432129304059950),(499,94018043166766),(500,355810211233259546),(502,1035907085977788447),(504,175925887369248),(505,432),(506,916151799441142539984130727986),(507,16643981345),(509,100617327558790),(510,2332724718724998253256490438705158),(511,68722698223645),(512,74962293196215708481609896),(514,111834124636345461234655251),(516,109417084951095775794380842),(517,12470404365078758055954),(518,113811735502894),(519,130872344544542949781004310),(520,623997044287575753677516202099),(521,16711885004),(523,916151800548438113600867549238),(524,1117019159479083107),(525,36572035401381016965955598),(526,40046685217280370731944832211624394778),(527,981902380739747955),(528,10552501493737053216794),(529,59489240927859545990974223600937484326),(530,4612194984015260254237),(531,62126165319697),(533,623991299749592318643716669482),(534,1040432681274720302),(535,1121528813870309583),(536,130872971697813208642543630),(537,76171182054724966793535567),(538,5111783786803820718258994399068275),(539,1441218405239021600),(540,1080943079432912926),(541,47834259308566),(542,93469628833838),(544,896344759919817999201428447274),(546,66524480462880),(548,118203473354823),(549,7342826557262040012062924129263658),(550,819721655856398366),(551,7261716728910819221443503138431066),(552,3691241495),(553,1540278906820018198),(555,59487983443237431062065177710027268179),(556,12214255649),(557,76171182108818190302298154),(558,1441214006856851488),(563,8523413695980551921847),(564,264949393471234821048244518918),(565,8486326530504804843567),(566,8892366571509669773358),(567,113811064496174),(568,79172421369905),(569,63228025774111),(570,14315231909132372639788),(571,1121496924005982254),(572,103372345032980684209872918),(574,9298280541962410467443),(577,1117013668229972168),(578,10551893412126692392967),(579,76171181541277770264526862),(581,10551893424771143294983),(582,413),(583,108208159100003779930284130),(584,9150566911256583331915),(585,1558295504352788506),(586,2066251526631850197006),(587,355801964828901393),(588,886441239347230965189692973159),(589,4036889545698482753770616078824425220110278674),(590,623997044324473768516387455091),(593,1441220603993653277),(595,7626810007715084200253083033165854),(596,16174678187),(598,8043600088863812591630),(599,1441182670305615901),(600,37783212025546253090938909),(601,14497153181),(602,4612203994514123972650),(603,968389932254560398),(604,98968060395688),(605,76170813119843492669636650),(606,23021416393462342130074329257126849070096464478239),(607,119852807495711),(609,810744701494034478),(610,34760565381070958293868591),(612,1139547611097399374),(613,563016481593032760),(618,166029410197518),(621,75264192488111804217884823),(622,4612231017210795745367),(623,136904701567183),(624,1134986279256711183),(628,16980582433),(629,16711393313),(631,8043591158639566749851),(632,4026990624),(636,113652235457531251960594505),(645,623997044287575774020696080499),(646,563013732679770189),(653,7600450414419017719822),(655,9187564043223227007144),(656,30790016974870),(660,138554640228553),(661,98967590625448),(662,58830449360938),(663,1121523314097201198),(666,7896138818633998622766),(667,931007081019862640065883078686),(669,34155844108738227463258143),(670,9150666051479267508390),(671,14832853192),(686,1085487370856874160),(687,277331515939561726010775109666),(692,14832697501),(699,1657386792527921200),(700,1085460978416574510),(701,1693419988130136120),(704,1121522765482541256),(707,132506721845357),(708,37783396492986987569217565),(709,16711393425),(713,63779392602162),(715,1693419988130267224),(717,1693419988130267192),(718,1711436585663037532),(721,1711436585663037500),(725,1711436585662906428),(726,132503030603822),(728,74962256072979097403523103),(729,2066251526631850164238),(730,136902620717201),(731,13873086517063852032088),(732,11843201539279130247199),(736,10551929453568162258970),(739,9298280537014675341427),(740,32989040082969),(741,396364600662482975),(742,8043753311868605218931),(743,1080990362124550243),(745,11437526309087280939039),(746,1441288232414609440),(748,420),(752,424),(756,1787947744971800582),(758,98967590600871),(760,1080967826297389200),(762,1823976541990764550),(764,9187519000082476769395),(765,37782621486516772542939146),(766,9187460451637516640371),(767,193140409412957761349448032266),(769,927821796849270799),(773,136353266909241),(775,9187564043226314096687),(777,9298280537015010918515),(778,136351656050720),(779,156547669236452464418905822690118446866454),(780,517972787932479526),(781,8892393559568301883424),(783,1751918947952836614),(786,1841990940500246534),(788,623997044287575753677314777203),(789,409845160357314579),(790,1837523629186318408),(793,1085466478256726062),(794,3514655),(795,3547439),(796,131953543487632),(797,130304208887976),(798,544997681010171936),(799,4612208486565724749856),(800,563016481593065532),(801,14942272545964605792262),(802,131944684052510),(804,8486322022506594091054),(805,3383583),(807,76171514199764863985188979),(808,23879015370781403396653070),(809,9297807598024261525520),(810,3547423),(811,14499591230488700059682),(812,72544035498868365467181078),(814,657603620183785518),(815,58830448975883),(817,3186983),(818,8523413684433464639535),(819,69823804979453883109654575),(820,3186987),(822,1040428282355720238),(823,1035941169831927838),(825,1085488470704095408),(827,486447589735653418),(828,3186995),(831,9298280537012527595635),(832,3383607),(833,3449143),(834,886430053425704782943010357286),(835,9298239943588489093232),(836,3547447),(837,1135020366264647741),(838,80273610948638),(840,1441220608355901472),(841,9150666051479267237934),(844,3547457),(846,36573216047057574356574222),(847,16107044897),(848,3318087),(849,16174678176),(850,1697298636805591089158),(851,3318099),(852,1472695771055865862),(853,1035926881885814886),(855,11437373169107428753439),(856,623997044287575753677247668339),(857,113810997600303),(858,517972787932512298),(859,3514703),(860,26391433527334),(861,16174678121),(862,206724829847640),(863,792727003308638254),(864,968374537145081902),(867,62126165450784),(868,3514711),(870,463901001410535438),(871,411077715827796721407849408258558233034758),(873,3514715),(874,119857237147681),(875,1080944184179867760),(876,810742502202245148),(877,355810211233259542),(880,9187564044321865908271),(883,1085460978416599086),(884,76171182108771461058199608),(888,80273610948714),(891,14942074387581001416719),(892,3416427),(893,3481963),(894,76171477301709337948520504),(895,74962256293718162583183475),(896,114852565094406983399596124),(899,14351814606019314769930),(900,3481969),(901,14295474321),(902,1040432130646196270),(903,940900322070005173692329197628),(904,3449203),(906,1044962122311065646),(908,916151800548483175985420566578),(911,1072086298937728802744458010638),(912,8486331036855090610223),(913,3449191),(914,517964540790104090),(915,16107921520),(916,113813212414112),(920,932338592495231022),(922,981902930159935603),(926,74962256293718160435380270),(927,569518312461471699435135221875),(929,119861264605322),(931,409845160357371918),(935,1121528813870399686),(942,15053052125886106181711),(946,1072107455434755999328456925206),(951,9298276019114752237646),(953,48384350666774),(954,309517351944682983435171766286),(956,96723363809133163582980128),(960,130872972157180921396854798),(961,62266394973562410019053594),(964,932356186828791854),(966,1085468126920122414),(969,69521167655619618109808774),(971,136904768463029),(974,199017712181283),(983,104580127104886311972225050),(985,1396207697397170198),(987,16322417255883433553510406),(988,15201202550773159034905),(996,517973337956999210),(1000,916145150349553544317935140914),(1003,85222285762590),(1005,819735405792378934),(1009,321),(1012,1080943082922696719),(1014,13577938677304702402590),(1019,9298276038363789754568),(1021,175934275977248),(1022,1121523315976249390),(1023,69823509831548701609443443),(1025,11878760480),(1027,1135006073687965820),(1028,9187523502031762809013),(1030,64986515114352048893673518),(1031,262473513392650549699564290058),(1032,13356478596660484194346),(1033,391843406298734606),(1034,16644489273),(1035,1135007172124975158),(1037,644062579161038879),(1038,963870377963151386),(1039,11437499269896189689875),(1043,104576326629737570555781146),(1046,1288112508703596558),(1053,1288112516152688671),(1062,517972787999858726),(1067,4026925088),(1068,1040432131183132718),(1070,130875075059018910893596686),(1071,36574286205931623916429342),(1072,247603725516224686323537100806),(1073,4422102624257213091369524367876211),(1074,12214255644),(1077,4612194984015260409898),(1081,1666451723256750181),(1085,8523413676186322133038),(1086,1085494515199189038),(1090,950359589014364275),(1093,1040445324785672238),(1094,1040432681274703918),(1102,30224916589484681816432654),(1104,30239925518358),(1106,1761313),(1107,931007081019907739284209598494),(1108,34155843964615892427595790),(1119,69521277926230652866912298),(1122,2028466281170160629202035841130502),(1125,5801338654073886930349219314401311),(1128,7637758284318683316270),(1129,76171477202680174462525527),(1130,131949516423225),(1134,1085462629361762350),(1135,136905372278830),(1137,960679253881880504874335223840),(1138,594254743876049161220111196174),(1139,1040455770146414638),(1140,539796867865422245702060654623),(1141,10469253151),(1142,856720400357830003531671060511),(1143,3481959),(1144,57494912126648379404099662147836174362),(1146,26296202859673312393682958),(1147,616566985499184916473507487888),(1148,1040455770548789294),(1149,3357663246469174509575),(1150,14429397049),(1152,1040455772629164078),(1156,11142297321521979711530),(1157,126451958202425),(1158,1441214006924009504),(1160,93468018196519),(1162,108203104088588605979287631),(1165,2039841),(1166,130872344540039350153633817),(1167,1657386792527921199),(1168,109407246106646),(1174,9663946783),(1175,1134987379708313724),(1179,3481903),(1182,1121523865061081256),(1186,16926990841650492131688462),(1193,824241204979908742),(1194,3416411),(1197,103371201177185291808202822),(1204,819740896169000983),(1212,138548934950973),(1216,13208413754460270542886),(1219,63228831621150),(1227,66497856779740531735527564),(1229,8486484158686758821927),(1230,98967590600810),(1232,927840490828922958),(1235,1080949679992332315),(1237,1135043453391888414),(1238,3416435),(1239,113812741644303),(1242,136346555850807),(1244,13651153631026661179442),(1246,16643465271),(1247,100063678767134),(1249,13208332681418425950255),(1250,16175136989),(1253,9298086821201158496334),(1267,16711868576),(1270,1117025214578606280),(1278,10469253150),(1281,113643639274792352479641625),(1283,1277985),(1286,1117012568718303392),(1287,14315123789751940145186),(1288,119310837670039),(1295,136903627784342),(1298,13356005721448725102666),(1299,136905372786864),(1301,138554640236765),(1303,1040449725517127830),(1305,13892804747),(1307,1085494518957400233),(1313,113254932422687),(1317,136904768421977),(1321,1035945575932575944),(1323,856730677555863171585989828686),(1325,16711909591),(1329,15906570445),(1331,13208413754460270772294),(1332,8486322008206566809616),(1340,118761685925911),(1341,9187514494833246453960),(1352,86441553801710807428620317),(1360,15089999657227509891106),(1362,104576695564619044209549341),(1363,66524144861216),(1364,126458401448087),(1366,14765236369),(1384,14905419600110645796898),(1385,3758489632),(1386,416),(1391,819754099772031030),(1394,1666430276203339874),(1398,12765709898993713274909),(1399,1360149213027319846),(1410,127008761258150),(1412,8855473083357954695207),(1417,12618090908207934595091),(1421,1121523315976560841),(1422,8560329705974532849870),(1425,10551929453568162258958),(1427,30225064158939170161885194),(1434,1044962122311327951),(1436,131949784834078),(1439,1035947225669820618),(1442,13651153627726985224245),(1446,59485062437019639940397353020015870024),(1447,15089945614031377539106),(1448,13208413748962376736809),(1449,29922832695026112912244742),(1453,111834124798475051578310686),(1454,138554640236747),(1456,119852069642270),(1460,1769505),(1462,1040455772629557383),(1466,1040449725315375251),(1468,1035883993079472151),(1484,12322780866295170981919),(1490,972895730300936330),(1493,1135033560404377661),(1501,1040455773166624934),(1505,62126433886240),(1506,113812742193227),(1509,12214550582),(1511,2028471242300489109506482273075206),(1513,127008023109774),(1519,127008760782983),(1522,1135039611141693582),(1523,1121528813870399654),(1524,119852807692343),(1526,1859699),(1527,1049465171377447046),(1528,136903694917816),(1529,1035947225669755014),(1533,113259361722383),(1538,12617969311018801094687),(1539,72846267115957694573904048),(1541,9150620988537844391975),(1546,98967590600734),(1548,11437373169657520111647),(1549,8523413693231168536710),(1550,13577366650333239574575),(1551,127008760971335),(1561,9187577554024525258919),(1571,1035927977571672118),(1574,1135026966354985116),(1580,9187577558973266985127),(1582,932325396946477086),(1583,13577348635934797389872),(1585,1085466478122246174),(1587,3825655838),(1589,136905573982392),(1593,131957033476281),(1597,69521389070624137571532934),(1601,76171477306276164662591656),(1602,1135026961186938955),(1606,1135039055814598703),(1610,1015838),(1611,1080977165501472815),(1614,981898531710288010),(1615,136905372336297),(1619,927841582420713487),(1623,13208386729564038815782),(1626,11806479219253095694365),(1636,9298276032309361516649),(1639,15435874337),(1647,9298122849998177460310),(1650,9187518998981891260583),(1653,113259563843727),(1659,136351656124446),(1670,30225396227355194209665034),(1671,1117024661197946937),(1673,9150404784419448447030),(1684,131951059410974),(1685,1080977167783157775),(1688,127007485730951),(1691,64685279801646617910739091),(1696,891425033308082321392344514600),(1702,136905372541104),(1704,891425031574052344718489354278),(1705,132505983983792),(1713,963817601337843719),(1715,111829881547431942942285874),(1718,2957639),(1719,1010267275345448851108805279782),(1720,487304290122605574901487157182466651111458),(1724,9150670557827942809815),(1731,113813010628679),(1732,1035927976699158551),(1734,1121528813870096557),(1737,136905372278929),(1747,8855419025868774957083),(1752,16643465246),(1755,8043744286519219970071),(1758,12027736552154121953286),(1760,1117005969499996217),(1762,1080962878159519856),(1763,113813011087375),(1764,127008760193063),(1769,108203104088588605979025455),(1773,981883686357368922),(1776,1135039061318017102),(1785,9298280541962477576307),(1788,1040455771018895529),(1805,15053083657681976754216),(1813,9150670554528602513606),(1816,12766074691113890070554),(1817,109412029908202684592807978),(1818,13892698183),(1822,9298194903193631940710),(1823,113810661818503),(1828,15975272211790069809183),(1834,157244524937242),(1842,12765664862997775466522),(1844,1134975281657012247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546965 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12f2255c06b0e8d 0xbc0d484bb02fe 0x12c0ef81d107ce 0xe341b1417f80da) (w 0x23b441c44bd821e 0xd241b484bc8983 0x1b240bf808f07c6 0x12a20bfc06d03c6)) (q (w 0x12c0bf822d043e 0x12a67198e3c82ff 0x161415981c3044d 0x131e11785d48387) (w 0x112a25dc4bb1125 0x12ec08b82d30952 0x178437d81d108b6 0x4fc25689688897))) (q (q (w 0x1f12254c1e30c6a 0x1f2c3e687c11c66 0x8bc01b8582895b 0x12c0bf844b0c2a) (w 0x38fc398403780da 0x61426381a482ff 0x98412b87190846 0xb8408b817b05ea)) (q (w 0xfcc344848d0d1e 0x176438885e111de 0xc920bdc0370096 0x100451584cd154e) (w 0x1e6411c87468847 0x1134553882906ea 0x8bc2d6822b0846 0xb840bd804b08da)))) (q (q (q (w 0x148201bc06d006e 0xbfc1f8417b88a2 0x112e1ba87991072 0x5ea226c44d0fa5) (w 0x2ce433b417b902a 0x1f343ea87c10f8a 0x36dc0838864898f 0x43c1a1813d1646)) (q (w 0x2092267c1e30c6a 0x20c43cc8839154a 0x7ca269c82906ea 0x10ac4194037806e) (w 0x6a43e7442b9062 0x135e12880368353 0x1d8c3b084b50ebd 0x96c41944ed89c2))) (q (q (w 0x13d641b88311072 0x1922253c4a70fa5 0x12845a6417f82fe 0x1c0428684f909ba) (w 0x1f3c3e289870a26 0x1f2c3e687d51356 0x23bc025813d0f8e 0x178438e872d0c6a)) (q (w 0x30c1e4848d03c6 0x108a27dc17f00d6 0x12c236822f0456 0xdc08080c309f6) (w 0x117a115c06d09ae 0xe542694423876a 0x78c36980370202 0x129c025806d0456))))) (q (q (q (q (w 0x11b6246871d0096 0x1ac37384510471 0x18d40808383027a 0x35e40a344a783c6) (w 0x151c24f854f0096 0x1f145b08e31130e 0x129c3e587cd0f82 0x178436986fb08da)) (q (w 0x135c036822b03c6 0xde0f980370202 0x1e42115c7e30895 0x1f4c4df87d50946) (w 0x129e123815688db 0x1da226bce3508a5 0x12d407e829b084e 0xd7405483ed1ace))) (q (q (w 0x114c1a483e3011e 0x100c36488ef0e22 0x17842ec80d301d2 0x45c0d484bb03c6) (w 0x7441ec845903c2 0x1a8c10f8328811f 0x12c0368143011e 0xd740ab408f806e)) (q (w 0x23e01b808f02fe 0x2832008c1110021 0x7ca054c8a50286 0x9ec496408f811e) (w 0xcbc45d41578286 0x116c25d8e3304f7 0x11941848157022e 0x78425680e9059a)))) (q (q (q (w 0x1bec2ec803708b2 0x55e036808f0bc2 0x229c447827b10d9 0x45c34f82c900c6) (w 0x123438e845903c2 0x27e0a1809e80c7 0x1b4047804b00c5 0x27c0ab81d105c2)) (q (w 0x4645034037806e 0x1f4c1e9837280c7 0xdc0f9408f8f96 0x1f2c0a387c0806f) (w 0x8e43d982248233 0xfcc344834300d6 0x78c36984d308a2 0x3a403584d6828f))) (q (q (w 0x6a42158403099e 0x43c0f186c90976 0x17f42858a5a82af 0x7440ab822588f6) (w 0x55e01b806d0096 0x11ec2fe80d10869 0x289211cc4cf0686 0x261c22e85fb0736)) (q (w 0x6a43e787d50872 0x1f2c3dd87cd0f8a 0x1ac1ae82390f8e 0xdc025815702fe) (w 0xfcc34c8ad50df2 0xe142e6415780da 0x160452d833d0c26 0x9ec459417f88f6)))))) (q (q (q (q (q (w 0x8e625d845b0646 0xb041628d0d07e1 0x7441148765045e 0x3a401e806b0472) (w 0x2554269881d099e 0xfcc34c81e30d92 0x12c0bf8873021e 0x2b544d6803702ae)) (q (w 0x12c0bf811900da 0xf6036803702ae 0x11ec52d88f713cd 0xf401b88df0116) (w 0x294c04a83a88117 0x2566f984cd18f6 0x43c26780f50b95 0xeac3e240f588ca))) (q (q (w 0x119419280f5071a 0xf64025806d012a 0x22c087803d006e 0x11ec6f985808117) (w 0x232c48a815481eb 0x184c2d68a570a22 0x37cc266802b0966 0x178447781e30c6a)) (q (w 0x842328ad512aa 0x464267881d026e 0xf402580f5021e 0x7cc045803700da) (w 0x1dca01ecb690057 0x104c1c6802105c6 0xdc01e806d08ca 0xac45281e10286)))) (q (q (q (w 0x17243bd402183e6 0xd44403402b8d16 0x1aac4ce8dc51342 0xe5c1c740379bb6) (w 0x128a01ec7251cca 0x22e44c87a317d2 0x78c369802b007a 0xad2015c3f30d32)) (q (w 0x130c143817107f6 0x13c442b82bf045e 0x103417a823d04e6 0x12dc06580c882ab) (w 0x1cd40b8822305ca 0x7cc406833901de 0x8420683e703be 0x4fc06882ba82af))) (q (q (w 0x55c1e1806b0446 0x77c13483e70352 0x78c31a806d03a2 0x8420681f30096) (w 0x1e146b3878682af 0xb5c082877d0efe 0xfec143822f0656 0x55c061826104ae)) (q (w 0x1a64036840d02aa 0x7cc2ec871107e6 0xa3429541558042 0xce425b81710192) (w 0xf0c64e80d1101a 0x1d1c083806b0706 0x9a41f384bb0352 0x10340e881db03be))))) (q (q (q (q (w 0x554025837d00da 0x4220abc02103e6 0xd1a084c26105ea 0xac40ce805b0742) (w 0xfec4688287011a 0x103408481bd04d6 0x36c202dc0c30042 0x8a4068806b027e)) (q (w 0x215c15f822f056e 0x18d413082f509e2 0x2c9c35a427b83c6 0x9f44bc8bab05aa) (w 0x215c19581e70722 0x234117819d07c2 0x6f41fd803b050e 0x30c02d887304f6))) (q (q (w 0x1c440aa804b02ae 0x10341f985d90d32 0x16e036802103e6 0xf9c23b832d0785) (w 0x12c0f9840d03be 0x8940f941558042 0x9cc12a41578096 0x11fc023419d8726)) (q (w 0x59416c8c4d019e 0x34415e837f02b6 0x10341e1806b027e 0x10e40f186350096) (w 0x9840ce81f305ea 0x1b40ab83df02aa 0x11e010805b0252 0x98402385f1050d)))) (q (q (q (w 0x55c1ef81550252 0x11e010805b00da 0x9ac46882ab0d61 0x16c0258155008e) (w 0x11e036802103e6 0x1b4023891b0151 0x12c111822c808f 0x10340ef83fb101a)) (q (w 0x87c2c2405b8042 0x77c02d83c317de 0x16e7158021081a 0x13341108aa90579) (w 0xbc402589c5045a 0x1e342008585048a 0x840368e2b00b6 0x17f401189e680b7))) (q (q (w 0x7cc0b4819108f6 0x8842eb839e8047 0x120459f8c0716ba 0x12c20683c3012a) (w 0x25601081f302d2 0x2540468be50a69 0x11c02d804b0046 0x13b41eb40478042)) (q (w 0xd41be83490182 0xafc0e584a3084e 0x3c410a82f106fe 0x4c0cb802d0d82) (w 0x6a425d88a50136 0xfcc34c81e30d6e 0x1a143af40138042 0x7bc5d5402d8ece))))))) (q (q (q (q (q (q (w 0x109c01680c112f2 0x3bc0c282bf09e2 0xf9c053836b0672 0x23bc37d83350026) (w 0x78c2f086350d6e 0x11c25d81a908b6 0x76c0e8806d0136 0x84452804b03be)) (q (w 0x25c1cc401383e6 0x124c07c83eb190a 0x4d409880e70412 0x1b240f082390806) (w 0x1bec3ce81e30da6 0x21cc25d845b0bc2 0x1d5a016c5d90e22 0xfbc1044035860e))) (q (q (w 0x96c443405b80e6 0xdfc06880811102 0x1b240f984f1057e 0x22fa039c02103c6) (w 0x5bc3218e550aa2 0x85403982f905fa 0x1e740f186350232 0x1c4443985e10df6)) (q (w 0xb2039c1f30bb2 0x116c25d81e1077e 0x78c36986c90c6a 0x3442428072805b) (w 0x215c15f81b506fe 0x78c31a811909e2 0x103a067c02103e6 0xad415e82bf01a2)))) (q (q (q (w 0x12842d3859c81df 0x1d1c3ae85730602 0x2d3c039807d0412 0x1cb408c81f1047e) (w 0x178437d879d091a 0x7cc2ec871110e6 0x22040f7887e80e7 0xafc1bf80d10102)) (q (w 0x29c06780730656 0xfcc34c86c90d6e 0x18d419a85e10df6 0x840f9811903c6) (w 0x65c0b2407384ea 0x5c401b807300fb 0x12ec0ef81db01de 0x178437d83f308b6))) (q (q (w 0x4c0f98119005a 0x26c03681d10096 0xd2016c021008e 0x95c17883fb0332) (w 0x1764388805b005a 0x4c0f9811908b6 0x7440ed81df0096 0x1b4010809b008e)) (q (w 0x65c158873e8027 0x23f4569822f034a 0xb84452810904d6 0x12ac1be402d83e6) (w 0x5c411783930452 0x1ce17a80ef10ae 0xdc0b882ef0569 0x5241be823d04e6))))) (q (q (q (q (w 0x1bec1f9826100e6 0x222201bc1f30bc2 0x90c1784073808a 0x65c1fd4081848e) (w 0x20604083c7034a 0x95c3e8805b006a 0xb408c844f006e 0x176447787110096)) (q (w 0x1b400981f30bc2 0x4e010809b008e 0x784440849b10fd 0x1b2437d82390976) (w 0x34403686350d6e 0x6a422d81e30bc2 0xb640e48265056e 0x14ac17880a703e6))) (q (q (w 0x4a40e881db002a 0xa4c31440158042 0x13c407782bf18b2 0x1daa016c2f507e6) (w 0x53c24087450b6a 0xde5b4814d0292 0xb60f9802d04c1 0xafc155843d15a5)) (q (w 0x46401b802d0822 0x7cc036804b02fe 0x11c0108013002a 0x5c410e82b28027) (w 0x3bc1f9401583b6 0x224404b8880805b 0x153c16987f51166 0x140a287d10b06)))) (q (q (q (w 0x18cc1fd815d0386 0x540168257037a 0x77c025806d095a 0x1bec04f81d103b6) (w 0x7cc2ec87110bc2 0x1602380210026 0xbd442b822f1905 0x127c0db8072802b)) (q (w 0x153c3fb833d0ce6 0xac42c181670e7e 0xe943198185032e 0x5413081bd04d6) (w 0xb843c6804b00da 0x7cc04f8047000a 0x160a002c0210026 0x14416c839f043a))) (q (q (w 0x8409481db0a56 0x7cc02380f4802b 0xb600980050096 0xafc114883b056d) (w 0x1a6442b8327045e 0x4640f183f30c6a 0x11c13082f5005a 0x1b402581f3013e)) (q (w 0x4c00280150042 0x104c5f88252805b 0x8a40b980490ace 0x9bc0cb82ab1a9a) (w 0x9ac1d2863305e2 0x4a400a802d037a 0x160108013000a 0x18d409e80170705)))))) (q (q (q (q (q (w 0x8bc3fd401383c6 0xb61288004802f 0x1ac1ae813d0871 0x18d442b822f0452) (w 0x69c165403783c6 0x26045d54047857a 0x15c08a87890692 0x84206809b02ca)) (q (w 0xf0a024c1850186 0x4f4232806b08be 0xc0c15f85370dd2 0x12400580bd018a) (w 0x40401b82f5008e 0x18d4025809b000a 0x23bc246871d03c6 0x84206806d0bc2))) (q (q (w 0x4201bc02d0186 0x28cc1e188eb06ba 0x103401b88a5011e 0x842468705000a) (w 0xe0c6d8401180da 0x1cfc11780d115a6 0xb400281010d7e 0xdc05e8792806f)) (q (w 0x5c1144037800a 0x4f4068806b056e 0x12608c80178706 0x4040238197006e) (w 0x78c31a802d000a 0x1b400883f30d32 0x11a008c0210096 0xdf4088811500fa)))) (q (q (q (w 0x14008808f0292 0x1c140f186350096 0xfea008c021091a 0x44002840d1466) (w 0x1ac09340578042 0x16e0f18635027a 0x16a039c9ab0765 0x93c440405b832e)) (q (w 0x113c52b8215007a 0x47408a837d0e7e 0x4c068805b07f6 0x1b4c01681010706) (w 0x9ac2f088ef03c6 0x95c0398057000a 0x4e010804b0022 0x399407c89b91909))) (q (q (w 0x18c22787d108ae 0x1cc00988a503c2 0x1c44008825700ae 0x17842ec86d311de) (w 0x12c002810103c6 0x18d400b401183e6 0x4e1f9869903c6 0xd2401b8db10571)) (q (w 0x261c26e86190f86 0x1f143e987d50f9a 0x6140cb80130f96 0x78c31a804700da) (w 0x7cc02580050202 0x840168011013e 0x9ac31986be8027 0xb40088013037a))))) (q (q (q (q (w 0xbea008c0050042 0x5940358303027a 0xf7c51980470786 0x103403681570496) (w 0xb400880050202 0x4e01081e30c6a 0x4c036817f0091 0x78c1f986350d32)) (q (w 0xb402580050202 0x4448d80210022 0x4e002824903e6 0x140118a330129) (w 0xb9a00bc0130022 0xdc406282ad055e 0x17b2011c47d14f6 0x1ac15b88dd05b2))) (q (q (w 0x4641c1813d01a2 0x18d402381970046 0x7cc094810103c6 0x5c124806d0096) (w 0x44009809f002a 0x225a002c021000a 0x4627a8a91086e 0xbfc41c8a911131)) (q (w 0x461be846d0022 0x205425e8dc9054d 0x12c0088375071a 0x18d436486990d12) (w 0x1bfc08781e307e6 0x4e0368bed000a 0x4c00ac06d0151 0x1a4c1f3401783e6)))) (q (q (q (w 0x1022010cbed000a 0x10dc6e089b50922 0x1bec1f9869909e2 0x21ac3ac40238bc2) (w 0xb63b484710eaa 0x22bc0b783350be9 0xbdc24588051132 0x3041be868b0946)) (q (w 0x2a9c21381f1005a 0x11740f186350592 0x306a016c3f30d32 0xb24016810f009a) (w 0x131c26980230882 0x14017804b00da 0x78c3698bed03a2 0x178437d83f30d12))) (q (q (w 0x840538007002e 0x11040c285d28047 0x12c0368c1b098e 0x22940f08459005e) (w 0x1bec01080070046 0x2fb41f985e10d12 0x7cc00b81d1000a 0x8bc0a28228802f)) (q (w 0x8627888570592 0x8e139823d0bd9 0x8c1be814913f9 0x239c27a853d0042) (w 0x3ec02581f305ea 0x5e002801704c2 0x79425e402184d2 0x9042c4402d8692)))))))) (q (q (q (q (q (q (q (w 0xde41c88290ea2 0x18419e802d07b5 0x9c4143808d0c72 0x2fb400286ff02d6) (w 0x52c07488a0805b 0xf65f686ff021e 0xf41ba80370f31 0x82c007846f005e)) (q (w 0x239c29e8185005a 0x222c061804b00da 0x8400b8257000a 0x2054151402d97da) (w 0xf1c117822b005f 0x18e40a3814a806f 0x95c0b58271006e 0x61434983f30d12))) (q (q (w 0xde5f680050a7a 0x2fc22f802f0649 0x1a2412b8037018e 0x1429e818507e6) (w 0x3a467b402f97da 0xdd401bc2a30552 0x614017810f0022 0x95c002804b0a7a)) (q (w 0x840368bed002e 0x1a2434c81e30c6a 0x33aa008c02d07e6 0x19b41388127048e) (w 0xb400881790336 0x460108017000a 0x1a2429e8185006d 0x95c0028bed07e6)))) (q (q (q (w 0x4422c81e1002e 0x5c253866c802f 0x7cc01080050022 0x5e2dc83268023) (w 0xd9c5dd822307c5 0x89c28283e28043 0xd041dd8482805b 0x160c10f83e10752)) (q (w 0x20e44748824805f 0x1440298582806f 0x41c127403d8022 0x20944148799008f) (w 0x1263dd88311072 0x21d444b80470f61 0x11e3e988cf1182 0xf6008809f0079))) (q (q (w 0x1360028bed06c9 0x3040068093024d 0x14e1398023047a 0xbd402984450091) (w 0x14e5f6800506da 0x14c0a288030451 0x1443e82f5009a 0x8bc18a8126809b)) (q (w 0xe4c011831d01d2 0x2442011c2f5073a 0xb2434e801700d6 0x1e6468984b0802f) (w 0x1b400b88391052 0x1e44252863e802f 0x33dc3e287d51356 0x5c06188d280a7))))) (q (q (q (q (w 0x134087802300a6 0x12c130806d05ea 0xf4002801110fa 0x15e1b28004809b) (w 0x117c0498d5300c9 0xba400580b911ba 0x9c444284b90c66 0xdd202dc00510fa)) (q (w 0x1124034406382f6 0x1f043a485930996 0x1f343e287d51356 0x15e40318cf70fa6) (w 0x12c02d820b02ea 0x15c1b6826f04ae 0x134002803d00da 0x69202dc01117da))) (q (q (w 0x1a2411782a3030a 0x11c16483f3154e 0x12c02b805b0092 0x134036825717da) (w 0x23d2023c011007a 0x1ac0c28375102a 0x12e431988dd034a 0x15e087800510fa)) (q (w 0x1a0434782c90655 0x8bc1ba80e90552 0x5d44688287030a 0x43c12b80570416) (w 0x15e06180051116 0x1eec3e289ab10bd 0x15e061810f00ae 0x1ac34081830451)))) (q (q (q (w 0x3a41648945054a 0x18e00b881700b7 0x1f543c882ff00a5 0x30c02b806300a7) (w 0xda02bc10f04ae 0x26ac1c3405b80b6 0x15c469805b0f8a 0x95c0368047021e)) (q (w 0xf4008804b009a 0x460f98011013e 0x1f143ea84a50e49 0x11e4aa82dc807b) (w 0x122026c2510021 0x118a02bc3f3123a 0x5aa02dc0bd018a 0x18e0028111022a))) (q (q (w 0x12bc16481bf119d 0x8bc031804906fa 0x43c035836d0452 0x40400288f1027a) (w 0x1b45f6804d0022 0x1a640f186d30c6a 0x196025801307e6 0x93c1b680630f21)) (q (w 0x1f043d787d5021e 0x12c03287cd0f8a 0x1b400981e30da6 0x44080800517da) (w 0x18e049865c8027 0xc140ba81730839 0x222c080811b023a 0x11c3cc4065800a)))))) (q (q (q (q (q (w 0x23d432688391052 0x1a3c2254047827a 0x5c325831f0592 0x43c061813d008e) (w 0x6140358b7500a6 0x69411486bf068a 0x194002888b0202 0x13400980c30096)) (q (w 0x141406d40178022 0x1252023c12707c6 0x16243c84053902a 0x1ac02987c50faa) (w 0x91420e8033008e 0x1940258017045e 0x44080888b0186 0x5e002804d0026))) (q (q (w 0xdb408787830899 0xc1411785ad00c6 0x44080811b023a 0x2fb4002804d0026) (w 0x14142c24047802e 0x1435f81a500b6 0x14c015810e80a7 0x40435f81110092)) (q (w 0x5c009804d0022 0x1ec2015c04b008e 0x230444b8875049e 0x14e0248aa7119e) (w 0x1ac0a2841b006d 0x6841b68127021e 0x14c088811500c6 0xac11785ad089a)))) (q (q (q (w 0x2fb400b80470096 0x4408080050026 0x5600a8013809a 0x44c19d88270de1) (w 0x5e0808111022a 0xc6408d811d0c05 0xf4c16e80e90daa 0x5c0a8837d038e)) (q (w 0x1b4c02581e10202 0x545f6869303c6 0x4c22c8011000a 0x460f98013013e) (w 0x1cf40e68df91119 0x1400880fb0346 0x1b4028802e8027 0xd84018880d1836))) (q (q (w 0x14241de8b0505e2 0x76c0ef8bed146e 0x1400880130346 0x26ac2be861a802b) (w 0xafc07d85b30a12 0x2164216809f01a2 0xe940358145045e 0x68c00a870d034a)) (q (w 0x1400880130096 0xe2469b401183e6 0x176c2ef82950027 0x218c49e40158416) (w 0xb400a828d01ee 0x76c3fe852b0416 0x14008806d0042 0x16ec20f401597da))))) (q (q (q (q (w 0x5e10582970192 0xe341a18d29090d 0x88c1ae85090a22 0x12c010801500d6) (w 0xa5a00ac00517da 0x118423185d10176 0x11e404540218416 0xe342ee86c90d32)) (q (w 0xa540f183f30092 0x141c01080170196 0x2fb43fe852b0096 0x44131806d03b6) (w 0x11540644017800a 0x176c2ef8295163a 0x14ac10580170a0a 0x140088bed0ffa))) (q (q (w 0x173407b401783b6 0x16ec03685070ba2 0x145f687fd0a56 0x177a010c01103b6) (w 0xa5c01085051422 0x98c1058017016e 0x145f687fd0a56 0x5e00a801103b6)) (q (w 0x131c1f98e49006d 0x141c63984608043 0x141419985c68057 0x17e406484150056) (w 0x141c6398ba48057 0xb428284da805b 0xa34010810f0056 0x7440c28017057e)))) (q (q (q (w 0x1b4105804b03be 0x145f687fd0a56 0x5e00a801103b6 0x162c0e884a9098d) (w 0x5c113806b0126 0x12c0ef806d002a 0x1e4200ac01107ce 0x1d0c1f0401787fe)) (q (w 0x78c364895b08ca 0x143c1a481df00da 0x2f4c0878bed043a 0x860028015043e) (w 0x412015c0c104a9 0x1b401584c700ae 0x5410e80211836 0x2fb43fe81d10096))) (q (q (w 0x560ed80050022 0x226444985510aed 0x3a421d84031122 0x12342638705006e) (w 0x43c11785110692 0x23e4284850f00da 0x12c0d0890106da 0x865f681d1000a)) (q (w 0x281a015c91b0021 0xf9c00a80670b16 0x2fb43fe852b0042 0x9440ed80050022) (w 0x8607987fe802b 0xb60fc808d02e5 0x201c6ed84250db1 0x8c0168dc5133a))))))) (q (q (q (q (q (q (w 0x239c02582eb05ea 0x5407d8021021e 0x30ca016c00500da 0xd042dd83e30826) (w 0x234093825500c2 0xb40be8175050e 0x1400880fb11ce 0x2214517402d802a)) (q (w 0x3c139826105d2 0x2282017c3670a5e 0x4bc10081a5030a 0x2e41ba8569071a) (w 0x3c011826104ae 0x43c5f688e71636 0x540028011005e 0x137c0084023805a))) (q (q (w 0x292c4ad402f800a 0x78c56986c9057e 0x49c1f183490a0a 0x1f5469480168063) (w 0x11e114806b099e 0x1ac26780170fa9 0x43c023822f0062 0x239c007846f005e)) (q (w 0x44025802317da 0xb40368015000a 0x17740178012802f 0x984148828b0526) (w 0x4401680170416 0xe4a009c06d002a 0x5e17582f51006 0xda011ca1f0021)))) (q (q (q (w 0x3ac086402d8d5e 0x131c3d782a90086 0x1a2401687b50f76 0x6140f183f30da6) (w 0x2214011810f1836 0x9cc13082e904ae 0x239c00b80a7001e 0x14025812317da)) (q (w 0x5e009806d002a 0x34a41da8a790685 0x7e442b808300d6 0x11ec025830f02e6) (w 0x3392011c2f50022 0x6941938ba5057e 0x8c005800f03fe 0x145f688e705ea))) (q (q (w 0x4423d83f30d32 0xba44428a1e801f 0x54008800f04c2 0x1db2007c01700da) (w 0x7e403585c9099e 0x17b4024826105ea 0x1b400b800f1836 0x2fb447380130096)) (q (w 0x1a92011c015000a 0x3ac26387af0086 0x9c4154802d014e 0x17b40f3802304ae) (w 0x1a240878c1b030a 0x78c1f9800f0da6 0x5c5f688e70092 0x1b400a80050096))))) (q (q (q (q (w 0x31ac008400f8026 0x6141c682a8802f 0x1a2400b80239836 0xa142ee832507e6) (w 0x8f413082570512 0x3c07d80050022 0x2c9a00bc013002a 0x131c3d7823b0086)) (q (w 0x295c4398b230866 0x8a4035847b021e 0x215c19382c5045e 0xbd414582930bba) (w 0x1b4c31a804904ea 0x1c441f9869903c6 0x11ec011402d8bb2 0x95c14482850bba))) (q (q (w 0xfcc344802d04c2 0x5c07d804b0092 0x440368013001e 0x43a007c015000a) (w 0x1f6c32e868d1036 0x1408881150042 0x82009c00f00da 0x1704260401796ea)) (q (w 0x8401e87908043 0x43c0f186350da6 0x12c0368013002e 0x4e0078101000a) (w 0x180c1cb8c1f0ca1 0xcec0b2868d0de2 0x1408881150226 0x1d2c09540178202)))) (q (q (q (w 0xb0424b84e10aa2 0x215c569868b12f2 0x8a4186822f0ef2 0x18d40f3813d00d6) (w 0x1c141f9869903c6 0x12947184021891a 0x8e3ea87c50f22 0x1240f186d30042)) (q (w 0x2fb4473801709de 0x1402585c509e6 0x3c03680130202 0xe0a00bc011002a) (w 0x17040878101076e 0x78c31a86d30046 0x5c01981010092 0x12c007801300da))) (q (q (w 0x49c07d8bde801f 0xac00740138342 0x7cc00280150026 0xbb402a8026801f) (w 0x12c00781f30a4e 0xdba007c0050022 0xf9415e88d10846 0x175c58283bd10f6)) (q (w 0x7cc5f6871500da 0xe7c16c81c508ee 0x3c00280110346 0x9842c5819c8027) (w 0x11dc094801304da 0x68c1cf82d9038a 0x4e00780050022 0x23440ad89e706dd)))))) (q (q (q (q (q (w 0x3441f282bd0102 0x1a5438487ed0b66 0x14440098a070656 0x21ec1de8715160a) (w 0xafc02581f317da 0x11dc0d2822f00d6 0x441cf82d9038a 0x4e00780050346)) (q (w 0x1ac24a80870d19 0x8bc15f811109d6 0x13c0808477034a 0xe7c16c81c50026) (w 0x1400781a30022 0xf94036811e802b 0x5450384950fae 0xafc0098101009e))) (q (q (w 0x11dc0d2822f00d6 0x441cf82d9038a 0x4e002800f0346 0x69400982450a3d) (w 0xe7c16c81c508ee 0x4400781a30252 0x33246e94005800a 0x3e41c88bb1186)) (q (w 0x1f3c5848d0f1831 0x362409981408023 0x2424605899b0f96 0x24dc11b8aef042e) (w 0x21cc22c81e10bc2 0x1456a89ad114a 0x10ac31e85b08027 0x5608b80d30352)))) (q (q (q (w 0x1b40098d0f0cb1 0x6a400a81e101d2 0x12c0e880050856 0xd0c0f4813c8027) (w 0x11a40dd891e802f 0x45c00a800f0aa2 0x1c7c175807b014e 0x64c17a827d06b2)) (q (w 0x23bc18986c7046e 0xfcc0488705126e 0x4c002848d0bc2 0x1404885b10096) (w 0x333c62f83f68027 0x1c140028551046e 0x4408b800f091a 0x1a0c00981e108b2))) (q (q (w 0x12c2f085d911de 0x7f445d400f800a 0x29c17540119166 0x62c48486cf03a2) (w 0xbd4160807b0022 0x64c22e83590e3e 0xfcc11b8bc30d8e 0x24dc24687050d1e)) (q (w 0xf3465340138bc2 0x2894109861900d6 0x311c21588311152 0x1f64415882f1072) (w 0x4e56a86f90026 0xe44010cdc70f81 0x28941a483cb0432 0x261c30c8c1d046e))))) (q (q (q (q (w 0x1eec3e687d50316 0x1c1449b80130f96 0x2b5424685e10df2 0xb0415140138b8a) (w 0x6b40c7402784b2 0xae2e788bd03ae 0x24dc4778683004e 0x232458485e10bb2)) (q (w 0x1fe44518833116a 0x1714002804b0026 0x162c3d44013801e 0xb6002818b14d2) (w 0x97403d84690541 0x2bbc1548219058a 0xd640168c19004e 0x3a411b8149029e))) (q (q (w 0x1c1422c81e1000a 0x1a0c2f08937091a 0x26bc337402d8bb2 0x8dc51282190692) (w 0x1f544c3818b0c32 0x13a401687cb0f9a 0x2b542f086f9126e 0x1a7c22c81e1000a)) (q (w 0xd0a007c00f0026 0x1394234401396f2 0x10140728233109a 0x18d41a186cd002e) (w 0x1a0c013871103c6 0xeb2016c15f0bb2 0x1642017c213041a 0x3b42d2867b059e)))) (q (q (q (w 0x11d2001c4690006 0x14b40c683b10c3e 0x178449b821b0f92 0x18d426a80168063) (w 0x5e2f0893703c6 0x2a9c5078707054d 0x370443487e1004e 0x1dc03f85d90d06)) (q (w 0x15ec1c082c68067 0x1a3c38e84370b36 0xb0c15140378592 0xcfc30b403d84b2) (w 0x2d4407f81d503a6 0x22bc46184d90c32 0xf42f088ef100a 0x11e2ec86830316))) (q (q (w 0x17d45a884e502dd 0x7540e984d91ba6 0xc5c00b840501ca 0x23bc49b834309aa) (w 0x62c01e87110bc2 0x35ba024c5d90d06 0x3940dc81d50c4a 0xd0c3668317080a)) (q (w 0x62c27f85d90e22 0x166a026c5e111de 0x1014164802909ca 0x1764388848d0e3a) (w 0x584024807b0b42 0x11c16482a70546 0x11e0c585d90d06 0x1ac03f83e310e9))))))))) (q (q (q (q (q (q (q (w 0x23044e1804d0692 0x15b402388010832 0xda023c5e111de 0x22ec2d08aa70466) (w 0x11c3f8889b1172 0x11e002848d0ada 0x642ac804110c1 0x10618b87c90a5a)) (q (w 0x11a400d827f0d99 0xf4288825d0082 0x374c5a889c30b22 0x1f343ea89870316) (w 0x1f1c3e589ab0fa6 0x178447780470f6a 0x142ec87110d06 0x168c1dc8bce8037))) (q (q (w 0x2d43db82790c82 0x63400f8618808f 0xd0c09e865f008e 0x164439681e30c6a) (w 0x23bc27c85d90e22 0x11e246871d0bc2 0x11c035822d194d 0x311c41b8d131062)) (q (w 0x20bc3dd84171072 0x1c4400d87d91056 0x12c00780050bb2 0xd5c0dd8c188093) (w 0x270c27f8d5106f6 0x364c3af404f8316 0x1364026405180e2 0x178449b84d5002e)))) (q (q (q (w 0x1784477806e802f 0x136002806b0316 0x9dc0d884690081 0xe0c15382a90162) (w 0x374c30c837b0366 0x21dc43487e109b2 0x1fc03b804d10de 0x15b40c5801700f6)) (q (w 0x1a0c2f088ef0b8a 0x4c020c0050bb2 0x28c00381ce80a7 0x81431d820705d6) (w 0x1aac12680db0b06 0x1c4028886d0ebe 0x104029806b00fe 0x74c1474041800a))) (q (q (w 0x14636683170372 0x1f342f088ef0931 0x151a029c06b0f96 0x1f0463183d10b0e) (w 0x2d14028805317f6 0x374c4e1851106f6 0x1f2c3e687d5130e 0x1c4402087b50f8e)) (q (w 0x17842ec88ef0df6 0x1714025856d000a 0x2f2a020c00f0092 0xb7c13c85ab0912) (w 0x79c0c385a90b22 0x1c44246872d1056 0x8bc38f40538bb2 0x20ac3ec8adf193e))))) (q (q (q (q (w 0x6e43128e1a80ab 0x213410c801f06f6 0x14c02a40578c32 0x4f4202865f00ae) (w 0x1f642e2856d0686 0x78c31a83f31072 0x176438885e1126e 0x14e4188c47105e)) (q (w 0x1560358499194d 0x1784477883100a6 0x124020882f0f76 0x10600780050096) (w 0x3542024c3210d99 0x26d426c82c90362 0x245f940538ada 0x364c0a984c907c6))) (q (q (w 0x24b45218053009a 0x1ac03f86f70de6 0xaa40b0825d0092 0x3a4452818b054e) (w 0x178447781e108b2 0x333c00285d90d06 0x3fa004c041001e 0x38c22384690996)) (q (w 0xf45a889bf054e 0x178447787c70f6a 0x18641aa85d90d06 0x1ac194403d8316) (w 0x1f0401e802700a2 0x374c262861906f6 0x23bc34187cd130e 0x1f2c0c585e10bb2)))) (q (q (q (w 0x116400487b50f8e 0x14020814303c2 0x185a004c00f0ada 0x57c28b853b0bfe) (w 0x374c1bd84e503aa 0x62c30c85e111de 0x45c00a85b1001f 0x3c03b880e802b)) (q (w 0x2bbc016835903d6 0x2f0c4868193058a 0x1234382868f046e 0x3e0c585e1126e) (w 0x1fe4451802b1191 0x12c00a85c5001e 0x23bc49b82750316 0x12c008400f8bc2))) (q (q (w 0x8dc5e1890d0592 0x1a3c00787f1116a 0x1652007c48d0e0a 0x11a412e82a9015e) (w 0x8dc57786cd0032 0x261c0c58dd30a2e 0x1f1c3e587cf0f9a 0x23bc49b8275001e)) (q (w 0x176438886830bc2 0xd245e2852c801f 0x23bc07e8a670426 0x1862008c06b0bc2) (w 0x289401783911b0e 0x329c02588390856 0x311c41888a900d6 0x20ac41787bb1066)))))) (q (q (q (q (q (w 0xfcc37d800f0fb2 0x3e00480050bc2 0x85a00ac18b0d71 0x207a013c5e1126e) (w 0x319c569402b81be 0xbe1888ad2805b 0x4c108802b0ded 0x2413a802f15a2)) (q (w 0x1fc400285d90d06 0xfc2009c7cb1136 0x13c26c81d903d6 0x189433586ad0dea) (w 0xac03d807f0bd2 0x57c2e2818b0ada 0x54366802d007e 0x1784477848d0d1e))) (q (q (w 0x1400985d90d06 0x13fa00ac00f0036 0x8cc1188b530d76 0xac00b807b00ee) (w 0x1784477856d04ea 0x8bc0c585d90d06 0x8cc1188d70802f 0x5c3da87c7130e)) (q (w 0x9d400d85c5002a 0x23bc007856d0012 0x14009818b0bc2 0x10140c340138096) (w 0x8641a181d503a6 0x1c442f08937004e 0x23bc02a40158bb2 0x61a00bc8310bc2)))) (q (q (q (w 0x9d42e280570462 0x6e41587d90ada 0x20dc20b8d13008d 0x54202865f0036) (w 0x20e400b8343027a 0x24dc0f1863504ea 0x1f642ec87110bc2 0x311c3dd882f1056)) (q (w 0x3c009804b1062 0x290a007c009000a 0x1b34191806b0652 0x50c0748ccf097e) (w 0x140f186c903c2 0x1f4c3cb82608027 0xf435982570a22 0x261c08c8b5b1ba6))) (q (q (w 0x1b400987cb0f9a 0x17842ec88ef0e22 0x2294004817d000a 0x4e007845903c2) (w 0x62c00ac3211831 0x176434181e1199e 0xf41854017800a 0x1f344c3818b03ae)) (q (w 0x5c3da87c70f96 0x4c2f0893711de 0x7840048275000a 0x12c2b6800f08b2) (w 0x5e667800e8013 0x1a0c22c801503c1 0x62c00986450bb2 0x240078459002e))))) (q (q (q (q (w 0xda004c04b000a 0xa43b3400f8b42 0x4e038874b0eb6 0x1174160829f0d9d) (w 0x240808394802b 0x164412e8468802f 0xc5c02885a116a2 0xdec2ec8711168a)) (q (w 0x23bc6e9818b0c32 0x7c153401b8bc2 0x1a0c028801b137e 0x1c445a287c70f6a) (w 0x62c30c837b0bb2 0x6e2f088ef1ba6 0xf442a6820f0059 0x6c03583e30f82))) (q (q (w 0x1f544c386fb0ada 0x1f3430c83490bc2 0x8200dc7cb0316 0x2894366839107a2) (w 0xd2400d87cf046e 0x261c3ea818b0c32 0x1bec00b87cb0f9a 0x5e02580050bc2)) (q (w 0x84c1c88d870a05 0x1c8c419842b144a 0x311c56a86f90bb2 0x20e40358831105e) (w 0x2094035804b091e 0x1eec41783e9027a 0x19543918017188e 0x2408083f30bb2)))) (q (q (q (w 0x545e14009800a 0x21a44388c97121a 0x170406f810f17a6 0x1fc03d806b0706) (w 0x64c32a848d0d1e 0x5ba00ac3f30c6e 0x2a9a00bc6f302da 0x1fc43a80330422)) (q (w 0x8610882a68037 0x9e5e98bdf0ccd 0x204c087402b800a 0x2c4c6de8c04805b) (w 0x5c35086f7080e 0x18dc382819306b2 0x123416282c10d92 0x1b1c5e181e307e6))) (q (q (w 0x5e31e807b046e 0xfcc30a86890041 0x8cc0074021937a 0x12343e387b5089a) (w 0x3743b6400f8fa6 0x2c8c082810e805f 0xd0c06c81e30c6a 0x21dc6f0813a8067)) (q (w 0xcc03f8d2b0fc2 0x14025800909e6 0xddc354835a8067 0x22645cc83d5066a) (w 0x11a410d4037990a 0x6c2288342807b 0x2fb400480330c1e 0x2ce409d401b800a))))))) (q (q (q (q (q (q (w 0x24019c4f30f9e 0x12c3ea87b5000a 0x183c007403f8036 0x24279803f0ada) (w 0x12c3ea800517da 0xac016400f8036 0xf2400b401b97da 0x100c4904017800a)) (q (w 0x1c9c69888930cca 0x43c09b80170fd2 0x6c5f6802b002a 0x2400784f3000a) (w 0x183c0108342802b 0x9c08780e9002a 0x14004800f17da 0x5e01787d2802b))) (q (q (w 0x1f5400487b50065 0x6e002804b002a 0x1f0c00d860f002d 0x3c00a8bed004e) (w 0x2192007c009000a 0x20e403688290eea 0x146538831104a 0x56025800f0f76)) (q (w 0x1a641ba8cb50f31 0x20e4002883307e6 0x23b200bc00f0096 0x1b4c29484cd0a7e) (w 0x99c087801703c6 0xc943dd8839002a 0x26004804b001e 0x3e16d819f073d)))) (q (q (q (w 0x1fc1f984310db5 0x5200bc60b002b 0x1a44462401b846e 0x323407388c71126) (w 0x5436d81c10a76 0xfcc31b81930d32 0x243411b80168043 0xa0200bc3f30d32)) (q (w 0xe7c2c5818517f6 0x1c140fe4027800a 0xae24686c71786 0x1f8443b8c9710de) (w 0x19544168780805b 0x1400d8008805f 0x14279804b005a 0x9c52b401b8b8a))) (q (q (w 0x1b4c31b82bf002a 0x78c1f986c7046e 0x6c025806d02fe 0x2200dc0050012) (w 0x5e00d8005002e 0xfa400dc58b134d 0x1fe4451800511ca 0x235437e402790e2)) (q (w 0xb6463845f08ca 0xb4441806d0041 0x19e412f89b907f2 0x12c4648691141e) (w 0x1a6438880d10156 0x176444e834307d2 0xa6401388c707e6 0x21c43fc88a3000a))))) (q (q (q (q (w 0x9e02382de8043 0x231c02586871192 0x22d447283e90036 0x21c445e80210b9e) (w 0x5c45187f91a56 0x5e00280090532 0x1714025802b0fa9 0x162c0ee40218f6a)) (q (w 0x1d246d880050096 0x1a6431b870500ea 0xfcc24686c70d6e 0x1f043e787cd03c6) (w 0x19d200bc005002e 0x98410c8101075e 0x8bc12681f717f6 0x19fc6c682ab144e))) (q (q (w 0x12740c288090a3e 0x149c5f3800f0e9e 0x5c0048bed0096 0x83402b402b800a) (w 0x2ac26c865f0062 0xb61f9863709aa 0x283c33181950079 0x35b41ab40338466)) (q (w 0x18646578d5106f6 0xf626c807b0422 0x61c15e85a915c9 0x2ac32f8057030a) (w 0xf41a1813d01a2 0x18d426c82310466 0x1c8c1f9863703c6 0x350201ec5d90e22)))) (q (q (q (w 0x6c432b839f0dde 0x2b4c17e82f9057e 0x176439185c510ae 0x1dd4036888e807f) (w 0x22cc3af858b0f52 0x106002807f1176 0x162c03c87470f55 0x22043b0834f01ce)) (q (w 0xfa405581e30d6e 0xfcc31b84d50db6 0x1f22023c00500fe 0x164410684f10be6) (w 0xe7c15e82bf04ae 0xb432f8057030a 0x10407a804709b2 0x2ac118823509aa))) (q (q (w 0x5431b871101a2 0xfcc2ec86db07d2 0x142b6807f0b8a 0x35440f684208083) (w 0x10fc28d807b0422 0x162c119803d0f3e 0x18d43918755007e 0x78c2ec80d509b2)) (q (w 0x21a43f0886f10ee 0xac025804110da 0x15b400480050b8a 0x198c0fa402b802e) (w 0x8cc5688a0f0bea 0x23ec01b404189aa 0xde03f8c851132 0x2e6410d85450b21)))))) (q (q (q (q (q (w 0x19e400f801d04be 0x86a00fca0f0066 0x400e804783b2 0x2ac50780410cd2) (w 0x3043d840018462 0x225c3b388870e8e 0xda00ec02b11a6 0x1adc31a84f30132)) (q (w 0x1b6c1f480ab03c6 0x1b41f9863709aa 0xde025800500fe 0x626a889f0001) (w 0x1c440f186b7003d 0xfcc31b84d50bb2 0xc7c2cd401f80fe 0x400f84e50312))) (q (q (w 0x7401b86910b42 0x1c7439680ab046a 0xfa400a86990c6e 0xa641f9848d0db6) (w 0x1403f804b09e6 0x26e2000c00900da 0x1ec01480b30162 0x176438883830686)) (q (w 0x2b40578592802b 0xde03d8028803b 0x1a2c3874049913a 0x160c351854f02b2) (w 0x8bc024404d90ee 0x1d54396801d009a 0x1b406a848d002a 0x1f8443a89cb10ee)))) (q (q (q (w 0x14025800110d2 0xb2000c02b002e 0x230445c871f0462 0x13541f486db1156) (w 0x1261f9863700fe 0x186402283530005 0x8cc32f8031041a 0x230c38f84d90462)) (q (w 0x12402588bb115e 0x1b6c1f484d50156 0x1a642b6829900fe 0x176438883f30c6e) (w 0x12c43b4003800a 0x400b80090006 0x157c0db40038056 0x26e420583370852))) (q (q (w 0x283c353867904be 0x1c7c118823315a2 0x1a64348863709aa 0x61c33480468063) (w 0x135438f8231141e 0x13dc2cb40458c6e 0x97c4dc85910886 0x10c33c80310436)) (q (w 0x1c7c0228a0f0216 0x18dc0f18635027a 0x1764388848d0e3a 0x741f986990d22) (w 0xa742784031802a 0x16a417c867d0b22 0x15c0c681870bea 0x106438f865f0462))))) (q (q (q (q (w 0x1c4445588c11172 0x18dc03f84d50bb2 0x1b6c1f480ab07e6 0x22cc00f871e8087) (w 0x18dc03f84d51136 0x1b6c1f480ab07e6 0xc426c8026803f 0x16841f9863709aa)) (q (w 0x197c0c687b6804f 0x138c44f815d195e 0x1a4400f802709ca 0x135405580430b42) (w 0x1a6403f86db07d2 0x1c4439183f30c6e 0x7401b401f8bb2 0x21d43b78027002a))) (q (q (w 0x7c43688690fc2 0xac00080030bde 0x15b40048299000a 0x80c60a4001802e) (w 0x3ec3a7849d1012 0x12c0008527001e 0x1db2001c009002e 0x14a409284cd0696)) (q (w 0x12c00187d3091a 0xf3a001c001002e 0x1ed403687c50912 0x3e3e687c10f8e) (w 0x3c036858b0045 0x1d240f186d305be 0x12c3ea803f046a 0x1f2c3e387b5130e)))) (q (q (q (w 0x1400b856d0006 0x13c2007c0010012 0xe7c3e482bf0be6 0x1bbc6a88185041a) (w 0x1c8c2e285a90cae 0xfc11982310bb2 0x83c03684ac803f 0x1f5401f801f001e)) (q (w 0x261c56a86f90096 0x1ed400b856d0f9a 0x1f2c00280090f8e 0x1db2007c0010006) (w 0x464a40178f72 0x97c33c88e28047 0x1a4403982df016a 0x1a6401185ef0b42))) (q (w 0x3c3e983f3130e 0x1ed43e380030f96 0x2414c80050002 0x22d401688bc8003) (w 0x4f40178231046e 0x18d41f985c50686 0x383c6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,13825368096),(1,41377089716618113947865507907661717518),(2,46),(4,12214755360),(6,98967590600843),(8,4198758404206189599806645290262543),(9,5030394146217594455690411388297222),(10,2535600816706272739443139013763094),(11,15201202550773159034910),(12,517972787932028935),(13,9187559492340035084315),(14,63779392118803),(15,22746659919308467969224317185005802032481807122464),(16,616528295666586115501218594846),(18,13423141001),(20,20771641853303566356222539050877313030),(22,1382809556954945019471751667714542372537950222),(23,130872971697813208642609166),(25,3367558182780851576965540416536485095205355526),(26,7505115550092362448891671143137296),(30,1121880282981164547400043351421452773849051707985843453983),(31,41375933359281838344592548466079842336),(32,411078048925814595148389560375438716551174),(37,253),(44,12618563801563381030982),(47,6494033116405420875912),(48,8523350638984000815243),(54,219),(68,117661637206151),(80,7379418285148323545222),(82,72542227618888097842954287),(106,3689560502618242146321),(109,1135039612819464334),(138,10537361547),(144,136903090692231),(149,61146921975065661993044060364001869858),(150,56826155070416369027793036),(156,4125806661722910723192713867073495789887176719),(158,1288047087694594062),(174,203417369485362),(181,9150666051473898553478),(183,14905419600110310195234),(192,8043748803868984664179),(201,166042362306595),(213,1035920284480225327),(216,1612345298024603689),(222,12282405043),(240,704545),(241,428),(249,114),(253,6309439573229223084079),(254,61147023404446352143336129904047947810),(268,1360113478899384334),(278,9298276038363789779086),(307,127008090284239),(311,1548467),(321,517963990765641781),(367,63779392733266),(371,118210788769938),(377,846771298080284719),(384,307039355139001662269479469084),(385,846777897297723539),(397,124528657664755642646847520),(408,1035946124077326383),(417,17594266599438),(433,103372308143959300899389462),(444,16617094427677771867898303765843034118),(446,9298276037809067155484),(449,17594266632214),(453,14564384972),(463,136901547188390),(465,14698537099),(467,828762946549137542),(494,8891848616315936186415),(505,432),(506,916151799441142539984130727986),(509,100617327558790),(510,2332724718724998253256490438705158),(535,1121528813870309583),(563,8523413695980551921847),(565,8486326530504804843567),(569,63228025774111),(574,9298280541962410467443),(582,413),(607,119852807495711),(618,166029410197518),(622,4612231017210795745367),(632,4026990624),(646,563013732679770189),(660,138554640228553),(686,1085487370856874160),(692,14832697501),(709,16711393425),(731,13873086517063852032088),(743,1080990362124550243),(748,420),(762,1823976541990764550),(780,517972787932479526),(788,623997044287575753677314777203),(789,409845160357314579),(790,1837523629186318408),(794,3514655),(795,3547439),(801,14942272545964605792262),(807,76171514199764863985188979),(809,9297807598024261525520),(831,9298280537012527595635),(838,80273610948638),(840,1441220608355901472),(844,3547457),(862,206724829847640),(867,62126165450784),(868,3514711),(871,411077715827796721407849408258558233034758),(873,3514715),(875,1080944184179867760),(880,9187564044321865908271),(892,3416427),(895,74962256293718162583183475),(896,114852565094406983399596124),(901,14295474321),(904,3449203),(908,916151800548483175985420566578),(912,8486331036855090610223),(913,3449191),(916,113813212414112),(922,981902930159935603),(935,1121528813870399686),(987,16322417255883433553510406),(996,517973337956999210),(1014,13577938677304702402590),(1019,9298276038363789754568),(1032,13356478596660484194346),(1070,130875075059018910893596686),(1081,1666451723256750181),(1102,30224916589484681816432654),(1108,34155843964615892427595790),(1157,126451958202425),(1165,2039841),(1167,1657386792527921199),(1175,1134987379708313724),(1193,824241204979908742),(1212,138548934950973),(1219,63228831621150),(1227,66497856779740531735527564),(1237,1135043453391888414),(1250,16175136989),(1270,1117025214578606280),(1281,113643639274792352479641625),(1299,136905372786864),(1329,15906570445),(1360,15089999657227509891106),(1364,126458401448087),(1366,14765236369),(1384,14905419600110645796898),(1385,3758489632),(1386,416),(1394,1666430276203339874),(1398,12765709898993713274909),(1399,1360149213027319846),(1417,12618090908207934595091),(1421,1121523315976560841),(1434,1044962122311327951),(1462,1040455772629557383),(1505,62126433886240),(1513,127008023109774),(1526,1859699),(1527,1049465171377447046),(1529,1035947225669755014),(1580,9187577558973266985127),(1582,932325396946477086),(1606,1135039055814598703),(1610,1015838),(1615,136905372336297),(1626,11806479219253095694365),(1647,9298122849998177460310),(1713,963817601337843719),(1747,8855419025868774957083),(1752,16643465246),(1813,9150670554528602513606),(1844,1134975281657012247)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546965 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xc04081801d0705 0x167c0d781eb0d9e 0x61462c81ab15de 0x8dc15f827d073e) (w 0x18dc0c986c71786 0x247c451400f87e6 0x2172011c4e509ce 0x18d409e88a90036)) (q (w 0xfcc31b819303c6 0x1424687050046 0x9e070862a8037 0x15041d181391132) (w 0x74c181812b125e 0xe7c0c28aef03a2 0x2f0c15f827d05ea 0x230c64688890d8e))) (q (q (w 0x4842e282991192 0x1764388848d0e0a 0xae1f986370326 0x7f44bc858b0ec1) (w 0x17143638bc3046e 0xc6002848d0e0a 0x100c2c58aed0f59 0xc43b188831126)) (q (w 0x1ac5e9802b00da 0x64c01180d50036 0x18dc0f186d3000a 0x13cc246870507e6) (w 0xbc1178a268037 0xac03580da8057 0xfcc002801b0a4e 0x6e02580090002)))) (q (q (q (w 0x173c235801f15c9 0x22a406888bd116a 0x176438883430006 0x8c1f986370326) (w 0x2322001c48d0e0a 0x12343828023001e 0x3e090800300f6 0xe7c0d581790c51)) (q (w 0xae00286c7057e 0x1f241a6855707f9 0x83c01e82df0c32 0x173c01f801f0422) (w 0x3c01588bd116a 0x8c001807700f6 0x17141e480050326 0x1c141f986370242))) (q (q (w 0xb445d4003891a 0xf43c3400f9186 0x17d407380d70f0a 0x13c400782f915a2) (w 0x57401d839f057e 0x327c12b83fb0356 0x2ac117823108d6 0x4f426a802f01a2)) (q (w 0x18d42e280050686 0x1c441f9863703c6 0x2042007c56d0bb2 0x83c2c185010a9e) (w 0xafc569822f0422 0x1b841a48391073e 0x36c1f183e10a22 0x6c001800f00d6))))) (q (q (q (q (w 0x2b5439186f90096 0x4841e480050bb2 0x19fa001c0090002 0xe7c37081ab02f2) (w 0xb4414184f0801f 0x8cc073864302de 0x231c44188930462 0x1b443988a9113a)) (q (w 0x78c31a8343027a 0x18dc0c985d90e22 0xa200dc00507e6 0x222466f8015003a) (w 0x7ea015c07b110e 0xfec18182b5004a 0xd8a012c00502d6 0x1c2c1be8cb51cd2))) (q (q (w 0x1edc01a802500c2 0x2f0c15f827d05ea 0x1dc34c82990d8e 0xd24589835f00f6) (w 0x78c364806b07c6 0x21cc038804b0056 0x6c2ec871100da 0xfcc31b819316da)) (q (w 0x960028bed0dfe 0x9446380291191 0xac1f183491626 0x1ec03688730096) (w 0x1c440c9801b00d6 0xfcc2ec86c90c6e 0x145f686ff03c6 0x6e00180090002)))) (q (q (q (w 0x42012c90b1171 0x4646788c309b2 0xb60ac805d0141 0x1d64329801d0c55) (w 0xdf401680130ece 0x12c0128011196a 0x1ac03d82bf074e 0xcc434c88a90d8e)) (q (w 0x1234382802301aa 0x1b400281930e6a 0x1c62017c3f30c6e 0x34423582570096) (w 0x2140168da70706 0x1cd401787630dae 0x1c14198802301aa 0x64c2ec8711091a))) (q (q (w 0xfcc31b806d000a 0x1c840bb82f28047 0x141fd83a708d6 0x174052812c805b) (w 0x454005800502b2 0x4c01387588017 0x2c016401380f6 0x4465a837d0026)) (q (w 0xac15f82f5004a 0x22a43638bc300d6 0x64c02580d50d32 0x1764388802310e6) (w 0x141f9863700da 0x173c26e88c88017 0x2c46388831126 0x6c03680230096)))))) (q (q (q (q (q (w 0x2e00480010006 0x3c4003836905cd 0x24000800b0112 0x4f4020889c800f) (w 0x5407080e70052 0x1a4431b81e30c6a 0x16da005c3f30d32 0x99c232848d0e3a)) (q (w 0x157404e87288023 0x3545e9838b0ece 0x144435e80111002 0x99c2338b3508ca) (w 0x2fb4025800506ce 0x2ab2009c48d0e3a 0x2bb43d885290ad2 0x225c06a84030ece))) (q (q (w 0x144008887119e 0x1c4443981e30da6 0xfd43f2401b8bb2 0x2222011c16102c6) (w 0x358c01940258636 0x2204015801d113a 0x1a442d0800b002a 0x21cc00d8023004a)) (q (w 0x18dc388801300da 0xfcc24685d90d32 0x12c2798299000a 0x400380030012) (w 0x21406689968017 0x11ac4a981bd04de 0x4f42688aa90202 0xd041e083c514c6)))) (q (q (q (w 0x1fdc71589ed00d6 0x604025822d0e6a 0x1c002833100da 0xc00581e30c6a) (w 0x1332009c0090002 0x38ac5f78bf3138a 0x2c009808900da 0xc0008009000e)) (q (w 0x1e11b80208007 0x143428e84a10c59 0x26ac3f687011542 0x1f4c16a804b0faa) (w 0x1cb403687c5000e 0x12343638bc30e0a 0x1f1c3da87cf046e 0x13cc00280030f9a))) (q (q (w 0x1f4c2888010800f 0x2fb4000842f166a 0x2e003804b0006 0x193c3e2834900b1) (w 0x2fb458d806d0e9e 0x1b243e180070096 0x4001800b03c6 0x4e00b87d28023)) (q (w 0x2c3e1848d0022 0xde2003c003000e 0x86428a81d30032 0x8dc27f850315de) (w 0x6141cf8db08017 0x1f1c3da843f0016 0xe7a005c1b1057e 0x12c4d5401198b2))))) (q (q (q (w 0x100c2c7859f0022 0x2c3e1806d0f8a 0x1b1c5e182bf04fa 0x18dc4c383c90f9e) (w 0x1764388872307e6 0xc3e680070f96 0x2e0048001000a 0xe40068c5d00bd)) (q (w 0x8d416d82d90e92 0x11f4007868d045e 0x1f1c3da8121007e 0x1f54198856d0f96) (w 0xf74569400d8096 0x1f2c4c3800d1b62 0x7c64a400d8f9a 0x163c00987c70f6a))) (q (q (w 0x1f0c03687c50806 0x1c44005856d001a 0x1f2c4c3848d0bb2 0x400187cd000e) (w 0x12fa000c0050012 0xe036800108e6 0x280a002c91b0001 0x1f543e9876d1b62)) (q (w 0x123438e80050096 0x7cc00081e10006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  intro h29 h32 h55 h59 h61 h76 h79 h95 h96 h97 h104 h112 h117 h125 h128
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546965 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4013,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1114 82),Z2074,(R u125 Z3209 125)⟩,⟨⟨Z323,(R Z4119 u117 117),Z323,Z323⟩,(R u18 Z1305 18),(R u112 Z2266 112),Z3572⟩,⟨Z618,(R Z1525 u29 29),(R (R Z2619 u55 55) u59 59),Z3817⟩,⟨(R u82 Z914 82),(R u34 Z1813 34),(R (R Z2907 u119 119) u128 128),(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4034 u29 29),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1161,(R Z2112 u97 97),Z3318⟩,⟨⟨(R Z401 u104 104),(R Z4144 u117 117),(R Z401 u104 104),(R Z401 u104 104)⟩,Z1355,Z2335,Z3635⟩,⟨(R Z670 u79 79),(R u32 Z1623 32),Z2670,Z3860⟩,⟨Z960,Z1882,Z2966,Z3950⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4055 u29 29),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1202 32),Z2171,Z3437⟩,⟨⟨(R u65 Z447 65),(R Z4160 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1395 32),(R u63 Z2396 63),Z3716⟩,⟨Z750,(R u98 Z1739 98),Z2707,Z3885⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z3016,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z277,Z4099,Z277,Z277⟩,(R Z1260 u29 29),(R (R Z2221 u111 111) u123 123),Z3496⟩,⟨Z525,(R Z1444 u76 76),(R (R Z2539 u97 97) u117 117),Z3784⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,Z2779,(R Z3913 u117 117)⟩,⟨(R Z1071 u117 117),(R (R (R Z2008 u104 104) u111 111) u119 119),(R u127 (R u125 Z3151 125) 127),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4018 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1126,Z2083,(R Z3229 u128 128)⟩,⟨⟨Z333,Z4123,Z333,Z333⟩,(R u82 Z1323 82),Z2283,Z3579⟩,⟨Z631,Z1545,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨Z926,(R u98 Z1839 98),Z2912,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3324⟩,⟨⟨(R u1 Z411 1),Z4148,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1367 u59 59),(R u112 Z2357 112),Z3644⟩,⟨Z718,(R u32 Z1630 32),Z2679,Z3866⟩,⟨Z964,(R (R Z1903 u97 97) u117 117),Z2972,Z3955⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4060 u29 29) u117 117),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1215,Z2181,Z3458⟩,⟨⟨Z455,Z4164,Z455,Z455⟩,(R u32 Z1401 32),(R u63 Z2402 63),Z3722⟩,⟨(R u32 Z780 32),Z1746,(R (R Z2722 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨(R u82 Z1009 82),Z1958,(R Z3092 u59 59),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4106,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1267,Z2227,Z3517⟩,⟨Z531,(R u125 Z1482 125),(R u34 (R u18 Z2561 18) 34),Z3791⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,(R Z2801 u117 117),Z3917⟩,⟨(R u18 Z1077 18),Z2015,(R u127 (R u125 Z3163 125) 127),Z3997⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4026,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1135,Z2091,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R Z347 u79 79),(R Z4128 u117 117),(R Z347 u79 79),(R Z347 u79 79)⟩,(R u82 Z1331 82),(R Z2300 u61 61),Z3615⟩,⟨Z650,(R u63 (R u32 Z1560 32) 63),Z2647,Z3837⟩,⟨Z938,Z1852,(R (R Z2934 u59 59) u61 61),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4045 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u32 Z1184 32),(R u98 Z2145 98),Z3333⟩,⟨⟨(R u1 Z423 1),Z4152,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1381,(R u112 Z2368 112),Z3680⟩,⟨Z725,(R u34 (R u1 Z1666 1) 34),Z2690,Z3875⟩,⟨(R u18 Z972 18),(R u34 Z1911 34),Z2992,Z3959⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4064 u29 29),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1229 u96 96),(R Z2195 u59 59),Z3464⟩,⟨Z512,(R u32 Z1407 32),(R (R u112 (R (R Z2485 u104 104) u111 111) 112) u128 128),Z3738⟩,⟨Z788,Z1764,Z2755,Z3901⟩,⟨Z1023,Z1971,Z3111,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z308,Z4110,Z308,Z308⟩,Z1285,Z2239,Z3536⟩,⟨Z558,(R u125 Z1493 125),(R u98 (R u82 Z2587 82) 98),Z3795⟩,⟨(R u82 Z901 82),(R Z1795 u97 97),Z2872,(R Z3921 u76 76)⟩,⟨(R u18 Z1087 18),Z2027,Z3194,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1154 u55 55),Z2102,(R u63 Z3269 63)⟩,⟨⟨Z363,Z4132,Z363,Z363⟩,Z1341,(R u125 Z2310 125),Z3619⟩,⟨Z654,(R u63 Z1572 63),Z2655,Z3849⟩,⟨Z949,Z1867,(R u125 Z2957 125),Z3944⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4049,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u32 Z1196 32),(R u98 Z2157 98),Z3341⟩,⟨⟨(R u65 Z440 65),Z4156,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1391 u123 123),Z2374,Z3690⟩,⟨Z745,(R u34 (R Z1729 u2 2) 34),Z2696,Z3881⟩,⟨(R u18 Z983 18),(R u34 Z1922 34),Z3004,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4091,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1239,Z2205,Z3489⟩,⟨Z518,Z1424,Z2499,Z3763⟩,⟨(R u112 Z818 112),Z1769,Z2762,Z3908⟩,⟨(R Z1048 u29 29),(R Z1984 u55 55),(R (R Z3118 u123 123) u128 128),Z3983⟩⟩,⟨⟨⟨Z315,Z4114,Z315,Z315⟩,(R u18 Z1293 18),(R u112 Z2254 112),Z3553⟩,⟨(R (R Z563 u76 76) u79 79),(R u32 Z1513 32),Z2604,Z3803⟩,⟨(R u82 Z907 82),(R u34 Z1801 34),(R Z2883 u55 55),(R Z3926 u76 76)⟩,⟨(R u82 Z1107 82),Z2064,(R Z3199 u61 61),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1115 82),Z2076,(R u125 Z3211 125)⟩,⟨⟨Z329,Z4120,Z329,Z329⟩,(R u18 Z1306 18),(R Z2273 u76 76),Z3575⟩,⟨Z619,Z1532,(R (R Z2620 u55 55) u59 59),Z3823⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,(R Z2114 u97 97),Z3319⟩,⟨⟨(R Z402 u104 104),Z4145,(R Z402 u104 104),(R Z402 u104 104)⟩,(R Z1363 u59 59),Z2337,Z3639⟩,⟨Z671,(R u32 Z1627 32),Z2671,Z3861⟩,⟨Z961,Z1893,Z2968,Z3951⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4057 u29 29),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1211,Z2174,Z3439⟩,⟨⟨(R u65 Z449 65),(R Z4161 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1398,(R u63 Z2398 63),Z3718⟩,⟨Z777,(R u98 Z1740 98),Z2710,Z3886⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z3017,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z282,Z4101,Z282,Z282⟩,Z1262,(R (R Z2222 u111 111) u123 123),Z3498⟩,⟨Z528,(R (R Z1445 u76 76) u96 96),(R u34 (R u18 Z2551 18) 34),Z3786⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,Z2793,Z3914⟩,⟨(R Z1072 u117 117),(R (R (R Z2009 u104 104) u111 111) u119 119),(R u127 (R u125 Z3153 125) 127),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4022,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1129,Z2086,(R u63 Z3235 63)⟩,⟨⟨Z336,Z4125,Z336,Z336⟩,(R u82 Z1325 82),Z2294,Z3602⟩,⟨Z633,Z1546,(R Z2643 u119 119),Z3830⟩,⟨Z935,(R u98 Z1840 98),Z2920,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4042,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3325⟩,⟨⟨(R u1 Z417 1),Z4149,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1369,(R u112 Z2358 112),Z3649⟩,⟨Z720,(R u32 Z1631 32),Z2680,Z3868⟩,⟨Z966,Z1905,Z2977,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4061 u29 29),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1218,Z2185,Z3460⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,Z1403,(R u112 Z2474 112),Z3724⟩,⟨Z782,Z1751,(R (R Z2724 u55 55) u61 61),Z3898⟩,⟨(R u82 Z1010 82),Z1959,(R Z3093 u59 59),(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z300,Z4107,Z300,Z300⟩,Z1273,Z2231,Z3521⟩,⟨Z532,(R u125 Z1483 125),(R u98 (R u82 Z2577 82) 98),Z3792⟩,⟨(R u82 (R u65 Z866 65) 82),Z1791,(R Z2804 u117 117),(R Z3918 u76 76)⟩,⟨(R u18 Z1081 18),Z2017,(R u127 (R u125 Z3166 125) 127),Z3998⟩⟩⟩,⟨⟨⟨⟨Z88,Z4027,Z88,Z88⟩,Z1141,Z2093,(R u63 Z3265 63)⟩,⟨⟨(R Z348 u79 79),Z4129,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1332 82),(R Z2302 u61 61),Z3616⟩,⟨Z651,(R u63 (R u32 Z1562 32) 63),Z2652,Z3839⟩,⟨Z940,Z1854,(R (R Z2935 u59 59) u61 61),Z3941⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4046,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1187 32),(R u98 Z2148 98),Z3335⟩,⟨⟨(R u1 Z424 1),(R Z4153 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1388 u95 95),(R u112 Z2369 112),Z3683⟩,⟨Z726,(R u34 (R u1 Z1668 1) 34),Z2691,Z3876⟩,⟨(R u18 Z974 18),(R u34 Z1912 34),Z2994,Z3960⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4081,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1230 u96 96),(R Z2196 u59 59),Z3465⟩,⟨Z513,(R u32 Z1411 32),(R (R u112 (R (R Z2486 u104 104) u111 111) 112) u128 128),Z3739⟩,⟨(R u32 Z789 32),Z1765,Z2756,(R Z3902 u29 29)⟩,⟨Z1027,(R Z1979 u55 55),Z3112,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z309,Z4111,Z309,Z309⟩,Z1286,Z2243,Z3540⟩,⟨(R (R Z559 u76 76) u79 79),(R Z1494 u95 95),Z2594,Z3799⟩,⟨(R u82 Z902 82),(R Z1796 u97 97),Z2875,(R Z3922 u76 76)⟩,⟨(R u18 Z1089 18),Z2030,Z3195,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4031,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1155 u55 55),Z2103,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z384,Z4141,Z384,Z384⟩,Z1343,(R u125 Z2319 125),Z3620⟩,⟨Z663,(R u63 Z1573 63),Z2656,Z3854⟩,⟨Z950,Z1872,Z2958,(R Z3945 u29 29)⟩⟩,⟨⟨⟨Z194,(R Z4051 u29 29),Z194,Z194⟩,(R u32 Z1197 32),(R u98 Z2160 98),Z3385⟩,⟨⟨(R u65 Z441 65),Z4157,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1392 u95 95) u123 123),Z2375,Z3691⟩,⟨Z747,(R u98 Z1735 98),Z2697,Z3882⟩,⟨(R u18 Z985 18),(R u98 Z1936 98),Z3007,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z244,(R Z4093 u117 117),Z244,Z244⟩,Z1245,Z2211,Z3491⟩,⟨Z519,Z1429,Z2511,Z3765⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1770,Z2767,Z3910⟩,⟨Z1051,Z1997,(R (R Z3119 u123 123) u128 128),Z3984⟩⟩,⟨⟨⟨Z317,Z4116,Z317,Z317⟩,(R u18 Z1297 18),(R u112 Z2255 112),Z3559⟩,⟨Z575,(R u32 Z1514 32),Z2610,Z3806⟩,⟨(R u82 Z909 82),(R u34 Z1802 34),(R Z2884 u55 55),(R Z3928 u76 76)⟩,⟨(R u82 Z1108 82),Z2065,(R Z3200 u61 61),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4015,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1120 82),Z2077,Z3220⟩,⟨⟨Z330,Z4121,Z330,Z330⟩,(R u82 Z1316 82),Z2276,Z3577⟩,⟨Z620,Z1534,Z2630,Z3826⟩,⟨Z917,(R u98 Z1828 98),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1176 u95 95),(R Z2115 u97 97),Z3321⟩,⟨⟨(R Z403 u104 104),Z4146,(R Z403 u104 104),(R Z403 u104 104)⟩,(R Z1364 u59 59),Z2339,Z3641⟩,⟨Z694,(R u32 Z1628 32),Z2673,Z3862⟩,⟨Z962,(R (R Z1899 u97 97) u117 117),Z2969,Z3953⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4058 u29 29),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1212,Z2175,Z3445⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1399 32),(R u63 Z2399 63),Z3719⟩,⟨Z778,(R u98 Z1742 98),Z2719,(R Z3895 u76 76)⟩,⟨(R u82 Z1007 82),(R u98 Z1950 98),Z3071,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z287,Z4103,Z287,Z287⟩,Z1264,Z2223,Z3500⟩,⟨Z529,(R (R Z1446 u76 76) u96 96),(R u34 (R u18 Z2557 18) 34),Z3787⟩,⟨(R u82 (R u65 Z859 65) 82),Z1781,Z2794,Z3915⟩,⟨(R Z1074 u117 117),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3154 125) 127),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4023,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1130,Z2088,(R u63 Z3236 63)⟩,⟨⟨Z342,Z4126,Z342,Z342⟩,(R u82 Z1328 82),(R Z2297 u61 61),Z3613⟩,⟨(R Z639 u29 29),(R Z1548 u96 96),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨Z936,(R u98 Z1841 98),Z2922,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4043,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2126 34),Z3327⟩,⟨⟨(R u1 Z420 1),Z4150,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1370,(R u112 Z2359 112),Z3651⟩,⟨Z721,(R u32 Z1632 32),Z2681,Z3873⟩,⟨Z967,(R u34 Z1906 34),Z2989,Z3957⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4062 u29 29),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1224,(R Z2191 u59 59),Z3462⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4166,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1404,(R (R u112 (R (R Z2482 u104 104) u111 111) 112) u128 128),Z3733⟩,⟨(R u32 Z783 32),Z1754,(R (R Z2726 u55 55) u61 61),Z3899⟩,⟨(R u82 Z1011 82),Z1965,(R Z3094 u59 59),(R (R Z3976 u79 79) u117 117)⟩⟩,⟨⟨⟨Z302,Z4108,Z302,Z302⟩,Z1274,Z2232,Z3524⟩,⟨Z536,(R u125 Z1491 125),(R u98 (R u82 Z2583 82) 98),Z3793⟩,⟨(R u18 Z890 18),Z1792,Z2859,(R (R Z3919 u76 76) u79 79)⟩,⟨(R u18 Z1082 18),Z2018,(R u125 (R Z3175 u117 117) 125),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4028,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1151 u55 55),Z2094,(R u63 Z3266 63)⟩,⟨⟨Z353,Z4130,Z353,Z353⟩,(R u82 Z1334 82),Z2307,Z3617⟩,⟨Z652,(R u63 (R u32 Z1563 32) 63),Z2653,Z3847⟩,⟨Z941,Z1860,(R (R Z2938 u59 59) u61 61),Z3942⟩⟩,⟨⟨⟨Z139,Z4047,Z139,Z139⟩,(R u32 Z1190 32),(R u98 Z2151 98),Z3337⟩,⟨⟨(R u1 Z426 1),Z4154,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2370 112),Z3684⟩,⟨Z729,(R u34 (R u1 Z1669 1) 34),Z2692,Z3879⟩,⟨(R u18 Z981 18),(R u34 Z1916 34),Z2995,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4083,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1234 u96 96),Z2198,Z3467⟩,⟨Z516,(R u32 Z1412 32),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3741⟩,⟨(R u32 Z791 32),Z1766,Z2757,Z3906⟩,⟨Z1039,(R Z1982 u55 55),Z3113,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z310,Z4112,Z310,Z310⟩,Z1288,(R u112 Z2250 112),Z3542⟩,⟨(R (R Z560 u76 76) u79 79),Z1500,Z2597,Z3800⟩,⟨(R u82 Z903 82),Z1799,(R Z2880 u55 55),(R Z3923 u76 76)⟩,⟨(R u18 Z1094 18),(R Z2032 u48 48),Z3196,(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4032,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,Z2106,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨Z387,Z4142,Z387,Z387⟩,Z1344,(R Z2324 u111 111),Z3632⟩,⟨Z664,(R u32 Z1611 32),Z2664,Z3858⟩,⟨Z951,Z1877,(R Z2962 u123 123),Z3947⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4053 u29 29),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u32 Z1199 32),(R u98 Z2161 98),Z3424⟩,⟨⟨(R u65 Z443 65),(R Z4158 u117 117),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1393 u95 95) u123 123),Z2380,Z3704⟩,⟨Z748,(R u98 Z1736 98),Z2699,Z3883⟩,⟨(R u82 Z997 82),(R u98 Z1937 98),Z3012,(R (R Z3965 u29 29) u79 79)⟩⟩,⟨⟨⟨Z275,Z4095,Z275,Z275⟩,Z1251,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨Z522,(R (R Z1441 u76 76) u96 96),Z2512,Z3773⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,Z2768,Z3911⟩,⟨Z1052,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z3120 u123 123) u128 128),(R Z3985 u29 29)⟩⟩,⟨⟨⟨Z318,Z4117,Z318,Z318⟩,(R u18 Z1299 18),Z2257,Z3560⟩,⟨Z588,(R u32 Z1515 32),(R (R Z2615 u55 55) u59 59),Z3810⟩,⟨(R u82 Z910 82),(R u34 Z1810 34),Z2898,(R Z3929 u76 76)⟩,⟨(R u82 Z1109 82),Z2067,(R Z3201 u61 61),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1121 82),Z2080,Z3222⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,(R u82 Z1319 82),Z2281,Z3578⟩,⟨Z622,Z1535,(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨Z924,(R u98 Z1829 98),(R (R Z2911 u104 104) u128 128),(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3323⟩,⟨⟨Z406,Z4147,Z406,Z406⟩,(R Z1366 u59 59),(R u112 Z2356 112),Z3642⟩,⟨Z695,(R u32 Z1629 32),Z2678,Z3864⟩,⟨Z963,(R (R Z1901 u97 97) u117 117),Z2971,Z3954⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4059 u29 29),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1214,Z2179,Z3447⟩,⟨⟨(R u65 Z452 65),Z4163,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u32 Z1400 32),(R u63 Z2401 63),Z3721⟩,⟨Z779,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2721 u55 55) u61 61),Z3896⟩,⟨(R u82 Z1008 82),(R Z1955 u104 104),Z3091,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4104,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1265,Z2226,Z3505⟩,⟨Z530,(R u125 Z1480 125),(R u34 (R u18 Z2560 18) 34),Z3789⟩,⟨(R u82 (R u65 Z862 65) 82),Z1789,Z2795,Z3916⟩,⟨Z1076,Z2014,(R u127 (R u125 Z3162 125) 127),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4024,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1132,Z2089,(R u63 Z3246 63)⟩,⟨⟨Z345,Z4127,Z345,Z345⟩,(R u82 Z1329 82),(R Z2299 u61 61),Z3614⟩,⟨(R Z643 u29 29),(R Z1552 u96 96),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨Z937,(R Z1850 u104 104),(R (R Z2933 u59 59) u61 61),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4044,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1182,(R u34 Z2134 34),Z3328⟩,⟨⟨(R u1 Z421 1),Z4151,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1375,(R u112 Z2367 112),Z3665⟩,⟨Z722,(R u34 (R u1 Z1663 1) 34),Z2682,Z3874⟩,⟨Z970,(R u34 Z1910 34),Z2991,Z3958⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4063 u29 29),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1227,(R Z2193 u59 59),Z3463⟩,⟨⟨(R (R Z511 u66 66) u76 76),Z4167,(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,(R u32 Z1406 32),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3735⟩,⟨(R u32 Z785 32),Z1763,Z2753,Z3900⟩,⟨(R u82 Z1012 82),Z1969,(R Z3096 u59 59),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z305,(R Z4109 u117 117),Z305,Z305⟩,Z1277,Z2233,Z3525⟩,⟨Z554,(R u125 Z1492 125),(R u98 (R u82 Z2586 82) 98),Z3794⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1794 u97 97),Z2871,(R Z3920 u76 76)⟩,⟨(R u18 Z1083 18),Z2021,Z3177,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4029 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1153 u55 55),Z2100,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z362,Z4131,Z362,Z362⟩,Z1337,(R u125 Z2308 125),Z3618⟩,⟨Z653,(R u63 Z1571 63),Z2654,Z3848⟩,⟨Z948,Z1866,(R u125 Z2943 125),Z3943⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4048,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u32 Z1191 32),(R u98 Z2154 98),Z3339⟩,⟨⟨(R u65 Z434 65),Z4155,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1390 u95 95) u123 123),(R u112 Z2371 112),Z3686⟩,⟨Z735,(R u34 Z1723 34),Z2694,Z3880⟩,⟨(R u18 Z982 18),(R u34 Z1917 34),Z3003,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4088,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1235,Z2200,Z3488⟩,⟨Z517,(R u32 Z1413 32),Z2488,Z3756⟩,⟨(R u32 Z794 32),Z1768,Z2761,Z3907⟩,⟨(R Z1044 u29 29),(R Z1983 u55 55),Z3117,Z3982⟩⟩,⟨⟨⟨Z314,Z4113,Z314,Z314⟩,(R u18 Z1290 18),Z2252,Z3543⟩,⟨(R (R Z561 u76 76) u79 79),(R u32 Z1512 32),Z2598,Z3801⟩,⟨(R u82 Z906 82),(R u34 Z1800 34),(R Z2881 u55 55),(R (R Z3924 u29 29) u76 76)⟩,⟨(R u82 Z1103 82),(R Z2033 u48 48),(R Z3198 u61 61),(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4033,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1158,(R Z2111 u97 97),Z3317⟩,⟨⟨Z393,(R Z4143 u117 117),Z393,Z393⟩,Z1349,Z2329,Z3633⟩,⟨(R Z666 u79 79),(R u32 Z1617 32),Z2665,Z3859⟩,⟨Z952,Z1880,Z2965,Z3949⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4054 u29 29),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u32 Z1200 32),Z2170,Z3432⟩,⟨⟨(R u65 Z446 65),(R Z4159 u117 117),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1394,(R u63 Z2394 63),Z3706⟩,⟨Z749,(R u98 Z1737 98),Z2706,Z3884⟩,⟨(R u82 Z998 82),(R u98 Z1938 98),Z3015,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z276,Z4097,Z276,Z276⟩,(R Z1256 u29 29),(R (R Z2219 u111 111) u123 123),Z3495⟩,⟨Z524,(R (R Z1443 u76 76) u96 96),(R (R Z2537 u97 97) u117 117),Z3774⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2776,Z3912⟩,⟨Z1063,(R (R Z2006 u104 104) u111 111),(R (R Z3122 u123 123) u128 128),(R Z3986 u29 29)⟩⟩,⟨⟨⟨Z320,Z4118,Z320,Z320⟩,(R u18 Z1303 18),(R u112 Z2261 112),Z3561⟩,⟨Z590,(R u32 Z1516 32),(R (R Z2616 u55 55) u59 59),Z3813⟩,⟨(R u82 Z912 82),(R u34 Z1811 34),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z3930 u76 76)⟩,⟨(R u82 Z1113 82),Z2070,(R u125 Z3208 125),Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
