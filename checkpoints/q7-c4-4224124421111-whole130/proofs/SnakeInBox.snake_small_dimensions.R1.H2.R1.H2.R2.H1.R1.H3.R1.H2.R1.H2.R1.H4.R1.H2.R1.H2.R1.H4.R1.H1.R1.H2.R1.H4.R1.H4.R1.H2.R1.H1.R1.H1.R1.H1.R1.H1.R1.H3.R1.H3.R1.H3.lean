import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2400873 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 13825064995) (lf 548871) (lf 548871)) (lf 58827026554891) (lf 13490512009) (lf 13724918087123332661300)) (node (node (lf 647175) (lf 12885639232) (lf 647175) (lf 647175)) (lf 106114751733905) (lf 63228026200147) (lf 3473695)) (node (node (lf 101715094462601) (lf 15435972710) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023607) (lf 16711884953) (lf 3408215)) (node (lf 864779649611399312) (lf 106115557171377) (lf 62129454243881) (lf 9663963152))) (node (node (node (lf 319495) (lf 16643981347) (lf 319495) (lf 319495)) (lf 7315267629) (lf 927853687049044106) (lf 13872528070709319761976)) (node (node (lf 3422773267) (lf 1597541) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 14832804051) (lf 3408175)) (node (lf 3959644171) (lf 136901614297257) (lf 1810589) (lf 3309923)) (node (lf 1482925) (lf 1728707) (lf 8855486620552901755048) (lf 136349106503696))) (node (node (node (lf 92919001391241) (lf 136351119769646) (lf 92919001391241) (lf 92919001391241)) (lf 1360113478899417126) (lf 15906611405) (lf 16443613405)) (node (node (lf 954862087519248530) (lf 126457662455886) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074901) (lf 12617996333166656897046) (lf 3359035)) (node (lf 8117414157133615939732) (lf 1414163272303001642) (lf 14497218720) (lf 3244397)) (node (lf 127005875314855) (lf 56630687899719) (lf 132507057627309) (lf 10201415704))) (node (node (node (lf 11476885643) (lf 548922) (lf 11476885643) (lf 11476885643)) (lf 35737416572945) (lf 14027448525) (lf 3350935)) (node (node (lf 118207768879251) (lf 868442) (lf 118207768879251) (lf 118207768879251)) (lf 30239992635415) (lf 48934106505241) (lf 3260741)) (node (lf 4362346521) (lf 12953559213) (lf 2007269) (lf 3375481)) (node (lf 7046897705) (lf 127007486173319) (lf 132506789224625) (lf 126454307012636)))) (node (node (node (node (lf 1204359) (lf 737315) (lf 1204359) (lf 1204359)) (lf 90068884532266470469812234) (lf 15638143177) (lf 1117027413064843444)) (node (node (lf 114910844690577) (lf 12885770304) (lf 114910844690577) (lf 114910844690577)) (lf 7084346957107568115856) (lf 63228026183699) (lf 3195173)) (node (node (lf 7969714099905612644488) (lf 16643981418) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953542169) (lf 12765570287955625001034) (lf 3539287)) (node (lf 811043) (lf 106115490054320) (lf 66528037642281) (lf 9664151568))) (node (node (node (lf 4765048839) (lf 105564793733166) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 6241755211) (lf 136904835801273)) (node (node (lf 10403094675) (lf 868419) (lf 10403094675) (lf 10403094675)) (lf 92487031301390908245950482) (lf 16443449557) (lf 3211569)) (node (lf 50031738707979) (lf 136901614280857) (lf 6376087631) (lf 3457383)) (node (lf 1368103) (lf 1679555) (lf 59930564976683) (lf 95667712540696))) (node (node (node (lf 900812294115631238) (lf 13087719478) (lf 900812294115631238) (lf 900812294115631238)) (lf 96768768688294) (lf 5302214727) (lf 134156258083004)) (node (node (lf 1677910023) (lf 136353267253326) (lf 1677910023) (lf 1677910023)) (lf 12148170901) (lf 119311441748119) (lf 3506491)) (node (lf 2214813719) (lf 1548349) (lf 106993846205060452603936802) (lf 3457393)) (node (lf 127005875298439) (lf 56630151012359) (lf 70926084186217) (lf 10469269532))) (node (node (node (lf 86321394720907) (lf 737338) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783085) (lf 16174948559) (lf 3547567)) (node (node (lf 118209782145171) (lf 15435874405) (lf 118209782145171) (lf 118209782145171)) (lf 1396146124410372118) (lf 14564384981) (lf 3211591)) (node (lf 35736342732817) (lf 864795044384964764) (lf 1612345848116068390) (lf 3187075)) (node (lf 12416589993) (lf 8486466154191170060422) (lf 132506722107568) (lf 136349911810076)))) (node (node (node (node (lf 1335435) (lf 15435874339) (lf 1335435) (lf 1335435)) (lf 95668988559498) (lf 1663051) (lf 66528306077753)) (node (node (lf 936845490254913676) (lf 13825065027) (lf 936845490254913676) (lf 936845490254913676)) (lf 8855301943827497287824) (lf 963886882651390098) (lf 3326245)) (node (lf 7969822190145161560200) (lf 66524816023577) (lf 1810525) (lf 3490139)) (node (lf 1859747) (lf 869298094524989600) (lf 132506789404873) (lf 117657408552976))) (node (node (node (lf 13355901063) (lf 117659421818926) (lf 13355901063) (lf 13355901063)) (lf 12684992653) (lf 7315628109) (lf 136904768684216)) (node (node (lf 12013756563) (lf 933955) (lf 12013756563) (lf 12013756563)) (lf 98968060313746) (lf 16443416725) (lf 3309875)) (node (lf 1286173) (lf 136901614182553) (lf 778319) (lf 3309929)) (node (lf 30239724199943) (lf 1876169) (lf 1630362445917274154) (lf 10201096216))) (node (node (node (lf 221195) (lf 12214640694) (lf 221195) (lf 221195)) (lf 1450033) (lf 114363102478534) (lf 8658034753)) (node (node (lf 47832447000599) (lf 126458199326806) (lf 47832447000599) (lf 47832447000599)) (lf 16443187381) (lf 972895731106496662) (lf 3375425)) (node (lf 6375563287) (lf 33539064504349) (lf 125359560868002) (lf 3424627)) (node (lf 8486322021408760414342) (lf 98531217821735768159698950) (lf 13577380161132188991568) (lf 10469457948))) (node (node (node (lf 139275) (lf 868410) (lf 139275) (lf 139275)) (lf 97318524493969) (lf 14027432081) (lf 3375385)) (node (node (lf 963870386017198226) (lf 16107044965) (lf 963870386017198226) (lf 963870386017198226)) (lf 101167352135846) (lf 14564384921) (lf 3408207)) (node (lf 10805813401) (lf 70922862567481) (lf 127558852821158) (lf 3383707)) (node (lf 15637881001) (lf 5973286983) (lf 1666395641519816786) (lf 12215148598)))) (node (node (node (node (lf 873787397950750854) (lf 16107044899) (lf 873787397950750854) (lf 873787397950750854)) (lf 3020251149) (lf 58829979607051) (lf 66527500640313)) (node (node (lf 3422724115) (lf 737347) (lf 3422724115) (lf 3422724115)) (lf 63225610018867) (lf 7852433491) (lf 3162411)) (node (lf 6107144219) (lf 136901614297269) (lf 1810645) (lf 3318163)) (node (lf 1482915) (lf 680003) (lf 136905372803273) (lf 126453501706256))) (node (node (node (lf 22541666230281) (lf 126455514972206) (lf 22541666230281) (lf 22541666230281)) (lf 26941189349415) (lf 13758980237) (lf 2007229)) (node (node (lf 46731190542357) (lf 117661569302606) (lf 46731190542357) (lf 46731190542357)) (lf 3557187605) (lf 48934106587159) (lf 3473719)) (node (lf 103914386186381) (lf 9150449853405299277976) (lf 14564335777) (lf 3441003)) (node (lf 88859811084653856798556166) (lf 1026937276964864194) (lf 62129722712109) (lf 10201284632))) (node (node (node (lf 5033517067) (lf 131953610063926) (lf 5033517067) (lf 5033517067)) (lf 62126769446959) (lf 13893189830) (lf 3195139)) (node (node (lf 3691175943) (lf 136353804124246) (lf 3691175943) (lf 3691175943)) (lf 1499191) (lf 118211594469526) (lf 3547567)) (node (lf 2214830105) (lf 11658617006051033448476) (lf 958565) (lf 3277173)) (node (lf 7046766631) (lf 127008023060679) (lf 13577380161131920359472) (lf 117658213859356))) (node (node (node (lf 5301985297) (lf 12885450816) (lf 5301985297) (lf 5301985297)) (lf 132503030849681) (lf 8855378520966094717072) (lf 3522845)) (node (node (lf 84628054252200188107210772) (lf 16643981413) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1515577) (lf 14564368537) (lf 3539279)) (node (lf 106113677861009) (lf 11806492703664571351088) (lf 127008761233574) (lf 3506559)) (node (lf 32438747504683) (lf 99135754527527676485877768) (lf 2007157) (lf 12886237248))))) (node (node (node (node (node (lf 548883) (lf 13825761358) (lf 548883) (lf 548883)) (lf 58827831861259) (lf 14564335817) (lf 16712114389)) (node (node (lf 647215) (lf 12885729344) (lf 647215) (lf 647215)) (lf 132504104607913) (lf 63227623530515) (lf 3490079)) (node (node (lf 119309428007061) (lf 136354877866086) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 136903761928345) (lf 3424599)) (node (lf 319523) (lf 106115557171361) (lf 66527500755017) (lf 10939924496))) (node (node (node (lf 581639) (lf 16644333688) (lf 581639) (lf 581639)) (lf 7315365933) (lf 112163810721930) (lf 136905641238745)) (node (node (lf 5570256915) (lf 1876163) (lf 5570256915) (lf 5570256915)) (lf 63225610002451) (lf 16443416787) (lf 3440943)) (node (lf 6107127819) (lf 136901614297241) (lf 14832803997) (lf 3359079)) (node (lf 1876141) (lf 1859779) (lf 9150634525732254580904) (lf 85772107743256))) (node (node (node (lf 110511187435657) (lf 12214288438) (lf 110511187435657) (lf 110511187435657)) (lf 97318524510375) (lf 15906480269) (lf 16443613373)) (node (node (lf 1237015) (lf 13825294414) (lf 1237015) (lf 1237015)) (lf 7852236853) (lf 12617996333166656798742) (lf 3391803)) (node (lf 8117414157133615939724) (lf 1414163272303001626) (lf 120960776274080) (lf 3342701)) (node (lf 100617059360903) (lf 47833655336967) (lf 15906480301) (lf 131951596797976))) (node (node (node (lf 13624369291) (lf 1597498) (lf 13624369291) (lf 13624369291)) (lf 62126769446953) (lf 132505178595533) (lf 3449251)) (node (node (lf 100615582834823) (lf 16107044954) (lf 100615582834823) (lf 100615582834823)) (lf 1396146674501828646) (lf 66526426882073) (lf 3293509)) (node (lf 4362346513) (lf 12953559197) (lf 1892455) (lf 3424633)) (node (lf 11879653543) (lf 127008023044231) (lf 132506990739664) (lf 10469851164)))) (node (node (node (node (lf 1335431) (lf 1335386) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 14564270217) (lf 2039929)) (node (node (lf 792721505079361672) (lf 131954281152576) (lf 792721505079361672) (lf 792721505079361672)) (lf 8855301943827497320616) (lf 102157552558725185994768402) (lf 3227941)) (node (node (lf 7969822190145161576596) (lf 16107061360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524816023605) (lf 12765570287955625000986) (lf 3391835)) (node (lf 1368227) (lf 106115490054304) (lf 108807751456828358694338600) (lf 105562780467216))) (node (node (node (lf 10134560903) (lf 11677491246) (lf 10134560903) (lf 10134560903)) (lf 12685025453) (lf 7315497035) (lf 136905574121688)) (node (node (lf 12013707411) (lf 1597546) (lf 12013707411) (lf 12013707411)) (lf 92487031319405306755432466) (lf 14564368533) (lf 3162419)) (node (lf 10470252690) (lf 106115288604825) (lf 778331) (lf 3506535)) (node (lf 30239724216359) (lf 1745091) (lf 58830516477995) (lf 100065759117336))) (node (node (node (lf 900812294652502150) (lf 113261912113206) (lf 900812294652502150) (lf 900812294652502150)) (lf 11812593834) (lf 12322848423588720623686) (lf 1056863)) (node (node (lf 3691192343) (lf 14362034262) (lf 3691192343) (lf 3691192343)) (lf 16443154611) (lf 119311441649815) (lf 3522875)) (node (lf 270363) (lf 35738222026805) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 6715398561535624495238) (lf 56630687883271) (lf 62129722695761) (lf 10940022812))) (node (node (node (lf 95118293082253) (lf 827450) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526737) (lf 14027448465) (lf 3383707)) (node (node (lf 118209782145159) (lf 15436914790) (lf 118209782145159) (lf 118209782145159)) (lf 101717107859607) (lf 136903762043093) (lf 3342663)) (node (lf 35736342700049) (lf 1581121) (lf 1612345298024710182) (lf 3219847)) (node (lf 11879653513) (lf 8486466157489704943750) (lf 1085497268139327664) (lf 11677319203)))) (node (node (node (node (lf 1597579) (lf 15436374118) (lf 1597579) (lf 1597579)) (lf 1417261) (lf 50033081294923) (lf 66528305946681)) (node (node (lf 936845490254913672) (lf 13826023502) (lf 936845490254913672) (lf 936845490254913672)) (lf 8855301943827363070096) (lf 116562394103954) (lf 3162407)) (node (lf 1269787) (lf 66524279021593) (lf 51133398294557) (lf 3539291)) (node (lf 10773348927599370633250) (lf 1597507) (lf 132506789404841) (lf 9664413712))) (node (node (node (lf 13356032135) (lf 11677679662) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 14027432139) (lf 1121530463204868280)) (node (node (lf 14161436819) (lf 1597554) (lf 14161436819) (lf 14161436819)) (lf 1482805) (lf 9003002018649834406036) (lf 3359031)) (node (lf 51131384602653) (lf 7084382990303170461848) (lf 14832836817) (lf 3342697)) (node (lf 56628540203047) (lf 1745101) (lf 1630361895557480490) (lf 13087473688))) (node (node (node (lf 352267) (lf 15369420854) (lf 352267) (lf 352267)) (lf 35737416622125) (lf 114363102478534) (lf 8657969217)) (node (node (lf 3691175955) (lf 14362165334) (lf 3691175955) (lf 3691175955)) (lf 12685058197) (lf 118761685926038) (lf 3440961)) (node (lf 778267) (lf 33539064438813) (lf 827491) (lf 3506547)) (node (lf 1384489) (lf 118211393167559) (lf 13577380161132188991536) (lf 105563585773596))) (node (node (node (lf 139271) (lf 16107044922) (lf 139271) (lf 139271)) (lf 132503030849705) (lf 16174948553) (lf 3424537)) (node (node (lf 963870386017198214) (lf 16108003440) (lf 963870386017198214) (lf 963870386017198214)) (lf 101167352135830) (lf 136903762043081) (lf 3440975)) (node (lf 106113677893777) (lf 70922862534705) (lf 1044962122311188646) (lf 3408255)) (node (lf 15637749897) (lf 7047028807) (lf 1666395641519816754) (lf 475171)))) (node (node (node (node (lf 1105927) (lf 16107462768) (lf 1105927) (lf 1105927)) (lf 7315234859) (lf 99740291179273090748661770) (lf 13872528070710125199448)) (node (node (lf 1812127763) (lf 1597530) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 7852466261) (lf 3244331)) (node (lf 50031738724379) (lf 106115288719529) (lf 14832803997) (lf 3514795)) (node (lf 1417385) (lf 811075) (lf 136905372803241) (lf 9664544784))) (node (node (node (lf 40133852274697) (lf 11677810734) (lf 40133852274697) (lf 40133852274697)) (lf 3288719403) (lf 14832771277) (lf 1941725)) (node (node (lf 99516339658901) (lf 13825163342) (lf 99516339658901) (lf 99516339658901)) (lf 7852171315) (lf 48934106488855) (lf 3506487)) (node (lf 121506572230797) (lf 33539064487979) (lf 14765719760) (lf 3457387)) (node (lf 88859811120682653817520134) (lf 1630279) (lf 13429734148748914294828) (lf 10201374744))) (node (node (node (lf 10403029131) (lf 12214747190) (lf 10403029131) (lf 10403029131)) (lf 62125695688721) (lf 1712209) (lf 3260675)) (node (node (lf 5838659591) (lf 827482) (lf 5838659591) (lf 5838659591)) (lf 31339772796967) (lf 1777753) (lf 3178821)) (node (lf 2214830097) (lf 106115557138589) (lf 1876195) (lf 3309941)) (node (lf 3825606697) (lf 118210990497927) (lf 132507057856721) (lf 10469720092))) (node (node (node (lf 385035) (lf 13087801408) (lf 385035) (lf 385035)) (lf 106114751766673) (lf 1728595) (lf 3359007)) (node (node (lf 84628054252200188107210760) (lf 16644874360) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953558581) (lf 136903762026649) (lf 3162451)) (node (lf 10805780625) (lf 11806492703664571351072) (lf 1908841) (lf 3539327)) (node (lf 58827026571307) (lf 14027399367) (lf 66528306159701) (lf 548899))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14362001443) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90067113590792198824411146) (lf 15638077641) (lf 16712114357)) (node (node (lf 114908697043081) (lf 15369502784) (lf 114908697043081) (lf 114908697043081)) (lf 132503030800529) (lf 63228026216531) (lf 3522847)) (node (node (lf 119309428007049) (lf 16107044970) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136297) (lf 9150562459341049888920) (lf 3473751)) (node (lf 352291) (lf 106115557105825) (lf 66527500754985) (lf 95667175669776))) (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (lf 11879686315) (lf 1679437) (lf 136905641238713)) (node (node (lf 82814444134824463330082835) (lf 15435874371) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 63225878437907) (lf 14295916693) (lf 3457327)) (node (lf 6107389979) (lf 106115288703129) (lf 14832738461) (lf 3408231)) (node (lf 1876149) (lf 11953940565911115726914) (lf 9150666052578913616040) (lf 10200834072))) (node (node (node (lf 110512261243017) (lf 105565330604086) (lf 110512261243017) (lf 110512261243017)) (lf 96768768688294) (lf 8707854109071898132620) (lf 16443482301)) (node (node (lf 1677910035) (lf 131955220676686) (lf 1677910035) (lf 1677910035)) (lf 12416622771) (lf 12617996332616565440534) (lf 3440955)) (node (lf 8117414155484147122316) (lf 1414163272302936090) (lf 1859683) (lf 3285391)) (node (lf 127005875364007) (lf 56630687948871) (lf 1080994217999302828) (lf 10201481240))) (node (node (node (lf 13624500363) (lf 13825065018) (lf 13624500363) (lf 13624500363)) (lf 62126769446929) (lf 14027448521) (lf 3482023)) (node (node (lf 118207768879239) (lf 933978) (lf 118207768879239) (lf 118207768879239)) (lf 1396146674501828630) (lf 66526426865689) (lf 3342661)) (node (lf 18143888220177) (lf 12685058205) (lf 1612345848116297798) (lf 3449251)) (node (lf 12416524455) (lf 7896134315035445444742) (lf 132506990739632) (lf 131951865233436)))) (node (node (node (node (lf 1597575) (lf 1876003) (lf 1597575) (lf 1597575)) (lf 95669055742114) (lf 15638012041) (lf 70926621122665)) (node (node (lf 936836693155217544) (lf 12885835840) (lf 936836693155217544) (lf 936836693155217544)) (lf 8855234388183685070992) (lf 118211795902611) (lf 3260709)) (node (node (lf 7969822186296669536392) (lf 136355548954736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953443865) (lf 12765570287955624935450) (lf 3440987)) (node (lf 1400995) (lf 106115489988768) (lf 108807751488355205353373736) (lf 13087408144))) (node (node (node (lf 13355786375) (lf 13087653934) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 6241787981) (lf 136905574121656)) (node (node (lf 12013723795) (lf 16107044931) (lf 12013723795) (lf 12013723795)) (lf 100617462112403) (lf 16443482325) (lf 3195187)) (node (lf 10470252682) (lf 136902151184553) (lf 6376054863) (lf 3539303)) (node (lf 56628003282983) (lf 1679561) (lf 1630362445917470794) (lf 10201022488))) (node (node (node (lf 1138699) (lf 117659958689846) (lf 1138699) (lf 1138699)) (lf 11812593830) (lf 114912858300615) (lf 25636634718)) (node (node (lf 5838675991) (lf 14362124374) (lf 5838675991) (lf 5838675991)) (lf 12685090997) (lf 118211661586583) (lf 3277117)) (node (lf 270359) (lf 35738222026797) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 8486322024707362447522) (lf 98530627489893313900199942) (lf 62129722695729) (lf 95667980976156))) (node (node (node (lf 918828891648401546) (lf 1876026) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849709) (lf 132505178595473) (lf 3424531)) (node (node (lf 819738705199775878) (lf 868453) (lf 819738705199775878) (lf 819738705199775878)) (lf 100617327796375) (lf 14564384969) (lf 3424585)) (node (lf 88521223381137) (lf 35738222010417) (lf 128108608413863) (lf 3416479)) (node (lf 15637815465) (lf 1646665) (lf 64329148424243) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 868387) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 58829979639883) (lf 70926621024345)) (node (node (lf 7674638256168252833928) (lf 14362001475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 1744981) (lf 3211559)) (node (lf 1946378259) (lf 94300641436780481642561560) (lf 51133398229021) (lf 3178845)) (node (lf 1384611) (lf 581699) (lf 136904835915977) (lf 9664503824))) (node (node (node (lf 891803995751907463) (lf 11677769774) (lf 891803995751907463) (lf 891803995751907463)) (lf 15906218125) (lf 14832738507) (lf 2007277)) (node (node (lf 7748434236364146507923) (lf 16643981379) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3825639475) (lf 1761367) (lf 3408183)) (node (lf 85837127663781805736280084) (lf 9150449853405433594024) (lf 14832836769) (lf 3359083)) (node (lf 56628003266567) (lf 1876173) (lf 1941613) (lf 113259898847256))) (node (node (node (lf 614411) (lf 126456051843126) (lf 614411) (lf 614411)) (lf 35737416622121) (lf 13960339658) (lf 3162371)) (node (node (lf 5838659603) (lf 131955757547606) (lf 5838659603) (lf 5838659603)) (lf 16443220149) (lf 972895731106496662) (lf 3473729)) (node (lf 1288081172622163990) (lf 35738221977629) (lf 860261) (lf 3539315)) (node (lf 3288670247) (lf 127007486189767) (lf 13577312604388730732592) (lf 13087506460))) (node (node (node (lf 385041) (lf 933946) (lf 385041) (lf 385041)) (lf 106114751783057) (lf 14027399313) (lf 3522841)) (node (node (lf 963870385950048390) (lf 933989) (lf 963870385950048390) (lf 963870385950048390)) (lf 101167352037526) (lf 136903762043033) (lf 3457359)) (node (lf 10805813393) (lf 70922862534689) (lf 1044962122311188646) (lf 3441023)) (node (lf 8560118009301034123400) (lf 5973352521) (lf 1666395641519685682) (lf 1335354)))) (node (node (node (node (lf 73735) (lf 933923) (lf 73735) (lf 73735)) (lf 4094042157) (lf 113813212455051) (lf 13872528070710125199416)) (node (node (lf 3422740499) (lf 827459) (lf 3422740499) (lf 3422740499)) (lf 63225475784723) (lf 7852499029) (lf 3309867)) (node (lf 3959644179) (lf 106115288719513) (lf 1810637) (lf 3162467)) (node (lf 1482921) (lf 1630403) (lf 136904835670185) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 131953073193006) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 15906513101) (lf 1941693)) (node (node (lf 117108525703317) (lf 13825253454) (lf 117108525703317) (lf 117108525703317)) (lf 4094107701) (lf 47834326425623) (lf 3522871)) (node (lf 121508719730837) (lf 33539064487963) (lf 14765719712) (lf 3539307)) (node (lf 100617059377319) (lf 47834058006599) (lf 16175177933) (lf 15369175064))) (node (node (node (lf 11476770955) (lf 136351656640566) (lf 11476770955) (lf 11476770955)) (lf 35737416605713) (lf 62127843434513) (lf 3293443)) (node (node (lf 5838921751) (lf 1876058) (lf 5838921751) (lf 5838921751)) (lf 31339772796951) (lf 66526426882133) (lf 3195205)) (node (lf 4362346525) (lf 12953559221) (lf 1908965) (lf 3342709)) (node (lf 3288670217) (lf 127008023109831) (lf 132507057856689) (lf 10469810204))) (node (node (node (lf 647179) (lf 113262583201856) (lf 647179) (lf 647179)) (lf 132504104607917) (lf 50033618231379) (lf 3408159)) (node (node (lf 101715631349911) (lf 15435907174) (lf 101715631349911) (lf 101715631349911)) (lf 35737953558569) (lf 16711885001) (lf 3277139)) (node (lf 12953329817) (lf 11806492703664571285536) (lf 66528037642343) (lf 83572547584016)) (node (lf 58827831877675) (lf 14564270279) (lf 66528306159669) (lf 1597475))))) (node (node (node (node (node (lf 1138823) (lf 14362632278) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 14027399305) (lf 16443416757)) (node (node (lf 114909770817677) (lf 126456722931776) (lf 114909770817677) (lf 114909770817677)) (lf 132504104607889) (lf 50033618214931) (lf 3178789)) (node (node (lf 6789122479188201341064) (lf 933994) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136281) (lf 51133398278219) (lf 3490135)) (node (lf 417827) (lf 106115288670369) (lf 66528037642313) (lf 100065222246416))) (node (node (node (lf 4764917767) (lf 11677417518) (lf 4764917767) (lf 4764917767)) (lf 12684992683) (lf 5436448843) (lf 136905641107641)) (node (node (lf 10134659219) (lf 15436636262) (lf 10134659219) (lf 10134659219)) (lf 92484965266054652776169490) (lf 14832836821) (lf 3522863)) (node (lf 50031738707987) (lf 136902151184565) (lf 6376087639) (lf 3424615)) (node (lf 1026919682631073954) (lf 1646787) (lf 59930565173291) (lf 10939990040))) (node (node (node (lf 756688309946753158) (lf 12214362166) (lf 756688309946753158) (lf 756688309946753158)) (lf 96768768688294) (lf 1695823) (lf 15906611389)) (node (node (lf 47830433718291) (lf 13825359950) (lf 47830433718291) (lf 47830433718291)) (lf 12685058227) (lf 119311441748167) (lf 3473723)) (node (lf 8117414157133615890572) (lf 1414162721943142426) (lf 63229100089443) (lf 3375473)) (node (lf 127005338427527) (lf 47834057990151) (lf 1974385) (lf 136349643374616))) (node (node (node (lf 909820593553113227) (lf 14362001466) (lf 909820593553113227) (lf 909820593553113227)) (lf 91882494582086001678942224) (lf 132505178595529) (lf 3514795)) (node (node (lf 118209782161559) (lf 16643981402) (lf 118209782161559) (lf 118209782161559)) (lf 1396146674501730326) (lf 66526426767385) (lf 3162439)) (node (lf 35736342732825) (lf 12684992669) (lf 1612345848116297766) (lf 3539321)) (node (lf 15637749927) (lf 8486430125394151096454) (lf 132506990543024) (lf 10469916700)))) (node (node (node (node (lf 1204363) (lf 1876131) (lf 1204363) (lf 1204363)) (lf 94569476931722) (lf 8560262142083443769480) (lf 66528306077785)) (node (node (lf 936845489248239752) (lf 136352327729216) (lf 936845489248239752) (lf 936845489248239752)) (lf 8855301943827497320592) (lf 117661972979906) (lf 3309861)) (node (node (lf 7969822190145161576584) (lf 16643981426) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023593) (lf 12765570287405265141786) (lf 3473755)) (node (lf 1466531) (lf 106115221553312) (lf 136905372803303) (lf 113259361976336))) (node (node (node (lf 11208417415) (lf 113261375242286) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 7315529805) (lf 136905573990584)) (node (node (lf 14161207443) (lf 16107724912) (lf 14161207443) (lf 14161207443)) (lf 100067639189666) (lf 14832803989) (lf 3277107)) (node (lf 10403070090) (lf 136902151184537) (lf 778327) (lf 3228009)) (node (lf 56628540153895) (lf 1745097) (lf 1630362445917470762) (lf 105563317338136))) (node (node (node (lf 106507) (lf 12214550582) (lf 106507) (lf 106507)) (lf 11745444006) (lf 114363102478534) (lf 8658034801)) (node (node (lf 47830433718279) (lf 15369683030) (lf 47830433718279) (lf 47830433718279)) (lf 12416622741) (lf 118761685926086) (lf 3350935)) (node (lf 221207) (lf 35738222026781) (lf 1035953273856082082) (lf 3391859)) (node (lf 8486285992611741450374) (lf 98531217785703672605851654) (lf 70926084153393) (lf 100066027552796))) (node (node (node (lf 918828892453707914) (lf 15435874362) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783081) (lf 16174948557) (lf 3490067)) (node (node (lf 963853893275631750) (lf 1876074) (lf 963853893275631750) (lf 963853893275631750)) (lf 828762948696850582) (lf 16711885015) (lf 3342667)) (node (lf 106113677893785) (lf 35738222010401) (lf 127558852821190) (lf 3359103)) (node (lf 12416524425) (lf 5436416071) (lf 63228563054643) (lf 12214255651)))) (node (node (node (node (lf 1597587) (lf 1335402) (lf 1597587) (lf 1597587)) (lf 4094009387) (lf 50033081278475) (lf 70926621024313)) (node (node (lf 1812111379) (lf 14362894422) (lf 1812111379) (lf 1812111379)) (lf 32439284441139) (lf 6241820755) (lf 3309863)) (node (lf 3959660571) (lf 106115288719541) (lf 1567303803253391388) (lf 3244381)) (node (lf 1417379) (lf 614467) (lf 136904835915945) (lf 15369109520))) (node (node (node (lf 13745036271623) (lf 15369355310) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 15906480331) (lf 2007261)) (node (node (lf 15944596496403) (lf 16644595832) (lf 15944596496403) (lf 15944596496403)) (lf 4094074931) (lf 48934106587207) (lf 3424567)) (node (lf 85837127663781805736280076) (lf 9150418326558640242840) (lf 14832771233) (lf 3391851)) (node (lf 88858040197222780681601030) (lf 1876181) (lf 62129722712141) (lf 117657945423896))) (node (node (node (lf 2885902347) (lf 12214681654) (lf 2885902347) (lf 2885902347)) (lf 35737416622097) (lf 13960339654) (lf 3187075)) (node (node (lf 47832446984211) (lf 14362230870) (lf 47832446984211) (lf 47832446984211)) (lf 9002857885867424759956) (lf 118761685827734) (lf 3522881)) (node (lf 1318945) (lf 35738221912093) (lf 893029) (lf 3178869)) (node (lf 3825541159) (lf 113812943986823) (lf 13577380161132188794928) (lf 113260167282716))) (node (node (node (lf 647185) (lf 16643981370) (lf 647185) (lf 647185)) (lf 132504104607919) (lf 16174948497) (lf 3490077)) (node (node (lf 1253401) (lf 1876082) (lf 1253401) (lf 1253401)) (lf 100617260679318) (lf 16711885013) (lf 3490127)) (node (lf 12953329821) (lf 11806208974138999439392) (lf 127558852591782) (lf 3473791)) (node (lf 1400875) (lf 7047094345) (lf 1666395090623021106) (lf 12885426211)))) (node (node (node (node (lf 188423) (lf 1335410) (lf 188423) (lf 188423)) (lf 3288702989) (lf 113263389532354) (lf 13872528070710125068344)) (node (node (lf 5570224147) (lf 1876035) (lf 5570224147) (lf 5570224147)) (lf 32439284424723) (lf 14564368595) (lf 3359023)) (node (lf 6107127827) (lf 136902151184567) (lf 14832738461) (lf 3260771)) (node (lf 1876137) (lf 1663171) (lf 9150666052579048063144) (lf 9664610320))) (node (node (node (lf 92918464454791) (lf 11677876270) (lf 92918464454791) (lf 92918464454791)) (lf 3154468903) (lf 14027432077) (lf 1810621)) (node (node (lf 954848893111279762) (lf 15369617486) (lf 954848893111279762) (lf 954848893111279762)) (lf 7852204085) (lf 12617996333166656897094) (lf 3211577)) (node (lf 8117288054694580748428) (lf 11584825526706189451290) (lf 14765654176) (lf 3178861)) (node (lf 127005338443943) (lf 56630151028807) (lf 16175177901) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 12885426234) (lf 13624254603) (lf 13624254603)) (lf 62126769446957) (lf 62127843385361) (lf 3326211)) (node (node (lf 47832446984199) (lf 15435874394) (lf 47832446984199) (lf 47832446984199)) (lf 31339772698647) (lf 66526426882121) (lf 3227973)) (node (lf 2214797329) (lf 106115557073053) (lf 1941733) (lf 3252619)) (node (lf 7046832169) (lf 118211393151111) (lf 132507057660081) (lf 15369207836))) (node (node (node (lf 385031) (lf 117660629778496) (lf 385031) (lf 385031)) (lf 132503030833297) (lf 63227757764691) (lf 3440927)) (node (node (lf 119307817394327) (lf 131956831289446) (lf 119307817394327) (lf 119307817394327)) (lf 35737953558553) (lf 14564270233) (lf 3359063)) (node (lf 12953329809) (lf 11806492703664302850080) (lf 62129454243913) (lf 85771570872336)) (node (lf 58827831894059) (lf 15638012103) (lf 13724904574675183108148) (lf 1597603))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x244612d82651051 0x24443c282590f15 0xe541cd85649223 0x60c0c485669227) (w 0x245e20183b8922b 0x246622c83fb08a9 0x1e6248dc9110bb1 0x1dc4391491d80ea)) (q (w 0x19ee3b8867a923f 0x1d9435149218da2 0x1b42492c7271247 0x4940aa49278ee2) (w 0x1b5e33486d69253 0x1b4c3b1c7650ec5 0x1a7a369c37f0c3a 0x15f430d469f8ee2))) (q (q (w 0x237c092886e9257 0x19ac3b7864c925b 0x24be3b887608cd7 0x1d82498c7710edd) (w 0x24ac2b28933923e 0x1dc436049358afa 0x1b8c38c868e8d83 0x1ca249bc3a50326)) (q (w 0x24ee2b589398cca 0x1934498c9310ec1 0x1aca49fc92b127b 0xeec22c492f925e) (w 0x250e0f385a49283 0x245a4a2c3df08b1 0x252622b89478866 0x1d1a4a5c43308ad)))) (q (q (q (w 0x253e3b7894d8ee2 0x1a124a8c64d0bb2 0x6cc12049538cd2 0x255e12c837e92ab) (w 0x1dea4acc7790c99 0x1a144adc64d0cd2 0x25761a787e48d0b 0x1f6a4afc3bb08ad)) (q (w 0xbca4b0c37b069e 0x252422c49638186 0x246e2be891a9293 0x1aaa4b2c46b08ad) (w 0x64c15486870ed2 0x1aae18082e28553 0x1c8a4b3c41d089d 0x92a391c5d1129a))) (q (q (w 0x1b04368496984da 0x1c5c3af86de92d7 0x7142b84717874a 0x25be234854092db) (w 0x25c644b88070031 0x18ca37ac74b0de9 0x158447d832f0a02 0xa0c1c749738aba)) (q (w 0x25de239854092eb 0x1ada37bc71b0ded 0x1db436146638cc6 0x624bcc67d0d87) (w 0x62405c89b1016 0x623fcc87b0ff2 0xee23fac8630fea 0x25ee28e851908ca))))) (q (q (q (q (w 0x19324bec53d0a82 0x118429f47758eea 0x13fc27c83b90a3a 0x256c35e497f92fa) (w 0x260628c83b892b7 0x25fc45d49838a3a 0x1a924c2c89b11ba 0x3c09546a58cca)) (q (w 0xb9c422412b825a 0x261e23083b8825b 0x22e24c4c88510fa 0x624c5c5310a5e) (w 0x1aca407c3b9101e 0x199c35d46b38ee2 0x263e34182e7131b 0x19fc381c7650e05))) (q (q (w 0x1bfa4c9c4c31323 0x19fa4cac7610ee2 0x1fc400c49978cc6 0x1d2c3bb47f19092) (w 0x1a9e33486a69333 0x92a4cdc7030de5 0x9a41c6499d8416 0x23624d0c361133f)) (q (w 0x268e43f884d0602 0x1a0a4d2c1c505ed 0x13d431746678cce 0x1bfe49386fe8d07) (w 0x64c35f876b0d11 0x269e19182f28d7f 0x2124429897f1095 0x26ae13481a69353)))) (q (q (q (w 0x201e4678807034d 0x1a424d6c6db0749 0x26aa330c1930cc2 0x63c17b469184de) (w 0xe8426c49ab8316 0x9dc1c449af873a 0x26ce36186b49363 0x9dc4dac1c50499)) (q (w 0x26e62398982936f 0x1c044ddc76d0e15 0xee4237853a937b 0x18c430185991306) (w 0xf7422b49bf8c5e 0x270e1e984569383 0x194446c49c59306 0x224c45f8982938f))) (q (q (w 0x21624e4c46908e6 0x26e642488531372 0x272e3278653111d 0x273646a858f11a1) (w 0x1c124e7c5bd0bcd 0x274e2b489d19272 0x69a35bc9230d6d 0x18bc31882d503da)) (q (w 0x16444c149238456 0xd8413e838c93ab 0x62c0c782f093af 0x182c28089731246) (w 0xc740be838b071e 0x12bc09e80c09247 0xe741f442d385a6 0xb4e05382d293b3)))))) (q (q (q (q (q (w 0x232a4edc531105d 0x93a4eec52f0a56 0xfa403289df838a 0x237a1f4c45708aa) (w 0x1dba4f0c901090a 0x1dbe326837d124e 0x249e437834f0fc1 0x278e3f3834f10e9)) (q (w 0x27961ce83a30af1 0x15a24f3c52b11cd 0x20b400c49e98afa 0x26ac00c47ed8fda) (w 0x200c00c49ab935e 0xb2406048039126 0x27ae24684d28593 0x168a0e7c18b039d))) (q (q (w 0x27b62f385e5080a 0x9324f7c2cb0561 0x1f824f8c1bd04de 0x27d643789f3822e) (w 0x18b23bcc71b0ef1 0x17a24fbc55d0ac2 0x1d224fcc4030812 0x68419b49fb8cca)) (q (w 0x95c1bf49fd8336 0x2806128824c93ff 0x22a3a8c7650ea1 0x253439a4a0380ba) (w 0x1d363b8874c8e6b 0xcd23b8c3df08ad 0x1d524a6c19b0342 0x7940e647558cd2)))) (q (q (q (w 0xe741d084d0839b 0x213c0d988de940b 0x28263b686b4940f 0xdea4a0c4111281) (w 0x25ac1a14a0b8da2 0x1952507c37b141b 0x143438a118ed2 0x7ec1008a138326)) (q (w 0x28562fd861e8403 0x179a50bc76d0e9d 0x19540024a1984a2 0xfec4ec46558cae) (w 0x286e36187248caf 0x2876173892f0c41 0x195e22c865708a9 0x1a8250fc225041d))) (q (q (w 0xc043e34a218eda 0x7fc4204a2385fe 0x119c1dc4a2590ee 0x19a633486ca944f) (w 0x153a365c1b30ad5 0x1ae22a7c1910ab6 0xc041bf4a298cca 0x28b62be86209457)) (q (w 0x1b52517c5f90be5 0x7dc12746658cca 0x19943a446d58352 0x1d264d982e28ccb) (w 0x26ce43d8301116d 0x1822518c2a10bed 0x28843a74a338952 0x1cee3a5873a8e9f))))) (q (q (q (q (w 0x1d2e113822b0495 0x1ca2510c1e30495 0x28a62b582e31452 0x16c251ac2a10685) (w 0x1db439b4a3783fe 0x22a51cc6b50e6f 0x177c2e24a3b8502 0x28f633483408bbf)) (q (w 0x14ea37dc7690df5 0x95c3ce4a3f88d2 0x8dc12c8a41907a 0x29064888a409487) (w 0x223a516c64b1459 0xf5422b4a45860e 0xf4c27483b8948f 0x2202524c4d909a6))) (q (q (w 0xf4c26b4a4b8a56 0x113426b4a4d89da 0xee424f84a10a76 0x1c9a226ca4d1492) (w 0xf7422c47278eca 0x21ec2328988949f 0x60429e498990fa 0x294e25383b894a3)) (q (w 0x1d5635e87550bed 0x21f252ac1a10525 0x7b42d14a5780f2 0xee252cc5e30bce) (w 0x13b41dc4a5b8952 0x8ac1b44a5d89d2 0x29861ef84d894bf 0xee235bc6b70481)))) (q (q (q (w 0x28243854a6389fa 0x28662da8a189413 0xce2532c29505ed 0x7fc42f4a678336) (w 0x28b4499856694d3 0x29ae25083b89267 0xa3a536ca010bb1 0x2222147c2910336)) (q (w 0x29be44382918a8e 0x18c2538c06308a9 0x7c42d04a738af6 0x16c253ac62b0c5e) (w 0xff422b4a778e76 0x261e232898694f3 0x73a53dc469089d 0x29f617b82f303ca))) (q (q (w 0x1e9e3d987a70031 0x29fe1c782cd0719 0xe940028a110db5 0x2dc01d80370db7) (w 0x59407c80fb0172 0xa5c14f8a12806f 0x134c250853c8173 0x6560ca8018852f)) (q (w 0x14f2508c4730771 0x1414540c5410876 0x18b2541c3ad0766 0x8ac1c54a858af6) (w 0x16042b34a87871e 0x14fc201853c9513 0x232c08d87d89517 0x2a3e1fe83e4951b))))))) (q (q (q (q (q (q (w 0x2a4631581f10c5d 0x2094549c0750f0d 0x2a5e4c884c0952b 0x55254cc2750495) (w 0x1a4254dc52f019a 0xab41794a9d862e 0x19f2348c691153a 0x11c429f4a9d8eda)) (q (w 0x24c430f4a9f82fe 0x26ec3b949318c9a 0x2a8e32685091543 0xe601c831301f5) (w 0xa842858a0905c9 0x105c36d4a09890a 0xfec2bb4aa58826 0x25e41a24aa7880a))) (q (q (w 0x134a4bcc1171536 0x5d423c4aa989de 0xecc1d7853b0a7a 0x2ab614185e49557) (w 0x12e01684010095 0x1c2a557c58f0bd1 0x11f436d4a9d953a 0x13e41dc4ab1890e)) (q (w 0x15ec2f44ab389fe 0xc441bf862104a2 0x298e27b8a62956b 0x1432508c46f1421) (w 0x69a55bc4150232 0x71c0df80190416 0x2aee08b81549573 0x2af63be815b0f45)))) (q (q (q (w 0x93a55fc3dd09b1 0x104422a4a219442 0x2b0e0f780489583 0x106c32f86cf0ddd) (w 0xc44310441b800a 0x256c17246ef8f52 0x26364c6870692b7 0x1dc3c24ac585ca)) (q (w 0x2b263428154958f 0x554565c99705c9 0x264e4c98154959b 0x78c0e74acf81ba) (w 0x19343bc870695a3 0x24a2569c4c30ef3 0x1dcc32646858d0a 0x1b9637283a495ab))) (q (q (w 0x1ca2569c0dd15a5 0x15f42b2864d1332 0x116c29d4729907a 0x2b5e0be897e9333) (w 0x159256cc46908a9 0x176c31547238e46 0x1c1e38d870695b7 0x112a56ec17b0a81)) (q (w 0x5ec5634adf88b6 0x2b8e334877a95c3 0x1af2572c64d068e 0x11a422b46bd8db2) (w 0x133c01884d295cf 0x2bae23b8ac695d3 0xe22576c17d0715 0x1af41744aef8506))))) (q (q (q (q (w 0x2ba41f384ce95e3 0xcc01882f495e7 0x2bde190863095eb 0x14ea57cc4ef14e9) (w 0xbc0e74afb89de 0x55257ec2f105e6 0x10f429d4aff81ba 0x2b6c29d4b018882)) (q (w 0x253e4a7864c9607 0x2444188817b0f51 0x1d1c3b085d30c42 0x15f42b24b059052) (w 0x2c2638184c0960f 0x18c2585c0af05e5 0x2c362cb857103ca 0x165c587c1c10ae1))) (q (q (w 0x1b7e36f83a49623 0x15bc2b8803307c9 0x2c561f085789627 0x250e2b789430af1) (w 0xd1a58bc58f0c55 0x79c2d04b19824a 0xc8c07182f29637 0x2c7e0ba8784963b)) (q (w 0x1432229c3bb08a5 0x2c7c2a14b21824a 0xe9258fc45b08ba 0x1ddc32646e38dc6) (w 0x15ac0ec858c8eef 0x1c6c3884b238aca 0x2b8e571864c8e23 0x20e2592c0dd05c9)))) (q (q (q (w 0x2b8c1a147298e52 0x20e4583883c964f 0x2cae1a483889653 0x2a863268aa10a15) (w 0x2cb629f84a70a81 0x1412597c3c50895 0xf742674b3195c2 0x2cd62c785e29667)) (q (w 0x1c2c59bc1190a15 0x1c2e32687730eda 0xdfa3b6c1a90acd 0xc7c317477385fe) (w 0x116c235891a9673 0x153e1d1854e9677 0xac2164c0ab0591 0x62c0e542b1831e))) (q (q (w 0x12461d084908397 0x1542304c5610c11 0xe741f545518322 0xf961ce83e487d7) (w 0x832249c3a10925 0x634107420d831a 0x123e1d0848e841f 0xf9a0e8c18b03a1)) (q (w 0x63c15743e7873a 0x8460c68210855f 0x1712211c39f0845 0xe7c21045c58abe) (w 0x107e1cf841e8843 0x167a4a3c39f128d 0x15742d0459f8aba 0x16962ae85a48b43)))))) (q (q (q (q (q (w 0x27ba2d1c55d0b45 0xdac52049ef831e 0x7360c581cc9483 0x287a519c5611465) (w 0xe745474a1f831a 0x81e0c28206951f 0x17fa495c64f1255 0xe541e845ff8ab2)) (q (w 0x8260c2820887a3 0x16322c5c5550b15 0x1564300458d8aaa 0xaae0c382aa8c03) (w 0x6da153c187054d 0x155c2dd41b78306 0x122e1cc848a8b77 0x6ea102c1850409))) (q (q (w 0x60c0dc41bb8306 0xf3e1ca83ce8373 0x152a1e6c3950799 0x6242a4454b8312) (w 0x15360c4854c8a93 0x24a22efc55f0bbd 0x193c49a49298a56 0xaa60c382a8926b)) (q (w 0x2aaa348c0150d21 0x63455c4aab8a36 0x106e1cb841a9573 0x29221f4c01307d1) (w 0x6141004a49935e 0x2a961cb8aa48403 0x26fa558c3991561 0x26bc22649bf93ee)))) (q (q (q (w 0x2cf60af8928889b 0x1232ec65d0009 0x1964002465f8cbe 0x1632d80048cb3) (w 0x29232dc66f0149 0x1a1c0c940a58cda 0x19be34481928cdb 0x64a343c68b0325)) (q (w 0x1a3c0c946898d1a 0x1a2e36e83a48327 0xfe21d2c6e10749 0x1dec32643f98dda) (w 0x19ce3b286728c9b 0xfe2052c7650149 0x1c6c33b43f98eca 0x196e38d865a8cef))) (q (q (w 0x19e233ac6d90ce9 0x1da438e46798db2 0x1a3e3b486e68d1b 0x1a62349c7690d25) (w 0x1dac35646998ed2 0x19663b586588d5b 0x1a2a337c76b0cdd 0x1d7c397468b8ed6)) (q (w 0x1a1e3af86868db3 0x1c7a36ec75f0dbd 0x1d1400246df8e8a 0x1a263a28688800b) (w 0x19721d2c7450749 0x1c64371465d8e32 0x197e367865e8dc3 0x620c5c18b0031))))) (q (q (q (q (w 0x64400c41998332 0x6360c680188323 0x620c7c18f0031 0x204c00c4197832e) (w 0x1b8e40f80188d9f 0x62373c81b0031 0x208c00c46ed8f96 0x1c6e40b80188e33)) (q (w 0x69a00cc7830031 0x440d3400b8016 0x5600a81a68023 0x152a0d3c7ff034d) (w 0xe6c2a4454b8736 0x15361cd854c8a93 0x15222a5c5530a95 0x154c2a645498aa6))) (q (q (w 0x15462ad85508a9b 0x69a0c8c3a30321 0x10f42ef41a79146 0x1b3e45386ce8bbf) (w 0x1b9a371c8b30dc5 0x1f5437646e7915e 0x1c6645b87188ddb 0x6238dc8ab0e35)) (q (w 0x14bc57f40198f1a 0x1c7e327891a8e3b 0x25e21f4c00707d1 0x14bc569472f82b2) (w 0x1d7e2938a088e8b 0x1b823b2c9d10ac9 0x523b4c4df09ba 0x11c438f476b85ae)))) (q (q (q (w 0x13c4377471f88b6 0x53c26246ef89b6 0x1dd44dd87030a1e 0x1054597477b95aa) (w 0x1f2e36183428f07 0x1ffe008800b031d 0xdea409c52b1065 0x26ec56a4817869e)) (q (w 0x207e20a8aa29037 0x24da411c31106fd 0x29f22c1c5830b0a 0x1f3248dc009015e) (w 0x19ac36849798232 0x2a8e0bf8ac69413 0x1302358c65d0d61 0x130230fc61f132a))) (q (q (w 0x1f2c33e49958ef2 0x2b4e08c871c8f97 0x175a57fc5bd14b1 0x2cbe22d846b1222) (w 0xf1e1e383bd0db5 0x2b1a59fc0af0921 0x5d429f4b4182ea 0x2d1628f84711687)) (q (w 0xdf25a3ca0906fd 0x44c0a14b498da2 0x2d2e0ed82a88227 0x1fb25a6c1fd0551) (w 0x1fb600880150016 0x1f345a7c1191535 0x55c0be81770f52 0x19fc2718b0896a3)))))))) (q (q (q (q (q (q (q (w 0x2cae17c8b2a9613 0xbc25a9ca410edd 0x12245524b5583c6 0x2d661dd844a96af) (w 0x187a59bc485166d 0xbe41c5461f81a2 0x1424388872a96b7 0x2d7620a83c50aca)) (q (w 0x142a504ca0906f5 0x1ea408c8a9b153a 0x26025afc15702fa 0x20a24c0c82d106e) (w 0x276422b4b619546 0x108c5b2c00716c7 0xdfa5b4c45516cf 0xc4406684c10dfe))) (q (q (w 0x244441487a909c6 0x55c0ba817702e2 0x2a9426f84be8dff 0x2b2406a80db0892) (w 0x26ec28789590e0e 0xa845664b6b95aa 0x134c0618ac8959b 0x2d440668b0896db)) (q (w 0x2c260be87a9090a 0x187a4cac0cd1329 0x1b84398461f860e 0x265626d89948e63) (w 0x1c125b7c0cd0981 0x151c25f85ad0e76 0x2dc62428415078a 0x28225b9c5471071)))) (q (q (q (w 0x2a8c29f4a09869e 0x33454b8a9a96eb 0x55c5048826952f 0x2ddc5a087cc96ef) (w 0x20a457087a90622 0x2dde4178ae19546 0x20a45a9834f104d 0x121437f87cd1612)) (q (w 0x2db237fc83d02ae 0x55c0bb87cd0232 0x2db44a78b3a96db 0x1bfc4188b331072) (w 0x2ddc51f846b107a 0x1bfa4a7c53b0a7a 0x2b844178a3f08d6 0x143a37fc53b0a7a))) (q (q (w 0x2bac3888aab12f2 0x20bc41d841512b2 0x21044a7847b0a76 0x20b441b83b91302) (w 0x2dcc5944ae1907e 0x30c26b83bb07ba 0x20ec3ba8ac90e4e 0x55c0bb87cd0232)) (q (w 0x2cbc2da86489653 0x2d4c33583490e8e 0x11ac414853d02ae 0x2ca451f883d0a76) (w 0x1bfc4188ae1147e 0x20dc1dc894f0946 0x14f441f8841105a 0x2dba37fc8331302))))) (q (q (q (q (w 0x136c3bc8831090a 0x1bfc27484f90f52 0x20fc41688370772 0xe3c12885d88dff) (w 0xa324a7c2f90c22 0x2b861c7838b0456 0x1d1c3b0894f0c41 0x20ca4a7c7610c36)) (q (w 0x20c237fc8130dfe 0x28244144b29890a 0x11e4555817f0f9a 0x260429e853b02ae) (w 0x180c31782f9104e 0x20b441b83b909ee 0x282c4144a098dfe 0x19241a483830cd6))) (q (q (w 0x18bc17c8a0915b6 0x14f40ab853b0c06 0x20b441b83b909ee 0x256a504c6ff1302) (w 0x1ea441280cb0542 0x209617c817d063e 0x19961bf86650bb1 0x15ec41288291222)) (q (w 0x209c317862b05f2 0x28fc235883d0c06 0x14f40ab883f1412 0x13dc4c0853b08b6) (w 0x1bfc41688370772 0x209618f86308dff 0x2a0437fc8130dfd 0x246e059891a9303)))) (q (q (q (w 0x20a448888230f51 0x208e0ab817702e2 0x2dac4dd85130a15 0x2d043e6811915aa) (w 0x5d44114a09890a 0x20a41a78b52965f 0x1b5c4118aa30f9a 0x11c4237883d0c9a)) (q (w 0x55c28e853b104e 0x210441786ff1302 0x26062bd85e29047 0x20e42be894f0e3d) (w 0x1d1c22583bb1286 0x20f44ac866b0dee 0x154422d846f082a 0x20dc416853f1076))) (q (q (w 0x20bc37f851d1082 0x1c7e41184db1066 0x1baa3f6c8370fd9 0x14941dc46eb8cbe) (w 0x19843a145238a46 0x133c05784928a4b 0x16442b74b3b89ae 0x2d4e143838c9683)) (q (w 0x178a5b5c3d90add 0x17925b6c3ff07f6 0x17fa5b9c5e7080a 0x2dde30d8621057e) (w 0x10b621684290895 0x10825bcc3bb0add 0xa1c1c74421886e 0x2df61dd84d696f7)))))) (q (q (q (q (q (w 0x2dfe21884290b59 0x1cca36cc6d90e81 0xb240864b818cc2 0x15e41ff85708593) (w 0x26064c085649707 0xdfa1f1c3e309ad 0x284429f4b858da2 0x105c0408ab0970f)) (q (w 0x36c5524b898826 0x2e361e284be9717 0x2e3e29d8475158d 0x4425c8c25f0325) (w 0xb4e1c5810f05a6 0x2e4e5c384e90a79 0x2e561d783fb1675 0x2e5e1d783d91675))) (q (q (w 0x1c7a5cccb950a81 0x1214385471f9516 0x20c42768b988e17 0x14843e688330e16) (w 0x20b438f85111306 0x1c2e41f8447106e 0xdfc37085fd1721 0x16242c38a151262)) (q (w 0x20d44148b050622 0x19ac0ab87eb1056 0x193436b87750ec6 0x1bfc1d98b308b13) (w 0x1d8c3778b608e3f 0x16f42f1857b0eea 0xdfa415c5391082 0x162418886ef0b9a)))) (q (q (q (w 0x1ea426d81571052 0x1b5c3ba876309e2 0x20ac41e8aa30c9a 0x1bfc21288230e3e) (w 0x1c2c420883f088e 0x20c450488328b13 0x210441f87eb106a 0x2e3a377c70b02ae)) (q (w 0x16262c486ef09da 0x120424480c91549 0x464285850d02aa 0x1fac41a817b0f52) (w 0x199c3888ac702ae 0xfb43e6883312b2 0x162428889830a42 0x20fc41b882d0e16))) (q (q (w 0x44405380c08b13 0xbe41bd46ef821e 0x1c7e2fc862c8e17 0x1a1e343869b040d) (w 0x72a3f5c31f0711 0x208e2b8856f0066 0xbdc17a82c50561 0xbe426d862e9057)) (q (w 0x251e24f89469413 0xee250ac5990771 0x15ba563c4f309d6 0x16545b54b058b2a) (w 0x2dae07583e29663 0x2e3e2b783fd1625 0x13ee28184fb0771 0x140e253843b122d))))) (q (q (q (q (w 0xbc0f282eb0395 0x18b248bc4d70aea 0x1a5a5c8c6050632 0x1a641024b998cba) (w 0x1d442f84b9b8cda 0x2c343f64b9d8eea 0xebc1d986fe973f 0x10cc21a8afa9743)) (q (w 0xd941b387ec9747 0x2e7e2df8b9e974b 0x15bc5acc45b16b1 0x2cec4184ba78bc6) (w 0x25e25d4c3bb078a 0x11c44884979963e 0x176429e853b16a2 0x20fc242850f12f2))) (q (q (w 0x1bfc419883b082a 0x2c7e41688371306 0x20c457d8b591675 0x199c37b8711163e) (w 0x162433589590e8e 0x2e84419883b082a 0x20f441688371306 0x16242bd858f0b2a)) (q (w 0x18145cf8ba6963f 0x2de42254b598c56 0x207c287851112f2 0x2d6441e8711090a) (w 0x2c7c41f89590dee 0x154441d8833082a 0x2bea4bcc589105a 0x245c4c183bb15be)))) (q (q (q (w 0x1bdc4bc8831172e 0x20b42a8883712b2 0x18c4419883b082a 0x16ea48bc589163e) (w 0x172c10d8b230db2 0x16b42d983f7085e 0x1c9c39b844b0aca 0x25643ba8ad50dee)) (q (w 0x245c41c85471752 0x20d441d84151742 0x20fc41985890c16 0x1b662408b568b97) (w 0x1ea241ac4851719 0x20c42428501132a 0x172c2c4891789de 0x20d22c4c833107e))) (q (q (w 0x32c0aa45cb8ef2 0x25e620884528ef3 0x15ba4cac1490a15 0x151c2b24adf87ba) (w 0x19bc3544b1f8776 0x180c53a4b2384ce 0x104422c4b57875e 0x2de630183b896b3)) (q (w 0x18ca5c6c0511425 0xb40864b9f8bf2 0x2cea016c9d90062 0x1ba25d3c3af07a6) (w 0xd743f6468b8d16 0x98c3304ba986c2 0x6bc2b34bab84be 0xffc22b41af8b0a))))))) (q (q (q (q (q (q (w 0x2ebe1dd8564975b 0xe2a5d8c1730715 0x10d45294bb3863e 0x2ed61ff844e94a7) (w 0x11525dbc0e909a5 0x118c5134bb9886e 0x2eee06e8928944f 0x29aa1c8c3490721)) (q (w 0x1abc1534a6b886a 0x2ef61fb85648d5f 0x124a58ac1c91629 0x2bc5994bbf893e) (w 0x250a5e0c3dd09ae 0x1d4a5e1c56f0812 0xcc43184bc58e0e 0xf545824bc78b2e))) (q (q (w 0x2f2624284c0960b 0x10441ee8b290a1d 0x12fa594c45508ae 0x15f42ec4bcb890a) (w 0x24f649e8620979b 0x2f3e28489bd0989 0x115a5e8c98714f1 0x151c3944bd3930e)) (q (w 0x115c59483bb1072 0x16244178ba1130e 0x1f3408c882d106e 0x261c4c1853f165e) (w 0x20dc2c4882f1742 0x193436b883d105a 0x245c42089590e22 0x2e844c3883b14f2)))) (q (q (q (w 0x20b441b8589105e 0xbc2394c83f1066 0x1dbc4144917852a 0x188c32483491752) (w 0x178c0ab825103da 0x260c2de853f0bce 0x2e844c384fd14c6 0x1624417882d106e)) (q (w 0x2e844c389c09653 0x1922597c82d106e 0xa240d0822b0c12 0x20c42828b0902f6) (w 0x178c52c81ed165e 0x260c2de853f0bce 0x20dc5d089870dfe 0x21042c4882f105a))) (q (q (w 0x1ca453c883f1652 0x16244178ba1130e 0x1bfe419882d106e 0x25644188711166d) (w 0x260c2888833174e 0x14ec29087cd107e 0x20dc5d089870dfe 0x16262c4882f105a)) (q (w 0x178c37fc6410c55 0x14ec4c187298b32 0x2cbe5d6862a9653 0x18ca59bc6050c5d) (w 0x12b41dc4bad8c0a 0x2a8e551854097ab 0x1d7a5afc48516bd 0x2d823afc0d10236))))) (q (q (q (q (w 0x260a5b0c5890ca6 0x150429f8bd789fa 0x20dc4168b6117b3 0x16243278841105e) (w 0x2ea40f6838e97b7 0x2ea631486230c92 0x20e441a899b0f05 0x20b441d85511626)) (q (w 0x2ea441f8831105e 0x13bc2818539087a 0x20b426d840314c6 0x14f25d4c45b106e) (w 0x20b44c18b6196c2 0x20a45d4882f106e 0x20f432788410ca6 0x18dc5b04bdd8b12))) (q (q (w 0x162432788410c56 0x2f6c5d48bdd080a 0x193c32988411052 0x16244178833107a) (w 0x20d42a3876496c3 0x163c41c883b078a 0x20c441f85e30af6 0x136c53184ef0b7a)) (q (w 0x20b45948837105a 0x1d964178833106e 0x20b4204898316e9 0x21043288829106e) (w 0x2c2441f48398b12 0x162432888290a7e 0x16f452e88310c76 0x20dc41688390bc6)))) (q (q (q (w 0x19444148aa31082 0x20bc41987651082 0x2d845758b610b12 0x19a41a24765905e) (w 0xee422085e2905f 0x5dc5af87cc9073 0x19fc3818b6e9077 0x46c54b4aa396a2)) (q (w 0x19245d288270f9a 0x179c2f181ed0c46 0x20a4329883d0b7a 0x14fc24281571546) (w 0x118441887a9107e 0x298c27785011306 0x162441b882d09fa 0x209e26d87651066))) (q (q (w 0x29742de89c114b1 0x20b441f8b091062 0x11a429f8833106e 0x20a43b2864f107a) (w 0x162441388410ca2 0x20f42348a791306 0x20b441388410c9e 0x209e3b28589106e)) (q (w 0x20fc5d3883b1061 0x1d94413897d1066 0x20b441b89830a22 0x20f241dc8270a76) (w 0x20ec41486530e52 0x14ec41688371306 0x130a394c589104e 0x26ec381850d12f2)))))) (q (q (q (q (q (w 0x2d44066867d0cfe 0x4644e1883109c6 0x1944414817d0f52 0x14843e687291082) (w 0x162429d85111306 0x20dc413897d1066 0x3b2394c765105a 0x154426b8579005e)) (q (w 0x18bc5e083dd063e 0x180c41b882d16ae 0x143c4a084c49077 0x19f433f89bb0e06) (w 0x20c45a880cd090a 0x193c420883f1076 0x4640be87a9130e 0x20a40bb87cd1066))) (q (q (w 0x1ca4234883d0ca6 0x20dc413897d0b12 0x15ba2c4c765105a 0x118453147298b1e) (w 0x1f3615286548ecb 0x178a413c65d0eb5 0x7b42d2482d8c46 0x46c28548378812)) (q (w 0xbc057818a9077 0x21061ef84d6907b 0x1a6633686990411 0x92a4a0c31110b9) (w 0x2a8e1a28a9783ee 0xf7c26b849f1291 0x20c4254a6194c2 0x1aa403b826695d7)))) (q (q (q (w 0x95433642678cde 0xc241bd46a984a6 0x9540c94b098696 0x1dc3c34b2984a6) (w 0x19ac1a78b4896a3 0x5400887f09693 0x9dc12347f190a6 0x1fc600587f096bf)) (q (w 0x92a5b0c0771095 0x79c2d14b6f84f2 0x2e9624f849096eb 0x2ea651081d1049d) (w 0x2f6e1268a1f049d 0x15c25eec42308a9 0x127c59f4bdf837e 0x10ce2198422967f))) (q (q (w 0x2f8628789bd097d 0x14fa3f8c8530fe1 0xc941c54be388d6 0x2d145594be586b6) (w 0x2fa61ad838a97cf 0x2a60a180a9028d 0x91a5f5c1e703a1 0x8ac2f34bed837e)) (q (w 0x2fc60d4824e97df 0x2fce0d482510491 0x159a4c0c9391301 0x1ce639c8bf58e4e) (w 0x135a263c4c71291 0x27b241ec4cf107a 0x92a5fbc19b04da 0x6a439c4bf98bc2))))) (q (q (q (q (w 0x10ce21984568e73 0x251e22b894709ad 0x136426983fd07cd 0x2ff610b8a1297f7) (w 0xbd25ffc1c317b5 0x62c1274c01838a 0x1945d44c03831a 0x301622b845507ba)) (q (w 0x15bc2bc81e70395 0x1d263a483428397 0x72a603c3dd0af1 0xac41794c0987ba) (w 0x20ac0e7819d03ca 0x6d40d68a129817 0x303612d8788836b 0x23ea607c2a10be9))) (q (q (w 0x1a2c1e64c1193ee 0x285c2fa468b872a 0x305635382409827 0x23aa60bc2a105c5) (w 0x30662ad855d15be 0x2afa3b9c2590ee5 0x251e1ee8a4f128e 0x284a263c49f098d)) (q (w 0x23ca55fc39b0aa6 0x306e2ae855f0bc6 0x307620483ff09ad 0x2a4416683830665) (w 0x136c5be4c1f8c5e 0xd040d4891696fb 0x245e35386690482 0x261a610c58f0ae1)))) (q (q (q (w 0x2f62611c5410a36 0x6a45324c258eca 0x30a621a8422984f 0x2762615c3ff13b1) (w 0x151c2f94c2d87fa 0x30c62cc85e2985f 0x1e22619c0770f39 0x30de4328c3580ee)) (q (w 0x30e604180750f1d 0x17624edc9db0b11 0x3742604c3b88ba 0x30fe08b87d6987b) (w 0x45c3f24c4190ca 0x30e44ed4c4390e6 0x28f651e864c988b 0x1a72623c08310f9))) (q (q (w 0x2232624c2050cba 0x1b8a625c79f04ea 0x313647b80110016 0x313e13782690015) (w 0x314613782690ffd 0x21b4008800b0fe9 0x6340c5824698a7 0x31560d380110016)) (q (w 0x3152629c01518a5 0x543fc4c55802a 0x315e442800b0022 0x21fa62ccb8307c9) (w 0x91a62dc887078a 0x124262ec1e903ca 0x16fc5fb4c5f8942 0x318e0f2824c98c3))))))))) (q (q (q (q (q (q (q (q (w 0x30742d14c6583d2 0x31a650885e898cf 0x112a635c07910c9 0x10fc0a34c6d882a) (w 0x2a637c51f0a7e 0x2152638c327065a 0x10fc0374c738a8e 0x1e1a63ac08b0126)) (q (w 0x1040494c7782ca 0x31e613781a68083 0x93263dc32d071d 0x140429e41c7838e) (w 0x11c423a83b898fb 0x18bc2048b1a98ff 0x15f42e94c818c5a 0x12fc4cd844a9907))) (q (q (w 0x32162c785e49337 0x14ea643c2270495 0x2c0c3244c899422 0xb343164b039306) (w 0x1432645c6050c92 0x241f34c8d882a 0x1692647c4931676 0x18a40f88c918812)) (q (w 0x32560ff85ae9927 0x187a64bc5970ae1 0x11ac22a461f89c6 0x148c1b386489933) (w 0x32764c18a3e9937 0x1dda64fc31f05e1 0x2f3a49dc5471276 0x138c3d64ca1890a)))) (q (q (q (w 0x138c3d54ca390ee 0x121441d4ca590ba 0x32a620285a4994f 0x32ae3d384e30e31) (w 0xc5c656c35d0715 0x32c618d838e995f 0x2cc1584cb384de 0x2fe42d04cb58596)) (q (w 0xecc23c4bf9880a 0xb2c1784cb7875e 0x134c65a82f29973 0x25c265ac31f1672) (w 0xffc5794cbb9356 0xd841c44cbd899e 0xac2660c269197f 0x330e17a82f1015a))) (q (q (w 0x1464662c5c50c91 0x177c3244cc78766 0x2acc4bb4cc98a76 0x11dc61c4ccb875a) (w 0x17da667c469199b 0x2f162428bc9178a 0x7b4668c1e70499 0x30ac5fc845699a7)) (q (w 0xeb4211891897f3 0x1de60ac877899ab 0x1c6a66bc32f15d9 0x23bc6388011002a) (w 0x1fc266cc32d064e 0x1ba66dc28304fa 0x15f442a4cdd80be 0x14fc274898699bf))))) (q (q (q (q (w 0x338e52e854099c3 0x33965088c7f0519 0x4425b0cb610f0d 0x4462d18409081a) (w 0x177a2a8c3a30aa1 0x132459f45a3845e 0x2c6e2ae8b1a8bbf 0x294a59fc16f17c9)) (q (w 0xe845354a53873e 0x2c862958b2094d7 0x30c23ffc0150ffd 0x14bc61e4be588ce) (w 0x2f262938bc8987b 0x2ada630c1a318c1 0x14a43c14ab78a52 0x2e562018b948f07))) (q (q (w 0x2d3a41ac5291069 0x100c53c4b4f82b2 0x2afe0c48abe99cf 0x172a5abc3b716ad) (w 0x1c60245cb8a52 0x31260c28c48980b 0x3202263c3a1098d 0x68c64d4c8193ee)) (q (w 0x24fe327893e9937 0x2f3a5f0c52717c1 0x345304bcf8a4e 0x6d60c181b494c3) (w 0x266a2c1c5550b05 0x14b45ae499b8a5a 0x1dee298877a96bb 0x2ad24a7c64f129d)))) (q (q (q (w 0x240794ab58ca2 0x69c3ff40f181e2 0x1ffe2938bca81e7 0x2fda279c4f3174d) (w 0x194c3b94bcb8346 0x207e294881e8ee7 0x2dc25fbc5271941 0x28845fc452d8a5a)) (q (w 0x2fe611485c496e3 0x20aa629c86d18a5 0x9e46344ca18386 0x33ae289883a99d3) (w 0x24da676c5470acd 0x15b45f54cef8b6e 0xd741c44beb8066 0x27c462a8cf1862e))) (q (q (w 0x33d618b838899e7 0x33de18d831718a9 0x315267cca631671 0x92a67dc24d037a) (w 0x6a41264cfd841e 0x1d2c3f589ec99ff 0x27c412581a30452 0x1fb2680c24d038a)) (q (w 0x73a681c31b062e 0x341666182b10012 0x341e2ae855f0bc9 0x135a684c3c51335) (w 0x340467b43e787ce 0x7140de89ec9a03 0x3202686c24d1a17 0x33544ec4d0f838a)))))) (q (q (q (q (q (w 0x344e03286569a23 0x2f8268acd0f05e9 0x345e22a83bb0822 0x34662b88b830b49) (w 0x162a68dc695036d 0x78c661458b9702 0x113620e844c9a3b 0x347e0e285510ae1)) (q (w 0xe2c29c85371991 0x15f44874cc986ba 0x546014d219202 0x69c6278d238022) (w 0x1b3a692c26904de 0x9a46278011002a 0x5438c4d2784de 0x34a647d800b0022))) (q (q (w 0x143a62ccc590af1 0x10542d94d2b882a 0x34be25184d29a5b 0x1ba698c2eb0499) (w 0x39c1794d338886 0x34de24285f09a6b 0x330a69cc51f14b9 0x540c841e783ce)) (q (w 0x34ee2ad800b0022 0x62a69ec1c51a31 0x69c0088d3f802a 0x1e7c22e88c69a83) (w 0x1b3634486cc9a87 0x3516196826f0711 0x2ed62d084051769 0x3ba6a3c57d0c39)))) (q (q (q (w 0x138c5e44d498996 0x101420186309a97 0x353e3378d1a9a9b 0x2d726a8c1ed1a31) (w 0x3a41794b5d890a 0x35560e282f09aa7 0x17a26abc06508a9 0x7ac1694d5988d2)) (q (w 0x356e0be838f0a7a 0x3576195817d071d 0xc1c27180d11439 0x357e15082e4943b) (w 0x1e9a6b0c52b0f71 0x2c3de8011002a 0x2c38d4d638f7a 0x359647780150022))) (q (q (w 0x359e00a800b0319 0x54008800b1005 0x17743164d69917e 0x35b615682f09ad7) (w 0x2d726b7c1170fb5 0x14d43174d718a8e 0xe246b5838b0c92 0x336e1788cda9ad7)) (q (w 0x9026b9c58f1045 0x6cc3a7c5f30e9e 0xa846b986cf0a8e 0x34ec1288cdb05b2) (w 0x1fb40ff81a70316 0x31346b287f504fa 0x3cc00a80110016 0x35ac2fc85610c0a))))) (q (q (q (q (w 0xe2413e8aef1362 0x336e03c801895df 0x159c2f9857b0e3d 0x151c0d989390ea2) (w 0xd0436786c70d8a 0xb6411b81ff1ae6 0x2d7c3f6471f8542 0x314c1a48d650e3e)) (q (w 0x62c69d8c4d031a 0x304400a80110016 0xd741b081a70c16 0xbc43f8471f95de) (w 0x54005818b0e3e 0x182c608801101e6 0x2bbc1ae8361034e 0x2d7e3a8867e8e3f))) (q (q (w 0x2ab26b5c1170fc5 0x2bbc2cd862d0c86 0x30e42c446438e3e 0x2bbe63587888e3f) (w 0x1e22635c54711bd 0x4946b74d7580f2 0x35de4c1853c9adf 0x17942ae85990c52)) (q (w 0xd841c08383034e 0x35e6321832d064e 0x151c4b88b5d1005 0x133c53d86cf1016) (w 0x5c1cf88ab0dc6 0x341d0839d0026 0x18a43248b030a22 0x157431285990b1e)))) (q (q (q (w 0x14cc2f148038af6 0x14f25aec62b0c92 0x189c31b85e5070e 0x190c6bc880316ba) (w 0x180c3208c889007 0x157c2de8a630c56 0xcb440185bf034e 0x150a320c643064e)) (q (w 0x176c58189830706 0x298c32086250b32 0x157c2df85bd034e 0x190c19683271006) (w 0x325451c82e28c83 0x190e15085470366 0x163421584990e61 0x17dc2f983f303be))) (q (q (w 0x9042b3856b0b66 0x1a942a381ff0c86 0x285c35c873b1272 0x6cc15082e30d6a) (w 0x1ae66838c548c87 0x1cc63cf8079118d 0x200e06e80cb0f6d 0x28e642181ff10ad)) (q (w 0xe1c1688a330a79 0x2c0e32085e50c92 0x51c0a0805b00d9 0xe1c2d1853e80b7) (w 0x33f60038cfc96bb 0x49460b89970ef1 0x1f5c43288c71af3 0x14ac63687b51096))))))) (q (q (q (q (q (q (w 0x1e4c03b88ba9af7 0x213a6bdcd7b1afb 0x35fe4728869182e 0x1ed442587790fad) (w 0x3606295850f082a 0x4946c1c1190fa1 0x26ec6bf8d811b0b 0x1be437889530d7a)) (q (w 0x14ac6bc4d7b9af6 0x215c3f188e11aff 0x35ec48388710f82 0xee416784b308f6) (w 0x7941dd839d066e 0x15442b8856f0352 0x33f40e844b385f2 0x219a0e6c1e5039a))) (q (q (w 0x21326bdc7ad019a 0x360640187ab019a 0x7341268ccf13b5 0x11a422d855f0966) (w 0x340a0e6c47708e6 0x73467b84b3999e 0xe340be81770a72 0x16f431a8b5d0bd2)) (q (w 0x1904581855f0b7e 0x276e31e85e4839b 0x4400c4b038702 0x260c03c879696bb) (w 0x12ca67bc4731392 0x178c2f2827d04ee 0x12ce58181cd0c76 0x4400a800b0d9d)))) (q (q (q (w 0x1fb26c3c8eb1a07 0x1fd267bc1a719ee 0x202c37189710ebe 0x5c3d986ed1676) (w 0x260c006839d0026 0x14cc29085191372 0xc9428885c708e6 0x9f42598cf7034a)) (q (w 0x17942f1828704ee 0x2c0c0e6863b155a 0x276c1c441cd85f2 0x185c2b344b3839a) (w 0x1a8c35287270eee 0x26e6409858892e3 0x17cc60b86110acd 0x1a8c50b86630e4e))) (q (q (w 0x151c0d982410d42 0x239c46f81ff0542 0x23844728869109e 0x314c0be8cac93b7) (w 0x25c412081ff0f5a 0x2c624b8c1b3060e 0xa8412086a10d86 0x151c4b88877144a)) (q (w 0x5f43e049718366 0x24241ae83070716 0xd746814aad9aca 0xc1c3df817d0716) (w 0x3132581c8eb1206 0xe2c1ae8c4d802a 0x243c18387c502fa 0x2ab4581897111ee))))) (q (q (q (q (w 0x9dc1438a9492e3 0x1e640d98d78955b 0x1d43be879f0efe 0x32b603a87889607) (w 0x2c0e0be81771606 0x33de31e8ccf0bc5 0x25c41438b030716 0xa0c13e82771372)) (q (w 0x19040e684b304a2 0x2c0e03a879a92e3 0x276c29589711559 0x154432088231372) (w 0x12cc13b828304a2 0x16d420885b092e3 0x333c61c85e308aa 0x4941a386c70e76))) (q (q (w 0x26e41438b0303fe 0xa5465684b304ee 0x9dc4dc828715fa 0x2ab60e684b30506) (w 0x7fc48387ff11a5 0x1a8c3618703068e 0x7fc5814d038d42 0x136c6818d798482)) (q (w 0xf741ea855f193a 0x4946678c390bc6 0x32b42b7839d0776 0x26e42a885710352) (w 0x12cc128828704ee 0x9dc67b89b8993b 0x12ac3b54cf78966 0xff4265850501de)))) (q (q (q (w 0x157c31d86350a76 0xe2c0be8ccf0bc6 0x327414a82f319ee 0x2ab42b8856f0392) (w 0x26e413e85510c82 0x734259828304ee 0xa0e03a8792839b 0x9dc14389b9039a)) (q (w 0x19320e6c9710966 0x28c2fb44b3982a 0x1dae03a879e8147 0x17a24b8c0750f41) (w 0x3741734aad88da 0x9040298bfc982b 0x327608b877897fb 0xdf201ac3bb0069))) (q (q (w 0x5841bd4cf784b2 0xa7c1744d0385fe 0x303e2428c0e853f 0x36264c58117164d) (w 0x362e2b0855d0c55 0x363652189111115 0x363e32986511219 0x36463ef87d51565)) (q (w 0x24404681eb0515 0x36560b087be9b27 0xe325a3c301168d 0x9ec1c64d9784ea) (w 0x299e0d08a669b33 0x2b364268d811599 0x20c46cdc0750f21 0x367e2c386e49b3b)))))) (q (q (q (q (q (w 0x35464b681c51aa1 0x6ee12080210375 0x34626d0c0250371 0x22e26d1c57119a6) (w 0x10445904da58106 0x19b434981ba9b4f 0xcec2e685ae8377 0x36ae39d85ae9b53)) (q (w 0x2b226d6c1210ca9 0x14043174daf9b02 0x325e0df8c969b63 0x36ce3c880771171) (w 0x19326dac4770bcd 0x9b4403482f905e 0x104456c4db784e6 0x36ee5b684569b73))) (q (q (w 0x5466af81510685 0x1e426dec46b0a81 0x2f9c6de4dbf84ca 0x370628d8c7e97cf) (w 0x2acc6e1c5410a7a 0x1e443ec8dc5968a 0x1b440a4837a9b8f 0x5263358b2712b6)) (q (w 0xa8435986c102a1 0x1e446e087d882a3 0x574280853d0a82 0xdec3db815702c6) (w 0x370644b88cf1a06 0x55c0b1815d1b8d 0x5843db8897119e 0x37261328c3a9b8f)))) (q (q (q (w 0x201a6e5c1a905d1 0xcac4034dcd86be 0x2cfc1c6838f06be 0x6fc1264dcf82de) (w 0x2a8e5718aa29ba3 0x2fa454182cf00b5 0x29fc63d8dcc9507 0x201a571c177071a)) (q (w 0x373c59f826f04d2 0x1edc59f87d89b9b 0x1e44403815f02b6 0x373e137827504d2) (w 0x15026e9c3270c5d 0x36432a4dd598fe 0x37662308ab29baf 0x376e1b28367100d))) (q (q (w 0x14ea6eec0430125 0x31f446c4ddf930e 0x18026f1c6511bc3 0x1a4c3364de58932) (w 0x378c5a38de09bcf 0x233c0b8897f1316 0x94443f884d112e 0x262c0b8897e9bc3)) (q (w 0x31f24c5c897119e 0x31f632888d902e2 0x31f40928a9715c9 0x235c150887f1196) (w 0x262c6f08867109a 0x5ec6df88d49317 0x268c280897f147e 0x233c6c4837b06fa))))) (q (q (q (q (w 0xd0c36086d1112e 0x213446b82a1022e 0x150a63ec87f069e 0x1dc3c8817b08ee) (w 0x23542808a3f1172 0x31f4328865311b2 0x219c43f898b0fb2 0x31f615088d69317)) (q (w 0x232a6c4c84d10ce 0x37865668dbf824a 0x1aec33389291195 0x360417f88d71abe) (w 0x2134433898b0f6e 0x45c50646bb90fe 0x16645d688069317 0x260c280826d04e6))) (q (q (w 0x194c17c89a311aa 0x233c128837d06ee 0x1952506c87f112e 0x2aec06980d9009e) (w 0x199c09b821f0cda 0xbec1a186c90cee 0x22541be837b05fa 0x21fc4268805119a)) (q (w 0x31a2027c1170a22 0x260c28c821f8b32 0x194432988d911aa 0x1f644c58a0d009e) (w 0x21fc44b88cf0a42 0x14843ec404f93ba 0x13e43f804f069e 0xd3c08b87cb1939)))) (q (q (q (w 0x13c3db85210fb2 0x219c6c486bb13ba 0x21fc6e3887f109a 0x2e1c27b853c809f) (w 0x51e25581468cef 0x14f429f84f918fd 0x1f2e1508b268d77 0x262e46b8a8d1469)) (q (w 0x283636886c11469 0x2a0e6e681771505 0x235c1c5817d1599 0x14fa5d6c35d05a2) (w 0x235c2d18acd02fa 0x2eb61ae8bad0c92 0xc1c1c5817d0f6d 0x27745d64de385f2))) (q (q (w 0x9d454187d9022e 0x201c1ae8de31b9e 0x213446c826904de 0x2bb61928aec9507) (w 0x27742908a8d1b5e 0x23543278dcf1506 0x201c1ae88d904ee 0x1922541c26904de)) (q (w 0x219a5d6c53f0b46 0x235a541c04f1506 0x27745664daf959a 0x5641838dcf91ae) (w 0x1f646ae81170f6e 0xd741b08363100e 0x2364027884d10ce 0x193c6a34de99506)))))))) (q (q (q (q (q (q (q (w 0x23646f18dae9bd7 0x45c0be8157109a 0x37a41c681770fb2 0x2774433804f1506) (w 0x37a667f82e69507 0x1984372848119d5 0x28d42ea835308be 0x1a0436189bb13f6)) (q (w 0x2b3464e83030cfa 0x277409287b70fb2 0x15ec2128cd702ee 0x232c0ab862d0b8a) (w 0x19241c588d70b6a 0xacc1ae8605064e 0x9d41348791100e 0x233444a825104de))) (q (q (w 0x190446a884d100a 0x21344c58866959b 0x277464e498b8692 0x21344c586c90cce) (w 0x35743db8ae30fb2 0x2b341ae8361100e 0x262e02788671506 0x335c0ab82f91b9d)) (q (w 0x45c4c5838d0712 0x2a0c5668ae30fb2 0x201a4c5c04f10ce 0x16743194acd86c2) (w 0xd843228807065a 0x225c4c184fd06ba 0x18146e9459d919e 0x225c4c184fd0c67)))) (q (q (q (w 0xbe46d74ae3919e 0x56457188071982 0x16746a28cd70f6e 0x277429087d9151a) (w 0x262c541804f10ce 0x15ac1f9858c809f 0x11041dc459d8ace 0xba24c5c5e713f2)) (q (w 0x7fc4694a83829e 0x2b8e08e8dac951b 0x34c6eb4ceb8cda 0x28f60ff8a3c9b5b) (w 0x15026d7ca5308a9 0x146c28f898714c6 0x150428f8a629b9f 0x180c5134dd38a7e))) (q (q (w 0x17cc6f285f69baf 0x1a343ae85491bcb 0x1aaa2a4c66d0cc2 0x4a446546b78d6e) (w 0x2b361ae8acc9bdb 0x37be03f807b0cb9 0xd1a6f8c1f90481 0x193446981ff02a6)) (q (w 0x1aac35a86bd0d86 0x54e32881b318fa 0x11dc2f489d50a7d 0x95c0ab88d50f22) (w 0xde41bd825104b2 0x7fc1a086c10da2 0x225c4678d8911a6 0x268c0a988d10ca2))))) (q (q (q (q (w 0x13c41888d910fe 0x2d0a0a9c867109a 0x23543c889d588ee 0x1ade35b825904ae) (w 0x2b9404d8ded0cb9 0x2774402889512b6 0x1adc0d881ab0326 0x14846c488d303fe)) (q (w 0xd341a7834b0fb2 0x21fc4d1865102a6 0x21344338805119a 0x54e46c804f1062) (w 0x262a35bc17f17c5 0x2b5c45c498b894e 0x1e424d1c0831b02 0xe3c566828100f2))) (q (q (w 0x22e40be82f91bc6 0x2d0e18387b715ae 0x28ba4d1c9a305c9 0x2a341a34a2f8a8a) (w 0x1ad44d14a8d8d86 0x225c4678dbf151a 0x236235ac831109a 0x1ad444b88cf1686)) (q (w 0x213443381531b12 0x37020a9c04f1062 0xa840a481510da2 0x5c44bf8da48293) (w 0x256a0a8c897119e 0x1f640a88d8113ba 0x21341508149069e 0x15c45178b168293)))) (q (q (q (w 0x6cc3a888d1139a 0x28d43a486c50352 0x235415085011b7e 0x1edc0b08de082a3) (w 0x5c466785428d6b 0x5441a787d90a42 0x194c46a86b50a02 0x52642681490c96)) (q (w 0x1f641a789dd164d 0x233c6d2897f02e2 0x235c150887f112e 0x64a0a8cdbf109a) (w 0x34c1208def03f2 0x1a94333815505be 0xdcc51a86c70d92 0x544325837506e2))) (q (q (w 0xbec17f87b71b7e 0x225446b814905fa 0x21344338805119a 0x21fc0a9804f1062) (w 0x5fc2358bd881a7 0x233c6d280750f22 0x20c40a980d3112e 0xc84403404f809e)) (q (w 0x170450a40d38632 0xd020a4c5e70bd2 0x151c2fb415183fe 0xdc61a4864882a7) (w 0xdce4da85511aa1 0x18142d084090c5d 0x7c458743759722 0x188424d85fe8b83)))))) (q (q (q (q (q (w 0x14942dd449b8c3a 0x17fe21585ba8a4b 0x1cf40fa86d70e15 0xf942a28c95007e) (w 0x15c42bb85b5154e 0x7042f285e9155a 0x6b4292403f8b26 0x32542d982410856)) (q (w 0x2b543bb87370d4a 0xd341a588d70a8e 0x171c40288cd0ede 0x16ea0fac86703fe) (w 0x16cc330842b0e86 0x1cdc14d83e5992a 0x235c2a38ad5147a 0x7fc2e38805119a))) (q (q (w 0x7d4129825510ce 0x16fc01f880683eb 0x94412b8c850f22 0x163c5c888670ede) (w 0x379201fc8d3009e 0x15f44a845778eba 0x2b5439b85b28b27 0x1ccc2ce46b58a8e)) (q (w 0xb3417846c58cc2 0x9444da470b858e 0x1d260ba8dd28e7b 0x1e4445c884d88d6) (w 0x225c46780750106 0x25fc6e28db29347 0xc443ec87b702e2 0x225c467837f1692)))) (q (q (q (w 0x195c45c49cd8ca2 0x7dc35a8411082a 0x944126824b0386 0x236432888d1139a) (w 0x13c46b886710fe 0x17741658648942b 0x26d41788cc31aa2 0xdf41bf834905f2)) (q (w 0x260c39e896d038a 0x28542a881c51706 0x233c469866b0da2 0x1944465804f112e) (w 0x19aa39ec87f11b2 0x37bc5944a158ca2 0xa6c15289cd145f 0x2014466889515ca))) (q (q (w 0x235c09281ff0ca2 0x234c50a86d110ce 0x21fc46c873d1062 0x3c415473d9196) (w 0x24a44e6c0c317b6 0xd141a787d8942b 0x1792546c1251346 0x2e446db88070b7e)) (q (w 0x23442a385670af6 0x2a9e0d481c5037a 0x19ec02788d7142a 0x232c4698867123e) (w 0x7fc3608a8c955b 0x194c46a8aad1062 0x219c46588d30cd6 0x2a8a360c73d10fe))))) (q (q (q (q (w 0x2a36433837d04a2 0x379420a833b0d69 0x1984347875d079a 0x159c2c083f30cda) (w 0x234446a85471276 0x7c0d481c5154e 0x254c50b8727142a 0x193456a87751592)) (q (w 0x235c3058805119a 0x219c092804f11a6 0x494546834d0696 0x1b04368886710fe) (w 0x1922402c8cb0e7a 0x9cc31181811bb6 0x2e1c2f385e304f2 0x13dc28e85bd08de))) (q (q (w 0x225c4678a630a02 0x260c64d8a50942b 0x179c5b9862508ee 0x34c6db85bf0bca) (w 0x28544df83190646 0x1cf446a8897119e 0x21fc4028653009e 0x7d401f88d0900b)) (q (w 0x234c1be825911aa 0xd3c4d187d8807f 0x2014418887f007e 0x1cf436086d110ce) (w 0x7d62bd8b1e807f 0x2cd42f1845711a2 0x24e40418ccf1172 0x7fc09283450d8e)))) (q (q (q (w 0x234c43388311196 0x235c43f865311aa 0x298c06989be8d83 0x225c46785bd0b7e) (w 0x21fc32988d50d82 0x1d243c840d3809e 0xd3c3ec8075199e 0xfc32988d501a6)) (q (w 0x225c46788051062 0xfe39e887f10ce 0x330a069c415146d 0x277401f46c1837a) (w 0x1cf656085b0807f 0xbd23a4ca630a79 0x11d44c148058186 0x1aee0bd86ba9063))) (q (q (w 0xfe01f8dc710fd 0x268e28d8a111ba5 0xc6c4038acd1b31 0x2856027803f062e) (w 0xe2c1c782811599 0xaaa50ac03f142a 0x1dc43e42ab8d62 0x1fc42cd88588d63)) (q (w 0xe541cc84c4946f 0x8f4126858894a3 0xaaa11ec2510352 0xdfa050c1870142) (w 0x2b2c38e42ab84c2 0x1b341ac4a8d81ba 0x1b3617d866c86b3 0x8ce119822b1909))))))) (q (q (q (q (q (q (w 0x1dfa551c0750f39 0x10340244aa780ea 0x2b0603b879e955b 0x20c4624b0f918e) (w 0x288c4a087aa963f 0x288c52287ae9283 0x291625a8d809447 0x1dba52bca570f15)) (q (w 0x446b34b4384b2 0xca43174c7d834e 0x1d43c54d518c0a 0x106e214841a9acf) (w 0xf3a6c4c1e31045 0x23dc6264da58dd2 0x36ce0418d68989b 0x36de3d083010f0d))) (q (q (w 0xbc2210c0650841 0x2c0088dbf8316 0x22243c188869b83 0x1cfa6e3c87d1102) (w 0x20c4324ddb8caa 0x378e65685889bc3 0x18c26f6c1c11985 0x3744274df38b1e)) (q (w 0xe742b748cb9196 0x545ae4df58746 0x180c3174b5d8016 0x37060798dc09bef) (w 0x24220c7c18f1b7d 0xe740e54a25944a 0x37e61d18dbf801a 0x2d1a6fdc34f0efd)))) (q (q (q (w 0xd626fec65104b2 0x194c5a14dff8446 0x143436c850a9687 0x129c25781088db3) (w 0x380e1e2856a9c03 0x381600980170d9d 0x2322703c0530cb9 0x1bb2704c84b0602)) (q (w 0x382e008800b002a 0x4400580150dcd 0xa8424285f69c1b 0x202444c89369c1f) (w 0x4a432e4e1191b6 0x1afc18a4127824e 0xc560ff8b188253 0x2f2235fc5bd1669))) (q (q (w 0x143a4cac485132a 0x31f258cc1230832 0x6cc6764e13844a 0x385e0d48c169c2b) (w 0x21da70cc0831175 0x386e43788731a8e 0x38761b0835d1a75 0x387e1b0835d1a51)) (q (w 0x388643981ff1209 0x37060d380151b81 0xb2607382c91a69 0x34d60ce81a10519) (w 0x1dfa606cc0d10e5 0x310c12d8789022e 0x389613e83889c47 0x54008800b1015))))) (q (q (q (q (w 0x38364798e0c9c4f 0x21da714c3c511fd 0x389a715c8e7024a 0xc6459b4e2791ba) (w 0x2d763cb8b5c9c5b 0x38be3da8c411535 0x38c603a8a9b0ef9 0x25d2719c0750f2d)) (q (w 0x1c2c66149758636 0x3ce60880f29c6b 0x38de1af835b1c4d 0x24a25d8c3631761) (w 0x386271ccbc91322 0x15e270ccde11252 0x270271dc2eb099a 0x53c1a34e3d88da))) (q (q (w 0x1e2271fc1ff0cd2 0x55403a8793024a 0x2f0c5cb89429c83 0x2f0e2b183dd1832) (w 0x246c41580331815 0x37b60ce8dec9817 0x128c59d4e438636 0x135a722c3dd1666)) (q (w 0xd847124e4787ba 0x69c0058d3e9c4b 0x15f449e4d3f8022 0x392e1cf89489c93) (w 0x3312527c3dd149e 0x1822662c1a106ba 0x502697ca331a5e 0x17e4324417382e6)))) (q (q (q (w 0xc42658a8e9c9b 0x393e117828c951f 0x21a2725ce4b08b1 0xb543f54e518232) (w 0xcc0e74e539a6a 0x395e68e838e9cab 0x2bf2682cd0515f9 0x1dc3d04e598b36)) (q (w 0x24a43ed4e5b9192 0x7b42b84e5d9576 0x1f7c7054e5f8382 0x3986252810c9c17) (w 0x1b3c38c8e490dcd 0x1e8403c88c89cc7 0x8d611a8d3280f3 0x2912699c2371b19))) (q (q (w 0x23ac6934a4585b2 0x31b62948c6c9a4f 0x2c626c6c6531b91 0xe9c6654b198a56) (w 0x356e1958d5a9997 0x320a4abc65312ad 0x341c4f64c838c9e 0x162e2aa858a93db)) (q (w 0x2f9a5cdc1851735 0xebc10f4be782da 0x5b60b68dc4843f 0x1492297c52f159d) (w 0x68466445258aae 0x2e60c380b8959f 0x26520a4c1a30291 0xec466549958a4e)))))) (q (q (q (q (q (w 0x32362948c8c9993 0x2f1210fc3a7043d 0x19445a345278a4e 0x262e683898a968f) (w 0x2252294c5290db1 0x1b661ca88b10ffe 0x31f25e2cc8311c5 0x34d467a4ccb8452)) (q (w 0xa046584dc586ba 0x67418d81e69963 0x32b20f3c1cd18ce 0x366c7188aa7022e) (w 0x5fc0be89590cce 0x2192633c15702ee 0x1dc3da4dc980ee 0x399e0668aba9ccb))) (q (q (w 0x7fc710825b0f35 0x150459685049c43 0x39a66518866965b 0x14f240dc81b1075) (w 0x1ee20a3c51b028e 0x1dfa735c79302be 0x56455d4e6d82be 0x39c655985409cdf)) (q (w 0x2af655e81591cd9 0x14f4736c4f9170d 0x29e653c8b2c9ce7 0x116c49f86110bb1) (w 0x32ac73186e70d9e 0x5c44b88b7165a 0x19ac3a383a70026 0x32bc72b4cab801a)))) (q (q (q (w 0x7fc6b24e5798ce 0x382c713811b105e 0xd8c72b8e6398a6 0x32bc1c5834906c2) (w 0x14847054e5798ce 0x199c2fc8b4f175a 0x389c27189591262 0x39d669488071ac6)) (q (w 0x15f41dd856f10dd 0x21a431087ff0af6 0x219c43b88731946 0x14f45198bac9947) (w 0x260c5e8897c9cef 0x30e46558bd18a32 0x30e44558bd09957 0x34640d484b303fe))) (q (q (w 0x1d842a88ca31956 0x9ec3ba87030cd6 0x94473b8e750346 0xc6c1c682f9063a) (w 0x328e6338caf1cae 0x328c4598bd10e61 0x39dc73a81a304f6 0xbe418d831d071a)) (q (w 0x328e6338caf1cae 0x145402c81850db5 0x143c06380cf105e 0x352c08d86d91076) (w 0x1dd438184e3090a 0x17ec7138ad51376 0x24f449885550b0e 0x358c6298e0b09c6))))) (q (q (q (q (w 0x387c5668c4d1c1a 0x328c1a4836106c6 0x395c17c831b063a 0x314a063cc67195e) (w 0x389c70584851036 0xe3473b85110a42 0x32bc4ba89d7189a 0xd241b18e62819f)) (q (w 0x275c4ba8807019e 0x31e6338caf018e 0xd8466181e31a7d 0xc7c4fb8bb3071e) (w 0x31e6338caf018e 0x2252067ca790a81 0x138c3e0481b94a2 0x1dc4604a5191a6))) (q (q (w 0x143574a798f32 0x151c25d8b06800b 0x138c3d187c51576 0x1f0c73387e48d5f) (w 0x9dc53f86b898cf 0x1f82651c9750b12 0x234443787bf1cce 0x2354633887291a3)) (q (w 0x21dc73387e898cf 0x267a655c8d90f8e 0x1db4178499f86be 0x159c014868a8edb) (w 0x398e0bf8c389caf 0x341273ac0771189 0x2e6a73cccc303c6 0x7fc48b4e7b80b2)))) (q (q (q (w 0x34d669a8e789cfb 0x1b0273fc17f1865 0x45c1a146c1833a 0x3a0e1c3824c9d03) (w 0x3a163e281590fcd 0x26bc63f8a5d052d 0xc5c5f4429788e2 0x333c4e08c3897d3)) (q (w 0xf745734e8782fe 0x237c5e288e695cf 0xe1c0bf8d34978b 0x142c2f6861c9a6b) (w 0x389c6b7857d062a 0x35946c38d29189a 0x1162744cc531c1a 0x2f44745c39d073e))) (q (q (w 0x3a240d1827b1872 0x1d8c73b85110a42 0x19343ba87110cd2 0xbe418d838112b2) (w 0x162469a8caf1cf2 0x16dc224868a97a3 0x139427380c90aae 0x39bc64a8b070b66)) (q (w 0x382c0ff85471c92 0x361c6948d63189a 0x199c6298e0d1aca 0x1c9c56a873712b2) (w 0x298453e4d358eea 0x32b40618e3f052a 0x199c32685891c82 0x30e42c48b0312b2)))))))))) (q (q (q (q (q (w 0x5dc0bf8d350346 0x33d417c831d0636 0x162406384b50712 0x20ba67ac15717a2) (w 0x2c0c73e81ff1c46 0xd8c326817f1bc6 0x162467a83490706 0xc7418d8d3499eb)) (q (w 0xe3c1b1836105f2 0x2f4467a838d195e 0x2f462c480c7096a 0x1db257ecb5515f9) (w 0x149c38282951272 0x21d42a388691a96 0x149e439857d10e2 0x149a3b6c45f126d))) (q (q (w 0x199c72e45279af6 0x199c4688527019a 0x17ec2dc876c8a4f 0x149c46b88d30f22) (w 0x15f448a89130626 0xafc33388d118ce 0x329c3dc4313885e 0x1edc3d187ad0f8a)) (q (w 0x16d432485110626 0x9441c28c830bb2 0x23442be817f0e22 0x5f4333817718ce) (w 0x358a189c5f902ae 0x2b347058c531cce 0xc4c724452786ba 0x1dd439387631256)))) (q (q (q (w 0xe241288c830aae 0x319c66086c10a4e 0x5dc468877713f6 0x2564333815702fa) (w 0x2c1c064868a8627 0x151c55d8c3b09ca 0x235c3ec87910f6e 0x39a452883f50d5e)) (q (w 0x17642ab842f0626 0x149c1c482511906 0x319c65588d10afa 0x1b040bb817d02fe) (w 0x199c0ab8bd11982 0x27ec3ba872712b2 0x392446843138eee 0xf321facc671956))) (q (q (w 0x32406280710dd6 0x2aec2738b0700ee 0x1f643c887b70a8e 0x244c48a86af11ae) (w 0xfd42be8e6914a2 0x5fc6338cab11a2 0xc4c17c831d02ee 0x25643ba86670e4e)) (q (w 0x1dc3be431382ae 0xfd6137838e879b 0x382c2888ca71c4d 0xe2c22d83630a7e) (w 0x19ac17c8711129e 0x314c6268e4912b2 0x32bc65988070afa 0x9444a844e59342))))) (q (q (w 0x358c22d831d071e 0x139426d84e30a82 0x201c6948d870afa 0x32bc4d08cb31c1a) (w 0x15aa189cbd10626 0x11ec1dd85f7184e 0x2e62272c4d309ae 0x1fd40db80b7009a)) (q (w 0x3ac074803901f2 0x159c27280290186 0x19d448f874d160e 0xb6431087670ec2) (w 0xe63f988610afa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(22,569517707961641409315949715604),(26,747680010643497031),(27,3122240455364105195389349438561857214248787978),(28,88868043832212519306305474776476741368483914323553098157011443729),(31,14362869846),(32,7674638261117061898385),(37,109412682498185),(39,14362787926),(45,544755279439118145865691332752),(60,1117005966950203439),(80,282270278373146871828672757766),(81,13651108582381641228307),(82,127242468005662085500534803),(84,8117414157133615882380),(92,2028404386284037923462673126735878),(99,7896075758889675243567),(103,9150548945243297022104),(105,109411771653779054783848495),(120,117659959230615),(121,6789212565475876470904),(136,614088687900872197106937569428),(137,8117414157133615824923),(147,122407096840672632358789126),(148,2434136759790973803798492227059736),(149,1278107),(150,93698835389548385819475990),(163,959370085461631116),(164,75264524556531677361733805),(168,11585037196439035723823),(169,13651108587333000773682),(182,1026927378205712529),(185,66498041368780108440174737),(197,873790146729820294),(198,873792345753075846),(199,7158165463545855164550),(200,124804368777350),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,107214464712872),(215,13208413748962376736809),(218,2089335797133173826439968242941962),(219,10846928735012546469894),(220,10847144907794660253702),(221,411078048925814595148352666896638757109794),(227,127005405601927),(229,8523413684433464967302),(230,16175136961),(231,1035923583082487942),(232,1035927981128999046),(243,74962293182696661584371862),(250,13208918204898341642343),(256,2170465435547780508135207559380998),(258,10994520702001000833034),(259,10994736874783114616842),(260,10994736881380184383498),(262,11678351531),(263,11544125578),(264,11678343306),(271,1121528813668868272),(281,1121528813870096557),(282,130302598029450),(286,6308634663),(307,2271877487495047783011337424404514),(321,9664413743),(327,1080969475564880016),(328,864754357286756416),(331,8412683686441143943313),(335,11437247068317056942099),(339,11289668611578937106450),(340,282280554095039643588122443794),(341,96718788228417968478093329),(343,12215287987),(344,12081062034),(356,534855084556336815274632355976),(361,66801121396443998319747208),(393,614090803521191644442253066334),(394,11585037213481465954351),(428,247606446115881701997610811420),(440,134156258082877),(441,1117024664486863023),(442,75264487744095128357609640),(456,869295894964731965),(466,14794739153262386675778),(483,16617114724944771795730637837180223498),(486,83572548034584),(487,12027736546106405347334),(488,12027736550504854511622),(497,1040450275608019079),(498,4036587345214876296287292840751223722029154338),(499,69521204589668203077222534),(500,64685206127272410331078795),(501,1035945575865442438),(506,869295894897696928),(508,127243279833567804797796360),(525,262471398731836522570574807046),(527,13826097355),(528,130305953980587),(529,13691871370),(534,12322848430735546228806),(537,113813078196362),(550,8412683685344517996683),(553,114363102478407),(581,12470404365078758055954),(583,14363033811),(584,117661972979858),(585,14228807826),(589,931043344366741608341088698420),(601,4722789847626051567654),(611,1026940026482221263),(626,7505377983709173572520184189345890),(633,136903627759817),(637,9187505488733100589209),(641,1026942225639678146),(657,1026942224498704541),(658,33853944681719847509622818),(660,57491443542417847953778846112267059206),(662,284758853980834210783664201807),(663,3247018808627060539418),(676,503637843795665278203456558679590902759458),(677,194621209362531),(678,194621209395299),(679,1884387),(680,227),(699,123324084731801904668377138),(705,2454431560583041301546289728946210),(708,11677712430),(709,297137347494716228791800496162),(710,13282196226605859799080),(713,38690090848697360352673840),(718,891425031574052344718489354278),(719,1117024664621465768),(720,1080992019110232232),(721,15906513073),(722,1117024664621220008),(733,1639371844329504812),(736,1040455771153162409),(738,131957301805228),(741,38689869442725882091987023),(751,14564352151),(767,1639371844329496620),(768,1675405039931916340),(772,136355885252788),(783,316949224343168704206558650393),(793,136903694753973),(800,16712081601),(801,163354646046384696539016463816118745096239),(806,28992077918),(810,14351864145614343323654),(811,1035945575932575878),(812,14499438098204019736582),(813,129660319644891343849947155),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,316946806048744554688024018976),(819,3514655),(820,3547451),(821,27717009502),(822,14315123789751604543522),(823,14499591230488700059682),(825,3449113),(826,3547417),(827,9187564041576644100256),(828,3547421),(829,3383583),(833,1121530462063755417),(834,4722789871266356789270),(835,2150183021712667094620374800023562),(836,14794739135668052885538),(838,3187043),(839,3187015),(840,68915892985502365178314899),(841,3186983),(844,2150183023526277184971203076702218),(847,3383599),(850,3481903),(851,3547439),(852,117269494144196338226946082),(853,11437526296992653131814),(854,3219763),(856,113262583087121),(857,3383607),(858,38689869460746878073782314),(859,120960172171409),(860,8892141388229699272872),(861,1026941674339901585),(862,3547447),(863,1121528813870252237),(864,101167352111273),(865,3416379),(866,487304290122605574901487157182466651111458),(869,13208332681418425950255),(870,960671696029278924051612762146),(871,1035908187906162790),(873,316949224343213728106459562016),(874,11744403495),(875,3547457),(876,1540348726412509251),(877,2028448957264014187361744988487686),(878,14647165200672710262850),(879,3285347),(880,14942313105852063088706),(881,80273610948722),(882,15052993570294320398402),(883,1080944184179867760),(886,702641815480746012),(887,534854176828936409132123234440),(890,3481935),(891,3514703),(893,3187027),(895,1121526614914212056),(897,3449175),(899,3514711),(901,103916131229862),(904,3514715),(907,12876277769596593307714),(908,1116972981198831736),(909,80273610948714),(910,1288077325875019802),(911,113261375783006),(913,316946806196426614562297086022),(915,3449191),(916,1121528813870399686),(919,3210003717241516040217),(920,113259362271279),(922,3023211),(923,3416427),(924,1634898480936575074),(925,3481963),(926,13356379571894910541866),(930,576509136654090295),(932,9187505490382368030880),(933,12685009069),(935,287236849347309189185243791398),(936,3449203),(938,1400682712608161842),(943,2332704912893443004169322554957849),(945,3449209),(946,9187505488733436240066),(948,122408203798455938494070850),(949,9664610351),(951,4722789856972772868128),(952,118211460325511),(953,96718234826095207838384153),(954,28186771550),(955,28455207006),(956,10551960978765352484889),(957,38688983926947801589170246),(961,100949254004974105169363023),(979,684627416971264024),(997,38689869402176441069002778),(998,963152109616575732607795412998),(1013,1121502422705299632),(1014,810743601982406702),(1016,819754099772031030),(1018,80273610948666),(1020,864771402066083904),(1023,12618090910408166268998),(1025,117657945169943),(1026,101167352037399),(1027,963869287847886934),(1029,80273610948698),(1031,64080595611984007657504902),(1033,11677720622),(1035,96718788228419618752167965),(1037,1540348726613663766),(1039,4722848418613416312911),(1041,8560329705972183711912),(1042,1121523865061171383),(1043,13761568335255637671942),(1045,100616455241874),(1046,9187582063123053093072),(1047,4722789854223926640666),(1048,1026942225102684305),(1050,103367400792108542938767439),(1051,1117024664621359281),(1052,596757225045801650684908077250),(1053,104575551798932480008347677),(1054,7969961822627082592394),(1056,972895730904776839),(1062,9187505483234871058577),(1125,117659958722583),(1160,864786795631353905),(1161,196819561537603),(1162,196819561537571),(1163,1072111691360620170398830813226),(1164,13893189833),(1165,1035943925054292115),(1166,126453501706287),(1167,3383655),(1168,2629919),(1169,136902151168153),(1170,2941231),(1171,1035913683047817277),(1172,1288079525166710806),(1173,13872496542763753201752),(1174,15435874331),(1175,3088695),(1176,4722911482202540408888),(1177,2454451367926602397904283508342822),(1178,36574286196931022469922886),(1180,3481959),(1181,38689869460746878073749542),(1182,4722911475605470642232),(1183,4464634545523806421080),(1184,1116992773347090489),(1185,74962256293719262832951494),(1186,118211393175687),(1187,1040456872678252694),(1188,8412692695292820635842),(1189,113813212455110),(1190,1116998273120780461),(1191,1020120928945452853645913292880),(1193,3547423),(1194,11142297321521979711530),(1195,11806425149669892284448),(1196,28723642462),(1197,4722789852024635015190),(1198,8855139778499468304443),(1199,13960339527),(1200,792328777972380189047449387040),(1201,101167352135703),(1202,13893157009),(1203,936862535705477259),(1204,132502896615594),(1205,2629947),(1206,1044962122311065775),(1207,132505648357536),(1208,136349106503727),(1209,125907034644600),(1210,1085473625350676640),(1211,132505648308384),(1212,114363101438023),(1213,1026942225102790850),(1214,1026939476189397152),(1215,1026934527514378393),(1216,128457260727661745998151750),(1217,125359158264002),(1218,87971198615630),(1219,1026937277300465858),(1220,954878032853188672),(1221,8892326058356624605360),(1222,2810167),(1223,1292563883072208918),(1224,2810143),(1225,28413003779752411122581526),(1226,856757874586225719177231654945),(1227,2547999),(1228,14765719633),(1229,26599578134329822517215302),(1230,96768768712843),(1231,869290946961080477),(1232,106114617548960),(1233,75264524628596418225111197),(1234,1040432131183337622),(1235,1121496924475826326),(1236,819743103379947574),(1237,7932924192900087103622),(1238,14315123807345938333762),(1239,14430003350),(1240,1085473625686343855),(1241,1116999922856960055),(1242,127005875372207),(1243,1085494516742807727),(1244,1425454),(1245,3416411),(1246,2842967),(1247,1121528812863504568),(1248,127008023118031),(1249,118211460325577),(1250,8412710711340664742082),(1251,1117010363989803073),(1252,132505983918158),(1253,136352327802993),(1254,100617059352599),(1255,132505111470256),(1256,2941271),(1257,1544791853705510950),(1258,132505916383377),(1259,132504104575136),(1260,1035945575462789254),(1261,9150620988535831134255),(1262,1753183),(1263,127005875364010),(1264,126450683011155),(1265,85769557909565),(1266,15503745190),(1267,16643981407),(1268,13208413754460270542886),(1269,972895731307430035),(1270,9150670557827942449320),(1271,16443138194),(1272,106115154436265),(1273,1035913683047768091),(1274,126454307012635),(1275,16711983288),(1276,132505715417264),(1277,3481969),(1278,1116994424628682904),(1279,96718788228417968880746513),(1280,11745411121),(1281,6494024117452704669832),(1282,118761685803158),(1283,1035927975893524519),(1284,136905572950073),(1285,15200693613227128848416),(1286,11843327642267988451354),(1287,316932297315501120111107112986),(1288,1085492868750647490),(1289,2028404384168011861222355525255174),(1290,117658482778198),(1291,3416435),(1292,132505110683697),(1293,2941243),(1294,38690090808156164995727385),(1295,11879669898),(1296,11745444009),(1297,1116998270905163831),(1298,136351119769643),(1299,8892357580805304344770),(1300,31133455732197912253710374),(1301,96718788480624496352821280),(1302,113643491664804369251631160),(1303,247607957531410640065261748242),(1304,13651108582383788974135),(1305,136355885293748),(1306,11585073225236054728730),(1307,75264229273503114548084790),(1308,100059182391339),(1309,7121204408759574691976),(1310,38689574254271261716135983),(1311,132505916866767),(1312,1080959577744744497),(1313,1080943079768596527),(1314,83568722632727),(1315,127007553347785),(1316,8412683686994054316182),(1317,12885680192),(1318,118211393167510),(1319,8523422702080295076047),(1321,1026942225639629000),(1322,8855301946026721869968),(1323,927847086018789423),(1324,74962293209726508034818248),(1325,9039931536143424225474),(1326,1026940026482163906),(1327,864795044385005724),(1328,1026938926433222791),(1329,1121521666105114818),(1330,100616455241779),(1331,1116998273120706712),(1332,864749956622573611),(1333,1026942225236975816),(1334,111227632512639596887867472),(1335,1035933475129811008),(1336,114363102093451),(1337,136903694680169),(1338,75264635363109006095352008),(1339,1914089222441615402),(1340,126457662799974),(1341,132505044336838),(1342,8486326530506415587462),(1343,106115020226720),(1344,14497194144),(1345,1396146124410372123),(1346,136905573728361),(1347,106115221528736),(1348,13208377720165357658150),(1349,14765596832),(1350,3209985700644520198170),(1351,119310837670039),(1352,136905573990569),(1353,100065222246447),(1354,100067236249654),(1355,11812593707),(1356,106114617524369),(1357,1288077324331466777),(1358,2842911),(1359,120960037953681),(1360,4722789871818260496410),(1361,131951059927087),(1362,2028466290842674116885172300431366),(1363,85771571027996),(1364,136903627784342),(1365,1080982672120594589),(1366,1049431081818857606),(1367,1121528813870252208),(1368,2028466291749516060052333485178886),(1369,1026940025743884441),(1370,7626978365443625745080110658355225),(1371,12765628834750780792861),(1372,571997214079711165617330774162),(1373,10551960980964577091606),(1374,85772108693537),(1375,29922832695026112912244742),(1376,9664610383),(1377,900821639964467334),(1378,1544765462205054998),(1379,9187505488733838868674),(1380,576512431497625622),(1381,1292563883072307222),(1383,9002952466407603216561),(1384,1035925232752582790),(1385,10551947485560401297437),(1386,27918336094),(1387,1026934527514648729),(1388,16174932170),(1389,9187577559523492823249),(1390,118761215697041),(1391,1044962122311327951),(1392,72542670448848202592682128),(1393,14351864159359312551942),(1394,4722789853673566847002),(1395,132506655056079),(1396,118761685926023),(1397,113261911916591),(1398,106115490029721),(1399,113259361812527),(1400,1950088878576943126),(1401,69521204589670402503540930),(1402,109413756493959),(1403,1121523865061089449),(1404,75264635363109006095343816),(1405,136903963369680),(1406,8486331036855090684078),(1407,74962293182703809416765640),(1408,15906570445),(1409,9664544815),(1410,1121523315976560841),(1411,13208413754460270772294),(1412,96718788228419618550841369),(1413,950360688727310483),(1414,1121523315976634537),(1415,13825605746),(1416,1121523315976364201),(1417,70126220951341723301773506),(1418,1040455772629557383),(1419,1121530463808970968),(1420,1558304301049856011),(1421,1080992019110232231),(1422,1121496924475826311),(1423,131955220676655),(1424,1558296054712582203),(1425,2271877479334687806636249575604240),(1426,1396163716999209010),(1427,4722789854223926706202),(1428,122105197422654854925770786),(1429,106114683740217),(1430,9150548945242827260056),(1431,9187577545777651245257),(1432,1121523315976626377),(1433,1040450275608510671),(1434,1121528814205984976),(1435,136903694680245),(1436,1121530462130938039),(1437,118761685942470),(1438,10551947470165225160721),(1439,106115020071065),(1440,1085494518957547718),(1441,4169387534761486311456),(1442,13758603409),(1443,4464535439940503601184),(1444,38689094508320405579890717),(1445,2312442300053332916468614301057042),(1446,18943669405368483423012558906721632274),(1447,1288079527045734425),(1448,100065222451254),(1449,1085473625686147217),(1451,1121528264047395029),(1452,13893156939),(1453,106115489857593),(1454,810742502202146832),(1455,3039519),(1456,113261912653878),(1457,8486466158589753491590),(1458,8486466158589753491595),(1459,69521130771167260872106184),(1460,8486466158589753524424),(1461,1040450275608289415),(1462,132506990485703),(1463,132502896590993),(1464,70428415458710187276583046),(1465,132506990485680),(1466,1117020816129196199),(1467,931043344366741608341088960596),(1468,9187582055974079889602),(1469,1085473625417711761),(1470,118207567044679),(1471,1630361895557636173),(1472,13318999609771288756258),(1473,127008761258150),(1474,15200693613226860347424),(1475,8892357585203552075936),(1476,247615514129579598823826194466),(1477,16617195862012337906097615701350211602),(1478,2028404384168011861222356129300486),(1479,70126220951343373106135234),(1480,136904768413877),(1481,8892357585203753402528),(1482,14430118089),(1483,127008090284233),(1485,247605539200129040543652315146),(1486,4722888963654916227154),(1487,1121523865061097589),(1488,117109666349102),(1489,136903627743435),(1490,119311374639250),(1491,118761685901513),(1492,1035927981598785670),(1493,123616834470152191827386402),(1494,1098999267975372960),(1495,1612398074985767010),(1496,106115221397649),(1497,1121502422705299616),(1498,8855486620551492485288),(1499,972895731106373779),(1500,130306088231117),(1501,10551947485560669921312),(1502,13208332681419164295238),(1503,14564352146),(1504,1040450275608486035),(1505,9150666051479267893455),(1506,111230326070596805665177648),(1507,1121523315305160857),(1508,12618090910408166268950),(1509,9150670557827942441133),(1510,111225898316026437949849648),(1511,27808651550416138681237526),(1512,614090803521097063351916167262),(1513,1026937277166174402),(1514,9039931538342447481026),(1515,1121521666373656770),(1516,1121521665501053088),(1517,11745411210),(1518,114363102494858),(1519,1044962122311000233),(1520,27506309415048039130251290),(1521,120960171901073),(1522,1121528814205788361),(1523,8412647649397586469009),(1524,869295345544462493),(1525,128106460790951),(1526,1040428282691272873),(1527,1085497266528559277),(1528,11745443879),(1529,96218676338727),(1530,1896072624640639014),(1531,34760011924705551143452694),(1532,131957301805227),(1533,8486470663288824971398),(1534,3367548648892260790728930442054176270729756678),(1535,100617059123335),(1536,1040432681274695830),(1537,873794544776331398),(1538,7933036814229268979851),(1539,1040455773166624934),(1540,69823804979453883109982342),(1541,8486452642841458229398),(1542,1080943079298834479),(1543,111829918476942290041921591),(1544,15369437304),(1545,1878064824006098994),(1546,1396163716999208998),(1547,11437499272096421175334),(1548,125908511481958),(1549,15369633904),(1550,128107534688406),(1551,75264635255000071962632344),(1552,1121528813870399654),(1553,68916926151805774565998749),(1554,9187505488733301915808),(1556,14832722058),(1557,1049465171377447046),(1558,1035947225669755014),(1559,13651113095330943262770),(1560,1121528814205796553),(1561,131951059927119),(1562,9664323642),(1563,13825605690),(1564,13825605679),(1566,1540279456911474743),(1567,927827290380263451),(1568,113260167282715),(1569,131951865233435),(1570,13825851536),(1571,113262583087151),(1572,163425616307353245215308726278),(1573,797233348962942992),(1574,98967590600818),(1575,8412584591307564245127),(1576,564559297937638673671957897362),(1577,98967590600762),(1578,8412526042313250930856),(1579,864790096045736000),(1580,8523413693231168536710),(1581,8486466149785069477952),(1582,101716571013289),(1583,121510397894802),(1584,1117025214175502509),(1585,101716638163113),(1586,12416573609),(1587,708174245916323503652739989536),(1588,8892375604000108069040),(1589,1035891143395270746),(1590,12322906976431257542726),(1591,923341288442667156),(1592,9187505475537685807239),(1593,8486321992267675230262),(1594,53199082463666751790989448),(1595,6715263390865646919705),(1596,7195099482442733838508),(1597,1121502421899878560),(1598,1026919682631098536),(1599,1026937277300359313),(1600,9187577558973266985127),(1601,13577348635934797389872),(1602,1121528814205984944),(1603,103915661418669),(1604,8892357585203820658882),(1605,1121526065158389941),(1606,12765628834750780792858),(1607,69521204589671502350762184),(1608,1117024664621359272),(1609,131957033476281),(1610,13355929156955920621615),(1611,1121523315976298665),(1612,13893189777),(1613,9003074067446503940253),(1614,10551960980966120595481),(1615,1121502422369714342),(1616,824254949143756935),(1617,72844901899247160209948718),(1618,9150404799260976144438),(1620,1117024664621293736),(1622,9664151599),(1623,106115154485408),(1624,869295344739156113),(1625,869295345141883040),(1626,9187451444437322227862),(1627,1080981022584717456),(1628,1103483076057931942),(1629,6752183951195412414550),(1630,70428415467721786926940354),(1631,106115221553325),(1632,106115221545133),(1633,101167352152230),(1634,9003092092840800952501),(1635,1099010264769462444),(1636,132504641339545),(1637,1067478468093370536),(1638,132505178587183),(1639,16174948399),(1640,128104917229737),(1641,15637799081),(1642,13893181578),(1643,136902151209113),(1644,1121502422503882858),(1645,5387097863744825974831),(1646,918845935957803149),(1647,8486321995566612815926),(1648,68916889262825625693470880),(1649,8412683685894341279904),(1650,564564738694185799157019934888),(1651,14564319433),(1652,72846340947968885301567633),(1653,2028404386283927211470834052063238),(1654,13208386729564038815782),(1655,153825742750172195952898288667683769876514),(1656,106115154485424),(1657,8412584592956764577964),(1659,96718788444595699669393440),(1660,75264635309051514633855159),(1661,8412539555311223431340),(1662,96768768704647),(1663,11812593703),(1664,72846193216375464522023087),(1665,11806492703664571342873),(1666,8486331036855224877224),(1667,16175112368),(1668,31133086873891927057096778),(1669,614091105974070521880817033383),(1670,74962293209725405503029423),(1671,75264635363083714307678375),(1672,8486466158039460298886),(1673,8486466158037581258886),(1674,75264635363083714307678358),(1675,515045625596097268704669745178),(1676,9150666051479267508390),(1677,14462490573459618586630),(1678,828762948831158441),(1679,127558852468911),(1680,1117019159076413545),(1681,68915929865478614002499718),(1682,1026926829993599151),(1683,8486371567602402451558),(1684,1116991675178483832),(1685,104576031423285595711594522),(1686,13355924648408021327914),(1687,1117027412192166038),(1688,833266548190077079),(1689,1080969473349263407),(1691,13651113095330339184727),(1692,8412710712440646025373),(1693,124806650757288),(1694,74962256293718160435437736),(1695,1026919682631073959),(1696,8412526040113757872262),(1697,927820695726858321),(1698,1121502422705234089),(1699,113643749955257346237980728),(1700,8006783227888810475654),(1701,103367622207080622914215958),(1702,136903225057464),(1703,2028374673607142817089751238328326),(1704,136903694655641),(1705,968375087236792467),(1706,1040432681274720431),(1707,114363102224523),(1708,132506722099376),(1709,118760209195161),(1710,106114684625049),(1711,11437499272096421175318),(1712,10201325592),(1713,810742502202212376),(1714,98967590600810),(1715,105562780467247),(1716,927840490828922958),(1717,85769020989467),(1718,828762948898177171),(1719,10469466139),(1720,284758551638698843234070356047),(1721,75264524642109965081100456),(1722,79170139275311),(1723,1026939475719635104),(1724,11142481971305725157414),(1725,117657945194519),(1726,13825605722),(1727,284753714275001728556503113753),(1728,117659959230487),(1729,85768014348315),(1730,10469728283),(1731,1035926881885814886),(1732,70126220951324129169359015),(1733,16711983320),(1734,13577312602188029632529),(1735,136355549028417),(1736,977393279795666972),(1737,594274090083935937877033230476),(1738,1035911484024561697),(1739,869298093920878737),(1740,869298093786661009),(1741,117657408553007),(1742,117659422294102),(1743,1010195646232350740450671951938),(1744,10847144907794660253719),(1745,9150666051479267565734),(1746,14462706763836066160646),(1747,1558357077675171899),(1748,7342512083313423121744144143638577),(1749,1914089222441812010),(1750,14351864157160289263626),(1751,8412710712440176369864),(1752,136905573728409),(1753,927840490828922927),(1754,132506990280849),(1755,9150404794861318774800),(1756,16174932043),(1757,1085497266528706761),(1758,118761148645521),(1759,1040455771824242862),(1760,8412544060560386654376),(1761,8412688181794434162833),(1762,8855306450726129352848),(1763,100953792367942524675424320),(1764,13824901137),(1765,1396207697397170198),(1766,7896075754493575372886),(1767,75264044981717607803781277),(1768,127005405601961),(1769,9187505483784626897053),(1770,8412688191692320538769),(1771,75264672261099652355055810),(1772,8412692693643553161369),(1773,13466420430076284846086),(1774,7674750854956036858001),(1775,8412706208291061620930),(1776,13824901167),(1778,112443752355270242096021554),(1779,10884029392041627942946),(1780,11437774055445365186582),(1781,13872496542763753201720),(1782,127005942538409),(1783,1823994136123162642),(1784,11142099159290017587238),(1785,1121528813870317752),(1786,15571148995),(1787,136903694917816),(1788,127006680727726),(1789,5756032705081943482384),(1790,36574175430877293685628960),(1791,269901153960467280018316476444),(1792,8154420235271450837128),(1793,13208332681419566997542),(1794,126456924520550),(1795,14942159960921925107718),(1796,9150512902143969075257),(1797,810742502202245148),(1798,1080962878159519856),(1799,111829881506892948957519927),(1800,27203930336646697224339496),(1801,1026919682966642856),(1802,108203104088588605979025455),(1803,11437733490063571353655),(1804,1288142746280001558),(1805,931005871798895127404382470200),(1806,124807523311784),(1807,1116998823144915064),(1808,8855085706165807865899),(1809,8855139796090580492315),(1810,132504104665261),(1811,98967590600794),(1812,8855473044873370263623),(1813,16643981339),(1814,136903694672053),(1815,86445796863649464919375904),(1816,86443804561210571946721306),(1817,15369109551),(1818,103916198355110),(1819,869298643206905946),(1820,34759975017706603835293718),(1821,69823804979456082334638231),(1822,1085494518219399313),(1824,10552186180188405760022),(1825,127006546518185),(1826,1103508916796055759),(1827,1040450275608486038),(1828,38690090848697360352739384),(1829,1026940026280861894),(1830,129757137567861),(1831,8855504605810728960144),(1832,3892551707),(1833,616568195125877223662843969680),(1834,1035937327380496551),(1835,487301631484064890391735115939970007236679),(1836,616566985941969825737838313646),(1837,136353267449976),(1838,10552240223384739512342),(1839,1040455771018895529),(1840,65289853522526062416937096),(1841,113262650990639),(1842,113259898404881),(1843,86441664482177448709169177),(1845,83572548124705),(1846,72846193337990247385137305),(1847,10551960980964375732246),(1848,8412652158497255063705),(1849,8892357585202343837849),(1850,131955220676625),(1851,9150575955844133167264),(1853,247610677356250354299502420008),(1855,1080970024246444111),(1856,1414163272303001629),(1857,869296444653486241),(1858,85772108447777),(1859,8892371093252379779119),(1861,1695939)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400873,get4 s2400873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec5678607130d 0x3724273cba71306 0xbe46608c5319e2 0x21b44f882370072) (w 0x21c443a854710c6 0x149e2e186488073 0x314c51985c386c2 0x132c4b3818e8d17)) (q (w 0x2fd2357c0eb01d2 0x1abc17a87750352 0x1a2c18b807710ca 0xe429c853514ba) (w 0x1eb43e887890a8e 0x21b443a886310e2 0x5fc0be817702ae 0x33b201cc57d13e2))) (q (q (w 0x330c6b28c4d0352 0x6a44028e5c8d17 0x14d459d46af93d2 0x16d435786490776) (w 0x33c466382511906 0x17e4660868b06ba 0x199c39389fb05f2 0x1dd43bb8e49127e)) (q (w 0x55c2be803912b2 0x361a01cc9f102ee 0x62c6628d27133a 0x261c24684a31056) (w 0x27c429d84d308c2 0x29844d78a4d1306 0xec1fc46eb91d6 0x12044d6858708be)))) (q (q (q (w 0x115421284110a1e 0xf44375853914ba 0x237c32c86550dd2 0x230438889af00e2) (w 0x1dd406180c50192 0x1e64564807712b2 0x23ac48087bf13ea 0xe440888a511d2)) (q (w 0x5f40bb8157096a 0xe65e8831302fe 0x10742b581a917b5 0x29744a484550776) (w 0xee272853909d2 0x232450b87270186 0x1dc56a87751592 0x1fa43d08547022e))) (q (q (w 0x240c487890910ee 0xc4c01c88fb116e 0x5fc0bb815717a2 0xeec2da87228073) (w 0x34c469784d70c92 0x314c1b08cc104d2 0x21c443a854713e2 0xc5c2738cf087a3)) (q (w 0x260c29d845b07a2 0x3724431886d174e 0x2f44189803909b6 0x3a0a1e8c17f0f12) (w 0xeec4f486af0352 0x55c72e80c309ae 0x1dd439389590cce 0x136c0bb857d07a2))))) (q (q (q (q (w 0xf465e883130072 0x1dc06186eb1181 0xfe64fa87991592 0x285c39380c309c9) (w 0x45c56a87751592 0x242443b87e90a8e 0xc4c1fc83d1121e 0x5fc0bb815717a2)) (q (w 0x124a01cc03909b6 0x133c29e80e90a32 0x24f41dd84db09ae 0x1a2c2a382f9160e) (w 0x1c9c2be8d65189a 0x32cc6c38d290eea 0xc4c01c8caf1342 0x26bc01d403997a2))) (q (q (w 0x39fc55d88c50186 0x23cc0ab81770fca 0xee482854710e6 0xec65789a11c19) (w 0x285c39389f11216 0x256456a87750cce 0x2f44189803911fe 0x2c0c0fa876a8073)) (q (w 0x162423481cd08ae 0x5fc2c48c3902fe 0x7d655d87e08077 0x199c3938cad0076) (w 0x79c4ac87750186 0x5dc0ab8589018e 0x35a201dc03902fe 0x1044713841515b2)))) (q (q (q (w 0x361c62685470b66 0x2b5439b8d6503fe 0x25d465789d718a6 0xee01c85890076) (w 0x9dc6308d0719e5 0x1c7a01cc0390076 0x5fc01c85511786 0xe3201dc589018e)) (q (w 0x79e29083631cee 0x1c7c189c3611b31 0x15447218bc31b66 0xec2c480c7195e) (w 0x27c469e403b8072 0xee01c803b0aa2 0xec2c48e87018d 0x260c5c943d18072))) (q (q (w 0xf4465789d7034e 0x15747218589018e 0xe401d81cd0b22 0xe601c803b136e) (w 0x32ea01dc3bb160d 0x2cc41540c781ce 0x7bc04943d185ee 0x117e18887c487f3)) (q (w 0x120643286851175 0xce2063c0c70f4d 0x63c0ca819901ee 0x34ac43e40c7818e) (w 0x381a07bc8891102 0x231a272c193003e 0x127c1f344e7878a 0x17da1f3c493075e)))))) (q (q (q (q (q (w 0x54a2c3c1870312 0x24ec4444153890a 0x2402345c887111a 0x139e5e484c309ce) (w 0xaaa1f3c3e717f5 0x2bfc1dc42ab861e 0x1ba61d984630d5f 0xac416582c70c91)) (q (w 0xf1422b88ba8dd7 0x1d360598b0a8e3f 0x19223b3cc5b10f9 0x2dd4126476d86ca) (w 0x20162a38d2c8f4f 0x14c445d48d190fa 0x5843da45318a56 0x24de2a8857891a7))) (q (q (w 0x29824a8c52b11bd 0x26de29889dd01d6 0x26dc4fac52b11b9 0x2946295880a936f) (w 0x20ca566c52b11c5 0x2bfe29588338506 0x14ea585c4cd08ad 0x14ac4704b559306)) (q (w 0x167c023840e96eb 0x2e662778d8a808f 0x23925e8c4ed174d 0x261c5aa4bf58a56) (w 0xe7c2274c2796ae 0xe742674c3b873a 0xbe44994c5b8742 0x2cc1e882f30352)))) (q (q (q (w 0x136c2be85df0926 0x3a452840b389d2 0x27744db896709b2 0x7fc65645df8a62) (w 0x7dc1c2824b1026 0x104421b85b30c92 0x292c22a85310d6e 0x1cdc3b08a2d0622)) (q (w 0x2c1c2fc8725123e 0x14fc2ef83bb126a 0x27d42988a5d130e 0x13c46b084e909b6) (w 0x2fd45ba85470166 0x2942059c9dd12a2 0x2cc2efc013002e 0x1cd42e840b3936e))) (q (q (w 0x2bfa392c64b0b5a 0x290239ac3850496 0xc4433282510496 0x16d432487351496) (w 0x192c20880650e4a 0x55c235845b0afa 0x2fd45ba85470a7a 0x261c26784a312a2)) (q (w 0x27d42ef85310a76 0x35844db80e914a2 0x2b3405984d701ce 0x1c96298845913ba) (w 0x1d2c17982cd0021 0x29443758649037a 0x13342518c0b07a2 0x27d44ee89b7091a))))) (q (q (q (q (w 0x303449487928e6b 0x1db40c0493384b6 0x82c0088cf10c0e 0x2e84126824b037a) (w 0x3a40738a511266 0x94439a84d30186 0x16d44a987470bb2 0x2c1c391872d123e)) (q (w 0x2dd42a387250776 0x15f45fa89dd0c96 0x261c235845b12a2 0x26dc2ef85310a76) (w 0x2cc29e815713ea 0x29ac22a40b3959a 0x27d44c180b28e47 0x177c4ee853117a2))) (q (q (w 0x13bc61340b3936e 0x2f442ef80b313ce 0x26dc4ee853113ea 0x28fc61684568167) (w 0x13a427686ae8e4b 0x2d5239ac46909de 0x2cc2348735174e 0x26dc2ef89f513ba)) (q (w 0x15742af85e28167 0x1c8e39184d29267 0x301a059c0b30a61 0xf745e0883d0322) (w 0x27744e080b2926b 0x11a429849678a62 0x38ec3174a4192ce 0x1544528cb331786)))) (q (q (q (w 0x177c52e8e4509ae 0x158c4db8c1907ba 0x14c423080b31482 0x37b2059c9dd12ce) (w 0x5f452545c18b82 0x2cc295884e92cf 0x14ae2958868936f 0xc1c18089671ac1)) (q (w 0x3f40764967936e 0x135c317802f1483 0xf747228bc1180e 0x277427785310166) (w 0x292e61d87348167 0x1d8448f895f160d 0x151c5258acd145a 0x13a44b38a4f12a2))) (q (q (w 0x277429d853f09b6 0x2dd42988bf513ea 0x342ef495f93ce 0x277457d895e8bbf) (w 0x1d1c536881292bf 0x28a448f81a90366 0x26dc32583bb160e 0x11a4566857d08b6)) (q (w 0x1d54172464b8a62 0x135c26780c308f6 0x26dc29582a10c96 0x118452e897d12ce) (w 0x14c44fa85df13ba 0x25445fa8b750a8e 0x279c2a889dd1786 0x14ae298895f08d2))))))) (q (q (q (q (q (q (w 0x25f429580b3184d 0x11a4232846114ba 0x14c44ee855112be 0xee2059c5df13ea) (w 0x13bc27688fb116e 0x192e1e989828a57 0x2cc4fa85df1305 0x25ec29889dd1386)) (q (w 0x177c4fa85310166 0x14c627187b48167 0x21621edc3db09a1 0x134642587871b1a) (w 0x19222efc58f171d 0x2ccc57c475595b6 0x13bc6c584a1095a 0x204e1fd84ce895b))) (q (q (w 0x247e47988af0771 0x19aa4a8cb951305 0x288c422466b8166 0x58c0ae877e92bf) (w 0x1a1403b879292cf 0x120605984810166 0x25ee05981250a15 0x25ea4dbc1751869)) (q (w 0x25624e1c929153a 0x5743ed49598166 0x1f4c0ac87ae93bb 0x27d60b087a293cf) (w 0x1e2a514c16110f5 0x292e43e8a2d80ee 0x1502536c59b15ed 0x362c53a4acd88ea)))) (q (q (q (w 0x2bde134824c94eb 0x27d257fc1771ba5 0xcac1fa49f582ba 0x2b7623a8adc87eb) (w 0x2dd643e81630f1d 0x2e8643e86511191 0x2fd647386511101 0x272e4e58d8f1115)) (q (w 0x156c0cf855d1045 0x282e1a78a0a9817 0x263e059898f02a9 0xde2606c30b0cd9) (w 0x7fc1a34c2784b2 0x329e38986691606 0x32ae464864f1189 0x32ce484864f1209))) (q (q (w 0x32ee473864f11c5 0x2b32662c15b0031 0x193c47f4acd82fe 0x2b3461c4cf59206) (w 0x185c30a80369a4f 0x185e0928342806f 0x222a695c4ed1305 0x25041bf495d92ba)) (q (w 0x1dbe059876e9a6b 0x279a2c4caef0b11 0x5643da49e793ea 0x4643bc4aef8fae) (w 0x2cc3e387e910ba 0x1e640d987869ac3 0x162605985889b1f 0x1502691c00b1a45))))) (q (q (q (q (w 0x5bc19b4d9989e2 0x12842538af282df 0x1dd605987749b67 0x2d1a03cc65100f1) (w 0x5743ef4b478166 0x2a860598aa09bc7 0x36ce5798db3191d 0x34e62918d39172d)) (q (w 0x1af41bf8bf305cd 0xa545074bf38dae 0x71460082f705f2 0x5560598154941f) (w 0x143225fc0b3097d 0x2cc285450d8166 0x142605985088a17 0x1312261c0b30985))) (q (q (w 0x2cc26044c58166 0x143e059850e8983 0x2aea225c0b30895 0x2cc4ad4abb8166) (w 0x24c6059893092b7 0x2b52326c0b30c99 0x2cc3bb4ad58166 0x187e059861e8eef)) (q (w 0x2b22572c0b315c9 0x2cc2164ac98166 0x20ee059883a885b 0x2e7249dc0b31275) (w 0x2cc5a44b9d8166 0x24fe059893e9693 0x2c9a3bcc0b30ef1 0x2cc64e4b278166)))) (q (q (q (w 0x28f60598a3c993b 0x12ca35ac0b30d69 0x2cc11e44b38166 0x20be059882e847b) (w 0x2d0a6f6c0b31bf9 0x2cc3e54b438166 0x37f60598e488f97 0x319a703c0b31cb9)) (q (w 0x2cc7204c678166 0x38fe0598e6e9c77 0x328a720c0b31ccd 0x2cc49e4ca38166) (w 0x206e059881a927b 0x1a2a01cc0b30071 0x2cc07b468b8166 0x139e05984e681ef))) (q (q (w 0x264a2c9c0b30b25 0x2cc34249938166 0x2ce05981f48d0b 0x179c22a843716cd) (w 0x1d441f41f588d2 0x22cc4c14e438f3e 0x11a45dc4e4591ee 0x2dbc0ff883e9c93)) (q (w 0x1f9c3e281810e5e 0x21d450f8c4d06ca 0x190432483490456 0x166c3118b65120e) (w 0x39242f185e7166a 0x2bec531850111ae 0x23dc7228a3f0a7e 0x28fa50fc4691166)))))) (q (q (q (q (q (w 0x13f461885990dfe 0x313250fc469143e 0x18ac318860503d2 0x87c6188599045e) (w 0x2d52724c8f709fa 0x264a5aac8f71166 0x75c5a64e5d819a 0xd0c1a2856905fe)) (q (w 0x1b5c334893906ee 0x216a5a6c7090e0a 0x30c0688e6785e6 0x2f842438b4d09ce) (w 0xd9416387e70236 0xd241158c4d0566 0x55c20a8649078a 0x188c31482511202))) (q (q (w 0x241c43a857b0b36 0x179c59a8bd911ca 0x14042de87c50bc6 0x235c5aa84db14c6) (w 0x2234724898315f6 0x23d445988f70c82 0x2b025a6ca1f118e 0x231c5a68e4988ee)) (q (w 0x20c41f4a1f943e 0x39a638384c2969b 0x12fa562cac50981 0xe742ef49d393a6) (w 0x156c50845df8e52 0x398c29f47298746 0x39be0af878a9cc7 0x30a273bc24d1371)))) (q (q (q (w 0x2d8e5b18455000e 0x131273cc0831371 0x34456249919322 0x39fe04188929cfb) (w 0x360e0aa89291b05 0x26e2741c0751371 0xb4419942498492 0x1afe23786be9d0f)) (q (w 0x12b623284ad130d 0x944744c9b51371 0x18ba746c37d19ee 0x277a747c3191972) (w 0x231a748c9b5044a 0x1502749c08312ca 0xab46a9498b9316 0x27ae07489ea9aa7))) (q (q (w 0x210274ac4310bad 0x30742d0484181d6 0x3a5e132879e983b 0x1b02045c08b0f3d) (w 0x3c0774e9983d2 0x75c1204e9b800e 0x2fbe2df8bee9d3b 0x2aba74fc603162d)) (q (w 0x162a750cb35045e 0x3a740dd458b83c2 0x3e404b81548377 0x28ec6264097818a) (w 0x4e61af835b0272 0x28ee19583251899 0x25608485030129 0x3a8e29e8acd0a45))))) (q (q (q (q (w 0x102c299813b0119 0x365c5a6413b8a46 0x2d360ab86b7118e 0xd6c09c81ef1899) (w 0x55c751813b169a 0x1b8a09cc8f71166 0x79405a8745006a 0x2141ad8c4d055e)) (q (w 0x127c09f817300d2 0x136c29f8c7f0956 0xe442d8a5d11ae 0x3a8c531890f0c9e) (w 0x23dc4598b4502ae 0x9d4749883e806b 0x148c20583fd0126 0x27f409c80350a66))) (q (q (w 0x2974327803901e2 0x55c7518a63121e 0xd647b88b3168a 0x11dc049840b1659) (w 0x297401a890b050e 0x2d140ab8ea314c6 0xd65d888f71166 0x1e7a034c8250071)) (q (w 0xd63e2803502be 0x17aa037c06f0119 0xd474240858c8e 0x20fc22a8730806b) (w 0x11042f3828704ee 0x150429f8ab314a6 0x55c66488b311ee 0x56c3f3408d806a)))) (q (q (q (w 0x13e429e85230127 0x23423b8a110f3e 0x55c45988f71992 0x1184398408d806a) (w 0x1f9c09e80f18a7e 0x2acc41f810702b6 0x356c13781eb0f3e 0xd445988f70502)) (q (w 0x41e0ab838b071e 0x41c09cc35d1899 0x55c1c7838b0456 0x31bc049879e820f) (w 0x28ec0ab838104f6 0x40c45988f71566 0x25435d4093806a 0xd7c3f3815b0f3e))) (q (q (w 0x414049838d0462 0x55c45988f70206 0x24e01a81071476 0x1b8c3888da700cd) (w 0x42405a8959007a 0x12bc25088e50256 0x1f9c0ad879f18fe 0x89c1af8875055e)) (q (w 0x55c45988f70462 0x261c39840958a22 0x1e7c0ad87e70a36 0xe34134827b107e) (w 0x24c29e8541012a 0xc9451d890f0c9e 0x23dc083831d065e 0x242c01a81571166)))))))) (q (q (q (q (q (q (q (w 0x9ec721408d811a 0x24e01a8a3b04d2 0xd7c3f3815b0115 0x404049838d0462) (w 0x23401a81571476 0x1e7c14081388117 0xe2c11587e702b6 0x2360ab808b071e)) (q (w 0x2acc41f851f01e1 0x2cfc6268d5b04de 0xe2c115808d02da 0x22cc47b808b071e) (w 0x223201ac03502ae 0x22e3cf803502c6 0x23dc0ae816d0fcd 0x22c01a888d1166))) (q (q (w 0x23633586d08117 0x223404581610f89 0x7fc5724035806a 0x24e52389828117) (w 0x116204ac15f0f5d 0x7142bc40b58866 0x4062428aa081e3 0x143a082c2a11519)) (q (w 0x80c5584107890a 0x2a7428741398a1e 0x10c191810e8277 0x1f0c42c879d02f6) (w 0x2d3c56980770186 0x11c42a1413d82aa 0x1e744c1891f02f6 0x2d3c03b813d0f86)))) (q (q (q (w 0x2e3a09ec8af11e6 0x376c2dd41738aa2 0x28fc49989c483d7 0x260a118cc5b08d2) (w 0xabe6c58a3f17a2 0x316c4e58d8b17a5 0x362c4c3853b0c96 0x102e62d82311396)) (q (w 0xccc60f81a1198d 0x2a442a88a510867 0x25f4301862f01fa 0x2d5c72383b718b6) (w 0x8c620582311396 0x2522205c6eb05e5 0x2fbc14444418776 0x146e2778230893f))) (q (q (w 0x24cc61d8a4f0d5d 0x272c23484e909da 0x217a118c2310a36 0x260a28dc8770ca2) (w 0x24cc61d86479b76 0x192e4e58a3f08d2 0x1cc64468651121d 0x272c51f863b0c95)) (q (w 0x2624329891e8c97 0x28ee301862a9313 0x31f2523cd57041d 0x18bc1668a91044e) (w 0x344a528cbf90c92 0x192254ec20f000e 0x2232113c5bf044e 0x22025a6c90b0ca6))))) (q (q (q (q (w 0x24a689c87f090a 0xca463e40939876 0x11a449943318662 0x2234082884498fb) (w 0x16f42cc8b68820b 0x369e2f38aaf0bd2 0x17743128b630c91 0x2d8e6d385990b1e)) (q (w 0x260c5f285990dfd 0x11a461d8c7d147e 0x18dc3174be58c96 0x315a6ddc64b0a76) (w 0x192a6edce0d0ca6 0xc8c0c04e85965e 0x14842a08dbb1d27 0x2d326ddc64b0a76))) (q (q (w 0x19f44dd850b1a26 0x36ec4228ad30232 0x8c443f88810fa6 0x55c29d85210a22) (w 0x247a689cbe50a82 0x147468986531d0a 0x18dc5f2853b0a32 0x3a4c3174d138a76)) (q (w 0xeac4be864b0c06 0x11942308989076e 0x36ee5f284471a26 0x180c54884330c5d) (w 0x2d3415088728867 0x55c31782f9151a 0x21641db83ab12fa 0x10440834e858c06)))) (q (q (q (w 0x36ec6218e849d47 0x119423089890c96 0x8c446a84471a26 0x10ca6ddcbe50ca6) (w 0x1c5c28b4e8582e2 0x2f2421484e10e2f 0x19fc4dd87030a1e 0x4944e18b3d0cfa)) (q (w 0x3345a68873090a 0x36ec09881710f86 0x22b4478879d11c6 0x1254118865311aa) (w 0xedc1d5897d02ae 0x344c23284611312 0x2442270cbe5088e 0x13142ea83bb01e2))) (q (q (w 0x19fc340870313f6 0x2d3442f8485167a 0x376c64d85510b6a 0x18ac742857b0632) (w 0x116c5ab8a910c5e 0x222c3c5864b0c06 0x8c443f80cd1102 0xeac4be81710f5e)) (q (w 0x11942308989076e 0x13845f284471a26 0x24462428b4c8bab 0x217c74981570209) (w 0x17541db83ab12fa 0x138443f862f05f2 0x262432586030462 0x344c230844708ca)))))) (q (q (q (q (q (w 0x46c42f410597ca 0x22042ea87d3020a 0x13f44e5410589c2 0x2424328888889c3) (w 0x34a43288c568bab 0x2f9667381048c97 0x1c6638c86510ff1 0x344e3e386510f5d)) (q (w 0x26226ddc4851cf9 0x3a16223898988c2 0x194c442887b0771 0x3a1422a4ea5923e) (w 0x272c0828be509ee 0x127c3244e8595b2 0x369c2f186230b36 0x41411884630b7a))) (q (q (w 0x1ba42348b66893f 0x16b2753c9cb16cf 0x1cec1dd85650b92 0x130438280b51272) (w 0x2d342428547019a 0x14043b287af16ca 0xe7c20884db1116 0x221c440823110fe)) (q (w 0x22245f281051d0a 0x188c3b64b65910a 0x9cc2f18c570302 0x14fc0fa85bd04da) (w 0xe7c234850114c6 0x4147428a530462 0x22146b389b917ca 0x8c44428ea716ca)))) (q (q (q (w 0x1db6742839f17ca 0x8c44e588fb16cd 0x1944742839f17ca 0xd946914b658eda) (w 0x9b4139839f0302 0x8c45b28e851b4e 0x127c2f186230c92 0x2f645f28a530a02)) (q (w 0x2d940828a63086e 0x21ca24fce85073e 0x2f2438489531252 0x238c3e18b4d019a) (w 0x2f640ab849f11aa 0x3a141cf84db0462 0x414280876d0ca6 0x1db43298c1b16ca))) (q (q (w 0x1db62348988893f 0x41422384f7093e 0x2f8224fcb6517ca 0x146c4c4c485024a) (w 0x115c1dd8731007e 0x13dc4e58bf508d2 0x104408284db0462 0xeec05a4b659d0a)) (q (w 0x1cc4242812517c2 0x2acc20e803f0a36 0x272c5fa850518fa 0x2f9408284db0462) (w 0x2d94742839f0822 0x21cc329885e96cf 0x1f9432987d297c3 0x220432988e29837))))) (q (q (q (q (w 0x25241dd89891acf 0x298c35f8b4d17c2 0xe7c208810509b6 0x2d9c5b2849f1d0a) (w 0x376a082c231007e 0x6940cf81a31266 0x111c3b64105820a 0x4160828b6517ca)) (q (w 0x8c63e186530f5d 0x235224fc1191acd 0x39723b6c87f0ca6 0x8c424f876d0882) (w 0x13dc53186bf1836 0x55c29d84db09de 0x41429f817b02ea 0x397468944419876))) (q (q (w 0x24446b349498776 0x2a6c33f87030982 0x5d460d849f02ae 0x4140bd8231019a) (w 0x127e26d84ef0eda 0x21fa4c4c46b0209 0x127c5ec49c7938e 0x138427b8ea5076a)) (q (w 0x127e4e589891876 0x362c31b8b2f1305 0x30ec4e5849f0a76 0x18ec323449f9312) (w 0x31f44c48c3b09c3 0x191e4c4853b093e 0x21a4597c9531b05 0x264c2618d6f0e12)))) (q (q (q (w 0x24018882b1b02 0x115c1dd8c2d1caa 0xfc0fa828504f2 0x191c67384db0e6a) (w 0x127c63e8c3b0d76 0x262429f817502ae 0x4944a441f5820a 0x2fd428d8457007e)) (q (w 0x55c0fa84411382 0x30ec08286bb0a7e 0x136c24f8c7d1312 0x191c6738daf0c8e) (w 0x4164c4849f18fa 0x20d42da89810e09 0x7d62a383c50a5a 0x7ae10181fd03d5))) (q (q (w 0xa160d982a10e9d 0x151c69687390499 0x22ac53185d48883 0x224c5318ba0893f) (w 0x2a5c2204647820a 0x1c1650f87308883 0x194448188a714c5 0x298c5fa4731910e)) (q (w 0x127c38284411136 0x1ce62378d070c8e 0x3400980170e31 0x1d3e1508e7c8e33) (w 0x19444a0885d0f8e 0x1ebc4af874e9293 0x15e46858949108a 0xfc242899b0776))))))) (q (q (q (q (q (q (w 0x105438c8a5d1566 0x1cc42c78bf50a36 0x1ce42a8849f0e0a 0x341c2f2857b0c8e) (w 0x1ce6237845b09b6 0x2e3c4cd83c50e61 0x1c142a88485082a 0x297424f803f17ea)) (q (w 0x2e8438c864b034a 0x11bc22d84db020a 0x10542428d088e9f 0x177c6b28e271b0e) (w 0x322c01f87291ad2 0x1d3c50f84ef09ee 0x1ce42f0826d04e6 0x14cc22d84db020a))) (q (q (w 0x14b46fa87308e53 0x3400980171016 0x287c2778a63112e 0x191c2ed85b509b6) (w 0x11bc394855f093e 0x1c6408281728e73 0x1ce438c8a5d0bb6 0x5ce23787290abe)) (q (w 0x1cc4382852d138d 0x1c6452e8bf502e6 0x16d4323849f0e72 0x11bc26d87290abe) (w 0x13dc03c8a5682e7 0x5cc4dc8477020a 0x14b62c78df480f3 0x34009801719b5)))) (q (q (q (w 0x26e423b86471422 0x341a394c46f02e6 0x1ce60cf81a30512 0x5cc39c80790e51) (w 0x344422407988ee 0x34442e41738f5e 0x5ce0b986510f8e 0x26ec28781250a35)) (q (w 0x127c32384150e02 0x13a44e38705090a 0x13dc1d983b717ea 0x90450c80d28e53) (w 0x1c4c38786a70e76 0x146c09281ff0a1e 0x15e40d481c51372 0x1ffc39881730776))) (q (q (w 0x121439488351792 0x2fd420a87050aa2 0x13e432389c7093e 0xedc1d984e909ee) (w 0x2e82069c07909b6 0x32e20b9c1050106 0x714385864905a2 0x1e2c5a387a08a37)) (q (w 0x25044af47298f0e 0x41403b8ba08e73 0x179c12882790e52 0x146c03c853f02ae) (w 0x5cc4dc826d0c96 0x1e42f385e303da 0x29742048b8e82e7 0x16f40b9451b8772))))) (q (q (q (q (w 0x34c082851b0a3a 0x5ce03c89330e32 0x13b439881f5138d 0x2fd40b986af075a) (w 0x136c49985d50aa2 0x2e8438280d300f2 0x192a069c719020a 0x5ce0d2819f0346)) (q (w 0x14b444d81f51c09 0x298c24f800d112e 0x1c1403c84db0c8e 0xdda24fc0d309de) (w 0x221c3df885505fe 0x146c4b184e68a37 0x1c4c38686d70e06 0xd9416389f30a1e))) (q (q (w 0x23f443789e1082a 0x4144608d8711be 0x28d442b451b8692 0x46c0d486690e16) (w 0x21c43f189d30e12 0xd240fa8485106a 0xbcc42745d5878a 0xddc26182ff0186)) (q (w 0x1cb439586d70e0e 0x22043dc85470aca 0xd241e285d511c2 0x139a1bbc2c706ca) (w 0x6a4061856713a2 0x1756163870b05e6 0x34417f82a11589 0x12142a385d51096)))) (q (q (q (w 0x22ec46187b510ca 0xdde082837710fa 0x35a46b281f51c4d 0x19245f7851b06ee) (w 0x15ec0f686230c52 0x179c2f1815704a2 0xea428e85bd17b2 0xfc2a8849f0bbe)) (q (w 0x34c27785011266 0x1e426d81050e0a 0x1e40928be080f3 0x7d632988fe81a7) (w 0x1c044dd80d30a1d 0x2d3424284db0982 0x272c277876d082a 0x7d444340d380f2))) (q (q (w 0x1db406680d283eb 0x272c280823109de 0x34e03c8d6700f2 0x41443e86531189) (w 0x34c329890486ef 0x34c444807906ee 0x14f203cc07906ee 0x25ea069c52102ea)) (q (w 0x2f844dd8b211712 0x2b741188b4f0cfa 0x2214288898307da 0x306c3fb888310f6) (w 0x3da24fc07901a6 0x19f44dd81051222 0x127c35d8231169e 0x1e40698c1b0232)))))) (q (q (q (q (q (w 0x127e516887b110a 0x1c343a882910be1 0x14a2148c1190a16 0x55433e89bb0102) (w 0xa4423d84d30186 0x4640ab862b0bf2 0x2d345ec81f507fe 0x2e545cb8b3b1836)) (q (w 0x260c28c852107da 0x21ec44280790a22 0x127c3b687f71106 0x31b444441f59396) (w 0xeec0aa86810dea 0x1db426984cf0186 0x55c29d845b093e 0x46403c81f50a7a))) (q (q (w 0x221463f8a2c8523 0x1e40fa853b10f6 0x127e08280f687db 0x1de40418e891089) (w 0x8c424f871312a6 0x32dc5ab808902f6 0x464148847b07da 0x14f429d89cb020a)) (q (w 0x28b2148c07903ea 0x14f41488c1b02ea 0x7d66b3807903ea 0x23cc45786bb1865) (w 0x30ca148c1f50ca6 0x24121f6c1f50ca6 0x19f44dd850f082a 0x306c6218911169e)))) (q (q (q (w 0x7d432983ed01a6 0xa441188d6700f2 0x2dac03386e68463 0x10cc20f8a5113d6) (w 0x31fc3018b570256 0x414069808708e2 0x14ec47988af1396 0x23541f680790a7a)) (q (w 0x7d432982910462 0x8c60608108810f 0x2412148c6251985 0x4f433e89bb156e) (w 0x1e43b68c4302ba 0x194c28c85111396 0x148460d8d6703ea 0x18dc315413d810e))) (q (q (w 0x146459d83ff07db 0x194c47988af1306 0x1e44e5813d03ea 0x316c44b4087810e) (w 0x2c5c65e862a827b 0x107e4bb8d7683eb 0x180c219cc8f091d 0x127e11e82e6891f)) (q (w 0x146e59a85611421 0x14a63d086510f15 0x23c11a805d0495 0x17a42f38983081a) (w 0x11dc06982790a76 0x20c03b89b90a52 0x21c03c871902e6 0x260c31d8c3082e7))))) (q (q (q (q (w 0x8d604381731266 0x1bb40bd8b4f0f65 0x3400980170032 0x14243898953046a) (w 0x5cc50f8485082a 0x14dc2908511010e 0x260c2cc8ce8846b 0x24cc11a889b0f26)) (q (w 0x21c04180771372 0x8d629b851902e6 0x1c0c287814f0989 0x1e0c37886f31376) (w 0x2c4a206c415078a 0x1e642c785299bea 0x1dc3c98485081a 0x14ec22d847308ee))) (q (q (w 0x1e40828551046a 0x21c0b98a1f096a 0x11dc03b879a846b 0x22ac4c1440d8a76) (w 0x24cc3cd8279043e 0x14dc04180771372 0x5cc03c8235081a 0x5c00c4235810e)) (q (w 0x1e3420f45d58026 0x150423b80770f2e 0x8d60438079046a 0x362c4c1859907d9) (w 0x178422045df827a 0x3a7c31587990af6 0x1e5c3c98a110c06 0x11dc66789b900ee)))) (q (q (q (w 0x4f42ef853b081a 0x21c03c8235143e 0x1544586408782e6 0x2c5c74f851a82e7) (w 0x1d5416689be846b 0x26e2206c6050a76 0x22f4425824b0c86 0xbe474988c11122)) (q (w 0x26fc4328c9b044e 0x28ec2cd85e11ad2 0x107c43e86530ca2 0x14ec23b8473081a) (w 0x322474f86031186 0x287c03c88bf1126 0x21c1bb81051742 0x14ec644860315b6))) (q (q (w 0x41444988bf1742 0x89e03c808706ee 0x166429b86ff1861 0x224c20f82271306) (w 0x4145d088bf00f2 0x8d203cc08706ee 0x163c6fa8d690b7e 0x21e58b860502e6)) (q (w 0x2c2de8b05101d 0x2cd469d80150022 0x18140438a271d42 0x163c6fa81730ac2) (w 0x2e12043cb171d3e 0x18d431541058cd6 0x104453d42278bc6 0x1cdc2b285ad0776))))))))) (q (q (q (q (q (q (q (q (w 0x151c3ba8ad50e4e 0x16fc6b28d87189a 0x166c2bd80790b6a 0x55c4be4377844e) (w 0x370417c837f081b 0x1c9c2b381b3146e 0x1fb433587750da2 0x151c62b857b00f2)) (q (w 0x58c1bf4441989a 0x1d442b385f305b6 0x19ac3ba86d10e4e 0x18bc2fc818f146e) (w 0x151c62b857b00f2 0x54005871b189a 0x171c499859b0022 0xbe42068104831f))) (q (q (w 0x110413c8019031e 0x2c62b8d870e36 0x171c03c80150022 0x944113859b1266) (w 0x1922005c3770bce 0x63e2cc86251306 0xee420e8a7100cd 0x63c317440d8c06)) (q (w 0x179c112822d081a 0xddc0058bef032e 0x63e49982270b32 0x330c48d8bb716c5) (w 0x1c8a206c5e715a2 0xccc5b1864901c2 0x166c2cc89330c4a 0x9b40c7840d137e)))) (q (q (q (w 0x179c0058bef044e 0x151c42d40e186ee 0x24742b485650366 0x1c9c22b83bb1606) (w 0x15ec03c89b90eea 0x179c136827f044e 0x2bf20c7c3770016 0x1dc41368bef16c6)) (q (w 0x240c782b10bce 0x89c1bb800b01c2 0x386242850a8017 0x18bc16682af16c5) (w 0x2e113800b0c0a 0x63e43a8bf710d1 0x2a113c4850989 0xdea005cc3b010e))) (q (q (w 0x360c434408d811a 0x11a4005427f9c0e 0xabe2b08dd68017 0x59c432866b1415) (w 0xc8c64d87b50fae 0x18ac317859905f2 0x38b46b485bf1126 0x1d443ba42b194da)) (q (w 0x18dc64443778be6 0x21f403c82b10c06 0xac600588bf1126 0x17e423d81f51171) (w 0x1d442f985f71c1e 0x231c15085470eea 0x224c43288c31176 0x2c158884b1182))))) (q (q (q (q (w 0x1d1a043c079010e 0x15ba0fac5d90cd6 0x167a206cb1307f6 0x382443e444183da) (w 0x138c06684c08a17 0x166e13285d68a37 0x2a6a2efcb4910c9 0x1c1c262464782c2)) (q (w 0x1a060ae87d68c97 0xe32357c2590209 0x304c56a46f182ee 0x1bfe0bb8be88de7) (w 0x112628784490989 0x26e2380c1190ef1 0x179a382c0c31802 0x55c50a471988da))) (q (q (w 0x1c8e53b87768e37 0x58c43f8dcd1b39 0x1f62394c71b0f22 0x1c6c3c8872902b6) (w 0x1ca40af87b68e53 0x39ca38dc71b0f22 0x255a394ccc90a46 0x12bc060472b8da2)) (q (w 0xebc20182308183 0x18ac74386308463 0x1d3e39d87768e63 0x260c3b6c4ff15b9) (w 0x194c35747718d76 0x9342ee85708f6f 0x14642c88c688fb3 0x5c439445919306)))) (q (q (q (w 0xb6e16d859c8e53 0x1b4a3f6c6f712b1 0x179c2f182510af6 0x203e18389308da7) (w 0x26c2391c4150e45 0x13444224835864a 0x224620a850e89a3 0x213c4258857090a)) (q (w 0x357c3098c0e912f 0x1c4c35e80dd187a 0x121438687510e06 0x1c360bf8b508c27) (w 0x1c4e03c89611101 0x284a488cb07110d 0xd14029801f03fa 0x246e56a86c31592))) (q (q (w 0x252636887611569 0x257e08d834f105d 0x5a41a780790edd 0x39a44ac496186d6) (w 0x284a4bbc3c512c7 0x77400e821d0582 0x3ec1bf809701f2 0x9741308c0c812f)) (q (w 0x294a0eec37d06f6 0x260622a845707fa 0x38324c4ca8700f1 0xc5c18d8a330a4e) (w 0x13bc6d945278706 0x57440b499395f6 0x271e0ae87e49337 0x1b9a04bc09706f5)))))) (q (q (q (q (q (w 0x2b524e5c0e901d6 0x109401b49d180f2 0x272c267804d14ba 0x1f0c3f288d508f6) (w 0x2bb40bb8bc90be2 0x2e4448686150c1a 0x159c2b5857b0776 0x285c33987030e4e)) (q (w 0x5543ce867d0cfe 0x32bc678815704ea 0xbac6608e0d06ba 0x23c440c88ad0186) (w 0x6f40d488f3115e 0x39d201bc873024a 0x1134633404d88ae 0x1cb4462895308aa))) (q (q (w 0x1341dd856b00ee 0x55c0bf8acf0f3a 0x2bb437f82cb0dce 0xab41ae8caf19e2) (w 0x23cc1798cc11c1a 0xdc0e181bd0352 0x242c482854711c6 0x8a4324404d91fe)) (q (w 0x34bc12589830387 0x23144a98c67149a 0x22bc2b580770e5a 0x23fc485854711e6) (w 0x34ac29342eb920a 0x23cc45784d714ba 0x19fc381851a889b 0x113446a8c67090a)))) (q (q (q (w 0x5fc3ce82eb0776 0x9a44d0815702ee 0xc7470687c306c2 0x6a4486804d062e) (w 0x151c4718037037a 0x13647f890b120a 0xbcc66082cb1c19 0xdc026831f1a1e)) (q (w 0x6f447f890b0a8e 0x383201bc90511c6 0xc7c6878cc10c0a 0xde0de80370072) (w 0x36f2026c9dd1101 0x1d3c2d942eb9302 0x1ffc46584c2863b 0x21dc180885e889b))) (q (q (w 0x1836297885a8a4f 0x2f8a30ac9810a7d 0x1f42339c4ff14a6 0x1c4a373c7db1642) (w 0x36f237fc869009a 0x5743f446738ce6 0x19cc64c4713911e 0x238c09288728ce7)) (q (w 0x1d3e578864c8e5b 0x272e0cd85bf13d9 0x9024e9c2a115c9 0xc1c3d0424184b2) (w 0x26346af49dd8efa 0x263627180d10986 0x36b41a1834b0cd9 0x2b8c3664a0b829e))))) (q (q (q (q (w 0x2e45058ac912b6 0xdac03c864d0cd2 0xbf403e80810173 0x1b441be837f069a) (w 0x1b361b580790cd6 0x76c171833b06f5 0x282e1b5807903aa 0x231a30ac61512dd)) (q (w 0x32c342496f80ee 0x28560b88a8a9427 0x286629081710a7d 0xdda51bc7510be5) (w 0x5fc62243778a8e 0x23040a988b894a3 0x295e45d88c71186 0x1d22538c9bb13a1))) (q (q (w 0x1d262918b4502ea 0x3372113c3c5044d 0x30944be44398872 0x261c3b28b5694ef) (w 0x2ad661788e0950f 0x14e422b4ac591ca 0x2b7603c895895b7 0x17d62fa84851589)) (q (w 0x18bc562c4a30925 0x13dc6fb4af1977e 0x2c4e1288104961b 0x370259ac0c31591) (w 0x2d36305831f1822 0x30c1798295164d 0x22fc44983b896c7 0x224a5b2c47508d6)))) (q (q (q (w 0x362c6ea4b679876 0xfde1fb858a96d7 0x162e19185010c61 0x2e160bf8275071d) (w 0x16825c4c52d115d 0x298c3184b8f99a6 0x3fc6a48ada9743 0x2ede2658c2c81ff)) (q (w 0x6f41658cc101e5 0x182c17a82f31a2a 0x33025dfc039063e 0x35a25f0c039063e) (w 0xc7c0de8d0f0c0a 0x16825f0cbe10072 0x18b42048be5926e 0x314474782cb151e))) (q (q (w 0x224c18f89f704de 0x2fbe01c8c9f015a 0x2f845f78e350711 0x2f865df8039063e) (w 0xe2471a86391a1d 0x3fa5f7c039063e 0x3a3c07fcadb0062 0x38d466180ad1766)) (q (w 0x2fd601c831f193e 0x2fd468786051a49 0x2fbc01c831f13ee 0x11625dfcbbf17c2) (w 0x15b456d4be19296 0xe418f8b390c5a 0xeec4b18d9a97df 0x136c2548adb149e))))))) (q (q (q (q (q (q (w 0x319a56dc0c31372 0x25643a386670bb2 0x5dc4918b330cd6 0x2f8422d83b90946) (w 0x15ec2ca856d08ae 0x55c5f78adb00d2 0x3504115827b1766 0x27dc1288afd03c6)) (q (w 0xbb40178039063e 0x2aec43940699d16 0x32fa176c1570fca 0x7046a08039063e) (w 0xc7c03489f7005e 0x18e4640456d8072 0x1a41c4856d15b7 0x2b82034c039063e))) (q (q (w 0xe418f8e5317de 0xbac35b456d833a 0x15b40bf82eb88d6 0x27dc034819d039e) (w 0x1a60178039063e 0x32c41c7822b1a81 0x15b618f8cc2839f 0xd0a034c06917e9)) (q (w 0x1a8436181511ad6 0x8ac0794afd9af2 0xe42778cb497df 0x1e4412d8afc97eb) (w 0x199c718479191aa 0x3884711833f0d92 0xcfe55e879115fa 0x1e460bb83631765)))) (q (q (q (w 0x9446bc86a50eed 0x26e419f83490fd6 0x248c17982950352 0xc7c03482f517ea) (w 0x3ca19fc0390f22 0x5fc6588313195e 0x3cc19f8cac81e7 0xc7c17989b90c16)) (q (w 0x2fba034c0690072 0x2ecc1c78cb1058e 0x30e2079c31f0c16 0xb1e5df89b900d2) (w 0x144445d8c3f0201 0x13bc54f88c71172 0x2fa416a8b3919f2 0xe3c658822b1ad2))) (q (q (w 0x2194163817f1766 0x27dc5df80691126 0x2eca034c039063e 0xc7c4fb8caf039e) (w 0x12ac05380be839f 0x18141ae8b3705ae 0xa0413d8d40814f 0x35040e08ada817f)) (q (w 0x29c05f838906c2 0xbc5d881cf02f2 0xc7c4fb8c9f05e6 0x38343278d28814f) (w 0x32c46578313017f 0x5fc079417982fe 0x29e0348179014e 0x78c0e08adb0711))))) (q (q (q (q (w 0xc6c0ce8cc30636 0x7064f88e8281e7 0x1e720e7c64f0f42 0x1a407981cf0382) (w 0x2a8c4dc40f3814e 0x193c74187a08383 0x2fa40f341c18382 0x268469441cf82ee)) (q (w 0x196c3a941e3995e 0x122406280b70bee 0x185a0f3c125054a 0x285c3618de506a2) (w 0x17245d78458858f 0x1cdc2d985af0822 0xb5633f87270cfa 0x93c33681a91511))) (q (q (w 0xa6c16a81f703fa 0x19f433f8727058e 0xb563ab85470c9e 0x34a469781c30495) (w 0x78c70f8317070e 0x110c21b80668387 0x1a44375818b0b8a 0x330417982f50486)) (q (w 0x29844c181c30712 0x2d3c06188d9149a 0x79c32a82d51c0e 0x57c3f4807100e6) (w 0x243c56b85470f8e 0x208445a87a1116e 0x21dc47d8e1f11f2 0x33d465d8cb30c9e)))) (q (q (q (w 0x73c09585511a7a 0x34ac2e140678382 0x134c52480151a5e 0xf4441588d5062e) (w 0x1f0c06180cd05ea 0x4ae47988af15ae 0x1bac2d18bb90b89 0xc5c6788d5305e2)) (q (w 0x2f444c18af71c1a 0x19fc3818d4b11aa 0x2b5c3e1812b1576 0x1e7401b890b02b6) (w 0x23cc439890d115e 0x34f40e780670fca 0xde0e08cbb0aa2 0x2eb42998d2b019d))) (q (q (w 0x25f44bf8caf1466 0xdc6554067871a 0xde07980a700d2 0x34546878d6d01fd) (w 0x37146578605166e 0x14d43244069863e 0xee2095c62301ff 0x3a2c4c3418b97c2)) (q (w 0x2ce431b86030a76 0x4ae18f89f70256 0xd1c6cd85ef097d 0x2a9c0ff85b3022e) (w 0x1cdc3818b030ed6 0x1a8435184110d86 0x1d946568d79088a 0x136c18f89f70f22)))))) (q (q (q (q (q (w 0x18dc30183bb0772 0x209456f856f1bea 0x393c116812b0c5a 0x35041b087eb04a2) (w 0x15440d481c9160a 0x26e44fb8cc31a0a 0x30e418f8ae11b8a 0xdc07980a71372)) (q (w 0x10245478be48257 0x2e4459b8d151a1e 0x33046b481c18c0a 0x1a466141c3863e) (w 0x3702034c31f038a 0x33040e1806906ea 0x27dc07980a70256 0x115a01bc037063e))) (q (q (w 0x1852034c0ef0996 0x2f72053c4691266 0x179c2df85bd0022 0xc6c18b84691266) (w 0xe1c1c080668023 0x11a449986410022 0x14fc67389828023 0x19e234893312fa)) (q (w 0xbcc6a980eb00d1 0x12a451982cb0a0a 0xe140e685dd0c92 0x18f42f340698c82) (w 0x260c51f80690712 0x44234893315ae 0x329c286406980ce 0x219a079c283024a)))) (q (q (q (w 0x10440798d7b031e 0x3bc177829508aa 0x3352079c4691372 0x17a456880f3001e) (w 0xffc1ea83d707a6 0x28fc28884570776 0x19c0bf806919ce 0x2d9c4998ad70022)) (q (w 0x2944008c03708d2 0x275c6578d6880d3 0x4401b806912ea 0x1a65b18ac88023) (w 0x9dc6838cc119e5 0x341c68080370022 0x4601b801104ee 0x2a8a01bc9b51395))) (q (q (w 0x1e2a079c9710c9e 0x54c440412b88d6 0x2224443887f111a 0x221c1bb888c831f) (w 0x2a0e1c0791112 0x332a0e4c447158e 0x56c3c541cf8abe 0x14aa0f1c9670fa6)) (q (w 0x190404341e789d2 0x8b62388b64810f 0x87a0bcc17900f1 0x564720421f8762) (w 0xb2e3298cf68507 0x28ea16acc5b1079 0x14b411a42ef89ee 0xbce0bd8672846b))))) (q (q (q (q (w 0x2962155c6510555 0x316c57943139266 0xc6e62d8cbc862f 0x348a19fcdf50819) (w 0x6143434377834e 0x1036183898c87af 0x1992118c4070461 0x193c2c944438ca6)) (q (w 0x12a662d8db2888b 0x1132255c6531d19 0x6140f5444d896a 0x123e311848e83d7) (w 0x2eda282c6510da5 0x193c6fe452b8062 0x170e03c868a8b27 0x1ba21bac31906e9))) (q (q (w 0x293c16a46158752 0x302460383dd000e 0x185e0bb853c85ab 0x33ea328ce790021) (w 0xde13b8cf1006e 0x196e3d0864f0f39 0x1e143cb8039006e 0x440bf808300ee)) (q (w 0x196c4eb8ca2806f 0x1d2c6514665806e 0x26e43328d9702f2 0xdc008808300ee) (w 0x5e603b8b5c806f 0x1f9201bc0370071 0x394201cc7e90c9e 0x193c43b46659ade)))) (q (q (q (w 0xc7c68e467390e6 0x26e2343c19d006e 0x2d3401b41bd837a 0xe3c65786870d17) (w 0xdc678856c8d23 0x446608e788adb 0x6f2351c037063e 0x111c0bf856d1872)) (q (w 0x24da0dec6870022 0x7044dc456d951e 0x5fc0de8c3902f2 0xdc18f8011088e) (w 0x7064f8868a837b 0x1a420dec6a30379 0x6f44c48037063e 0x7020dec037063e))) (q (q (w 0x70601b831f1982 0x67459b856d06e9 0xc7c17a8011088e 0x33046824011806e) (w 0xc7c34383750d16 0x44345456d806e 0x1942008ccc1038a 0x420e0ccf10382)) (q (w 0x15b43438037063e 0x31e2008c6510382 0x190400841c184d2 0x5fc5bd4011806e) (w 0x285c2fa89e0806f 0x5044f3431f8de6 0x32c427414182ae 0xc4443b456d8f72)))))))) (q (q (q (q (q (q (w 0x7b45f645f58f5a 0x494432465197be 0x49444846879176 0x1a4618388e68d17) (w 0x1f3a351ca130f69 0x32c56446d38232 0xb9c15a80a08dd3 0x24a4440478585d2)) (q (w 0x25643b7866710be 0x149e29388428f23 0x216444583011219 0x212c35188648fd7) (w 0xf1425f46a39176 0x20f62348d56904b 0x153c2fb82951349 0x25e43ff454f8a8a))) (q (q (w 0x19fc4dd87030a1e 0x2312433c4850cfa 0x37442a48919c52 0x11602286ee91b3) (w 0x20e625385031071 0xfe01f8011009d 0xf5a04bc051012d 0xd0c1a08057042a)) (q (w 0x7e41a689169247 0x138c4bb497184a6 0x374c23a874892eb 0x1aec3b68a5292f3) (w 0x2aaa4c4cc991b7a 0x296a4c6cc7f08ee 0x278629080d31516 0x338c52e846b1319)))) (q (q (q (w 0x20b4324498d968a 0x27c631d85e2905b 0xf7459984a117a5 0x29262808dbc9477) (w 0x36c230fc4850c3d 0x33143764a518646 0x29660068013002e 0x25fc3cb815b0fbd)) (q (w 0x221252dcabd14b2 0x10e40ae809104ea 0x36f44c081a30fbe 0x148452d846b1932) (w 0x10e631f8d968123 0x14843ef815d110a 0x9d41fa8c549513 0x2a9e6cb835d1342))) (q (q (w 0x1ecc6b18c7f07f1 0x2e144d0835d154e 0xfe628c8d9704ea 0x1dc2020c2710081) (w 0xfe44f3827190f6 0x2a24290815d02b2 0x260c63f8ddc87f3 0x1ba553c26b0a32)) (q (w 0x167c20783eb000e 0x10c0208e0b1aa2 0x338c4c18d91154e 0x14843ea851918fe) (w 0x25d43f440418a3a 0xd747058c7b0072 0x365c13a89a1019a 0x1c6c02089e70f46))))) (q (q (q (q (w 0x1f843ea8c7f19c6 0x146429083f90fae 0x10654480910a3a 0x382a021c35d15d9) (w 0xfd40218b5d02b6 0x10455e81e31342 0x1144c140418a42 0x6740cf832b1566)) (q (w 0x11628e85190a42 0x1042908a5b1889 0x10142f085a08083 0x24658085c480df) (w 0x1ecc09e82f90ebd 0x354459b884910c6 0x69c3ea86e31c5a 0x3400980171136))) (q (q (w 0xcae28885211306 0xa4c0d3874906d1 0x18943248381059a 0xa4a1b4c1ed0aba) (w 0x69c63f8ce51a4a 0x2c3429d81ed0aba 0x15741958369166e 0xcae2ca858f03da)) (q (w 0x14f404482691889 0x1b3443443698a76 0x236c42788811176 0x37ea1f5c8091132) (w 0x1e43e58a4b00ee 0x2d4461a81251582 0x21f42ef87d687f3 0xfae03c83eb07f2)))) (q (q (q (w 0xfac2c58e9100dd 0x55c0cd82510302 0x292a1fcc089051e 0x18c417c859f820a) (w 0x177e03c825100de 0x177c0e2829112d9 0x182423085510336 0xa4614781a10766)) (q (w 0x231444586cd10e5 0x176440d88f11032 0x1dd44fd870309a2 0x2fac59d8d810eee) (w 0xa44398857b049e 0x66c12883f902e2 0x18240ab845b044a 0x1e423081a10766))) (q (q (w 0x371a148c089051e 0xfc3bb81050dea 0x1924148853c87f3 0xda4115822f0a76) (w 0x32a2148c53b08c2 0x68c0cd840516f2 0x34d46c0812c86d3 0x360a096c0790e72)) (q (w 0x4b40b8810d0186 0x232c13f410d82ae 0x1af4096810d02e2 0xcd432686d712a6) (w 0x6a4134804900f2 0x15c44118b3307c2 0x66c0d082511286 0xebc0ab85510346)))))) (q (q (q (q (q (w 0xda417784b10946 0x22465b86490522 0x8ac117853b0a7a 0x2ea400380b48093) (w 0x352c447402d805a 0x36043d78881111a 0x1e40ab802d1a6a 0x2ba45d4402d809e)) (q (w 0x1dd436b8703005a 0x9a403c83350c9a 0x8940cd81a104a2 0xbbc25884a3075e) (w 0x32dc324829106d2 0x8bc29d853d0112 0x2ca016c0490456 0x55c1768d61088a))) (q (q (w 0x199c07989588167 0x30c2698d8081e7 0x5f465680f30166 0x26e414789db0c2e) (w 0x116c1288049005a 0xa441b482ef0946 0x14ec29e80890c92 0x2422016c22b045e)) (q (w 0x12644488571456 0xe1c199817107d5 0xb430489871742 0x68c0cd81a104a2) (w 0xda429e808902ae 0x8bc324853b0522 0xbe41fc402d8456 0xee44c38ba1172a)))) (q (q (q (w 0x116c0d181a10c12 0x351c44740b380f2 0x1d84082888b110e 0x223a079c0790cd6) (w 0x1e44458887179a 0x22d46778908821b 0x15f42c0857f1042 0x4b62ec85d70aaa)) (q (w 0xc443f281710f85 0x1e74486887312c2 0x19842db8d9e844b 0x229440888fd1206) (w 0x175c096855503c2 0x1dbc15e82250bb2 0x1ddc4fd80f3021a 0x25b4059849505de))) (q (q (w 0xb40088079051e 0x84c128829106d2 0x116c2a886490bf2 0x14ec29e808902ae) (w 0x3112016c22b045e 0x224016826d08d2 0x2e72016c53b0a7a 0x229c1c3854700f2)) (q (w 0x2ce4558df50c62 0x2cc2f08e8b08f1 0x22cc09e8609090a 0xe9c1d583a91136) (w 0x14ec29e8089005a 0x8bc0d086490bf2 0x2d2443d402d8456 0x18bc1c3886300f2))))) (q (q (q (w 0x1f5431b815704a2 0x14740d183b90a42 0x2ce2ca802d0a32 0x1e40de89a10395) (w 0x2cc2a0845b03ea 0x247c1dc800d073a 0x68c12882350b2a 0x15ec016851d0a32)) (q (w 0x21a059c22f0aa2 0x4f445385a11ae2 0xe9c44d88b31156 0x115c62040f38af6) (w 0x270c65641cb8202 0x5fc13489b91b02 0x72c03c81bd02fa 0x15040ab8485096a))) (q (w 0x72e01685210a22 0x2b5403c82691cf1 0x72c20a85091376 0x260c1ff859900de) (w 0x66c28880b301e6 0x72e24281a3005a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,9187564034978701901902),(8,1581239),(10,1026919682631073939),(12,657604719695413264),(22,120960776020141),(26,933921),(27,132504104665233),(28,1117024659453255708),(29,13208765039629923311714),(31,1753174),(32,8855473104801653456929),(33,12953493657),(34,8154334685021546479769),(35,337599989490933565040269309454190415839366),(36,792356585627828932756778647584),(37,109412682498185),(38,105563585986593),(39,14362787926),(45,544755279439118145865691332752),(51,132505044271264),(52,55617339787097661344317466),(55,1049465171041722536),(60,1572993),(66,8892375600151548895408),(67,136905372663886),(69,4722848400468722704410),(70,576496490458316832),(72,131957301903532),(73,1040456873080914127),(74,864774695634083857),(75,239478555724340992991440336951216474191485872986333206),(80,282270278373146871828672757766),(81,13651108582381641228307),(82,127242468005662085500534803),(83,16174932128),(84,8117414157133615882380),(89,9187528014428624003245),(90,13893157002),(92,136123914217843328727649065152280560484358),(95,9150666023438097121409),(96,995394484165582994),(99,5030569954562493603929949803167830),(103,9150548945243297022104),(105,14496800913),(112,12765664863547799822362),(120,1040455772025577647),(121,75264229489695689415131228),(123,12766074746088867758106),(127,1099008066014642337),(128,4722884447410435317786),(130,576496490189815840),(131,12765664862997775466522),(134,911198831170329078187952701488),(136,614088687900872197106937569428),(137,8117414157133615824923),(147,122407096840672632358789126),(148,2434136759790973803798492227059736),(149,941366134459334672),(150,61149518160634641779709352876397953068),(156,31606166133276965496078020243272295203887317729286),(157,1292583126337929242),(158,14497112150),(160,66498004475290311619412001),(163,959370085461631116),(164,75264524556531677361733805),(168,11585037196439035723823),(169,111829881547431942942285874),(170,157232310468630),(182,1026927378205712529),(183,614076596982460083579682824349),(185,136904701575337),(188,810742502202146895),(197,8412670174545434951874),(198,873792345753075846),(199,13651626560119993008178),(200,124804368777350),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,107214464712872),(215,13208413748962376736809),(218,2089335797133173826439968242941962),(219,10846928735012546469894),(220,10847144907794660253702),(221,411078048925822023393198867443441444667426),(222,131954348843137),(224,878308042290372783),(225,1035933475196633138),(227,127005405601927),(228,616566985757434843652125376704),(229,5050896936656098108549001812598871),(230,16175136961),(231,130304208887976),(232,1035927981128999046),(238,64474048483590812123112580156039102481),(241,105563586428961),(243,119311441690744),(245,2271899778879121177442568313651206),(256,2170465435547780508135207559380998),(258,10994520702001000833034),(259,10994736874783114616842),(260,10994736881380184383498),(262,11678351531),(263,11544125578),(264,11678343306),(271,136905372541104),(275,103367400792108542871592982),(278,116562259484750),(280,517519691585273118271856623762),(281,1121528813870096557),(282,1121528814205984984),(286,401447),(288,11142342363015744405542),(292,96768433111086),(307,2271877487495047783011337424404514),(312,1026926278425583680),(319,157240632016918),(321,1288077326143430681),(322,2353044271366085089298874074783786),(331,8412683686441143943313),(335,11437247068317056942099),(339,11289668611578937106450),(340,282280554095039643588122443794),(341,11806461178465904492561),(343,9187582063121241071810),(344,9187564034977695195214),(355,8458685868383992670689152393953309),(356,534855084556336815274632355976),(357,11806425149670160719904),(361,66801121396443998319747208),(362,571997215260460432665081200814),(365,59822521210098784730594229708680224808),(373,1026934527447269521),(375,16712007893),(377,125358218354833),(393,9150670557827942711496),(394,11585037213481465954351),(395,8486475169637500305608),(397,8597218685024632193230),(398,576519582752784426),(399,126039002773623529552928818),(405,75264340183679178301120684),(408,9187505471138766872729),(415,8560329705974331482318),(428,247606446115881701997610811420),(440,134156258082877),(441,1117024664486863023),(442,9187559539074045223080),(443,1026919682832433320),(456,869295894964731965),(466,14794739153262386675778),(483,16617114724944771795730637837180223498),(486,83572548034584),(487,12027736546106405347334),(488,116010759012502),(491,262473513392659557448776220682),(493,7969961829224621981831),(497,1040450275608019079),(498,4036587345214876296287292840751223722029154338),(499,8486470661086043586694),(500,64685206127272410331078795),(501,62266764079618610717655072),(502,136904768725208),(506,869290946692645017),(507,297137347494756763937762803746),(517,8707854095876281778322),(518,36574249186331140179812377),(525,262471398731836522570574807046),(527,1085492869018960032),(528,130305953980587),(529,13691871370),(534,1504253408134668358),(537,8486475167988299972808),(540,995401632266322065),(544,1117024664621465777),(545,34155991687204313848217632),(546,544997684231667760),(548,856757873700759480692629520406),(549,1504246261309063238),(550,12618392664777339625542),(553,114363102478407),(559,684613671464738873),(576,7600707147087380480022),(581,12470404365078758055954),(583,75264672225071954981929160),(584,117661972979858),(585,14228807826),(589,931043344366741608341088698420),(591,1396146674501820438),(596,8486497688185728516296),(597,96722588789153246367678496),(598,616566683526006965990978085058),(601,576487143736950822),(607,1540279456911474758),(608,1540279456911474710),(609,1540279456911376406),(610,1540278906820018198),(611,1026940026482221263),(624,8892357585753039560898),(626,2028404384168011874736454016098322),(627,103371644007116257754800150),(633,136903627759817),(637,9187505488733100589209),(641,1026942225639678146),(642,596758433233301089616807788576),(644,1558296054712647754),(645,9150512907648506642489),(646,1558296054712582170),(647,1558295504352788506),(653,1540297598853333017),(657,1026942224498704541),(658,33853944681719847509622818),(659,1116998272918437945),(660,8560329705974331457736),(661,126458401448087),(662,136905372786883),(663,3247018808627060539418),(664,7600743172038122463310),(676,503637843795665278203456558679590902759458),(677,194621209362531),(678,194621209395299),(679,111834013960417611940257874),(680,227),(694,100065759412247),(699,123324084731801904668377138),(705,2454431560583041301546289728946210),(707,203417369329699),(708,113261375782970),(709,136904768413849),(710,13282196226605859799080),(712,8892371100401084678320),(713,544997684231733304),(717,111225898279994890608189457),(718,891425031574052344718489354278),(719,62266763908466425809207328),(720,1080992019110232232),(721,15906513073),(722,1117024664621220008),(733,1639371844329504812),(736,127008761110697),(737,1035933472109625382),(738,131957301805228),(741,38689869442725882091987023),(746,107212048482320),(762,1116976274834145337),(767,1639371844329496620),(768,1675405039931916340),(772,136355885252788),(774,55010331046479033889194010),(777,104878779481598909382877239),(778,74962293182703809349656776),(779,120960776151197),(783,316949224343263281998092230681),(793,136903694753973),(800,16712081601),(801,163354646046384696539016463816118745096239),(803,1288077326546059289),(805,1932092074401251350),(806,3539072),(808,1040455770481967273),(810,14351864145614343323654),(811,1035945575932575878),(812,14499438098204019736582),(813,1117024658647949328),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,10469220379),(819,3514655),(820,3547451),(821,3383424),(822,14315123789751604543522),(823,14499591230488700059682),(825,136355549028410),(826,3547417),(827,9187564041576644100256),(828,3547421),(829,3383583),(832,927827290380312609),(833,1121530462063755417),(834,576510784042172438),(835,13825064987),(836,14794739135668052885538),(837,12765628834200420999227),(838,3187043),(839,3187015),(840,1116942189436788761),(841,3186983),(844,2150183023526277184971203076702218),(847,3383599),(849,7600878297071990980640),(850,3481903),(851,3547439),(852,117269494144196338226946082),(853,11437526296992653131814),(854,3219763),(855,4722875425365424463904),(856,113262583087121),(857,3383607),(858,4722884455657577725994),(859,120960172171409),(860,8892141388229699272872),(861,1026941674339901585),(862,3547447),(863,136905372786893),(864,101167352111273),(865,3416379),(866,487304290122605574901487157182466651111458),(869,13208332681418425950255),(870,2028436574841048498591740620718112),(871,1035908187906162790),(873,819740900195745819),(874,11744403495),(875,3547457),(876,1540348726412509251),(877,2028448957264014187361744988487686),(878,14647165200672710262850),(879,3285347),(880,14942313105852063088706),(882,15052993570294320398402),(883,1558331239151779868),(884,576490991020883993),(885,129757137494162),(886,702641815480746012),(887,534854176828936409132123234440),(888,106115489988765),(889,576524531696025650),(890,3481935),(891,3514703),(893,3187027),(895,1441257444344545336),(896,1288079524898250777),(897,3449175),(898,1040432681273638935),(899,3514711),(901,103916131229862),(902,869294794445807670),(904,3514715),(905,1116998271174115361),(907,30226576963107594317611036),(908,1085497266461343889),(909,14362001441),(910,1288077325875019802),(911,7674737304020282171463),(913,4722852930459380867114),(914,72846267124964893895811206),(915,3449191),(916,1085492867542261913),(917,15200626059232449781792),(918,16107044891),(919,3210003717241516040217),(920,75264192533143952200892568),(922,72846267160995340651978946),(923,3416427),(924,1116998272919207993),(925,3481963),(926,13356379571894910541866),(930,576509136654090295),(932,9187505479386580361361),(933,12685009069),(934,116010826260627),(935,576490992228941846),(936,3449203),(938,75264635367607107359219900),(945,3449209),(946,9187505488733436240066),(947,8486466157489234174016),(948,122408203798455938494070850),(949,9664610351),(950,13490135185),(951,576496490458251296),(952,125357345939601),(953,96718234826095207838384153),(954,3440768),(955,3473536),(956,1288059731944095769),(957,38688983926947801589170246),(961,100949254004974105169363023),(962,51509897194785923004818461721001803782),(968,7084126218045341564950),(979,9150634525730375336111),(987,508942495779250208),(997,4722884429816101527578),(998,963152109616575732607795412998),(1004,8892398123648451731622),(1013,9150666030035837517881),(1014,2744448),(1016,819754099772031030),(1018,80273610948666),(1020,864771402066083904),(1023,12618090910408166268998),(1025,117657945169943),(1026,109412029908202684592807978),(1027,963869287847886934),(1029,80273610948698),(1031,4722911482202137485337),(1033,972895731106586825),(1035,96718788228419618752167965),(1037,188030850195478),(1039,4722848418613416312911),(1041,8560329705972183711912),(1042,12618036865563303231567),(1043,13761568335255637671942),(1045,100616455241874),(1046,75264524664624667032158396),(1047,576493741612023834),(1048,1026942225102684305),(1049,11678122074),(1050,8892199941622327533721),(1051,1117024664621359281),(1052,72846340947973834647601346),(1053,12765561280206010277917),(1054,132505044082827),(1056,972895730905047175),(1062,9187505483234871058577),(1075,710640454329898249015769358362),(1096,8855473096552094556231),(1099,104579684274942151886290970),(1128,7342742365850772844723108072390698),(1129,927825091357057057),(1132,1035927976699158551),(1160,886434588447054839993682411584),(1161,196819561537603),(1162,196819561537571),(1163,1072111691360620170398830813226),(1164,13893189833),(1165,1427393350175690777636576004053539818221813778),(1166,126453501706287),(1168,2629919),(1169,52174349017582079009859655311515041832),(1170,2941231),(1171,1035913683047817277),(1172,1288079525166710806),(1173,13872496542763753201752),(1174,15435874331),(1175,3088695),(1176,576527280542253112),(1177,16175112400),(1178,69823436044572409723961478),(1179,15503769766),(1180,3481959),(1181,4722884455657577693222),(1182,576527279736946744),(1183,544999334170386520),(1184,1116992773347090489),(1185,74962256293719262832951494),(1186,118211393175687),(1187,1040456872678252694),(1188,1020135437826175646525613670425),(1189,113813212455110),(1190,1116998273120780461),(1191,1020120928945452853645913292880),(1192,1026942225505460418),(1193,3547423),(1194,11142297321521979711530),(1195,11806425149669892284448),(1196,3506304),(1197,576491542320398358),(1198,8855301932278463569979),(1199,4722776346173823598621),(1201,576509136654090262),(1202,13893157009),(1203,85771571175457),(1204,132502896615594),(1205,2629947),(1206,1044962122311065775),(1207,13825359889),(1208,130873009199297203173449773),(1209,125907034644600),(1211,4722830402015615115286),(1212,9187505476085763776657),(1213,1558296054712647739),(1214,1026939476189397152),(1215,1026934527514378393),(1216,1026942225639669967),(1217,125359158264002),(1218,87971198615630),(1219,1026937277300465858),(1220,8412647649397787795601),(1221,8892326053407882608800),(1222,8412683678194806792337),(1223,2066283055127843782678),(1224,1292580927314640918),(1225,75264118741672855439212738),(1226,856757874586225719177231654945),(1227,2547999),(1228,14765719633),(1229,11806492703664504242205),(1230,96768768712843),(1231,869290946961080477),(1232,106114617548960),(1233,75264524628596418225111197),(1234,1040432131183337622),(1235,1121496924475826326),(1236,819743103379947574),(1237,7932924192900087103622),(1238,14315123807345938333762),(1239,14430003350),(1240,1085473625686343855),(1241,1116999922856960055),(1242,127005875372207),(1243,88521222774842),(1244,1425454),(1245,3416411),(1246,2842967),(1247,1121528812863504568),(1248,127008023118031),(1250,8412710711340664742082),(1251,1080949679992610849),(1252,132505983918158),(1253,1117025214175510701),(1254,100617059352599),(1255,132505111470256),(1256,3408064),(1257,4722884429266077171738),(1258,132505916383377),(1259,132504104575136),(1260,1035945575462789254),(1262,9150269686871960772624),(1263,127005875364010),(1264,74055119085534635856470161),(1265,85769557909565),(1266,15503745190),(1267,105563586494497),(1268,13208413754460270542886),(1269,972895731307700371),(1270,9150670557827942449320),(1271,16443138194),(1272,132506722214096),(1273,1035913683047768091),(1274,85772108046369),(1275,16711983288),(1276,132505715417264),(1277,3481969),(1278,1116994424628682904),(1279,96718788228417968880746513),(1280,11745411121),(1281,6494024117452704669832),(1282,118761685803158),(1283,1035927975893524519),(1284,136905572950073),(1285,6491138615640113003696900110884896),(1286,11843327642267988451354),(1287,38385170492571267276562905856058064922),(1288,1085492868750647490),(1289,4722776342875020197913),(1290,120959769223321),(1291,3416435),(1292,13959930009),(1293,2941243),(1294,38690090808156164995727385),(1295,16712081522),(1296,11745444009),(1297,1116998270905163831),(1298,136351119769643),(1299,8892357580805304344770),(1300,107215268880409),(1302,105562780590144),(1303,247607957531410640065261748242),(1304,13651108582383788974135),(1305,136355885293748),(1306,11585073225236054728730),(1307,1896079222515712050),(1308,100059182391339),(1309,69823878793456725729599682),(1310,4722848401019082522671),(1311,132505916866767),(1312,6826115050925536198790),(1313,1080943079768596527),(1314,83568722632727),(1315,114363102232747),(1316,1121510117407400081),(1317,113262583742528),(1318,118211393167510),(1319,8523422702080295076047),(1320,136905573720217),(1321,1026942225639629000),(1322,8855301946026721869968),(1323,13651626560120932646962),(1324,107212853870625),(1326,1026940026482163906),(1327,864795044385005724),(1328,1026938926433222791),(1329,1121521666105114818),(1330,100616455241779),(1331,1116998273120706712),(1332,864749956622573611),(1333,1026942225236975816),(1334,1121528812863414441),(1335,1035933475129811008),(1336,2842816),(1337,136903694680169),(1338,9187577558973267247304),(1339,1121521665433944224),(1340,126457662799974),(1341,132505044336838),(1342,8486326530506415587462),(1343,106115020226720),(1344,14497194144),(1345,1396146124410372123),(1346,136905573728361),(1347,75264487744119319358464194),(1349,14765596832),(1350,3209985700644520198170),(1351,119310837670039),(1352,136905573990569),(1353,100065222246447),(1354,100067236249654),(1355,11812593707),(1356,106114617524369),(1357,1288077324331466777),(1358,1035945575932330155),(1359,120960037953681),(1360,576511335945879578),(1361,131951059927087),(1362,2028466290842674116885172300431366),(1364,136903627784342),(1366,1049431081818857606),(1367,1121528813870252208),(1368,2028466291749516060052333485178886),(1369,1026940025743884441),(1370,13651113095330674720818),(1371,12765628834750780792861),(1372,571997214079711165617330774162),(1373,1288061931168702486),(1374,85772108693537),(1375,29922832695026112912244742),(1376,9664610383),(1377,900821639964467334),(1378,16443400338),(1379,9187505488733838868674),(1380,70370891874326),(1381,1292563883072307222),(1382,118760746262673),(1383,9002952466407603216561),(1385,10551947485560401297437),(1386,3408000),(1387,1026934527514648729),(1388,16174932170),(1390,3506368),(1391,1044962122311327951),(1393,14351864159359312551942),(1394,576493191252230170),(1395,132506655056079),(1397,113261911916591),(1398,106115490029721),(1399,927827295346475041),(1400,136903359135890),(1402,109413756493959),(1404,75264635363109006095343816),(1405,136903963369680),(1407,9187505483784627167389),(1409,9664544815),(1411,13208413754460270772294),(1412,96718788228419618550841369),(1413,968389932321726615),(1414,16711852216),(1415,13825605746),(1416,1121523315976364201),(1417,797207507151290400),(1418,1040455772629557383),(1419,1121530463808970968),(1420,1558304301049856011),(1421,1080992019110232231),(1422,1121496924475826311),(1423,131955220676655),(1424,1558296054712582203),(1425,2271877479334687806636249575604240),(1426,1396163716999209010),(1427,576493741612089370),(1428,122105197422654854925770786),(1429,106114683740217),(1430,9150548945242827260056),(1431,1950144406665560086),(1432,1121523315976626377),(1433,1040450275608510671),(1434,83021718093850),(1435,136903694680245),(1437,118761685942470),(1438,10551947470165225160721),(1439,106115020071065),(1440,1085494518957547718),(1441,508942496047685664),(1442,13758603409),(1443,544971292731113504),(1444,4722659249284238802973),(1445,2312442300053332916468614301057042),(1448,100065222451254),(1449,1085473625686147217),(1450,118761216082034),(1451,1121528264047395029),(1452,13893156939),(1453,106115489857593),(1454,810742502202146832),(1455,3039519),(1456,113261912653878),(1460,8486466158589753524424),(1461,9187451442788121706641),(1462,132506990485703),(1463,132502896590993),(1464,70428415458710187276583046),(1465,132506990485680),(1466,927847086018904097),(1467,931043344366741608341088960596),(1470,118207567044679),(1471,1630361895557636173),(1472,13318999609771288756258),(1473,127008761258150),(1474,106115221545105),(1475,8892357585203552075936),(1476,136904701403248),(1477,16617195862012337906097615701350211602),(1478,2028404384168011861222356129300486),(1479,1080992019110232239),(1480,136904768413877),(1481,8892357585203753402528),(1482,14430118089),(1483,127008090284233),(1484,16711983319),(1485,247605539200129040543652315146),(1486,576524531696156754),(1487,1121523865061097589),(1488,9187523509178924023992),(1489,136903627743435),(1490,119311374639250),(1491,118761685901513),(1492,1035927981598785670),(1493,123616834470152191827386402),(1494,1098999267975372960),(1498,8855486620551492485288),(1500,130306088231117),(1501,10551947485560669921312),(1502,13208332681419164295238),(1504,1040450275608486035),(1505,9150666051479267893455),(1506,111230326070596805665177648),(1507,1121523315305160857),(1508,12618090910408166268950),(1509,9150670557827942441133),(1511,27808651550416138681237526),(1514,9039931538342447481026),(1515,1121521666373656770),(1516,1121521665501053088),(1517,11745411210),(1520,13893214406),(1521,120960171901073),(1523,8412647649397586469009),(1525,128106460790951),(1526,1040428282691272873),(1528,11745443879),(1529,8782716688778993169534749866459158),(1532,131957301805227),(1533,8486470663288824971398),(1534,3367548648892260790728930442054176270729756678),(1535,100617059123335),(1536,1040432681274695830),(1537,873794544776331398),(1538,7933036814229268979851),(1539,1040455773166624934),(1540,69823804979453883109982342),(1541,127008962429102),(1546,1396163716999208998),(1547,11437499272096421175334),(1548,125908511481958),(1550,8855486620552029077654),(1551,75264635255000071962632344),(1552,1121528813870399654),(1553,68916926151805774565998749),(1555,96718788444595699669467183),(1556,14832722058),(1557,1049465171377447046),(1558,1035947225669755014),(1561,131951059927119),(1562,9664323642),(1563,13825605690),(1564,13825605679),(1565,13960339651),(1566,1540279456911474743),(1568,113260167282715),(1569,131951865233435),(1570,13825851536),(1571,113262583087151),(1572,163425616307353245215308726278),(1573,797233348962942992),(1574,98967590600818),(1575,8412584591307564245127),(1577,98967590600762),(1578,8412526042313250930856),(1579,864790096045736000),(1580,8523413693231168536710),(1581,14497276099),(1582,101716571013289),(1583,121510397894802),(1584,1117025214175502509),(1585,101716638163113),(1586,12416573609),(1589,1035891143395270746),(1590,12322906976431257542726),(1591,923341288442667156),(1592,9187505475537685807239),(1593,8486321992267675230262),(1594,53199082463666751790989448),(1595,6715263390865646919705),(1597,1121502421899878560),(1598,16175112399),(1599,1026937277300359313),(1601,13577348635934797389872),(1602,1121528814205984944),(1603,103915661418669),(1604,8892357585203820658882),(1605,1121526065158389941),(1606,12765628834750780792858),(1608,1117024664621359272),(1609,131957033476281),(1610,13355929156955920621615),(1611,1121523315976298665),(1612,13893189777),(1613,9003074067446503940253),(1614,1288061932712206361),(1616,824254949143756935),(1618,9150404799260976144438),(1620,1117024664621293736),(1621,1117024662808698958),(1622,9664151599),(1625,136355549028458),(1629,136355549028442),(1632,106115221545133),(1633,101167352152230),(1635,1099010264769462444),(1636,132504641339545),(1638,132505178587183),(1639,16174948399),(1640,128104917229737),(1641,15637799081),(1642,13893181578),(1643,136902151209113),(1644,1121502422503882858),(1647,8486321995566612815926),(1648,68916889262825625693470880),(1649,8412683685894341279904),(1651,14564319433),(1653,2028404386283927211470834052063238),(1654,13208386729564038815782),(1658,1117024664419311718),(1661,8412539555311223431340),(1662,96768768704647),(1663,11812593703),(1665,11806492703664571342873),(1666,8486331036855224877224),(1667,16175112368),(1669,614091105974070521880817033383),(1670,74962293209725405503029423),(1672,8486466158039460298886),(1675,515045625596097268704669745178),(1676,9150666051479267508390),(1677,14462490573459618586630),(1679,127558852468911),(1680,1117019159076413545),(1683,972890782700150831),(1684,1116991675178483832),(1685,1026942225639727298),(1686,13355924648408021327914),(1688,833266548190077079),(1689,1080969473349263407),(1690,792356585258758943291015036960),(1691,13651113095330339184727),(1692,8523422704279318184093),(1693,124806650757288),(1694,74962256293718160435437736),(1695,1026919682631073959),(1697,927820695726858321),(1698,1121502422705234089),(1701,103367622207080622914215958),(1702,136903225057464),(1703,2028374673607142817089751238328326),(1705,968375087236817043),(1706,1040432681274720431),(1707,114363102224523),(1708,132506722099376),(1709,118760209195161),(1710,106114684625049),(1711,11437499272096421175318),(1713,810742502202212376),(1714,98967590600810),(1716,927840490828922958),(1719,10469466139),(1721,75264524642109965081100456),(1722,79170139275311),(1725,117657945194519),(1726,13825605722),(1727,284753714275001728556503113753),(1728,117659959230487),(1729,1288115261442097174),(1730,10469728283),(1731,1035926881885814886),(1732,70126220951324129169359015),(1733,16711983320),(1734,13577312602188029632529),(1735,8486322008206566809616),(1737,594274090083935937877033230476),(1738,1035911484024561697),(1739,869298093920878737),(1740,118211459940505),(1744,10847144907794660253719),(1745,9150666051479267565734),(1746,14462706763836066160646),(1747,9187564033879257505968),(1748,7342512083313423121744144143638577),(1749,1914089222441812010),(1750,14351864157160289263626),(1752,136905573728409),(1754,132506990280849),(1755,9150404794861318774800),(1756,16174932043),(1757,284753715345052496971002429465),(1758,118761148645521),(1759,1040455771824242862),(1761,8412688181794434162833),(1764,13824901137),(1765,1396207697397170198),(1767,75264044981717607803781277),(1768,127005405601961),(1769,9187505483784626897053),(1772,8412692693643553161369),(1775,8412706208291061620930),(1776,13824901167),(1777,125904550895649),(1778,112443752355270242096021554),(1779,10884029392041627942946),(1780,11437774055445365186582),(1781,13872496542763753201720),(1782,4464621008333423632416),(1783,1823994136123162642),(1784,11142099159290017587238),(1785,1121528813870317752),(1788,127006680727726),(1791,269901153960467280018316476444),(1792,8154420235271450837128),(1793,13208332681419566997542),(1795,1288115259294613526),(1796,9150512902143969075257),(1797,810742502202245148),(1799,111829881506892948957519927),(1800,27203930336646697224339496),(1801,1026919682966642856),(1802,108203104088588605979025455),(1803,11437733490063571353655),(1804,1288142746280001558),(1805,931005871798895127404382470200),(1806,124807523311784),(1810,132504104665261),(1811,98967590600794),(1813,16643981339),(1814,136903694672053),(1815,86445796863649464919375904),(1817,15369109551),(1819,869298643206905946),(1820,34759975017706603835293718),(1821,1288108661419540502),(1822,1085494518219399313),(1823,1288061930967343126),(1825,11678122098),(1826,14832697458),(1827,1040450275608486038),(1828,132505177833551),(1829,1026940026280861894),(1830,129757137567861),(1831,8855504605810728960144),(1835,487301631484064890391735115939970007236679),(1836,616566985941969825737838313646),(1837,136353267449976),(1838,3247018808625516986393),(1839,1040455771018895529),(1840,65289853522526062416937096),(1841,990906281056804911),(1842,113259898404881),(1843,828760198038306870),(1845,83572548124705),(1846,72846193337990247385137305),(1847,864770297587572761),(1848,8412652158497255063705),(1851,11812519982),(1852,1425487),(1853,247610677356250354299502420008),(1855,13826023471),(1856,1414163272303001629),(1861,1695939),(1863,1121515066753458342),(1866,111225898279986644271079472),(1867,648581026087968817),(1868,100617193644201),(1869,117657945956491),(1870,11142090152090762821673),(1872,1121528813870252205),(1873,12766061192959392145434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26e20fac11b10e1 0x1e40bf82691606 0x1f8c2a081f50202 0x2cc03785210396) (w 0x72e016819b0a22 0x1e413d82691065 0x24e438f856483eb 0x1bc2bd81f50eee)) (q (w 0x1444079898307fe 0x237c2a381a30336 0xb40e588e10166 0x143408d88748397) (w 0x9ac73c41f58e1e 0x7d437a87831a86 0x242c2888447082a 0xb429087e711ca))) (q (q (w 0x7d422b88c683eb 0x1bc0e58901120e 0x3cc4c183ff0b32 0xb40cd85110166) (w 0x2cec46b41cb8346 0x72c59d803e83eb 0x2cc079898307fe 0x146428881a30336)) (q (w 0x41444040b3805a 0x2cc1f640f380f2 0x55c2cf40b3805a 0x1dc41fd83d30a82) (w 0x39c4d784d71306 0x68c03c8a67129a 0x316c4a841cb85f2 0x72c1c385410346)))) (q (q (q (w 0x72e059802d04a2 0x1104207802b008d 0x31144e083d3149a 0x68c0cd8c5b1306) (w 0x5f429b826904f6 0x2cc0e5827d0716 0xfaa015c22b005a 0x11e0ab81810592)) (q (w 0x26e46828d35188d 0x944023826b0ee2 0x2e9c0e585210336 0x15040ab8b3b0802) (w 0x2e5c32686d7172a 0x1e40d18c5b1306 0xb428c80b30056 0xb3c084402b8342))) (q (q (w 0x5e46b4402d821e 0x21ec4428982808f 0x1f7c3ea8982821f 0x260a112c5210397) (w 0x21a2117c86d10c6 0x21f2135cd6f1b0a 0x1a2a13ec7d7069e 0x57443d428f890a)) (q (w 0x138c4a442918faa 0xbb60ff882e8593 0x1b0c6af8b2b1469 0xcce33f86630cfa) (w 0x22021b4c4250749 0x1e1a1d2c7b905fe 0x1e4a1f0c84502c6 0x26e21f5c88102c6))))) (q (q (q (q (w 0x36343cf43f999a6 0x16b2200c88d1216 0x222420a87770e76 0x166a207c0791102) (w 0x54c47f444188ba 0x235448588e3120a 0x12c652e8b96892b 0x13466488ca90a81)) (q (w 0x26e22cac17d1991 0xc5417481f717e2 0x19fc3618663068e 0x9ac3ed827f0cfa) (w 0x1f443f382a10fc6 0x167e72b85648b37 0xc443e780110fa5 0x234c43e45df860e))) (q (q (w 0x2f244de883a8c4b 0xae45a546e3890a 0xdec1be82190132 0x19e436b8137026a) (w 0x4d606889768133 0x19b209bc5df0f45 0xbec17e86a91be2 0xa7e06b829e8433)) (q (w 0x334494812510cd 0x109c21785ac8573 0x7840eb8566884f 0x21c42a3886e83c3) (w 0x177e6398856885f 0x255233ccc9d0fcd 0x11a4699470f83fe 0x7cc556471f88d6)))) (q (q (q (w 0x1e2c394809483e7 0x1ca204ac88510f6 0x1d7e3be878d0f2e 0x25604a816102c6) (w 0x20ce242861312f5 0x20aa41dc42308b1 0x2d401988678062 0x143a019c0110ff2)) (q (w 0xc442c948cb824a 0x235617c8af491a7 0x236c47a8d371199 0x14f2466c5590aa6) (w 0x374c48fcdcf0eca 0xc7e18f8ad4929b 0x2ffa4a8c1610f8d 0x2b8c3234961800e))) (q (q (w 0x21cc354cb090d52 0x1f0c45688f11032 0x41433386d704b2 0x4403c8add0c9a) (w 0x1aa24bac9b90036 0x1f0c45688f11032 0x193436b8b430ede 0x26f638384c08d53)) (q (w 0x2c724e0c5511629 0x241918db113de 0x33426d8e389387 0x362c46e88f702c2) (w 0x32824edc86d0f7a 0x5d44bc4a2b8012 0x199c1358e3b149b 0x296e03c8add1592)))))) (q (q (q (q (q (w 0xc422b8469150d 0xfc4ed89c1001a 0x270c00380090066 0x1bac17c8e5894cf) (w 0x9442de837f0bc6 0x369c27e8a6314a6 0x111c56c84690016 0x27040088079001a)) (q (w 0x24019803f13b6 0x1bae4b089c3000e 0x298c52984370815 0x102e006800909fa) (w 0x14ec28885210dcd 0xd3c22a84110816 0x25d43548a8705f2 0x199c38886d70dd6))) (q (q (w 0x6c0068add0c9a 0x276c4e0801100f2 0x1c0048033007e 0x299c4b089b91386) (w 0x6c6bd8a5a8037 0xfc4ed8011001a 0x270c00380090066 0x279a00dc9611372)) (q (w 0x276c00d8157129a 0x240038033007e 0x6e4e18011001a 0x6e00d84ef1081) (w 0xa5c205cde31109 0x13c40f181570a82 0x444f380e713ce 0x279c17981e2852f)))) (q (q (q (w 0x1bb2354c0110816 0x259a375c7f902ba 0x1f5c4fa87df05e6 0x25360ce8a548ddb) (w 0x34624b3c0e71801 0x28aa0f8c57103e2 0x376429e497581c6 0x29142cd49c18a7e)) (q (w 0x270e0ab80110f9e 0x29163cd82651111 0x294e69f8d3b1841 0x301c604802f14c1) (w 0x204e4098316805f 0xb5252ac0cb1251 0x30640c542d59832 0x24433418b87ba))) (q (q (w 0x219e2a8893718b2 0x205249bc99f18a5 0x296e0c281891a5a 0x2b8a530c1a9131d) (w 0x2632533c15500e6 0xfcc38b498d82ea 0x323428785d9092e 0x1bdc38889fb18da)) (q (w 0x1c5e20a89590eee 0x1c5a378c3630de1 0x32343bb89fb1d2a 0x331a38bc9590e22) (w 0x31fc4f0814700d6 0x1ae290853f168a 0x99421f81130e2d 0x22c4035879f08f2))))) (q (q (q (q (w 0x239445988f711ea 0x1e44858131088e 0x14fc22d8a8b111a 0x117c48741138a42) (w 0x9943cf89790ee2 0x44c1a4837d06f6 0xd448588b311ee 0x1e432686d7111a)) (q (w 0x44c0ba8ac08227 0xb443138a328227 0x5dc3788bad0716 0x1484089861706c6) (w 0x5d474b888c8227 0x2c24675414782ee 0x117e0668976887f 0x32c3bc83071595))) (q (q (w 0x280e5018c748e2f 0x2a2629e8a9f14c5 0x23dc3278a77121d 0x26042a04a8b9166) (w 0xd846ad8c4c9303 0x2a9e66b85010086 0x231a555c34916b5 0x390c0bf808305d6)) (q (w 0x1cf2556c83f11ee 0x21d239ec7770e76 0x1dbc556888d069a 0x1e4446883f04a6) (w 0xc340824acb955a 0x262c29f4ad184aa 0x45452687e69317 0x19b432a80c51592)))) (q (q (q (w 0x243c565807b00fe 0x22cc47b83110612 0x23d403a879f15a2 0x58403c881d1162) (w 0x20fc556888d0f8a 0x16d411d873c822b 0x41448582510e32 0x231c23581150d5e)) (q (w 0x241c03a879f1cf2 0x1e441f87c502c2 0x231a08acaad111a 0x23dc3b5808305e6) (w 0x143a08ac115107e 0x1c4408f8ac9013e 0xcf405046af92b2 0xb9402882c1003a))) (q (q (w 0x1af438e80f901f6 0xd445889530cea 0xb9200ec85b01ba 0x1af40658ac9067a) (w 0xdf444640a18c9a 0xb5a07cc25104ee 0x330462640fb8652 0x2702160c383022a)) (q (w 0x3e408a467582fa 0x148c303864881f3 0x552233c467144e 0x243c15582a9013a) (w 0x1e7c47a885b1722 0x181405d80fa8c0f 0xc0417f890f0f8a 0x9e42ee860681f7))))))) (q (q (q (q (q (q (w 0x9cc1368c4d01f6 0xa5408a8277111a 0x18140b881108c0f 0x4546aa80bb05ae) (w 0x166429186488177 0x1f14188890f0c0a 0xbe445988f70176 0x25ba05dc0fb10b6)) (q (w 0x181c05d85e308ce 0x31341a689e3020a 0x9b4139888d0f3e 0x23dc128827704f2) (w 0x256433381151166 0xa541a4864d0dae 0x67405d40fb856e 0x30c16e8e668177))) (q (q (w 0x199c0aa82f9052a 0x1e0c46b411192b2 0x123c04389010636 0x243c2c782af0c46) (w 0x17e447281110c3a 0x148c22d89070c92 0x17945b985e70af6 0x256437b88b311ee)) (q (w 0x231a16bc7750ec6 0x16d4472872315b2 0x241c2d88411120e 0x3ec4f182d70b6a) (w 0x1cec572882f0692 0x158c2a542d78eee 0x9342d78cfd03a2 0x241c08a85b50b7e)))) (q (q (q (w 0x27b42c8864888cf 0x17e43ab868d08ce 0x7342bd861d0936 0x1dd43b188b311ee) (w 0x243c00887770e76 0x26c463282f90c82 0x2843e24467822a 0xb5c233888c891f)) (q (w 0x2b941a482b701f6 0x298412640fb905e 0x1f1417c80cb05af 0x31341ae88351362) (w 0x4442d811504ee 0x26840be89fc88cf 0x73466884671982 0x1e4008864104ee))) (q (q (w 0x41207dc11501f6 0x223403c8ae50222 0x235a233c2510223 0x243c1dd8afb1cba) (w 0x284c463864f089e 0x168c26d843700ee 0x192447280910b8a 0x4442d836b1896)) (q (w 0x1f1407d890b06ba 0x9bc1348c4d0086 0x20ba21bc467022a 0x243c32783070142) (w 0x242c008885b0c0a 0x313402187c501f6 0x119c08a826f04d2 0x113e3278a128143))))) (q (q (q (q (w 0x14d459b849b921e 0x1f14008885b070e 0x9bc1348c4d0086 0xc9c24d4387822a) (w 0x10dc47283870716 0x216c02187c50142 0x9a4626835d0022 0x242c233811504de)) (q (w 0x34842ec40a181f6 0x44374885a870f 0x14fc0a38110886f 0x119e29080fb1216) (w 0x2a1c3cf8265070d 0x119c1c3c45b08d6 0x20bc33589e30e8e 0x242c45988f7111a))) (q (q (w 0x10dc3e2446781f6 0x22cc47b846715ae 0xe2417c8de8886f 0x1b0c33183450692) (w 0x32c64e867d0cfe 0x5dc0be87e70f8a 0x1e40de8a8b10b6 0x3ec4858115086e)) (q (w 0x5fc56044378142 0x1e41a4838d08cf 0x199c3618959068a 0x1f122a5c8c70cfa) (w 0xcbc0bb85998cf2 0x171603c8389071a 0xe2417c832f091d 0x123e05083490b8a)))) (q (q (q (w 0x98c06c807d0171 0x22341a686cd1592 0x22c440e85c5091e 0x3ec48580a111ea) (w 0x123e1a48437118e 0x4403c8b35134d 0x31413182a88b8b 0x242c47a8ac90222)) (q (w 0x44446807901f6 0xd342e287c510b6 0x123c42d8011111a 0x10dc2a58295056e) (w 0x2a9c2cc41118142 0x6f4154c85b0de2 0x152c088882f00f2 0x44621b80fb0142))) (q (q (w 0x1e40de86670551 0x4441a38ae50d92 0x1aa088c0fb0142 0x171c45988f7028e) (w 0x414132879f13c6 0x11220dec3490ca6 0x1e12154c48701aa 0x144039824d0352)) (q (w 0x1dd433181151162 0xb1616289a48893 0x123e22c80650169 0x31322a5c9b50229) (w 0x259c3e2459994fe 0x454180831110b6 0x13bc6f945c585f2 0x41417c85c5121e)))))) (q (q (q (q (q (w 0x45413b8079111a 0x171612888d7006a 0x338c29e8a3b08f1 0x168c195460794ba) (w 0x2f0c27784570166 0x194e2a883dd15be 0x2e5c048832b0b49 0x13bc41b40918056)) (q (w 0x126c3e240918122 0xd4195c4f109de 0x14ec0448ac08937 0xf644c1849b0a7a) (w 0x2444b6856f10b6 0x46c05081f70ca2 0x194c46381130fce 0x1544483887511ca))) (q (q (w 0x22cc47b85c51216 0x22646b8115006a 0x1bd43bb846700f1 0x119e29e899918da) (w 0xeec1ec89830656 0x2b7c2b7885b118e 0xd445988f712da 0x235c47288750aa2)) (q (w 0xcae08a89071216 0x2c321ecc4ef1921 0x133c59d80af1482 0x119c1dd80f109ae) (w 0x15440e38907118e 0x260c29e85a511ca 0xf6447b88b3172e 0xcac08a808919a2)))) (q (q (q (w 0x19422c446791ae 0x119c1ee89350496 0x22cc1958cd107b2 0x22408a81c711ae) (w 0xd9408d87e68657 0x23dc0fb8ab901f6 0x92c01a81151166 0x176c0578ac50c92)) (q (w 0x15bc2bc84d7099e 0x235c47288750aa2 0x2242c8853b022a 0x3ee19588f71166) (w 0x5f442d8a550f89 0x254c3bb80790022 0xeec63686f90dea 0x14ec463845b01f6))) (q (q (w 0x21d44838035147e 0x2242c88b9311ca 0xcac47b88b311ae 0x297429c89ce81f7) (w 0xcac2c88b9301f6 0x22446b88b311ee 0x3ee0d48c148113 0x152c42d8bbb11c9)) (q (w 0x22401a864d12a6 0x256a195c36b00f2 0x1e4564808d067a 0xcac43a436586d6) (w 0xc0424f8b468657 0x22401a885b01ba 0xdac03c864d0d7a 0xe241ae82c087b3))))) (q (q (q (q (w 0x46447242c1871e 0x5dc4cf859888cf 0xbe44c784670fce 0xd40d481bf0582) (w 0x216c04480dd022a 0x934195888d0022 0xf0c32a42c1822a 0x64c23e84870dc2)) (q (w 0x239461e84250cda 0x1c0c0fe82031cba 0x19fc05084db14c6 0x243c55d8117166e) (w 0x5dc18383030fce 0xd74576838b0f8a 0x23d4458881d01ba 0x22401a88b311ee))) (q (q (w 0xacc483801110b6 0xb041378269189a 0xc0e43a82f9022a 0x45c05086d5131d) (w 0xc0c1608115006a 0x4442d808901ba 0x28643a81770fce 0xeec35e80fb0ae5)) (q (w 0x138c32789630c9a 0x1f14193890f09a2 0x2841ae8aed0716 0x216c2a8808901ba) (w 0x9bc1348c4d0022 0xb0408a82771216 0x5c407740a18606 0x300457a80ad13c6)))) (q (q (q (w 0x4540e282f10af2 0x1dbc2a88089096a 0xd4446810505f2 0x28403c82c104a2) (w 0x3ee0b889e2815b 0x2b442d82ff0f8a 0x94401a876f020a 0x28444680790582)) (q (w 0x11a46108b2c815b 0xc0c53b8d188607 0x22425a88b311ee 0x2e0c1608e5f015a) (w 0xc0e08a8551038a 0xd462c88d50209 0xb041288089096a 0x15e4050888d00f2))) (q (q (w 0x22608a8551038a 0x22cc47b897f0605 0x2f52044c089015a 0x150429e8a811a9a) (w 0x243c3e28db10a02 0x4141ec82f905fe 0x2234056808910b6 0xb0412880a100f2)) (q (w 0x22601a88b311ee 0x140472280fb0a79 0x1dbc08282ff0f8a 0xdac5a38079121e) (w 0x113c47240a1806a 0x1f146458875121e 0x168462680431306 0x9dc13782691216)))))))) (q (q (q (q (q (q (q (w 0x9442d180a1111a 0xd408a88b311ee 0x45c22440ad8112 0xbba07dc0351592) (w 0x193c123890f1636 0x11a421b890b03ee 0x45c03b88c7130e 0x1e7c06580fb10ea)) (q (w 0x5f40bf87e70f8a 0x45445988f702ee 0x3ee0568089006a 0x29fc4d08c651899) (w 0x231a160c115071e 0x3ec1604135826a 0x34427340ad815a 0x13e446b88e50f8a))) (q (q (w 0x23dc2348a111726 0x14f426d80891166 0x348439c893c81f7 0x22427b84f9121e) (w 0x282160c4db00f2 0x31fc050c79f04ca 0x14f407d890b0582 0xb6445988f71306)) (q (w 0x1e44ac8707111a 0x28448540fb815a 0x21d2050c0ad111a 0x1f9c3e282c1993a) (w 0x19344a9817502f6 0x284234896e85df 0x1e407d82ef0f3e 0x14043e240a1815a)))) (q (q (q (w 0x4145a382ff121e 0x2b61b58079006a 0x1aec5608455118d 0x16c420888b311ee) (w 0x1cec483824b03ee 0x9442f385b50eee 0x1e4722853b015a 0x3ee050811506d6)) (q (w 0x13bc46b84550269 0x3ec3e28949121e 0x16d40fb85b10822 0x2b412885e70496) (w 0x1cec722853b09b6 0xdac03c866b0eee 0x241c0448901006a 0x1e9a07dc1150142))) (q (q (w 0x9dc2f48089143e 0x28408a80fb111a 0x4d60508b5481f7 0xbbe01a84671591) (w 0x26ec1e083cb0271 0x19f430681110822 0x239413f866508aa 0x235c587842510ea)) (q (w 0x193c48784ef14c6 0x1f143f380cb05de 0x20740be817f02ee 0xd445988f711ea) (w 0x241c16c80891202 0x4d426d80fb1216 0x4460508e450a7e 0x32c3bc82ff012d))))) (q (q (q (q (w 0x1e7c3f3817b0f8a 0x19c44a98265028e 0x19ac32680ad0da2 0x14fc0888079111a) (w 0x207409a84db1c8a 0x28401a88f51162 0x23204bc0fb1216 0x1f1417f80a1837a)) (q (w 0x2b604b80350eda 0x1f144f185211429 0x9943b7810505fe 0x25c01a80ad0f3e) (w 0x231c6028cd4815b 0x23945698ab711ae 0xd45598c890a22 0x4541d6890705b2))) (q (q (w 0x23dc45983af1422 0xbfc4f1808c81f7 0xd43f380fb0f8a 0x2564388864d12a6) (w 0x3ee04b80ad1216 0x136c276801d11ad 0x1f1429d82ff1a06 0xb6407d87290a42)) (q (w 0x284433586d10c9a 0x25c1d780ad1216 0x39c200ec8f71166 0x1e0c0fa40ad82fa) (w 0x3ee044890111ca 0x256437b83af120e 0x231c1fd840308b6 0x1f9a088c09708ca)))) (q (q (q (w 0x2b43e285210582 0x4d647b88b3075a 0x5dc6c082ef0fcd 0xb6429d853f09da) (w 0x744468111015a 0x23dc4598097075a 0x744468111026a 0x7604b864d12a6)) (q (w 0x143446384111231 0x46433e89bb156e 0x9dc4fc41118e02 0x2f64487864f1216) (w 0x45445988f70a82 0x115c273413580f2 0x136c27683fd11ae 0x144433f853b0e06))) (q (q (w 0x241c04481110e02 0x1f1406581770fce 0x23dc45983ad015a 0x44603c813511ca) (w 0x44423a8465161d 0x27ba00ec01d012e 0x148405d8649055a 0x414626834913c6)) (q (w 0x944139826d01f2 0x223401a85e70bc6 0x454234866b0da2 0x7442d801100f2) (w 0x28fc52e8c2c812f 0x11a431d845712c2 0x25243e240bb8b7a 0x22cc47b84db1566)))))) (q (q (q (q (q (w 0x216c008888d006a 0x2ec04b4111803a 0x45404488b311ee 0x1f1204bc01d10b6) (w 0x298c559890f11a6 0x22448088b311ee 0x7442d8011111a 0x14ec5dc80bb89b6)) (q (w 0x4d604b890b0c76 0x19241a4812500d1 0xbe42fc887511ca 0xd448785931256) (w 0x224480866b0ec2 0x136c09a801100f2 0x216c04b890b0a76 0x276405a4135803a))) (q (q (w 0x4d457d801b07d2 0x45429d80bb075a 0x25c485801d10b6 0x30ac1f641158112) (w 0x4d600d84f308ae 0x46c4af85ab0a19 0x115c1dd8875160e 0x2564388888d120e)) (q (w 0x1e448087750e4e 0x23943f385110022 0x242c05d8135121e 0x260c28e8521012e) (w 0x216c08a88f71166 0xd0a08ac089003a 0x278c08d895f0132 0x223401a88f510ea)))) (q (q (q (w 0x4403c864d0cd2 0x2663f3801d10b6 0x19ac3a383870229 0x22cc47b80971216) (w 0x4444680790112 0x278a04bc01d10b6 0x223401a876f0226 0x216c0088079120e)) (q (w 0x171c04b88c7003a 0x31fc27b8b568227 0x23dc08982650f3e 0x4444680891166) (w 0x44e2e3801d10b6 0x1dc43e283110141 0x44c4878d210802 0xd445988f70b8e))) (q (q (w 0x1e43358747111a 0x231c00e885b0022 0x242a089c089012e 0x25c46381131c92) (w 0x1e401a80a08227 0x7442d8011111a 0x10043b887c48143 0x22cc47b857d0622)) (q (w 0x4444680891202 0x25c463801d10b6 0x1e0c47241158b8e 0x25c46384ef11ae) (w 0x4d648380891202 0x18c44c183ff01f5 0x2c3448381350a76 0x28417c8115121e))))) (q (q (q (q (w 0x1d1c08988b311ee 0x1e44ac86f70cd6 0x231c00e885b0022 0x148404c40fb812e) (w 0x26629d88e50a22 0x256437b8113026a 0x7442d801100f2 0xeb42de8312826b)) (q (w 0x4e408880988273 0x3ec4858135121e 0x4403c866b0226 0x266044801d10b6) (w 0x25c4638ab7120d 0x14843f385110e22 0x2564089853b11ca 0x7442d801100f2))) (q (q (w 0x264c22f88d681f7 0x1dc41d6890f0f8a 0x2846a180bb022a 0x1d1c08988b311ee) (w 0x216c00880790cd6 0x240404b88c7003a 0x3ec26d80990112 0x3e43118370812f)) (q (w 0x298c2de85e70bc6 0x44c01a88b311ee 0x4403c866b0da2 0x242c07d801d10b6) (w 0x4e40884035812e 0x1e43358113121e 0x22400e885b0022 0x7604b890b01f6)))) (q (q (q (w 0x745ec85350069 0x44c45988f701f6 0x7145478e8e803b 0x136c747403581e2) (w 0xd4603887f12c6 0x154407883bb00f2 0x30c0088829038a 0x1e2c22a86b0806b)) (q (w 0xd468c82790bc2 0x384c00780651056 0x22142e0824d17b6 0x20a42a8896d038a) (w 0x4441489df0022 0xa7424185f6806b 0x1cfc3a086550dba 0x77c2e685bb0a4a))) (q (q (w 0xfcc02a80230442 0x1ddc49c8ced0966 0xc742158ad5142e 0x114c58340898a8e) (w 0x261c32787771272 0x13a43de87b30f6a 0x185204bc4ef0f8e 0x8e412440998f7a)) (q (w 0x6a41f7812d04a2 0x2c1c2d681f70436 0x1cec2cf831d0ace 0x17ec20887471272) (w 0x25c33587770bfa 0x1f0c327857d127e 0x1efc00e85470132 0x13b426d84b50f76))))))) (q (q (q (q (q (q (w 0x297421284ef0f8e 0x1f043de87b30f6a 0x1ef43da84e9149e 0x26604187a8812f) (w 0x1ddc1dd86f518d9 0x171c327845d1286 0x179c13b80988143 0x2843e18a110b7a)) (q (w 0x297454f877d0aa2 0x1f0427787c709d2 0x1ecc4c187b9012e 0x393204cc4ed0f7a) (w 0xdf430d80bb8692 0x178c0ab82510af6 0x28442de8b930bce 0x266c507873881f3))) (q (q (w 0x1e8c09289e7069e 0x1df40418b451372 0x1f0c4a180a1151e 0x19ac36b876101f2) (w 0x297426d85510c9a 0x111c27787c709d2 0x1f0404b87b90f5a 0x13b43de87b31306)) (q (w 0x26604c87af00f2 0x28207cc98d0ef9 0x7f42d740a18aa2 0xefc37286610b72) (w 0x7842fd873b160e 0x24fc3bb8727057e 0x151c3d68775127a 0x1f0c327857d003a)))) (q (q (q (w 0x136c3dd87b10f4a 0x1ef43d98a5d084a 0x2643df80970f82 0x4e204bc4ef0f8e) (w 0x26404b84e91422 0x13bc3de87b314ba 0x1ed423b83cc812f 0xf3207dca3f0a76)) (q (w 0x1fb4636411182fe 0x2cec1ff89f08227 0x25c6448a111306 0x3ea08ac7b30f7a) (w 0x3ee04b81150a32 0x4564c681170f45 0xdf4132877d00d2 0x3ec3e187b30f7a))) (q (q (w 0x2662096c7af00f2 0xdb43d185d90a42 0x3ec3e18097069e 0x1f2a09ac7af00f2) (w 0x9943d5877d022a 0x15ec09a837d025a 0x1ecc3de82f90c62 0x1ebc07d87c3012e)) (q (w 0x1e433587470da2 0x1e8c13280f8822b 0x1ecc3de899b020a 0x1ebc03c80fb0f86) (w 0x299c03a870481f3 0x19b43df898d0efa 0xd3c1a6857d0f46 0xc2c187812d026a))))) (q (q (q (q (w 0xbe408a87c70e72 0x1eec3d887a501f2 0x3ec3e187b30f7a 0x19ac3a386d10f5e) (w 0x3e603c864d12a6 0x279c08ac5210a79 0x7404b80f902ae 0x44429e40f98f5a)) (q (w 0x4b607c87b5012e 0x4d621d8b9508f1 0x4b409a8acd1305 0x3e404b87b30f7a) (w 0x4442a0412d81f6 0x3e404b87b5025a 0x4445d389828223 0x1ef43d980970a76))) (q (q (w 0x3ec0888a87026b 0x357a0a3c7bd0f66 0x7433f82f90cc6 0x2ccc061827f15e2) (w 0x55c0a38bc11c8e 0x4d4256853d0c2e 0x25c3d987bd0222 0x3e400887ab01f6)) (q (w 0x1a143dc41118f5a 0x391c30380c302ae 0x1ef4232846108d6 0x193c3d680970f66) (w 0x4443e380fb0f86 0x1ef44be412d825a 0x12a209ac0970f66 0x25c29e812d172a)))) (q (q (q (w 0x2a5c4e94135826a 0x1df412d81171372 0x4d40bb817f0f46 0x19ac3a385d904a2) (w 0x4b43df857d003a 0x1f0c32787ad08b6 0x1eac08887c701f6 0x2712088c0f90022)) (q (w 0x25c088853b0f7a 0x5fc3be8e650f66 0x25c07c81110a82 0x1ee427188e6812f) (w 0x44626184c5090a 0x5fc5ec80671965 0x1d4461879b08d6 0x1e447788ab0106))) (q (q (w 0x107c6958b92825b 0x107c4c18e6c826b 0x11dc6ba41479992 0x218c03388650a7e) (w 0x2d4c1438084837b 0x260c29984091aea 0x19c20f8865037a 0x21b443180790ce6)) (q (w 0x35d2042c12d03fe 0x21b4431851918fe 0x6f45448d74837b 0x21453b8bd910ca) (w 0x7fc03c886310da 0x10244f84085825a 0x2164327885c837b 0x32b20fac0790022)))))) (q (q (q (q (q (w 0x4b40ff807902fe 0x249470a4085810a 0x926542812d92aa 0x224a14ec0cb012d) (w 0xab61ce839f14f6 0xab403c8d271305 0xb0420481cc8583 0xab403c898309c2)) (q (w 0xb064e489331392 0xbbe03c855d0399 0x1e2181c1cd00f1 0xc4e1608ccd1cc6) (w 0x1cd427485630315 0x62e51f840905de 0x44438489531c75 0x190422b801d0776))) (q (q (w 0x62c0278d8100f2 0x2b5c23486b702ae 0xbbc181831300ce 0x1e400882ad0582) (w 0x38940b789d68317 0x190400881a10336 0xb06199815482df 0xa846768a1b0681)) (q (w 0x62e041818a85df 0xe24181c17d066d 0xc4e03c8011071a 0xa1417c85f90491) (w 0x16bc1cb85c90c86 0x1a842aa87370b66 0x182c4aa8547025a 0x9266c48570825b)))) (q (q (q (w 0x18a431180ff0715 0x165c727828d0166 0x3fe03c80110492 0xa16656812d1239) (w 0x3fc00e8251010a 0x3fe11b818b0aa2 0x34fc53b809118b1 0x361c605824918e2)) (q (w 0xc9c0d38c53025a 0x5fc13d82810716 0x94400e855101fe 0x21411b80790022) (w 0xbc61c40918316 0x154408b8a8d009e 0x4411b8c0b0542 0x32c2cd402f80f2))) (q (q (w 0xbe401780ff8f46 0x3272017c079065e 0x13c36480970cce 0x4408b8a8d068e) (w 0x96c09641a780f2 0x69c3f287e10efe 0x62c04282a1005e 0xe2419782f902ae)) (q (w 0x2441c6817702fe 0xe340bf8cad00f2 0xbe00e80790122 0x260c5318acd1605) (w 0x1e447788ab0a3a 0x5fc5444091805e 0x23bc04880750f36 0xbe03c802f1156))))) (q (q (q (q (w 0x5fc5ec88311511 0x214c4248a930123 0xbc0d3c0790022 0x92631c862c805f) (w 0x740968c0b11d5 0x23cc436879704b6 0x21411b801111de 0x96e0d380790316)) (q (w 0x2c3471d82d51b01 0x9ee11b80110ac6 0xa142e78e150f31 0xe0c13d8aa300ea) (w 0x3a2c53b8ad702ae 0x1b2449c86671872 0x21415083410d8e 0x740d383490316))) (q (q (w 0x1e4017825b0aa2 0xbba12dccad1606 0x4b60d9812d0b9e 0x22bc4558863114e) (w 0x23aa13dc18b010a 0x23bc479886d025a 0x62c042827b0122 0x69c03c802f0692)) (q (w 0x36fc048402f84b6 0x442a8802f1816 0x7412d823700f2 0x67c0d180be805f) (w 0xbac6554085834a 0x1d432d817f0106 0x62c017808500f2 0xd841ae80be805f)))) (q (q (q (w 0x13bc18b408580f2 0x62e1d083a7025b 0x154c2f98b5f1939 0x307a0d3c2a10ab2) (w 0x1e400885350c8a 0x2dc24480a484b7 0x29608b80c5054a 0x2de1a8829b0685)) (q (w 0x262a13dc64f0f85 0x1f1a140c28708ee 0x3194189427b84f6 0x1e401789b90712) (w 0xe46bf8cba850b 0xa1e0fa827b0ce6 0x263c40180cb01f5 0x1e4008826b16c2))) (q (q (w 0x7342ed8beb08ae 0x93400e81a9050e 0x4414282d10c92 0x5f40ab838905f2) (w 0x26e41c6817702fe 0x179a142c079005e 0x1e41c685370c76 0xa8400e4285850a)) (q (w 0x19fc33182e50ce6 0x5dc01c8cbb0e02 0x9ec065838905f2 0x7d403c838d02fa) (w 0x151c1634285850a 0x198467a80390eba 0xe2c47c8d1902ee 0xbe40eb83070352))))))))) (q (q (q (q (q (q (q (q (w 0x357c174818503fa 0x19fc3618663068e 0x32c0928b3d0cfa 0x742a88cbb0542) (w 0x10c13d86731966 0x7d432d80bf0566 0x9dc137826904ea 0x1e401789b9050a)) (q (w 0xb1c0108abe817f 0x69c05286610eba 0x28d41a980b70c16 0x1b0c1a38203030a) (w 0x357c0eb81190cfa 0x9fc33f866305d2 0x4a2052c2a10262 0x6140eb80a50f76))) (q (q (w 0x2dc6af82e906a6 0x1b0c3318a35068e 0xdac13f867d0cfe 0x2af408c860b00f2) (w 0x200a052c2a10262 0x2f2402740b7853a 0x314a094c4db09de 0x19fc38181290c66)) (q (w 0x46455e8155014a 0x9a46a280110262 0x335c05b801d04ea 0x1e401789b9017e) (w 0x382c2908616814b 0x26e405f8d450c66 0x314a0d3c079005e 0x9ee6b18b5d167a)))) (q (q (q (w 0xc9c1c581771385 0x13c384895304f6 0x2940d384ef0252 0x9a46a28011016e) (w 0x2fc66b801d04ea 0x29603c802f1372 0x13c5a882b91095 0x2b3c26d84ef1086)) (q (w 0x57c19386050c66 0x443d587870fe2 0x7413a82691a8a 0xbc4dc80bf19ae) (w 0x2cbc38441a780f2 0x18cc1c5812902ee 0x1f046b28cd902be 0x69c05b80a50f36))) (q (q (w 0x9a46a2801119ae 0x7401789b904ea 0x377a052c0bf00f2 0xb5a094c6370c06) (w 0x55c19782f9016e 0x5dc05f83891b0a 0xbc4dc80a5071a 0x2ed431541a780f2)) (q (w 0x14d429b80931852 0x351410581cf0c92 0x26e403c80bf0c82 0x1fc4429824b005e) (w 0x212c6a28389064e 0x2941c6817f16a2 0x69c03c8011017e 0x4a213dc02f1372))))) (q (q (q (q (w 0x214c1c4827b0c4e 0x5fc5a8884b1092 0x4405f80a5071a 0x3272052c1a700f2) (w 0x21a43dc826b0666 0x4442787db0ada 0x372c2bc412980f2 0x14bc33f83bb0cc6)) (q (w 0x13c2d0826b1c0e 0x136c27784fd02ee 0x1814319838b0c5a 0x15443208d45064e) (w 0x21a400e82a10ada 0x2447358011109e 0x335c05288dd1136 0x1e401789b9017e))) (q (q (w 0x9a40bb8128834f 0x740d38e271342 0x26e405f8d4519ae 0x2960528079005e) (w 0x1ba05fcc63071d 0x313c53b84ef18b2 0x14f429f862d1a7e 0xe1431f863913ee)) (q (w 0x387404281c10702 0xbc4dc827704de 0x1e4052835d06c2 0xbe46dd804e80df) (w 0x27dc71384db09de 0x25cc3de82a11b16 0x26e40088c55003a 0x2941ae8361005e)))) (q (q (q (w 0x4a6305806f00f2 0xcb40528cd10491 0xbc4dc806f0252 0x2a74510412980f2) (w 0xd8401789b9034f 0x2120e0c079014a 0xd8401789b90d72 0x21603c80a506ba)) (q (w 0x26e40e6ccd10399 0x1bc0948085005e 0x45c160424980f2 0x55c1248039016e) (w 0x2146ae80a506c6 0x7403780790252 0x26e40948085017e 0xe60378079005e))) (q (q (w 0xd843f8826f0399 0x1e400880a506ba 0x2d82037c02f1372 0x13bc12d8b0d1bbe) (w 0x2441968d5d009e 0x7d463d88531092 0xbc4dc826f00de 0xe41ae83610fe2)) (q (w 0x21603c80a50022 0x2fb403b81c11095 0x1eac39784b503ee 0x7d40488787010a) (w 0x1f3c1378d5d00de 0xe442988490fe2 0xd2401789b90022 0x2941ae836306c2)))))) (q (q (q (q (q (w 0x9bc6e8403980f2 0xd741b0803918a6 0xbc4dc8079014a 0x1dc0d3886480df) (w 0x5fc3c4806f096a 0xbc4dc826f18f6 0xe41ae836118a6 0x3722037c079014a)) (q (w 0x13bc12d8b0d1bbe 0x5fc3c4806f009e 0x4463d832d02fa 0x314c137886310da) (w 0xbc4dc835d06c2 0x1be03c80a50072 0x33443c48d591b91 0x1bc3398c65006e))) (q (q (w 0xd7401c8c5304de 0xbc4dc80a506c2 0xde326802f80f2 0x39c19c40398d7a) (w 0x1b745de811280df 0x814624869b0792 0x1dd43938415063a 0x271c3b74079805e)) (q (w 0xbc439888b12ba 0x78c2058270810b 0x1a0443e40a593ce 0x102c14887708253) (w 0x221a0d3c9e703c6 0x309a0e0c79902c6 0x5843be41cd805e 0x105c28741f582c6)))) (q (q (q (w 0x47c15441238246 0x926488888a840b 0x96e4398b0710dd 0x76c15082fb1245) (w 0xa8411f874e84d3 0x208a11fc02f13a6 0xbc1bf42718aa2 0xa16017837884f7)) (q (w 0x1872143c02f0c41 0xbc2eb428d805e 0xa7601785d08523 0xdea154c02f0ba5) (w 0xbc2ec42b9805e 0xb1e017895a8583 0x1dea16ac02f0e89 0xbc33542d7805e))) (q (q (w 0xbbe017893085d7 0x2b52189c02f0ee9 0xbc4ac432b805e 0xcce0178776865b) (w 0x2dda1a8c02f103d 0xbc5724353805e 0xde60178ac886e3 0x2c221bdc02f0b95)) (q (w 0xbc49d437d805e 0xe060178b9c86ff 0x28721c1c02f1691 0xbc5934385805e) (w 0xebe0178a3c870f 0x1ad21e1c02f0edd 0xbc25943c9805e 0xf6601789fe879b))))) (q (q (q (q (w 0x386a1f6c02f105d 0xbc3e543fd805e 0x1006017893c87ff 0x2fca205c02f0d09) (w 0xbc5504417805e 0x10de01784808857 0x412080c02f0201 0xbc4cd4105805e)) (q (w 0x112601789d28877 0x284a227c02f1235 0xbc40b4453805e 0x77601781dc88bb) (w 0xc7222fc02f12ed 0xbc391431d805e 0x11e6017896288cf 0x1bca034c02f00d1))) (q (q (w 0xbc4af4481805e 0x236017808c8907 0x22a220c02f0881 0xbc407408b805e) (w 0x126e0178790890f 0x187a24fc02f0d45 0xbc02444a9805e 0x12b60178b128093)) (q (w 0xbb2259c02f15a1 0xbc18f42ed805e 0x10fe017843e863f 0x222261c02f0d5d) (w 0xbc0894089805e 0x44e6db878a805f 0x902268c95d10e5 0x21a447188e103fe)))) (q (q (q (w 0x139e0fb844889c3 0x13de44388d11101 0x41227cc039182d 0xa8416345259282) (w 0x14d6233884a8a5f 0x119c29bcad91095 0x152e2da884f10ae 0x36aa2ccc1c510cd)) (q (w 0x230c2cdc3330a8e 0x31ac2d7459f9182 0x16d4199873b08ce 0x16d40fb859f03ee) (w 0x73c7168d808b47 0x18d43178a910662 0x8a42af88e1044e 0x2e2c16b4331807e))) (q (q (w 0x242426f84dd01aa 0x121411384db0662 0xfc1e288e106f6 0xcb4383881511da) (w 0x215c0a1829685af 0x494205844902ae 0xf9c31e863b0186 0x184007800711c2)) (q (w 0x21c4114820f00ba 0x167c2d188fd05ae 0x21c202ec5b503ee 0x3a3c69e406189ce) (w 0x20ac26581cf0bba 0x25b407885c1049a 0x8340078551038a 0x18442b400f8452))))))) (q (q (q (q (q (q (w 0x21c402e8125001e 0x21c40928060801f 0x174007859910ae 0x83c4708229041a) (w 0x119c434400f8452 0x13e42a5406190ca 0x10840fb89b105f2 0xa5e31e8229041a)) (q (w 0xa5c440846710f9 0x7dc2da81a900c2 0x8dc02e8035001e 0x305a14bc229041a) (w 0x239c42786bd0602 0x13e216bc467006e 0x18416b884b1c12 0x3c0fb85b5052e))) (q (q (w 0x15443ec81c50352 0xa5e02e8229041a 0x2abc58b8ac7067d 0x1f6412182970b1e) (w 0x1742a8855f0b7a 0x18d4114820d0026 0x10f431d8afa852f 0xba2198c29717f2)) (q (w 0x213a19fc2a101ba 0x1af419f84218a6a 0xcc401f8061006e 0x7dc2da81a9038a) (w 0x8a4106800f00ba 0xcc457d8c588663 0x18ec003805d0aa2 0xcc614b8bf9087a)))) (q (q (q (w 0xb5e45d82d71101 0x119c425850b182d 0x305c21042d785ae 0x1af416b838905f2) (w 0x7141218061006e 0xa5c1988da30352 0x1742a881f70b6a 0x18f4114820d001e)) (q (w 0x3e00e8229041e 0x1a2a02ec4d7007d 0xdfc437406188f6 0x20f4107420d90e2) (w 0x90e0078229041f 0x90c5fc843d148d 0x50a114c229001e 0x2da054c0a9025e))) (q (q (w 0x7b41c4412f82fa 0x281c1a48d190ae2 0x19a4470855102a2 0x7442782a1006e) (w 0x389a0a1c1a910d2 0x3304126826f0086 0x1ee444081431372 0xbe418383010352)) (q (w 0x213c15082c705d2 0x7447380370d7a 0x133c01f424390d2 0xc3c14384db096e) (w 0x17dc2fd847b1c22 0xbc41598295156a 0x151c00888811986 0xa5e1dd88e1003a))))) (q (q (q (q (w 0x136c16bc1570a81 0xa5c17c828701e6 0xb041f781a908b6 0x16e42db8b0719da) (w 0x237c5e285470afa 0x15441288e991a7a 0x24e44fd88e311c2 0x1d8c1958a170666)) (q (w 0x4400e88e70626 0x15f467f8cec81e7 0x238407989b511be 0x239c199893911c6) (w 0x3ce0618243003a 0x1442a380a30369 0xa5468c808b11be 0x330c178834b033a))) (q (q (w 0x22642a88971122e 0x6a41958a1711b6 0x44440825909c2 0x7fc47180c30486) (w 0x1a9c47080f31372 0x28e434801d006e 0x2c1c1f785fb1c21 0x11140d68deb0b6e)) (q (w 0x2f141a6834b0a8e 0xbe40f881cd11be 0x138412c81a90146 0x4444080f31372) (w 0x23842a880c30486 0xdc35386d711c6 0x1d8c199893913f6 0x21a400e88e70626)))) (q (q (q (w 0x17dc53282428147 0x135c01f84b70976 0x164c58384db0776 0x15440f888df0a8e) (w 0xccc49c88e311c2 0x74473832b142e 0x33b2079c2f90146 0x34f446f81ad8afa)) (q (w 0x4444084e11372 0x6a40f28c17109e 0x23842a882f901e6 0xdc35e86a711c6) (w 0x7447383331272 0x13844dc40f390d2 0x6a400881c51102 0x7c6541808a83cb))) (q (q (w 0x33040df80431a7d 0x22043dc81f11372 0xa8460b86ab060e 0x6b446f81e5109e) (w 0x238c47088dd0352 0x24e401b86bd0d4e 0x21a400e88e70666 0x7c473b41bf81e6)) (q (w 0x237c68c857103da 0x238c4708551035a 0xccc49c80370d7a 0xbd442782a111ce) (w 0x7407980a3037e 0xeec02e41f190d2 0x2c1c2fb84db0972 0x17600e85470b26)))))) (q (q (q (q (q (w 0x220404d834d1719 0x17f40a1808b02a2 0x7b4668828d1372 0x34642b881d30af6) (w 0x9416f805d11be 0x213c12182a103e2 0x28c07981bf05ea 0x19a449c8a170ec6)) (q (w 0xdc199832b0626 0x226400e855111ce 0x238c47088db1012 0x53c045405d90d2) (w 0x26e40d48a008137 0x27c41386008147 0x17cc2fb84990586 0x11241ff85a70406))) (q (q (w 0x26c05182a9029e 0x6a401285710af6 0x22642a88c1705ca 0x182c47188e11012) (w 0xdc35e82a100ba 0xcac50b833313f6 0x209a079c869003a 0x50e2fb8de5013e)) (q (w 0x6fe14883f70551 0x1d5c06f86fb0915 0x37940a18499013e 0x6fc2d385f30bee) (w 0xffc10181fd057a 0xccc4fd82a10892 0x22020a1c32b142e 0xacc17d8e271982)))) (q (q (q (w 0x53c0a141bf85f2 0x182c47088091132 0x50e00e856310d2 0x33041c4835d1c4d) (w 0xd041018dac829f 0x220412f836d0cda 0x50c12881db029e 0x22642a88c97037e)) (q (w 0xa8447088db1012 0x21a400e80370cd2 0x26c4dc414385f2 0x7415088e10286) (w 0x16e4675409b90d2 0x202444c823d0552 0xaf419989fb11b6 0x19a40d8808b02a2))) (q (q (w 0xdc35e82e903ae 0x7dc1b683408287 0x9440a782471102 0x6e20a7c2f910d2) (w 0x16e433686930042 0x26e40df814f0552 0x15c42bd85970286 0x26c17481a903ae)) (q (w 0x20242a8856301e6 0x17447188e111b6 0xdc33486bd0542 0x21a400e833313f6) (w 0x38541fc85a08137 0x18b4317857b0812 0xccc49c805d11c2 0x26c46f8ab50bf2))))) (q (q (q (q (w 0x21a41958a170542 0x12f401f40f3803a 0x30c2bd8c1d0aca 0x12f426c803e8287) (w 0x53e061847b0776 0x122c56383690df9 0x15942bf844d007e 0x50c31584db029e)) (q (w 0x281c04f89b918ca 0x3cc17c8c1705ca 0x2ad42fb85f90932 0x285c04d88df0a8e) (w 0xcac35e87071272 0xa8401b832d0666 0x226446e801d05b2 0x238c470889b11b6))) (q (q (w 0x15da04dc05d10d2 0x27e13d837d1756 0x5ac3ed89790f25 0x27c079c15702ce) (w 0x18b417c83230f72 0x202446e8ab50bf2 0x182c434889b11b6 0x742a380111102)) (q (w 0x2374079409f91c2 0x3ce3dc88811136 0x1cec13d8da90119 0x162c07941438666) (w 0x11fc370414f8022 0x2e842778425007e 0x1b0471382130326 0x6a41c084e11372)))) (q (q (q (w 0x18c43168cc30bf2 0xa6c0a7814305f2 0x16042bf8b91013e 0x202444c88dd0af6) (w 0x174471889b11b6 0x26c42780111102 0xbac36888e10a8e 0xcac50b80370d4e)) (q (w 0xdd204fc869003a 0x7546a74143833a 0x84c1be827b0f6e 0xc8c71387b901e6) (w 0x50c66182f90642 0x33b42b281a90052 0xccc3688939013e 0x742b182eb0a8e))) (q (q (w 0x238c47088db1012 0x44440805d10d2 0x39da04fc09b109e 0x238c08287b704a2) (w 0xc8c07982f91102 0x17404d884f0022 0x1a7c39589b8829f 0x3cc0a781e5038a)) (q (w 0x17447182f90646 0x26c42780111102 0xcca0a7c09f11be 0x26c42781e50d4a) (w 0xfa0a8c09f11be 0x3a3c26d84cb08f2 0xbd466183bb0186 0x237c0a781510af2)))))))) (q (q (q (q (w 0x17404d884f013e 0x1c1c196409b8aa2 0x15e41dd87ff013f 0xfc00e84db0aa2) (w 0x10245c7414f8136 0x1214217838082a3 0xc7c15085de82d7 0x18140b58cc30702)) (q (w 0x5ae00e84850bf2 0xcb43838c3d0bbd 0x136c00e809b090a 0x10640da41bf807e) (w 0x33b464a83c90b72 0x215451c82a50536 0x383c2fb885710b2 0x1cec3938485037e))) (q (q (w 0xcb438386d90666 0x1d4446684db0136 0x6fe00e803f0626 0x21c44378e151085) (w 0xc4c39381bf03cb 0x16844dc819d1986 0x18b42bd840902a2 0xfc04d814f02d6)) (q (w 0x30f4421414f803a 0x1c1c61e4151890a 0x136c00e8485065a 0x127436d416b807e) (w 0xa944bd8b1916fe 0x177c0a983c10702 0x1c4442b87ef10aa 0xccc39d83130ea2)))) (q (q (q (w 0x121426087ff004e 0x74196870702a2 0xcb438386d902d6 0x1d4446684db0136) (w 0x13020a8c03f0626 0x5ae00e8485139a 0xd244ed8bd70281 0x5ac4dc87b7039a)) (q (w 0x2c40558495031e 0xbdc4158295002e 0x30c0a880110646 0x1c1c3a886d70982) (w 0x136c1968313006e 0xbe404d803f090a 0x15440a78c930ae2 0xa840e140ab803a))) (q (q (w 0x385442240b1908a 0x53e3ac8de48283 0x50644381411111 0x22a055c4ef0155) (w 0x46c08041518542 0x21244298d2a82d7 0x1e1c54f8844833b 0x1ce4046816502ce)) (w 0x13bc28e84f1012e 0x210c3e7834f06d6 0x2cb 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,9187564034978701901902),(7,15906488491),(8,1581239),(10,1026919682631073939),(12,657604719695413264),(13,136903090692231),(14,114),(21,118761685655725),(22,7969808679346279465096),(23,481935193277063238),(25,932345737978658880),(26,127005874454574),(27,432),(28,311),(29,13208765039629923311714),(31,1753174),(32,8855473104801653456929),(33,12953493657),(34,8154334685021546479769),(35,927840490828923024),(36,96723216019022085041291296),(37,109412682498185),(38,105563585986593),(39,14362787926),(45,544755279439118145865691332752),(46,16644964442),(48,12766097217358364532795),(51,132505044271264),(52,6789226010846232313882),(53,72543961765977054579499153),(55,614083246332735893521032347799),(60,80076315231497168894443141128726043989931039884722186),(66,1080969474155085872),(67,136905372663886),(68,156548001685547136136507382776407676731426),(69,481917599077490714),(70,35738154893344),(72,1121521664561520785),(73,1040456873080914127),(74,1085473073849827361),(75,14429650968),(76,1040450825363849240),(77,1966170),(79,343),(80,41210753670511944265621118922057703441),(81,3288711207),(82,105563585773601),(83,16174932128),(84,8117414157133615825034),(85,136905305563302),(86,8412652158497255334041),(88,69520318997284393587310651),(89,136903694622893),(90,13893157002),(91,10200997911),(92,136123914217843328727649065152280560484358),(93,129757136986173),(95,869291496851185824),(96,995394484165582994),(99,5030569954562493603929949803167830),(103,9150548945243297022104),(105,14496800913),(112,12765664863547799822362),(120,1040455772025577647),(121,1121501870532804641),(123,12766074746088867758106),(124,118210386133016),(125,132505580797976),(127,702645108444758044),(128,517964540790104090),(130,35737886392352),(131,12765664862997775466522),(134,911198831170329078187952701488),(135,121509458214976),(136,103372307846721725492936726),(137,9150449851753615007760),(138,14496825501),(145,1558295504352829451),(147,122407096840672632358789126),(148,927847086824210465),(149,941366134459334672),(150,9187514494833246453960),(151,106113677058071),(154,1085492868951851168),(155,702645112874147868),(156,1117025214175772877),(157,1292583126337929242),(158,14497112150),(160,886434588447329560670866243631),(161,1121528264047124661),(163,1085492867542286489),(164,75264524556531677361733805),(167,120906233092572646318964786),(168,4243233054552609906714),(169,111829881547431942942285874),(170,157232310468630),(178,65592158737383317473599542),(181,4243165518152532975645),(182,1026927378205712529),(183,132504104575133),(185,136904701575337),(188,810742502202146895),(197,1121522765482541251),(198,873792345753075846),(199,13651626560119993008178),(200,124804368777350),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(206,995414829090390070),(211,12886179873),(214,108203325485551235583762470),(215,13208413748962376736809),(218,2089335797133173826439968242941962),(219,10846928735012546469894),(220,10847144907794660253702),(221,411078048925822023393198867443441444667426),(222,1085489020795486409),(224,1035933477075992609),(225,1035933475196633138),(227,127005405601927),(228,616566985757434843652125376704),(229,121509457920028),(230,11806425149670160793647),(231,130304208887976),(232,1035927981128999046),(238,7870367244415686452791706793541649),(240,1612345298024603689),(241,105563586428961),(242,108207347177501578609770543),(243,119311441690744),(245,2271899778879121177442568313651206),(249,128102769434758),(250,83572547919905),(256,2170465435547780508135207559380998),(258,12766687180113188610067),(259,10994736874783114616842),(260,10994736881380184383498),(262,1035891140911906854),(263,132505044091051),(264,11678343306),(268,64473683330876377718920003313610309666),(271,136905372541104),(274,14832697372),(275,103367400792108542871592982),(276,1941675),(278,116562259484750),(279,14832697402),(280,517519691585273118271856623762),(281,1121528813870096557),(282,1121528814205984984),(286,401447),(287,4243016879570935824406),(288,11142342363015744405542),(292,886437612163876186140134916160),(301,108207716328559133046915130),(307,2271877487495047783011337424404514),(308,427413762655321143917864083924467887513646),(309,1277979),(312,1044962119358202024),(317,1441187618644951072),(318,7600923335263932358715),(319,157240632016918),(320,1085474175777505425),(321,1288077326143430681),(322,1441187618913452080),(323,1693419987324829752),(326,1693419988130267192),(327,104576326629737570555781179),(334,1657386792527921232),(335,11437373171306787553299),(339,11289668611578937106450),(340,1657386792527921200),(341,11806461178465904492561),(342,16174833742),(343,9187582063121241071810),(344,9187564034977695195214),(348,1441187618913452064),(352,1657386792259289136),(354,8523229028602338467990),(355,30790016974870),(356,1020135437826175645975857856537),(357,11806425149670160719904),(361,66801121396443998319747208),(362,48384350666807),(363,14497218593),(365,59822521210098784730594229708680224808),(373,413),(374,481918149437284378),(375,66528238829624),(377,125358218354833),(385,74960522092585459421348001),(393,420),(394,11585037213481465954351),(395,8486475169637500305608),(397,8597218685024632193230),(398,58830449360938),(405,416),(406,428),(409,424),(415,11437499287489785290790),(424,481935743771099215),(425,113652751966364216383438932),(428,247606446115881701997610811420),(434,2398342472750273396758),(440,32438948806682),(441,1117024664486863023),(443,1026919682832433320),(444,2147696662),(445,4243215057748501389391),(447,517972787932479526),(448,63779392733266),(449,292766414593589277),(450,4464580488031405129753),(451,32989308665882),(456,869295894964731965),(466,864774697379110967),(471,481918149437308975),(481,35738154827808),(483,16617114724944771795730637837180223498),(486,26391433527334),(487,12027736546106405347334),(488,116010759012502),(491,262473513392659557448776220682),(492,11806208971939372072977),(493,7969961829224621981831),(496,864791193677381665),(497,1040450275608019079),(498,4036587345214876296287292840751223722029154338),(499,8486470661086043586694),(500,64685206127272410331078795),(501,105562780680225),(502,32989308600346),(506,869290946692645017),(510,113648177709826064551198776),(511,517946946456313882),(512,66527433523256),(517,50031738748950),(518,36574249186331140179812377),(519,864750508660351040),(523,1072108970797933207916078432278),(525,262471398731836522570574807046),(527,1085492869018960032),(529,13691871370),(531,1630361895557537869),(533,50583642456090),(534,1504253408134668358),(535,126451555524666),(537,8486475167988299972808),(539,927820692035207190),(540,995401632266322065),(541,1441187618846343197),(543,3568255355679117545971117879083974603999223814),(544,13577312604387052888081),(545,34155991687204313848217632),(546,544997684231667760),(548,517946396431958042),(549,1504246261309063238),(551,145657469730896578290034604044681839067154),(553,409860005374984217),(558,11806208973589243494429),(559,463919145969901590),(572,48384350666774),(576,63779392602162),(577,409863304178384925),(579,544999332492271641),(583,13893157035),(584,117661972979858),(585,14228807826),(589,864724117025456150),(591,927841588997636128),(596,36574286205931623916429337),(597,96722588789153246367678496),(598,97311141593120),(600,8523422700980045160642),(601,292759817054060569),(607,1540279456911474758),(609,50032745381907),(610,1540278906820018198),(611,1026940026482221263),(616,1080969474155085885),(626,2028404384168011874736454016098322),(633,136903627759817),(635,896338109278166472930401714218),(637,9187505488733100589209),(641,1026942225639678146),(642,596758433233301089616807788576),(644,1558296054712647754),(645,9150512907648506642489),(646,1558296054712582170),(647,1558295504352788506),(653,1540297598853333017),(657,1026942224498704541),(658,9150404799259365212192),(659,1116998272918437945),(660,8560329705974331457736),(661,126458401448087),(662,136905372786883),(663,517946396499173398),(664,7600743172038122463310),(667,1085478573085147190),(676,503637843795665278203456558679590902759458),(678,194621209395299),(679,111834013960417611940257874),(680,227),(694,100065759412247),(705,2454431560583041301546289728946210),(707,203417369329699),(708,113261375782970),(709,136904768413849),(710,13282196226605859799080),(712,8892371100401084678320),(713,544997684231733304),(714,132504641609881),(717,517973337956999210),(718,891425031574052344718489354278),(720,1080992019110232232),(736,127008761110697),(737,1035933472109625382),(746,107212048482320),(751,1035927977571672118),(762,1116976274834145337),(767,1639371844329496620),(768,1675405039931916340),(772,136355885252788),(777,104878779481598909382877239),(779,120960776151197),(786,927847086555775009),(800,16712081601),(803,1288077326546059289),(805,1932092074401251350),(810,14351864145614343323654),(811,1035945575932575878),(812,14499438098204019736582),(814,14942159955973048975366),(815,15089733908562725388294),(816,15089887040847405711394),(817,3449143),(818,10469220379),(819,3514655),(820,3547451),(822,14315123789751604543522),(823,14499591230488700059682),(826,8412706203342051221657),(827,9187564041576644100256),(829,3383583),(833,1121530462063755417),(835,13825064987),(836,14794739135668052885538),(837,12765628834200420999227),(839,3187015),(840,1116942189436788761),(844,2150183023526277184971203076702218),(850,3481903),(851,3547439),(852,113811735674913),(853,11437526296992653131814),(854,3219763),(857,3383607),(859,120960172171409),(861,1026941674339901585),(862,3547447),(863,136905372786893),(864,101167352111273),(865,3416379),(866,487304290122605574901487157182466651111458),(869,13208332681418425950255),(870,2028436574841048498591740620718112),(871,1035908187906162790),(873,819740900195745819),(875,3547457),(877,2028448957264014187361744988487686),(879,3285347),(881,284754017687192385712879280150),(882,15052993570294320398402),(883,1558331239151779868),(885,7084252366119948566561),(886,702604427185627164),(887,534854176828936409132123234440),(891,3514703),(895,1441257444344545336),(896,1288079524898250777),(897,3449175),(899,3514711),(901,103916131229862),(902,869294794445807670),(903,91277847448039477437923375),(904,3514715),(905,1116998271174115361),(907,4464359791306953932825),(908,1085497266461343889),(909,14362001441),(910,1288077325875019802),(911,941366134459211823),(914,72846267124964893895811206),(915,3449191),(916,1085492867542261913),(918,16107044891),(920,75264192533143952200892568),(922,72846267160995340651978946),(923,3416427),(924,1116998272919207993),(925,3481963),(932,9187505479386580361361),(933,12685009069),(934,116010826260627),(936,3449203),(938,75264635367607107359219900),(943,1085453831522942992),(946,9187505488733436240066),(947,8486466157489234174016),(948,122408203798455938494070850),(950,13490135185),(952,125357345939601),(953,96718234826095207838384153),(956,1288059731944095769),(987,508942495779250208),(998,963152109616575732607795412998),(1004,8892398123648451731622),(1013,9150666030035837517881),(1016,819754099772031030),(1018,80273610948666),(1020,864771402066083904),(1023,12618090910408166268998),(1026,109412029908202684592807978),(1027,963869287847886934),(1029,80273610948698),(1033,8486475169637500330190),(1037,188030850195478),(1042,12618036865563303231567),(1046,75264524664624667032158396),(1049,36574249208860685067837495),(1052,72846340947973834647601346),(1053,113813145305226),(1056,972895730905047175),(1062,9187505483234871058577),(1096,8855473096552094556231),(1099,104579684274942151886290970),(1125,1558295504352788539),(1126,24832032869),(1132,1035927976699158551),(1161,196819561537603),(1162,196819561537571),(1167,75264044927674412275335325),(1168,2629919),(1171,1035913683047817277),(1172,1288079525166710806),(1174,15435874331),(1175,3088695),(1177,16175112400),(1179,58337312412494697623429178),(1180,3481959),(1183,544999334170386520),(1184,1116992773347090489),(1186,118211393175687),(1187,1040456872678252694),(1188,1020135437826175646525613670425),(1189,113813212455110),(1190,1080969475833340048),(1191,1020120928945452853645913292880),(1192,1116976278525190177),(1193,3547423),(1194,11142297321521979711530),(1195,11806425149669892284448),(1198,8855301932278463569979),(1200,12282355847),(1202,13893157009),(1204,132502896615594),(1205,2629947),(1206,1044962122311065775),(1209,125907034644600),(1210,100617059246215),(1212,9187505476085763776657),(1213,1558296054712647739),(1214,1026939476189397152),(1215,1026934527514378393),(1216,1026942225035681952),(1217,125359158264002),(1218,87971198615630),(1219,1026937277300465858),(1220,8412647649397787795601),(1221,1085481872426139808),(1222,1026938925560864913),(1224,1292580927314640918),(1225,75264118741672855439212738),(1226,856757874586225719177231654945),(1227,2547999),(1230,96768768712843),(1231,869290946961080477),(1232,106114617548960),(1233,75264524628596418225111197),(1234,1040432131183337622),(1236,819743103379947574),(1237,7932924192900087103622),(1238,14315123807345938333762),(1239,14430003350),(1241,1116999922856960055),(1242,127005875372207),(1243,88521222774842),(1244,1425454),(1245,3416411),(1246,1932092624492707862),(1247,1121528812863504568),(1248,8412706203342050951321),(1251,1080949679992610849),(1252,132505983918158),(1253,1117025214175510701),(1256,3408064),(1258,132505916383377),(1259,132504104575136),(1260,1035945575462789254),(1262,9150269686871960772624),(1263,127005875364010),(1264,74055119085534635856470161),(1266,15503745190),(1267,105563586494497),(1268,13208413754460270542886),(1269,972895731307700371),(1272,132506722214096),(1273,1035913683047768091),(1274,85772108046369),(1275,16711983288),(1277,3481969),(1280,11745411121),(1281,53199082513208547453575304),(1282,118761685803158),(1284,136905572950073),(1285,6491138615640113003696900110884896),(1286,11843327642267988451354),(1288,1085492868750647490),(1291,3416435),(1292,13959930009),(1297,1116998270905163831),(1298,136351119769643),(1300,107215268880409),(1301,100617059221639),(1302,105562780590144),(1303,247607957531410640065261748242),(1304,13651108582383788974135),(1305,136355885293748),(1306,11585073225236054728730),(1307,1896079222515712050),(1308,100059182391339),(1311,132505916866767),(1313,1080943079768596527),(1314,864770300876505137),(1316,1121510117407400081),(1317,113262583742528),(1319,8523422702080295076047),(1320,136905573720217),(1321,75264524642111064458494120),(1322,10551947470167238508569),(1323,13651626560120932646962),(1324,107212853870625),(1325,199017712181283),(1326,1026940026482163906),(1327,864795044385005724),(1329,1121521666105114818),(1331,963203791195364248659031146513),(1332,864749956622573611),(1333,1026942225236975816),(1334,1121528812863414441),(1335,1035933475129811008),(1336,2842816),(1337,136903694680169),(1338,9187577558973267247304),(1339,1121521665433944224),(1340,126457662799974),(1341,132505044336838),(1342,8486326530506415587462),(1347,75264487744119319358464194),(1350,3209985700644520198170),(1354,100067236249654),(1355,11812593707),(1356,106114617524369),(1357,1288077324331466777),(1359,120960037953681),(1361,131951059927087),(1362,2028466290842674116885172300431366),(1364,136903627784342),(1365,106113609998393),(1368,2028466291749516060052333485178886),(1369,1026940025743884441),(1373,1288061931168702486),(1374,85772108693537),(1377,900821639964467334),(1382,118760746262673),(1387,1026934527514648729),(1388,16174932170),(1390,3506368),(1391,1044962122311327951),(1393,14351864159359312551942),(1395,132506655056079),(1397,113261911916591),(1399,927827295346475041),(1400,136903359135890),(1404,75264635363109006095343816),(1405,136903963369680),(1407,9187505483784627167389),(1409,9664544815),(1411,13208413754460270772294),(1413,968389932321726615),(1414,16711852216),(1416,1121523315976364201),(1419,1121530463808970968),(1423,131955220676655),(1424,1558296054712582203),(1425,2271877479334687806636249575604240),(1426,1396163716999209010),(1428,122105197422654854925770786),(1432,1121523315976626377),(1433,1040450275608510671),(1439,106115020071065),(1440,1085494518957547718),(1441,508942496047685664),(1442,13758603409),(1443,544971292731113504),(1451,1121528264047395029),(1452,13893156939),(1454,810742502202146832),(1456,113261912653878),(1460,8486466158589753524424),(1461,9187451442788121706641),(1462,132506990485703),(1463,132502896590993),(1464,70428415458710187276583046),(1465,132506990485680),(1466,927847086018904097),(1470,118207567044679),(1472,13318999609771288756258),(1473,127008761258150),(1474,106115221545105),(1475,8892357585203552075936),(1476,136904701403248),(1480,136904768413877),(1482,14430118089),(1483,127008090284233),(1484,16711983319),(1485,247605539200129040543652315146),(1487,1121523865061097589),(1489,136903627743435),(1490,119311374639250),(1492,1035927981598785670),(1493,123616834470152191827386402),(1494,1098999267975372960),(1501,10551947485560669921312),(1505,9150666051479267893455),(1507,1121523315305160857),(1508,12618090910408166268950),(1509,9150670557827942441133),(1511,27808651550416138681237526),(1516,1121521665501053088),(1517,11745411210),(1520,13893214406),(1521,120960171901073),(1523,8412647649397586469009),(1533,8486470663288824971398),(1534,3367548648892260790728930442054176270729756678),(1536,1040432681274695830),(1537,873794544776331398),(1539,1040455773166624934),(1540,69823804979453883109982342),(1546,1396163716999208998),(1547,11437499272096421175334),(1552,1121528813870399654),(1553,68916926151805774565998749),(1558,1035947225669755014),(1561,131951059927119),(1562,9664323642),(1563,13825605690),(1564,13825605679),(1565,13960339651),(1568,113260167282715),(1569,131951865233435),(1570,13825851536),(1571,113262583087151),(1572,163425616307353245215308726278),(1577,98967590600762),(1579,864790096045736000),(1580,8523413693231168536710),(1581,14497276099),(1582,101716571013289),(1583,121510397894802),(1584,1117025214175502509),(1591,923341288442667156),(1595,6715263390865646919705),(1598,16175112399),(1599,1026937277300359313),(1601,13577348635934797389872),(1602,1121528814205984944),(1603,103915661418669),(1604,8892357585203820658882),(1606,12765628834750780792858),(1610,13355929156955920621615),(1612,13893189777),(1613,9003074067446503940253),(1614,1288061932712206361),(1618,9150404799260976144438),(1622,9664151599),(1633,101167352152230),(1639,16174948399),(1647,8486321995566612815926),(1648,68916889262825625693470880),(1649,8412683685894341279904),(1651,14564319433),(1654,13208386729564038815782),(1661,8412539555311223431340),(1662,96768768704647),(1663,11812593703),(1666,8486331036855224877224),(1667,16175112368),(1669,614091105974070521880817033383),(1670,74962293209725405503029423),(1672,8486466158039460298886),(1675,515045625596097268704669745178),(1677,14462490573459618586630),(1679,127558852468911),(1684,1116991675178483832),(1686,13355924648408021327914),(1688,833266548190077079),(1692,8523422704279318184093),(1694,74962256293718160435437736),(1695,1026919682631073959),(1701,103367622207080622914215958),(1703,2028374673607142817089751238328326),(1705,968375087236817043),(1706,1040432681274720431),(1707,114363102224523),(1708,132506722099376),(1711,11437499272096421175318),(1714,98967590600810),(1719,10469466139),(1721,75264524642109965081100456),(1725,117657945194519),(1726,13825605722),(1728,117659959230487),(1729,1288115261442097174),(1731,1035926881885814886),(1735,8486322008206566809616),(1737,594274090083935937877033230476),(1738,1035911484024561697),(1739,869298093920878737),(1740,118211459940505),(1744,10847144907794660253719),(1746,14462706763836066160646),(1750,14351864157160289263626),(1754,132506990280849),(1755,9150404794861318774800),(1756,16174932043),(1758,118761148645521),(1761,8412688181794434162833),(1767,75264044981717607803781277),(1775,8412706208291061620930),(1776,13824901167),(1778,112443752355270242096021554),(1779,10884029392041627942946),(1781,13872496542763753201720),(1782,4464621008333423632416),(1783,1823994136123162642),(1785,1121528813870317752),(1788,127006680727726),(1791,269901153960467280018316476444),(1792,8154420235271450837128),(1793,13208332681419566997542),(1801,1026919682966642856),(1802,108203104088588605979025455),(1803,11437733490063571353655),(1804,1288142746280001558),(1810,132504104665261),(1811,98967590600794),(1813,16643981339),(1814,136903694672053),(1815,86445796863649464919375904),(1817,15369109551),(1819,869298643206905946),(1821,1288108661419540502),(1822,1085494518219399313),(1823,1288061930967343126),(1827,1040450275608486038),(1829,1026940026280861894),(1837,136353267449976),(1840,65289853522526062416937096),(1845,83572548124705),(1847,864770297587572761),(1851,11812519982),(1852,1425487),(1853,247610677356250354299502420008),(1855,13826023471),(1856,1414163272303001629),(1861,1695939),(1863,1121515066753458342),(1868,100617193644201),(1869,117657945956491),(1870,11142090152090762821673),(1872,1121528813870252205),(1873,12766061192959392145434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400873 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x594424885314b9 0x253c0508cde82cb 0x261c42588570136 0x2e1c29f885908b6) (w 0x217427484ed09b6 0x2a7c3c384ef05d6 0x21244298a5d033a 0xc72050c165108a)) (q (w 0x2ea442b85df03ee 0x2f8422a83df0822 0x38fc0618a95128e 0x28429c870d1096) (w 0xcb4333819d153e 0x214c52e84f1012e 0x211442187cf1092 0x31dc3d540a182ca))) (q (q (w 0xef442589a90d6e 0xa9402c865f0dca 0x4cc1c38345020e 0x46c28885150a26) (w 0x1fbc428884302d6 0x19a41968711108e 0x4ce0ab804f006e 0x1eac0b2c7710f0d)) (q (w 0x4cc422816702d2 0x1f32099c84910a6 0x7741c3810700b2 0x1b441a7811b0906) (w 0x210c196871105d6 0x14043b8885d0f0e 0x214c42387ef10a2 0x2f2401381331092)))) (q (q (q (w 0x136c19687070ffe 0x1f3c050884f009e 0xcb43838bc91b02 0x284427804f09b6) (w 0x360456b8896804f 0x9c42288430236 0xcb438387111792 0x136c4248853109e)) (q (w 0x9e050804f0f9e 0x2d843b2894b08a1 0x298c26d84790776 0x13f442988490e92) (w 0x3604277804f004e 0x2f24427405989de 0x13c6c0832d0e0e 0xec42c40a189b6))) (q (q (w 0x1cd422b88550bbe 0x1c9c5b08a4f08c2 0x2974274898d0626 0x214c02c885d0142) (w 0x2d8201dc0271092 0xec0b887711382 0x9c42488530a42 0xee04f8bc8804f)) (q (w 0x148402cc1590f9d 0x56c0b2409f8f56 0x27e04f884910a6 0x27e04f85210f9d) (w 0x28642488530ee1 0x16605080590f55 0xd8c4f08bad0719 0x1640b08845168a))))) (q (q (q (q (w 0x212442980a10f56 0x31ba02cc09f02ae 0x14f41c58ab30206 0xf840af83630f56) (w 0x27c0ab884910a6 0x1f3a04fc0590f0e 0x1643c3809f02b6 0x27e0ba8dc280b3)) (q (w 0x27c050c0270039 0x185a081c8531092 0x338a099c17719c2 0x4cc291851f08ca) (w 0x391c6c0413382ee 0x308c29e41658186 0xbe453982c082d7 0xbac29281050e8e))) (q (q (w 0x21140b8845b04ca 0x185c29e853b0f0e 0x16442c852101a6 0x28fc5b0419d804e) (w 0x77603b8536837f 0x213c2088b211085 0x1e1c196871103ba 0x40c01381bf0a22)) (q (w 0x247c57f4103833a 0x40c00e419d82ee 0x776278853c837f 0x107a0f8c2a10901) (w 0x1922121c1570346 0xd9c204840313e2 0x68451985bf1936 0x14740de83b8848f)))) (q (q (q (w 0x6f60d18503094e 0x8ac2f2857b0801 0x91c38981bd0c92 0x68412184db1466) (w 0x6f60ab89d70b7e 0xd241d7874b1371 0xd4415642439156 0xa8412186490a22)) (q (w 0x22ac4318609090a 0x6840de83ab1136 0x6f62df82d9009e 0x89400681690ba9) (w 0x11cc5088477021e 0x6f60de801c8487 0x1f5423b81690031 0x34009801710f6))) (q (q (w 0xd8411581350bce 0x55c2df81a306ce 0x8ae112864882d3 0x21ec17781670bf2) (w 0x13c407d89d7074e 0x4d445b8c5b09b6 0x5a40ab85bf0346 0x26cc0a340fb837a)) (q (w 0x68c4eb8a2302d3 0x3ca07dc0fb02ae 0x19040ab889b028e 0x14f41d5824281e7) (w 0x55c28081470a82 0x59c3d941bd8c82 0x90a0b3c87b0faa 0x59c33b8bd90a32)))))) (q (q (q (q (q (w 0x59e3208157037a 0xab4453837b009d 0x19dc26d84ef1712 0x3cc0b385210a7a) (w 0x171c0ab80fb003a 0x28da079c1a305b2 0x218c2a383130542 0x171c5c488ab114e)) (q (w 0x28444168c8881f7 0x19242fc860301f6 0x16fc00e81a30a42 0x9b46b940fb86ce) (w 0x19220b3c19b190a 0x16fc0d08a330a42 0x4f20dec0fb06ce 0x226c45b88631066))) (q (q (w 0x91e5b68b408487 0x68c28882430a45 0x3ec2a88247037a 0x30c20542438b7e) (w 0x141422d802e848f 0x217c293887110ca 0xa4659982d9048e 0xa5e1508301058d)) (q (w 0x30c14888691102 0x1ca43d6429189a6 0x68c24284a903e2 0x68430483ab0bf2) (w 0xd9c121864901f6 0x28fc6be41f18b7e 0x90c0de81f101a6 0x133c1dd829081a7)))) (q (q (q (w 0x3cc16c80d3009e 0x128c2fc81bd02de 0x192407d81a10c12 0x34e2df83670486) (w 0x12020f8c24709a5 0xa840f8804f090a 0x128c06988e710ee 0x90c32485f90c12)) (q (w 0x16fc07981a105b2 0x34e0de80fb06ce 0x6f643b870f1205 0x2d1c42f870f110d) (w 0x1b5c3538049037a 0x272c4dc8251006e 0xb640b780d318c2 0x12600e80fb01e6))) (q (q (w 0x19044eb83031c49 0x34e0cd81a105b2 0x7207dce6109a5 0x7cc07d416f8a5e) (w 0x5bc61b40fb87c6 0x2b9c50880fb0186 0x316c4e585e70bca 0x68c278802b1b6a)) (q (w 0xb640d083350b7e 0x54207dc0d30336 0x1246568b031ade 0x5be0bd89b9003a) (w 0x31640d480391829 0xb64027855108d2 0x9b45e581c70bce 0xe60b780fb0b7e))))) (q (q (q (q (w 0x3ee6b780dd06f1 0x272c57380770a15 0x3ec02784f10056 0x124079817b0226) (w 0xb6406980390a4e 0x217c08d81508057 0x14944dc88810fa6 0xe616c825104da)) (q (w 0xbc11e85251101 0x3ee0d485790776 0x16fc01c8db50301 0xac00e804901e6) (w 0xd3c506416f81a6 0x2224438811b08ba 0x5bc0c0c8e10fc6 0x3cc16c802b0e72))) (q (q (w 0xae00e80d30092 0x124046834f01fd 0x34c16c873901e6 0x1ebc08d871681ff) (w 0x3fc440888f0fa6 0x124069801d0542 0xe1409a804e81ff 0x179422d857b01f6)) (q (w 0x219401c89cb0bce 0xac2a885bf0346 0x7416c87390302 0x21dc079804901a6) (w 0x19c07f87ad10c6 0xe601580ff10c6 0xac0d18863028d 0x8f460b40fb8072)))) (q (q (q (w 0x3fe01b81050d7a 0x3fa0a3c87b028d 0x3cc0d1814702d2 0xe4015801d01a6) (w 0xd3c1ff402b81f6 0x1f8c44488710236 0x74069804911c2 0x16fc23785e68073)) (q (w 0xd3c69687da81f7 0x27cc1a084f70a8e 0xccc22486690e76 0x3fe1508447006e) (w 0x21c31189c90c91 0x92c64381f701fe 0xac0b380d30092 0xe416c801d0aa2))) (q (q (w 0x3fe2df85e50bce 0xc4c4f987271c29 0x15ec07f89b902a2 0xac0b380490bca) (w 0xb642df801d0aa2 0x6cc1e640ff8072 0x26e40a881ff13e6 0x12407f825104da)) (q (w 0x742a8802b02ce 0xe601c82d90b7e 0x1d6439982db1bc9 0xbec17e86890cc2) (w 0x146453187548093 0xd2407d83b90c06 0x12b40468b730bce 0xc4c39387510092))))))) (q (q (q (q (q (q (w 0x21ac3f9886f085e 0x59c01c886310be 0x742a8802b0c16 0x84c0d182d90b8e) (w 0xae06980f30b7e 0x380201cc2550d89 0x34e257810b1586 0x3ce1728da105c5)) (q (w 0x314c6b2812502a1 0x1f4441987e881f7 0x1b8c3dc40ff8fb6 0x136c07f81590f5a) (w 0xe9c23a8acd17b2 0x16405b8abd02ae 0x3fe4f3871b0022 0x8944c181590f65))) (q (q (w 0x1f7a07fc51101fe 0x338a085c7bd02b2 0x25c0ac87d518fe 0x146428e810b01fe) (w 0x3fe2908157157a 0xb1c01d82a110d1 0x6a42a885748217 0xdc17c86bd182a)) (q (w 0x101c25886ef0e36 0x2b4020840507f6 0x68c4eb89831566 0x146407f81570342) (w 0x4402c8a590a3a 0x20cc629411b83c6 0xcbc1928d291c4e 0x104258871b05a6)))) (q (q (q (w 0x14441d88595080e 0x55c52c80450a3a 0x78c008805901fe 0x1e5a020c5330236) (w 0x46e112898302b6 0x46c1d880410159 0x3fc28e81e314b2 0x365c13883168083)) (q (w 0xffc215834908f6 0x46438d84f11b7a 0x25cc46e8c531066 0x1dc40d281a30aba) (w 0x1640ab8511008a 0x8940ae810f0022 0x4f2022c0ff0eda 0x46428885330202))) (q (q (w 0x2b63b682251136 0x22dc38d8833045d 0x2b42a0850109e2 0x4402c80451136) (w 0x1db4112815d021e 0x10407f851102ae 0x5340a5823e8083 0x11fc24e8380808b)) (q (w 0xec42ae8528815b 0x43e3a8831281ff 0x294a07fc55b01fd 0x9b46f98b1705a2) (w 0x5cc398411984e6 0x51e18082b88237 0x8aa0b3c64b0659 0x15841d88349069e))))) (q (q (q (q (w 0x11dc5ae41698abe 0x69412882570bd6 0x157c2ae81a3033e 0x21b20b7c25911e6) (w 0x21b20c0c67b1252 0x60436882b902d2 0xbe44038161019a 0x29444fb8b990f7a)) (q (w 0x67c46e8c570ac2 0x34120c0c1a50346 0x8dc0b7828505f2 0x21b40b482eb0da2) (w 0x68c0d2819f18ae 0x66e22d829c82df 0x160c53d8b6911e6 0x7f42d480ad117e))) (q (q (w 0x276447785470d16 0x10a40b789b912ea 0x146c08387bd0822 0x1c0c4dd89fb0536) (w 0xccc1c383ed0202 0xed41d883130656 0x5a46c3889f101a 0x1214436812518ae)) (q (w 0x67c0d281a3100e 0x60447d88dd11ee 0x2d7423b893282df 0x67c63e88bf00ee) (w 0xbda0d0c1a3034a 0x6b40d48cc300de 0x1c9c0d088f311de 0x741c382950626)))) (q (q (q (w 0x315c0b48d8711f6 0x4940d181a5033e 0x5bc0c088dd10da 0x341c23b828880df) (w 0x15740d1819f0bc6 0x20c116416f8abe 0x25b44dc83b71c66 0x12a0c0c55b0aba)) (q (w 0xa2c6c9808f02f6 0x108a025c1a3033e 0x11545ae804b00be 0x20c45f856f00ea) (w 0x25b44dc816f0302 0x15741da855b00de 0x12e0d181a5033e 0x21b40b4812507fd))) (q (q (w 0x6940cf8c5710a6 0x7446e804b0346 0x1be17c80688097 0x28aa047c083117d) (w 0x2c1c47d40eb81d6 0x2b7c4a28ba882d3 0x2c840808411119e 0xd240fb86490a22)) (q (w 0x3ec1ff84491372 0x49419589bb003a 0x156c0d2886d11ba 0x15740d18561033e) (w 0x12c00888530abe 0x23e4dc808f01f7 0x13c40bc84390a79 0x12c0d1819f034a)))))) (q (q (q (q (q (w 0x5be04780fb117e 0x5bc19b8b8502f1 0x440d1819f034a 0x22fc5cc804b011e) (w 0x5fc0bc416f81f6 0x67c0d2816f0303 0x3ec45f804b0346 0x5bc07d80fe82df)) (q (w 0x67c0d2818081ff 0x3ec45f804b0346 0x3ec0bc88be8303 0x5e60d2819f0346) (w 0x136c2f78b6b02d1 0x37416a8b25098a 0x740bc8b8505f2 0xf140d088f30302))) (q (q (w 0x1c0c39380ff1b0e 0x201c01b83130d7a 0x3ec45f808f02de 0x228c025801110a6) (w 0x6940cf81a3076e 0x23e092813a8097 0x10443c987891c76 0x25a07dc47b00ea)) (q (w 0x3ec07fc1f51cde 0x30c07384590022 0x23e047892881f7 0x29c209dc7930f12) (w 0x12944c341698022 0x14241358511028a 0x12c23d83a10a1e 0x1cc21f414582d2)))) (q (q (q (w 0x254c13d8155061a 0x21a41a680370dae 0x202446d87b91102 0x3fc1a481451132) (w 0x3fc24d40738022 0x115c02f80730022 0x18c12582510276 0x21041d08c0300ca)) (q (w 0x3ec4dc80af0992 0x104400880e701fe 0x1ce061847b08b2 0x39e43987b710bd) (w 0xde2039c96500e5 0x11ac29d40fb84d6 0x26e419686671c76 0x2e9406180ef12c2))) (q (q (w 0x3be03980af18be 0x664405840b18a5 0x3bc0718195032e 0x3be05783a10186) (w 0x279c0fa8ba5013d 0x3fe02580af0742 0x38c3758be70031 0xcc077816301fe)) (q (w 0x1cc00880af0742 0x18c09f40338096 0x55c29e405f80be 0x3ea031cba518be) (w 0x18c061853d02e2 0x1cc62f8ba51d36 0x17a019c033015e 0x11ec0b3405f82e2))))) (q (q (q (q (w 0x1334061803f0776 0x44c08240338066 0x116c38f8075021a 0xbac3a3846908d6) (w 0xc4003883a80c7 0x12441d9803301ea 0x133405a4031815e 0x123c12740738062)) (q (w 0x213c047884281c7 0x2204180836481df 0xda047c08f11ce 0x23c293885f082e) (w 0x12844c3408f81de 0xe840be86750a82 0x302403140ef8096 0x14f40ab89b90aa2))) (q (q (w 0x1c1d089870942 0x3bc26684570096 0xcc039800701da 0x18e01884c9015e) (w 0x14f207acb0b0061 0x261c2508af101fa 0x13241d0806301ea 0x1cc00380ed0062)) (q (w 0x18e02580af0066 0x17e0f1805f08b1 0x14f407e8683011d 0x1294251867500be) (w 0x1194235898714d6 0x116422b841100ca 0x1cc00380ed00c6 0xcc01884c9099a)))) (q (q (q (w 0x2bc23d83a10186 0x12c4c640318096 0x17e025897e8067 0x260a031c04b12f9) (w 0x12c4c340738096 0x2be0258a5c811f 0x392a07ac04b1421 0x12c57c40fb8096)) (q (w 0x3fe0258a6281fb 0x52086c04b1565 0x12c5ec40158096 0x4ee02584fa8227) (w 0x251a09fc04b0a45 0x12c56b41458096 0x5be02584c682d3 0x342a0bcc04b18fd))) (q (q (w 0x12c6e741818096 0x65e02586ba832b 0xdda0b6c04b02d9 0x12c20f41998096) (w 0x6860258728833f 0xbca0d1c04b19c5 0x12c2c841a58096 0x71e0258770837b)) (q (w 0x21320f8c04b1c25 0x12c67d41f38096 0x8960258d3e8427 0x29da115c04b150d) (w 0x12c0e4422d8096 0x8f602588388393 0x2622121c04b12f1 0x12c4c042478096)))))))) (q (q (q (q (q (q (q (w 0x9ce0258a5284e3 0x3432142c04b1bbd 0x12c4e042898096 0x1ae025806a8517) (w 0x4d2148c04b0ced 0x12c04841358096 0xb460258d388123 0x24a169c04b1345)) (q (w 0x12c04f40938096 0x4ce0258132813f 0x6720b5c04b02d5 0x12c08c419d8096) (w 0x10ec4908aba8097 0xc7208cc15d01ba 0xe6c1cb89b903fe 0xc472342db90c2))) (q (q (w 0xe6c51840319666 0xe5c46542df8732 0x43c16f42ef8732 0xbc610b869885bf) (w 0xbba179c4ef0061 0x43c2fb42ef8e22 0x7416f8860821f 0xbd6049853a85bf)) (q (w 0x43a181c1570119 0x43e00e83990736 0x9ea186c34f1d01 0x3ea18bc6d71402) (w 0x3ee1ee803109d2 0x4d216dc2db1151 0x2254153834d0606 0x1a5425f86ad0cde)))) (q (q (q (w 0x6dc308860f115a 0x15ac4898b0703b2 0xc4c38382bb0e4e 0xe54196810f0702) (w 0x1fec44e839b0726 0x21e41cc80030002 0x8dc16f88470022 0x22d4452801d05b6)) (q (w 0x226417787528003 0xce40d08a5e8007 0x26946aa870b1a62 0x17dc2fc82950c92) (w 0x34f43ec80030be2 0x15445c185c100e6 0xe4c00081c510c2 0x7400883990736))) (q (q (w 0x616f884705b6 0x330c17c8a010885 0x14f4747845b02ae 0x1cc45680ab0a76) (w 0x25b45c18c210af6 0x4443c83930aa2 0xb6c16f8847038a 0x13bc40d40038002)) (q (w 0x15ec17b862b0186 0x1c9c2b589130352 0xc4c38382950bf2 0x2294196810f0702) (w 0xe641cd83950006 0xb7c4238001003a 0xe0ec81b68003 0xb1c01d85f91411))))) (q (q (q (q (w 0x29bc18e410f8902 0x1ed432388b8826b 0x9940b1810483b3 0x7d473787ae854f) (w 0xb6e51487b283eb 0xeec1ee82d5009d 0xbbe54f80ae85bf 0x1b6a17bc57d050d)) (q (w 0x14242878051085a 0x121426f84dd154a 0x380c40843038002 0x23218fc1830312) (w 0x41e3406f80de 0xb944cb8154864b 0xc427a8bc285cb 0x222c268808c865f))) (q (q (w 0x21411d83ec8663 0x29f219ac4d110e6 0x76c2724339846e 0xcc4042829b042a) (w 0x20641bc838707da 0x271c268887311e2 0x21662180011116 0xcc60008a2f0799)) (q (w 0x4fa1a8c5471209 0x141c412435d89fe 0x1bdc383844b06c3 0x231447f8891065a) (w 0x5ac1ae828a86c7 0xa84172435d82e2 0x14fa1b3c8730e5a 0x8021b4c1a30a3a)))) (q (q (q (w 0x43b442018002 0xdd6000865c86d7 0x1b921bbc0011359 0x432a437d8002) (w 0xe260008658870b 0x6d21c9c0011891 0x45fe41b58002 0xe5e0008dee872b)) (q (w 0x2b8a1ccc0011b59 0x4093439b8002 0x7ae00081ea824f 0x2e21d5c001089d) (w 0x436640b98002 0x1600080048763 0x2221d9c00114cd 0x403c40898002))) (q (q (w 0x1e609886648003 0x264a158c0110561 0x4438643b58316 0x72632081c8876f) (w 0x8aa148c2d30521 0x2540f1422b88d2 0x4474c8292812b 0xb4e08b83ec8527)) (q (w 0xee642f83ff1089 0x55c0f1824713cd 0xee61e183b8848f 0xf0c15c82651b6d) (w 0x1c721dec0370dae 0x1e221e0c0dd1322 0x1d454a879b02a2 0x2df44f443c79372)))))) (q (q (q (q (q (w 0x86c1c943c98b26 0x86e20a8d2d0b5a 0xcca1c9cbdb1371 0x26f21e6cced1272) (w 0x121c163832d0bda 0x239a068c30701a2 0x3343be43e18816 0x21bc6bd822687c7)) (q (w 0xcd21f7c86910ca 0x15c1a143359886 0xb741bc40578682 0x1d4402442dd870e) (w 0x4142a3834d1272 0x2d1c1e183330626 0xd0e40c88f1120a 0xfde17f80cb06cd))) (q (q (w 0x2a340618145007d 0x1cb443982a106ce 0xf5e02983d687f3 0x1af41018a0b0171) (w 0xbac01b84490da2 0x23c447f83430803 0xec2201c9051032 0x100c19788c50802)) (q (w 0x1544482881911e2 0xcbc1a6808c865f 0xd9c06c83f70f86 0xa843968a8d007e) (w 0x29a4444432f90e6 0x232418387b486cf 0x10061c2866c87ef 0xd6e1af835b16b9)))) (q (q (q (w 0x19a46af836f0681 0xa8418980370cc6 0x3744d7803e86bf 0xc4c33182e90186) (w 0x15e40d487f50542 0x100e0c8818d073a 0x842202c39d0af1 0x644201884901e2)) (q (w 0x64600e818d073a 0x26bc62d84f101d9 0x846044859a81db 0x100e0c68e8b1125) (w 0xccc39d88051155 0x1b3c201818d03ee 0x63600e880b0322 0x32e18380cb05c9))) (q (q (w 0x32a0c8c2c51801 0x25ac0a340cb8542 0xb0c15c42c5946a 0x217a15cc6010612) (w 0x2c8a161c881024a 0x1aac1a5834d03aa 0xb1a172c147168e 0xc2615083ff1556)) (q (w 0x116008804500b1 0x4f2183c3070b25 0x79e1d484b503ce 0x11d405780730a79) (w 0xda60ab836908e2 0x6343058c5d066d 0x34009801703ce 0x2e146cb82cd06d2))))) (q (q (q (q (w 0x1e321b4c01102ae 0x9bc05f440382be 0x11143cc40bf86b6 0x68c02d845b05a2) (w 0xc9c16787a118de 0x9bc13b8b5d0f3a 0x2fc1c6838b04a2 0x100c0ab899f02be)) (q (w 0x16e1b48abd012e 0x3405fc01701d9 0x72a076c0110066 0x68e076809702b2) (w 0x14f20e5c4ed1599 0x1f540d1826f85de 0x3b40e5815702b2 0x4cc61c40ed812e))) (q (q (w 0x3b455e80970806 0x4fa02dc05b1372 0x13c429e8541172a 0x14f204bc4f118b6) (w 0x16c04b84f10082 0x3782020c01d02ae 0x13c416b405b847e 0x279c01981f481db)) (q (w 0x3402080ed0347 0x13c409f853c81db 0x1040ab81f503c6 0x3b60768407001a) (w 0xf40e5c03313cd 0xf6006804101da 0x3b600680410345 0x93412781e903e1)))) (q (q (q (w 0x4fc24983da8347 0x3400480bd0a7a 0x3b427880e50212 0x14f205ec03d02ae) (w 0xb408480bd0182 0x55c07680e509e2 0x26e2004c03d0012 0x4c019402d96de)) (q (w 0x2f66b783fe807b 0xf6020803d034d 0x31a060c041034d 0x5e4057824313d6) (w 0x240208157096a 0x13c462d40af88e2 0x2be02080af05b6 0x2bc00480bf0065))) (q (q (w 0x1fe2004c03d0182 0x14ba00cc01902c6 0x45201ec3ff06de 0x7d40f184f102ae) (w 0x7d2004c0410012 0x2be02081571b32 0x2fe278800905ad 0x2bc05f82db0395)) (q (w 0x223a004c0090082 0x19841be404192a2 0x2fe13c89b8815f 0x30626b816f09b1) (w 0xf3a063c2df08ad 0xde2072c3770d1e 0x8c1bf40ed823e 0x76c74e41098042))))))) (q (q (q (q (q (q (w 0x5be13689b8823f 0x72e27180cd07c1 0x78e16181011101 0xde20f4c34d0375) (w 0x7c60df884f0da6 0x26e211fc1c50345 0x6440d1426d92d2 0x1a5a0c8c1c51802)) (q (w 0x9a20d1c1b906ea 0x9e66af826986da 0x6e434a807d0711 0xa846af82e9060a) (w 0x34f20dcc0370d7a 0x24bc60b42cf8b82 0x3692143c57b050e 0x59c01183f10712))) (q (q (w 0x136c01d42d18076 0xb7e09f854285af 0x462177c71d112d 0x213c3ed88e70602) (w 0x3ce6f380f28233 0xc161bc80c30321 0x9c42b806109a5 0x1054261838480c3)) (q (w 0x1f4428885706ee 0x6842fa8316864f 0x218c0e2830504d6 0xcc01f4317806e) (w 0x1dc6a5878906b7 0x218c0d080b70f5a 0x2dc0cb878886d3 0x6f41b48d8300ee)))) (q (q (q (w 0xc5c4218b4704a2 0xcb4383866710c6 0x6f642f8e7910ee 0x396c18bc1c7016d) (w 0x1f721b4c8b710ba 0x2dc18682e50342 0xfc4d780610542 0x111c2e38a5b05de)) (q (w 0x30c0c88077024a 0xc5c52540619372 0xda4030887b108a 0x199c35e89b90322) (w 0x30c36189bb0e6e 0xcb401b80830da2 0x111c175840b13a2 0x136c4ca4061837a))) (q (q (w 0x15044dd87070a22 0x11dc4e8832d0a7e 0x55c004871b012a 0x10ea030c01d00c2) (w 0x2d843e781c71282 0x23405d828c8323 0x1f643dc857b0622 0x15440d0852112da)) (q (w 0x226c18281c504d6 0x15b205dc2eb0ec2 0xc0416386ff0342 0x21a444d884f0542) (w 0x6f601b86d71102 0x1ee205dc0bb1cf1 0x226c02681610342 0x2ec0de428d9102))))) (q (q (q (q (w 0x239c00e828d1102 0x161c20d406180c2 0x121408080d5020e 0x1ec03f8145007e) (w 0x102c3888a170186 0x2ee092832d13a2 0x64c594830f0209 0xa9414d834d072e)) (q (w 0x26e4334831505da 0x23244618305006e 0x22f440088650d0e 0x28fa06ac06110fa) (w 0x9ac3ff813f09b6 0xfc19683050e0e 0x27945c18c070776 0x1e2209fc1c501e2))) (q (q (w 0xa363d681bd838e 0x21dc175894900ea 0x36e408342e590be 0x3ec01f89d11376) (w 0x14ec26d82e5024a 0x26e415684690126 0x1842a880d5027e 0x75410180b88127)) (q (w 0x112460b80d9069a 0x142c20582c5168e 0x1a1c46488c31096 0x21f445e880110ca) (w 0x9a06ac0370d7a 0x11a417a84db018e 0x24e030809301aa 0x31e3c481a50f59)))) (q (q (q (w 0xa245ed85e11aad 0x25b43ec81c513be 0x36668b845681ab 0x1e4a049c0930039) (w 0x3c44dc80751c7a 0x35209fc3dd0aa2 0x1ee206ac1c50aa2 0x11b41648203834a)) (q (w 0x26e417580750f26 0x220409f803f01aa 0x18404988bb11ce 0x136c0d4828681ab) (w 0xc60188c0715be 0x11a40d082c90f71 0xfc08c8b250d66 0x22ec44d85510062))) (q (q (w 0x2204473830100c2 0x21a406a884f0542 0x4a2018c01d0126 0x24e31288930342) (w 0x11b461d815700cd 0xc404a80610126 0x18618289b88063 0x18206ac1250609)) (q (w 0x3544dc40618106 0xe6433640d58106 0xd341a5805304c6 0xe1c1b883b10816) (w 0x208442e890d0542 0x2e2094c12511f2 0xc2c6ff413f84c6 0x1d1c15382ab0882)))))) (q (q (q (q (q (w 0x5d4035428785d6 0x1e4143878900d7 0x1fcc435886304d6 0x12ac030834910e6) (w 0x21dc43980370dae 0x76203cc03110ca 0x26e461c81c70066 0x1b5c255827d060a)) (q (w 0x49419680370cce 0x1e406a88c51126 0xd6c6c140798062 0x71c3d680b71a96) (w 0xa1e3c480d590c6 0xcb415386670e0e 0x21dc421852710e6 0x21643f5832e8513))) (q (q (w 0x4fa155c03100f2 0x1e043ca8b47069a 0x64209fcb61077a 0x6460e380b70206) (w 0x21244d98e170809 0x20409f81910746 0x102c36b86bd00fa 0x4a41558077006e)) (q (w 0x4a601880790512 0xfc290817103b9 0x32c546827d0f6a 0x212c28582a1058a) (w 0xa2409281291192 0xc402e803100f2 0x26d44a68cc280f3 0xa9c4dc82f9038a)))) (q (q (q (w 0x32e439878900ea 0x26e43db81a50be9 0xc443980cb06e6 0x61c0dd412980f2) (w 0xd34466808b03fe 0x51412c80bb0616 0x30c4dc89570596 0xc1436b86a7142e)) (q (w 0x158c01b89d10816 0x22e09282d9088e 0x148405dc17517c5 0xc144dc83351546) (w 0x1ac3f4413f824a 0x1d41a4834f0f42 0x22dc36b89b90956 0x4940458037060a))) (q (q (w 0xc403c8129027e 0xfe2045c03100ba 0x1e401888590fd6 0x144405d41298116) (w 0x3741e08bcf04d6 0x10441dd803f090a 0x11ac64c845701f6 0x210c29382a70f12)) (q (w 0x2ee03c808b0252 0xfc5dd81030f9d 0xef44a9834f01f6 0x3a8c01f4103806e) (w 0xcb438880fb08aa 0x71c652413f824a 0xeec24280d90782 0x30ec07d8965007e))))) (q (q (q (q (w 0x2ec092810308d6 0x2ee04580790252 0x1ee2081c2a711c5 0x4642068175130a) (w 0x3ec4b2803f0776 0x213c18081030f26 0x22c05d886911ce 0x1e60188079088e)) (q (w 0x2b4061832502cd 0x1c6c16785450a9e 0x218c146408b8012 0x48c0458e788177) (w 0x161c3838b75040a 0x143c21489d1142e 0x404242832d0e22 0x22e09280090e36))) (q (q (w 0x22dc389816d0081 0x8c02a83848083 0x145c15281670e2a 0x153c05685f70186) (w 0x10a42c382cf0a8a 0x121419687110a1e 0x392056c1250202 0xec1f8802309ba)) (q (w 0x143c214808302ce 0x404242832d0e22 0x26e4081c14d01cb 0x23340458041015a) (w 0x57401889d1142e 0x58c0b080bb024a 0x158c03c80090e36 0xfac0b687b88063)))) (q (q (q (w 0xc4020c89b009a 0xf2018c07902c2 0x5840b180bb024a 0xf6004871b01ba) (w 0xf4434829711cd 0x1c6c018805901ba 0x17a018c0790012 0xf60ab81f50f1a)) (q (w 0x115c26d83d505bd 0xf42358c3b01b2 0x121437680c7024a 0x5740b1871b02ae) (w 0x111c03c800902c2 0x80c1f5403d8062 0x1e40b08031007a 0x29540e387ae8063))) (q (q (w 0x1845258953108a 0x220443d887d006e 0x4aa01ec85f0586 0x217c01a813f00ea) (w 0x37407d803e809b 0x134422840b00c3 0xf642f8881007a 0x16406e80810371)) (q (w 0x1c441028083006a 0x158c43e832d0e0e 0x2438d885f0fee 0xd203cc03d1102) (w 0xb0c44185630206 0x220401e80090e36 0x7d201ac031111e 0x104464c805f80be))))))))) (q (q (q (q (q (q (q (q (w 0xd402c8613020e 0x55c004871b00f2 0xb0c42f888f007a 0x74018887b1102) (w 0x15542ab82a88063 0xf60ff81ba806b 0x224c31281c716e9 0x22e2908be280f3)) (q (w 0x17e43d815700bd 0x81c056c3750d39 0x36616789b8818f 0x98c03e80810171) (w 0x26e2081c3b104be 0x1945ed40f181e2 0x7f41a0410793be 0xd3c16e843a8233))) (q (q (w 0x48e17586d1022e 0x4a60c182411031 0x4ae15a809d0755 0x1dc3d7817b0f15) (w 0x2f8c0fa4145993a 0xb4a0b3c15706ba 0x130c0f54187869e 0x102c00f831d0b5a)) (q (w 0x6462d68b210862 0x1d340d482f90791 0x3ac5fd83e707a2 0x38e07189b8834b) (w 0x23f447488110079 0x6e61cd866c807b 0x47414d81b50661 0x289417683af0242)))) (q (q (q (w 0x242441088f91372 0x16bc2ff831c836b 0x1d0c3ae8de50676 0x1d441a5834d0cc2) (w 0x49447341bb8626 0x17cc152829b0756 0xc4c3a8882111f2 0x7f411085ae83bb)) (q (w 0x1ccc67f859c83d7 0xafc0f58661036a 0x6ec1e1825103ba 0x171c41088f903c2) (w 0x1c9c48189090a8e 0xf320dac8770626 0x6ec0ef820383aa 0x77e2a3808d020a))) (q (q (w 0x24244e88737036a 0x240c41088f90b8e 0xdd20dac8770062 0xde418e801f00aa) (w 0x3794152833d0676 0xd3433081930eba 0x15618987510696 0x17b424e897b11cd)) (q (w 0x1d743e38de50572 0xafc3d08bab038e 0x1541e181dd04ca 0x22dc41088f903c2) (w 0xcb438882eb0da2 0x151c18987510e4e 0x414131805483bb 0x24242a381dd011a))))) (q (q (q (q (w 0x240c43b81b5121a 0x6d601888f91042 0x7763f081a10f7d 0x324062807106e9) (w 0x64c3368b230766 0x81e05b8d5e8193 0x9ac07083d3007d 0x1444039845710d2)) (q (w 0x11a409c810d147e 0x71c3c4807710ca 0x218c19687110342 0x166c73d85ac81c3) (w 0x60467685b50b0a 0x21c4435824d0352 0x83c6204221846e 0x1de45918077082e))) (q (q (w 0x88442181af016e 0xdc2e387d106aa 0xc4c393832d0cce 0x9443d687f310d6) (w 0x8dc2fa8105043a 0x84c1598220841f 0xd6415b82c68443 0x88442181af016e)) (q (w 0x1c9c630820f0262 0x21bc3f9886b0626 0x41410e8251085e 0x166a098c0e10bea) (w 0x15ec2da83cd0472 0x37841288d590e32 0x4c44dc80750f12 0x21c407085f5020a)))) (q (q (q (w 0x318411040e190de 0x1e2403a825d1372 0x149c2fa8251038e 0x10bc070808d0786) (w 0x1c9c0da886310de 0xc44e887370626 0x4c645381dc81c3 0x6dc30c802508bd)) (q (w 0x151c1e2837f0aca 0x11a44b08724804b 0xfc34a80250f6a 0x3e43d5866f0a42) (w 0x1f043dd87a50f46 0x8dc09883130e4e 0xf4c080803e804b 0x1cc22b87db04d6))) (q (q (w 0x4e40868a3f0a22 0x1dfc03b87d708d2 0x1b209cc7d5038e 0x4c1d480a908ee) (w 0x68429081711432 0x3184012806d8272 0x5d403340258062 0xab43d187b50efa)) (q (w 0x2a60e3877e80cf 0x1d415680671432 0x944dc8083199e 0xd241808311061e) (w 0x961a6834b069e 0x1e8c06485850405 0x1f8c3f087c90fba 0x604114824a80cf)))))) (q (q (q (q (q (w 0x19c0df8181849a 0xcb433385c7040e 0x41412883130cc6 0x19e630806d046e) (w 0x1b62a381ff07c9 0x1f8c3f087c90fba 0x1e043ca806c83bb 0x14844ea879b0f32)) (q (w 0x26e412b825503ba 0xd34012810500ce 0x6d41a4834f0696 0xc44e887370b8e) (w 0xa941d5402581c2 0x1eec3d28117061a 0xdc33481370f82 0x23418783110616))) (q (q (w 0x4e454b818680cf 0x8ec0c3406d84a2 0x1b44dc825303ba 0xc2c1e185c700ce) (w 0x602033c08d061e 0x1d7a036c1bf04a2 0x275403689b904ae 0x51c18880670a42)) (q (w 0x384012808d0786 0xbac4e886d10e6e 0x6f2012c1b50062 0x2341e185f504ca) (w 0x1d46a7406790c6 0x71c64187890b72 0xc04185830f06da 0x218c17587470bea)))) (q (q (q (w 0x19e03387f310d6 0x1a5443480d5036d 0x98c2fe87890cde 0x4141fe82a704be) (w 0x96c014806701ce 0x21cc438842f035a 0x6d443587f310de 0x199c1758761004a)) (q (w 0xc4c393832d0e0e 0xa9c05440678062 0x61a036c4d10faa 0x16d40cd40d587ae) (w 0x1f5413280a881c3 0xa9406340a98fca 0x8ec10a8053003e 0x61c55d830d030a))) (q (q (w 0xdc334832d0cce 0xdac2fc893e818f 0x14842da85b70c92 0x4dc641803f0326) (w 0x3e43dd87a50f7e 0x6da09bc7c10f86 0xa43bf869500ea 0x6b40e3866f160e)) (q (w 0x1f543e487dd0a8e 0x1c9c26889270fc6 0xdb409b83010626 0x1d1c1a48311061e) (w 0xd7453c413985d6 0x4020c0c8a7038e 0x1cb4471835d06c6 0x15f4160419b915e))))) (q (q (q (q (w 0x13c401f81810336 0x286429e845b09b6 0x4dc09c852102e2 0x1d1c188830f06da) (w 0xd2c1a7834905d6 0xa468d4137869a 0x151c33785650273 0x15f44ab8263035a)) (q (w 0x249c3f187c90fba 0x98406441b789a2 0x1f0c0358a430f3a 0x326457881911e2) (w 0x1ae453806b0f31 0x17e429d80e10c91 0x15f42c98deb09b6 0x148406482a700d6))) (q (q (w 0x1d1c3688207036e 0xcb433382eb0ec2 0xd2418987270cc6 0x4141a6834b069e) (w 0x66c01f406b826e 0x60426d84f10b26 0x5c450c853d08b6 0x4dc035806d0a42)) (q (w 0x4e4583406b869e 0x6b40f582590cde 0x1eec3d287bf0a8e 0x23a2036c7c10f86) (w 0x2141d581a9035a 0x7dc15289b9048a 0xc3406382ed030a 0x1c9c0548117030e)))) (q (q (q (w 0xc2c01b86690626 0xf0c128808d061e 0x1740928068810b 0xc3c0368085037e) (w 0x51c17c830b0622 0x19c035808d0786 0xbac3688025036a 0x274439b83130e4e)) (q (w 0x16dc14e40258062 0x13c401f405d884e 0x27414d83aa80cf 0x21f2034c379070e) (w 0x16b42088ad9081e 0x222453789d10e6e 0x16a456c84f680d7 0x1ac44081910822))) (q (q (w 0xcb438885c710be 0xc453789d10e6e 0x4d2035c0251112 0x2dc193406d96b2) (w 0x26e40e38497034a 0x292c07b83bf191a 0x21ec43e8c470ece 0x1cdc02e87110fee)) (q (w 0xa4175874713a2 0x1c9c443857d0ace 0xde4061832d0626 0x220453788890586) (w 0x17612789b88053 0xa403681f703fe 0x15f42b381a90776 0x221c53783130e4e))))))) (q (q (q (q (q (q (w 0x29bc124888910be 0x1ac44583130e4e 0x740188025111e 0xa606e8364804b) (w 0x1eba035c9611371 0x36c181406d832e 0xdec1e28205044e 0xcb438887070dee)) (q (w 0x23240a68226810b 0x1c1c38d890311ce 0x3652054c009065a 0x70445387e102da) (w 0x31e018802502ba 0xc7c06380850081 0x233439381610e36 0x2a400483130ea2))) (q (q (w 0x9403c8031004a 0x2a60a5802480f3 0x55c145816713e9 0x31c5f1878c818f) (w 0x1c6c0ab81010a22 0x2a402081630012 0x106012816100f2 0x1f422f84df1561)) (q (w 0x1c6c287814d0102 0xdac1a940798012 0x10ac286847d0826 0xcb438882eb0ec2) (w 0x2a636f87590e42 0x10b403c836b06c1 0x1c1c37b87210152 0x1c6c1e2832d0e22)))) (q (q (q (w 0x10b403c40a98012 0x1c6c1e28c8d082a 0x10400e40798012 0x1c6c0a6845e8083) (w 0x115404940c78012 0x136c2868411018e 0x11dc4ea85410a22 0x1c440d38157012a)) (q (w 0x2a42a640c7865a 0xcb438886f700f2 0x15f41898727122a 0x31c393888b0492) (w 0x220416180850626 0x223c44187f70e36 0x1043b3887d110e 0x1e601880250012))) (q (q (w 0x2940ab808b00bd 0x9603c8041004a 0x29143c9802f0f1d 0xbac3a382c104ca) (w 0x330c716823e805f 0x2aa020ce2d038a 0x1064dc8041038a 0x17e17e826304f5)) (q (w 0x1b0203cc3191aa5 0xc6c31540858642 0x32142df87f08117 0x37cc02587310652) (w 0x12e2c7802702e6 0x151c0ef81eb0091 0x1fc1a680b88153 0x17c0a88b430242))))) (q (q (q (q (w 0xd0a055c2eb0da2 0x114c34840a98152 0x198c2788099040e 0x4bc13f40998626) (w 0x1cc05cc53d0c2e 0x31e25a8b97027a 0x21dc4348077050d 0x1c1c33380c70132)) (q (w 0x26443240c9865a 0xcb433380c70192 0x357c17c8b848133 0x3261898663086e) (w 0x21a43c482d7013d 0x26e403b80c910c6 0x1c7470c827f0d0e 0x199c04c803f01ba))) (q (q (w 0x2b340394099865a 0x212c1db8b610a7a 0x4404c80271092 0x60c0d14099803a) (w 0x13bc06340db83ae 0x1e244318242818f 0x5dc4dc80770192 0x1c7413f8e190d0e)) (q (w 0x199c063803f01ba 0x2d82063c099065a 0x31c00888490122 0xba204cc01d0132) (w 0xa846af811d01b6 0x3260308098818f 0x8c06880c70f59 0xd740b5811109b6)))) (q (q (q (w 0x198c196870702ee 0x38ac13580510626 0x4441dd89648047 0xfc011835d1c76) (w 0x1c1c1358e8b01f6 0x158c19683790cce 0x672011c0c90132 0x264030827f1d16)) (q (w 0x8e011832d0cce 0x594008817d1351 0x4404c8027088e 0x6fc3e740618046) (w 0x199c42180611576 0x740088023065a 0x18629888c88047 0x11a40d08177019d))) (q (q (w 0x55c0a583088133 0x164004871b01ba 0x442064c0110046 0x3461dd839d02d2) (w 0xec13584db02d5 0x218c43b886901ca 0x9ac0928e3681b7 0xe3c1c5830903da)) (q (w 0xcfc0d481570ae6 0xc4c3318d5f05f2 0x164004871b01ba 0x8a070c0110046) (w 0x1c1c0684045808a 0x11406d40d1865a 0x158c1898751119a 0x4402c80dd02ae)))))) (q (q (q (q (q (w 0x26e401180090e36 0x1146fc822c808b 0x116008802302ae 0xe8c5c2835d1cd5) (w 0x38417c826b024a 0x55c0688d5f0612 0xc4c331804501ba 0x8c02c80090e36)) (q (w 0x136c03140458022 0x11443188690076 0x4402c80dd02ae 0xee01180090e36) (w 0x11635b846b04e1 0x56c3d6835d0fa1 0x346431878902be 0x9ac092889b0339))) (q (q (w 0x114068803b0612 0x4402c80dd02ae 0xee01180090e36 0x16406e814b00b5) (w 0x8c004871b0022 0x2cfc49b403b8076 0x56c3d687d107ea 0x40202dc15702be)) (q (w 0x14f404f851104d6 0xbe4085886909b6 0x218c02d8789170a 0x55c01d89b90192) (w 0x1c6c008805901ba 0x8e00e80230012 0xd1401dc2f90721 0x92c0d481f705ce)))) (q (q (q (w 0x198c06e8157049a 0x1c6c01b86690626 0x32600880590012 0xc22068c08315dd) (w 0xb9a06dc01d01ba 0x7dc0d483ed0076 0xc4c331824b049a 0x8341dd80c08077)) (q (w 0x8441e582008183 0x8342c082a30532 0x21ac0d981e505d2 0x21c4421886f0fe6) (w 0x38618987270cc6 0x23c26a83df01a5 0x14f40778a0508ca 0xfc02284f10a82))) (q (q (w 0x30c06e80b7025e 0x1ee40e58306808b 0x102c396892d1c56 0x5411840d386f2) (w 0x56021852100e6 0x23241fb806105ed 0x2192030c8c51182 0x3964378869044e)) (q (w 0x1e22077c08300c1 0x5b4077405b80b6 0x3be12182eb0ec2 0x21cc3d6830710ed) (w 0x11ac06740f790de 0x1c5d440cf82ee 0x1e00880b5091e 0x1d46c789dd05cd))))) (q (q (q (q (w 0xeec06780071372 0xfc01b82d50d7a 0x5ac09980b709b6 0x6fc0bb819d06ba) (w 0x19a067c0230022 0xde2033c0b701ba 0x2840314045808a 0x33c1358011008a)) (q (w 0xdfc001856480c7 0x741dd86970bbe 0x2a54062800706ea 0x1eac03a8071003e) (w 0x21543f788570f0e 0xc4c1bc80450e4e 0x5f413580110046 0xe067806302fe))) (q (q (w 0x1b9c08681590f71 0x114420884350a1a 0x136c28882d50776 0x55c2358dbd0d6e) (w 0x1c4438d805904d6 0x1e0088009065a 0xc00381691579 0x34c07b4003819e)) (q (w 0x27c01f8d8109b6 0x5dc019816d0486 0x1e0118011037e 0x2dc06e8097007d) (w 0x1160bb8011037e 0x55421b8c350d0d 0x199c0018007008a 0x24b40644007865a)))) (q (q (q (w 0x26e422f80f704ea 0x27c077806109b6 0x5dc001816d0486 0x37401182eb0ec2) (w 0x6fc00380090e36 0x16c2c440238022 0xfd459f8046808b 0x49406d4061933e)) (q (w 0x11462280611cd6 0x1c004871b0046 0xc00881bf02ee 0x9ac18b8378800f) (w 0x9bc6c04023800e 0x1c4464681c70a22 0x212c0f88011065a 0x440118857109e))) (q (q (w 0x8e003826b0006 0x15041fa89a10029 0x2dc03383c70172 0xde433380c3003a) (w 0x1c1358011065a 0x440118b610046 0x4bc1bc40158006 0x540bf802396c2)) (q (w 0x1c13580030022 0x7bc5018c5c802b 0x9d44d082cd066e 0x3444dc8b851b2e) (w 0x55c0018091038e 0x1160088015000e 0xfd402189a1008d 0x55c0228abd188a)))))))) (q (q (q (q (q (q (w 0x1e0018007002a 0x26200ac52113a9 0x10e0bb82910266 0x11624f84371869) (w 0x26e413b803b00b5 0x1140a5803b9872 0x68405b80150086 0x1c00881bf02ee)) (q (w 0x11614080068087 0x9ac1bc8067033d 0x1145b080070086 0x11600380a70022) (w 0x16406e82810075 0x29c02280090e36 0x10c13580070022 0x5fc0018022800f))) (q (q (w 0x10c135800702ae 0x49444d40038022 0x467458002800f 0x30c0338a05007d) (w 0xcb433383790e3a 0x1e32011c863000e 0x20c03b89b91532 0x4c0068017031a)) (q (w 0xec00888928077 0x22436540038006 0x7144dc4011992a 0x10e10589b88077) (w 0x26e2022c3e91371 0x25b44dc404796e2 0x18667e89b880b7 0x26e2031c1991371)))) (q (q (q (w 0x26744dc40718426 0x24614989b88113 0x26e204bcd1f1371 0x41c4dc4085810a) (w 0x27e07589b88133 0x1c6a025c04b1371 0x121408740098012 0x305c05181048143)) (q (w 0x69a051c0370d7a 0xe52053c157022a 0xba414f818501be 0xcec05bc1b312aa) (w 0x255402982f08173 0x1522064c7f310de 0xa841a680b71022 0x17c3db82bd0192))) (q (q (w 0xbac36882591686 0x1d4401b86bd0d4e 0x154c2f940b78626 0x27405640c98ab2) (w 0x7c0c282170412 0x305c17182e700a6 0x1522056c1b312aa 0xd3460b834b0356)) (q (w 0x2b443788110542 0x311a067c259039a 0x2b40e640d18006 0x60c0dc40ad84b2) (w 0x34e19f871d0042 0xbec13483c3069a 0x19a435e89530052 0x1d4415080c9006e))))) (q (q (q (q (w 0xa601482fd0626 0x3fc0fa8b4513cd 0xb6a06dc0a70a02 0x29e06d80a70a02) (w 0xa7c174801f0709 0x7e42a4866d0366 0xbec02b8341030a 0x24067836f05fa)) (q (w 0x2e7a00fc2a10192 0x11ec2b484810af6 0x30c26b84d30776 0x1c9c01b86bd05d2) (w 0x13c06dc4f50626 0x21ec0198a2c81d7 0x3de0ba824281df 0x1e243d682ff054d))) (q (q (w 0x59a07dc1f306ba 0x2e2080c157032a 0x4144aa82bd05fa 0xdc35e86a70786) (w 0x7540c180f28173 0x41460b834d0696 0x32401b86bd011a 0x3ce15083130ea2)) (q (w 0x9ca083c0730a75 0x4ec6f98bc70652 0x404052410b8a5a 0x91a052c00310f6) (w 0x326400c410d8202 0x340098017073e 0xc012400d821a 0xc161871c8027)))) (q (q (q (w 0x379200bc03712a6 0x31c17d87570a8e 0x1c74592839b0242 0xdc35e895301ba) (w 0x6618987510542 0x29d409284f50749 0x1542fc8069011a 0x32430585470be6)) (q (w 0x17c18987510542 0x23fa086c2eb0da2 0x1cdc39388190152 0x1d4415080c90656) (w 0xb8406040a98626 0x1c741bc804f0186 0x30601b895305b2 0x13c2778b570509))) (q (q (w 0xb6400180250052 0x43e08188c28053 0x1f82088c35111fd 0xbfc09187bf06ba) (w 0x230208ac8a701e6 0x62408885470206 0xc4c3a882a10192 0x6608480188223)) (q (w 0x17e402784f301f9 0x9aa07ec5f302a6 0x9407e80c101f6 0x218c189875105b2) (w 0x217c438842f10de 0x30643488730006 0x126424480530001 0xc4c3a885f70be6)))))) (q (w 0x16b42db85b9100a 0x61958737082a 0x414c80531735 0x201420a85ad0b72) (w 0xcac39b80c110ca 0x21c4217886f10d6 0x1b44439805f10d2 0x6001885f05d6)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,72544035197097503552290848),(1,193),(2,143617366974359995321851920390),(3,13086711835),(4,704545),(5,9187564034978701901902),(6,136903090765857),(7,15906488491),(8,33070466534549884803311827481567789018949733367842),(9,248),(10,16174522513),(11,47833051226144),(12,163354645944962740163449246583109842124832),(13,136903090692231),(14,114),(15,2268332881595202464728531087786095704358994276372361633825),(17,13086679072),(18,2031808),(19,119309226369078),(20,2676402520159210863599310669033069137319280672),(21,16174653495),(22,132502560841774),(23,510089329938089432625042735169),(24,16644890816),(25,118210520391825),(26,202317723639856),(27,432),(28,32702437332454480851705718958408879864043574444066),(29,127005875298350),(30,50183022047647015859545163626417872940),(31,1753174),(32,1121528264114233390),(33,95119232557102),(34,64685206127272410330783790),(35,70428415458710186940743726),(36,33801217360022313011377338762068873468206637219874),(37,616566985868011711553083981870),(38,69823103899583092080992320),(39,14362787926),(42,163354645944955315847759547251088553164832),(43,1414163272303001611),(44,12214255649),(45,1044962122311065646),(46,11409866798),(47,11806425149669825126432),(48,96768567074862),(49,98967590600750),(51,14563074071),(52,2332742053813708535521707353702426),(53,12282028078),(54,8117441196322760163352),(55,6751801097942783492122),(56,824257699667869742),(57,14832697538),(60,1121514516997644435),(66,136901479964718),(67,136905372663886),(68,96768634216494),(69,75264635318065312367788238),(70,35738154893344),(71,116562259992770),(72,8855261411430716538926),(73,1085480772779491361),(74,132504037228577),(75,127558852468782),(76,1040443126635085870),(77,1966170),(79,118209782013998),(80,75259875432023017860251670),(81,34759015656393339046314016),(82,136903089717281),(83,16711680033),(84,39881505124896686249669499649924718624),(85,19109944616642772262654349288686239776),(86,435612943369210359391100203294945976967215),(87,247613398103517349159771635746),(88,69520318997284393587310651),(89,136903694622893),(90,13893157002),(91,313079718319957071033442751090512500219936),(92,2089335803480514048811931305107488),(93,3892510736),(94,702624767815409719),(95,132503030603822),(99,51509917566327511716527197915302674438),(100,203417369485362),(101,72544072437431547728502842),(103,276896103665739471972096261737461717327329070265327663),(104,13824950319),(105,421997657215537724161153539272163365027872),(106,2150183025642155659744282621050909),(108,9150666051479267631150),(109,5050852361142391573011155040747558),(112,569507428439327483624784519190),(113,113812742389806),(114,103371644007129451826987030),(115,8855301878398635597856),(117,41375953782828998407182735672183504934),(118,50029926727699),(119,968379483537662016),(120,1040455772025577518),(121,284757039042380109021027090464),(122,132505379938498),(123,136902218064017),(124,118210386133016),(126,4125976822847123876212220105033646776389427250),(127,136903761952962),(128,9187410900495736479777),(129,279804674938864637917742252064),(130,35737886392352),(131,118761216082114),(132,63229100089351),(133,9187564043224837619865),(134,1526545169035104163273871340406156646788566340953723650080),(135,4178456184841346464644091070398496),(136,39881505337822372822251437398459605024),(137,136903157891232),(138,4665466750776529087419716618010656),(140,11585037196439035723821),(141,75264192600711141422186648),(143,1360118426701742121),(145,292766415063351325),(147,14942272559708702466054),(148,11142914320168420458531),(149,145657469609199644183546207444986526646295),(150,9187514494833246453960),(152,1085493960878817304),(159,8523332624583477649467),(160,886434588447329560670866243631),(161,1121528264047124661),(162,708159736850786430736054804509),(164,75264524556531677361733805),(167,120906233092572646318964786),(168,4243233054552609906714),(183,132503030833198),(188,116562259886225),(195,35738087669789),(197,1121522765482541251),(199,13651626560119993008178),(201,14905419600110310195234),(208,132504171552921),(215,13208413748962376736809),(221,4036598235580089173313597255656979784693776418),(222,106662896025616),(223,12215099446),(225,1035933475196633138),(227,13020373137),(228,9187564034428946186434),(231,130304208887976),(232,1035927981128999046),(236,86446092236734625036640282),(240,1612345298024603689),(241,864754356548460608),(242,108207347177501578609770543),(243,14430003320),(244,27586980878749665626088987342541916282733447168034),(249,1121510119689134225),(256,264949393471234821048244518918),(262,1035891140911906854),(268,64473683330876377718920003313610309666),(269,60149737269758787654810196241998233606),(271,136905372541104),(274,98967590600871),(277,1121522765079896258),(279,14832697402),(281,1121528813870096557),(282,1121528814205984984),(286,8892375600152152965314),(288,11142342363015744405542),(307,2271877487495047783011337424404514),(309,1277979),(310,132502762373166),(313,9187564043223227007144),(316,427446162770274953533887961668028731867158),(318,7600923335263932358715),(319,157240632016918),(321,1288077326143430681),(327,104576326629737570555781179),(335,11437373171306787553299),(339,62126769504273),(343,9187582063121241071810),(344,1121528812863414350),(353,12885426203),(357,11806425149670160719904),(360,19109721470519122455508624879827173386),(365,107215269855265),(373,413),(377,136904701567183),(393,420),(394,11585037213481465954351),(399,1612415116274950179),(405,416),(406,428),(409,424),(410,1080969474155085871),(412,8486326530504804843567),(415,11437499287489785290790),(428,247606446115881701997610811420),(431,34759015656392788417978390),(435,105557411618859),(444,2147696662),(447,517972787932479526),(448,63779392733266),(449,292766414593589277),(450,1751918947952836614),(451,32989308665882),(457,11141201966),(459,222654259019794),(471,481918149437308975),(474,9187514494833112236232),(476,58035154474291976380612634),(481,35738154827808),(488,116010759012502),(492,11806208971939372072977),(497,684626314036174864),(499,8486470661086043586694),(503,846820508001962237850074931258),(512,247603725516224686323537100806),(519,864750508660351040),(529,13691871370),(535,126451555524666),(537,8486475167988299972808),(539,927820692035207190),(541,1441187618846343197),(576,63779392602162),(585,14228807826),(601,292759817054060569),(633,136903627759817),(661,126458401448087),(662,136905372786883),(676,503637843795665278203456558679590902759458),(680,227),(709,136904768413849),(710,13282196226605859799080),(717,517973337956999210),(720,1080992019110232232),(737,1035933472109625382),(746,107212048482320),(751,1035927977571672118),(803,1288077326546059289),(811,1035945575932575878),(819,3514655),(820,3547451),(835,13825064987),(836,14794739135668052885538),(850,3481903),(851,3547439),(852,113811735674913),(862,3547447),(863,136905372786893),(865,3416379),(869,13208332681418425950255),(896,1288079524898250777),(899,3514711),(903,91277847448039477437923375),(904,3514715),(910,1288077325875019802),(915,3449191),(918,16107044891),(923,3416427),(936,3449203),(953,96718234826095207838384153),(987,508942495779250208),(1033,8486475169637500330190),(1126,24832032869),(1132,1035927976699158551),(1171,1035913683047817277),(1174,15435874331),(1180,3481959),(1193,3547423),(1194,11142297321521979711530),(1195,11806425149669892284448),(1198,8855301932278463569979),(1202,13893157009),(1221,1085481872426139808),(1237,7932924192900087103622),(1243,88521222774842),(1247,1121528812863504568),(1256,3408064),(1260,1035945575462789254),(1269,972895731307700371),(1277,3481969),(1291,3416435),(1308,100059182391339),(1316,1121510117407400081),(1317,113262583742528),(1323,13651626560120932646962),(1334,1121528812863414441),(1335,1035933475129811008),(1340,126457662799974),(1357,1288077324331466777),(1364,136903627784342),(1390,3506368),(1397,113261911916591),(1405,136903963369680),(1409,9664544815),(1411,13208413754460270772294),(1414,16711852216),(1416,1121523315976364201),(1423,131955220676655),(1426,1396163716999209010),(1432,1121523315976626377),(1441,508942496047685664),(1451,1121528264047395029),(1472,13318999609771288756258),(1473,127008761258150),(1476,136904701403248),(1480,136904768413877),(1489,136903627743435),(1520,13893214406),(1539,1040455773166624934),(1547,11437499272096421175334),(1552,1121528813870399654),(1558,1035947225669755014),(1561,131951059927119),(1564,13825605679),(1610,13355929156955920621615),(1612,13893189777),(1651,14564319433),(1654,13208386729564038815782),(1672,8486466158039460298886),(1711,11437499272096421175318),(1719,10469466139),(1725,117657945194519),(1754,132506990280849),(1776,13824901167),(1778,112443752355270242096021554),(1782,4464621008333423632416),(1814,136903694672053),(1815,86445796863649464919375904),(1851,11812519982),(1855,13826023471),(1861,1695939),(1872,1121528813870252205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2400873 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x222453780fd0049 0xb6400188871102 0x1f8a029c3130ea2 0x8c01481230a42) (w 0xa600082a100a6 0x6402784f30219 0x2024054860b05b2 0x151c009860b01fa)) (q (w 0xc02981150052 0xa84189875105b2 0x13bc04540198002 0x17f41df80ae8053) (w 0xa44478b07035e 0x16e42db847b0932 0x103c0c785f70bf2 0x21f44448a6f0162))) (q (q (w 0xb643fb88871116 0x1d4415080c90e4e 0x43c48240538626 0xc7c081408b902a) (w 0x1c9c16c804f14ae 0xc4c3a882a10192 0x4c30580290152 0x17dc2f9847b0bf2)) (q (w 0xa84064808b0222 0x6402983130ea2 0x92000c0030002 0x400cc003014e) (w 0x1a24151814e8003 0x90410b81090402 0x15f42c082cb05f6 0x217c43980e70366)))) (q (q (q (w 0x21bc21781e510e2 0xb6400187f310d6 0xdc35382eb0da2 0x418987510e4e) (w 0x1c3c2e68c948053 0x222c4448a6f0282 0x3aa029c2d9110e 0x1f0405b81b305f2)) (q (w 0xb6448288fd019e 0x32435e82eb0da2 0xa402987510542 0x1c9c19587370002) (w 0xc01b86a70626 0x37b43b989090c16 0x14c17586d1120a 0xcac39b80010052))) (q (q (w 0xdc35383130e4e 0xdb460b408b8006 0xa841d781b30e1e 0x6c4093809a8153) (w 0x23fc02f82410326 0x4a41a5834d0152 0x22c0ff8151075e 0xa415080c900a6)) (q (w 0x1a9c17586d10006 0x1d4439380370d7a 0x419587370626 0xc029885e8053) (w 0xc4c39380370d4e 0x14e000832b0e6e 0x8042fb82bb0701 0x37c06b8241097a))))) (q (q (q (q (w 0x3840d986cb0b02 0x10bc0f2887110e6 0x1a9c16c886b10de 0xc4c3a88727006e) (w 0x2b2045c0530002 0x241447e801f0602 0x1af435382eb0da2 0xc4c3a880370cd2)) (q (w 0x2404580530002 0x23641af401f8052 0x22c00f81ff0152 0x1a9c16c80290012) (w 0x14c00080370d7a 0x7e00180310003 0x1c740908021018d 0x13c010c33f01ba))) (q (q (w 0x158c16c82f30053 0xdc35e895300a7 0x3bc0a287d28117 0x2cc427780730a7a) (w 0x21f401b895310f6 0xb6400f80290116 0x217c00085630aa2 0xc01b86bd12a6)) (q (w 0x2b600180308117 0xa8406e80a10135 0x217c04580ad0012 0x26a004c0010006) (w 0x26dc05d87d10e02 0x13bc29e886500ee 0x154459882f3045e 0x7c000803712a6)))) (q (q (q (w 0x121407682d0803f 0x1fcc2b184470136 0xa6412f84008117 0xbfc59281050546) (w 0x219404080770176 0x37438e80510116 0xdc35e89530002 0x21cc02f886b0fe6)) (q (w 0xb6402782eb0da2 0x146004801f803e 0x2f41dd802f12b9 0x15ec240847b099e) (w 0x71c0b8845b0bf2 0x14ec31786310a7a 0x2cc427780f900e6 0x14c01482a10aa2))) (q (q (w 0x254c16c80030046 0x2b417f80370d7a 0x2402880f305f2 0xc2004c0010ac6) (w 0xa60008003014e 0xc5404d40098012 0x217c44482a1005f 0x2401b86690006)) (q (w 0xbe01789048063 0x4a200fc01f0061 0x2ac2a44051830a 0x255c5a182fb069a) (w 0x182c17586d100be 0xc4c3a882a10192 0x158c00f82a1005e 0x14400080ad0cd2)))))) (q (q (q (q (q (w 0x2401b86a70062 0x14042a040018052 0x6000801c8013 0x74c00fc29906b1) (w 0x1840d481d105c6 0x414128821d1cee 0x1fcc01582d9011a 0x4001885f10d6)) (q (w 0x1632014c0370d7a 0x33b40e983f31702 0x1840d481d1041a 0xd5c1aa82511cee) (w 0xac2e3808d020a 0x21c443587f30c16 0x1c9c437800310be 0x4009801d0626))) (q (q (w 0x95400f402f85b2 0x23408282e3043a 0x255200fc0370d7a 0xe2018c1fb04a6) (w 0x234082801f06aa 0x42e3842f0092 0x6cc43587f30c16 0xc418987510e4e)) (q (w 0x21bc00980370d4e 0x7e438800310be 0x151c0dd81190091 0x1cdc39380370cd2) (w 0x1d4415080c90656 0x42018c2fd0626 0x221c53781ff0366 0x1cdc39387f71112)))) (q (q (q (w 0x1d4415080c90656 0xdb402b40118626 0x37c14f80b9070a 0x1f0410c80db009e) (w 0x6cc05482e9102a 0x19a435e86a705b2 0x1d4415080c9006e 0xe617f82f90626)) (q (w 0x7e00f802f0051 0x6841e183570fa1 0x12405d87ad04ba 0x10bc437801f05fe) (w 0x1fcc435886310be 0x182c00085c70006 0x4c18987510e4e 0x11ec03384d2803f))) (q (q (w 0x29bc00b85f7009e 0xc4c3a882d90006 0x1af46af80c30542 0x7c051801f006e) (w 0x1e6400a8926802f 0x441ec81b3011a 0x40018c17002e 0xdc35e82eb0da2)) (q (w 0x88c1a04011803e 0x1d6434481fd0b36 0x29bc15f8de503c2 0x1fdc44481c3110e) (w 0x32439380370cd2 0x26fa00ac3130ea2 0x9e41e1401789de 0x34c0c18031069a))))) (q (q (q (q (w 0x254c19f80dd0042 0x32401b86690d7a 0xbec18987510542 0xb6400b804f05fa) (w 0x5417c80010b8e 0x182c00f82a10022 0x5e01180030026 0x23f4098834f075d)) (q (w 0x5417f80170072 0xc00f82a10022 0x74009860b0002 0x3fc085811a8023) (w 0x445c4858f0d7e 0xac2e382d90006 0x600c80130002 0x262a008c16f0291))) (q (q (w 0x1a200ac477017e 0x78402a401783c2 0x860448070803f 0x85413182b501a9) (w 0x61c1e18387011a 0x1592011c117069e 0x10441dd85ad0b9a 0x9943c38c9912ca)) (q (w 0xcac1c187270e6e 0x1f3c42a85470626 0x216442b801d037e 0x400188451086) (w 0x108c05980208053 0x2e8c4ec402181fe 0x115c22a8021075a 0x1ac0a1822b00c6)))) (q (q (q (w 0x41a010c0851d16 0x79c27784f30456 0x84009402b8c16 0x344405a40218052) (w 0x8400680248053 0x98c03440218006 0x210c00188450772 0x7400088510fde)) (q (w 0x1f3c1a78859022e 0x210c0018845037e 0x362017c00110ae 0x326404840318aa2) (w 0xe4c73b80990086 0x84017803b00ba 0xc0068030805f 0x84000802f00b2))) (q (q (w 0x40138086801b 0x111c00e8003004a 0x892013c00d0043 0x38c13680471722) (w 0x195c0148c2d00ca 0x26aa014c00d00d6 0x14ac031841d00f2 0x118c5f0801108aa)) (q (w 0x3401481c909d6 0x2c013808500d6 0x111c009800d0006 0x178402240119d16) (w 0x301c5c183931cee 0xec006855100b6 0xd9a006c0270022 0xd2c0f440118006))))))) (q (q (q (q (q (q (w 0xdc5a187b70d4e 0xa60ff802784b2 0x1edc02a86a7023d 0x1fbc2ef80371686) (w 0x7442b805910a2 0xc42280130c16 0x3451c88591086 0x158c013402f8002)) (q (w 0x210c4228a39005e 0xc02c88510fde 0x84006800110b2 0xc02688808043) (w 0x33413f402f8042 0x32c05d866703e6 0x340018075065a 0x4c179803f0042))) (q (q (w 0x30c19c4031805e 0xb0c1a38379052a 0x217c00889d10d86 0x4c00d800d0006) (w 0x1d6c6f240118042 0x1fc03d8397000a 0x122404e85f6800b 0x285c15e800501da)) (q (w 0x39c43489d11686 0xc3f98873085e 0x34009860b0002 0x460178010800b) (w 0x3458181f30fc5 0x47c02a402f8026 0xdc35381ff0a8e 0xe4455802e8073)))) (q (q (q (w 0xd344668051007a 0x285c353834f0696 0x274401b8b430f6e 0x4001802b000a) (w 0x4412c80130c16 0x4fc04d4005801a 0x2c34745808f0062 0x4400287b705f2)) (q (w 0xcd2002c00d0026 0x22bc03a879d03e6 0x1400680130006 0x29242ea4005803a) (w 0x294080816305b6 0x8400d80030d52 0x1600281570026 0x3a8411982af0c91))) (q (q (w 0x308458882250b7e 0x2e44673823d0aa2 0x362c784470016 0xac07f8c2d17c1) (w 0x1474584470016 0xc00980210036 0x3a2c0108003001a 0x5a002c0050026)) (q (w 0x10ec1a789390a8e 0xccc3688023022e 0x6fc42a82eb0f9e 0x211442187ef10a2) (w 0x1f8a005c0010006 0xdfc29088ed0046 0x6a457d85c3041a 0x123421983bb07f6))))) (q (q (q (q (w 0x2aa41f384d707a2 0x2c04f84ef0006 0x9fa006c0050026 0x124c4098afb0a42) (w 0x3406180e916ae 0x14005803712a6 0x249a006c01309de 0x1dc03787990066)) (q (w 0x21bc00188870316 0x3449680051182 0xf0a006c0130016 0x9941538547003e) (w 0x200445e878f1186 0x35ea008c3331272 0x21940728077037a 0xcb4383803f10c6))) (q (q (w 0x14440364017800a 0x21ec16181e31536 0x162c3d9401b8006 0xe9c00385a11536) (w 0xd3c0e387a2803f 0x9fc6b780cd00de 0xdc4a9801f01ee 0x2c042801b003f)) (q (w 0x3401b8953007e 0xa3c3cd401b8026 0x1400880770f26 0x292c19687110c16) (w 0xfc00180170036 0x460028013001a 0x221c437801f14f1 0x214006803f0022)))) (q (q (q (w 0x4c00280030016 0x1bc07b895c8017 0x21cc462872d1866 0x2c42c88af1116) (w 0x4c00280010006 0x14575400b803a 0x146f0400d8002 0x5e07b8c388023)) (q (w 0x2c7a00dc00501a1 0x1461c401f800a 0x9f45a140218016 0x8407b83350106) (w 0x1400d80110006 0x1473f800b0026 0x2c340bc400b8016 0x6e3db82f90226))) (q (q (w 0xe1c04682630255 0x45c1a7838306f2 0x21640df87cf0046 0x211442187ef10a2) (w 0x2a010c0010006 0x8600980210082 0x1e8a011c00501a2 0x30e407b801b02f6)) (q (w 0x7200dc0050966 0x7fc19d801b0a92 0x9c1a5834f069a 0x440288b43006a) (w 0x158c000802304b2 0x1a944fd860b0016 0x4c18987510666 0x46010801f0042)))))) (q (q (q (q (q (w 0x22bc07880291155 0x2284424887b10c6 0x441d1839d0ffa 0x4001800b0ac6) (w 0xc8c4df400b8032 0x400188450023 0x99a00cc5010016 0xe1c10a81db056a)) (q (w 0xd3c0c3808d0786 0x214442587cf022e 0x1400088430fde 0x4400dc00b0b8e) (w 0x64280800b0342 0x4400640198026 0x2c00980190a02 0x11dc10f83b48023))) (q (q (w 0x2c03b878b017e 0x4c001800510fa 0x1f4c07b878a8033 0x6401f828300ee) (w 0x217c009803712a6 0x1400887af10fa 0x6fc00d40198006 0x2a00dc0190002)) (q (w 0x2bea00fc4ef0562 0x30c1f340218a42 0x27ac04f8789086e 0x3dc01080f500ee) (w 0x86277800b000a 0x1f404080c50435 0x21c4217886904fe 0x8e008800301f2)))) (q (q (q (w 0x38b405f81cf1b69 0x1dc1a7877f005a 0x254c011826b00de 0x29b44e88737006e) (w 0xc00f80210016 0x4c277801b0032 0x1a1c0ec401b803a 0x8601b8953000a)) (q (w 0x8e01f800507dd 0x36d2013c3e3086d 0x9c01680bf001e 0x14010802300ee) (w 0x2c01f832d0e0e 0x6c00c8011003a 0x34041801e801f 0x38ba00cc013001e))) (q (q (w 0x2b743338005002e 0x3c04180130006 0x3e00c803f0022 0x400180970095) (w 0x6006800b0b1e 0x29b411a85bf04e5 0x163c5c886bf01fe 0x2c009800f0002)) (q (w 0x55c00a4001803a 0x2c0018001012a 0x40418092801b 0x14006800b0006) (w 0x11dc0bd80088003 0x1dc323878d0f66 0x4b401b803f12a6 0xe841d38025000e))))) (q (w 0x2c431800310f6 0xe00280011126 0x2c001852d0025 0x2) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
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
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h7 h15 h31 h55 h59 h61 h62 h79 h95 h112 h123 h125 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2400873 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3993,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1039,(R u98 Z1829 98),(R Z2991 u62 62)⟩,⟨⟨(R u15 (R u7 Z318 7) 15),(R Z4069 u109 109),(R u15 (R u7 Z318 7) 15),(R u15 (R u7 Z318 7) 15)⟩,Z1225,Z2070,Z3464⟩,⟨⟨Z599,(R Z4155 u121 121),Z599,Z599⟩,Z1401,(R u112 Z2268 112),Z3718⟩,⟨(R Z824 u79 79),Z1643,Z2654,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4013,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u18 Z1089 18),(R Z1901 u117 117),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z423 1),Z4089,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,(R u98 Z2148 98),Z3538⟩,⟨(R u15 Z632 15),Z1429,(R u126 (R u112 Z2371 112) 126),Z3773⟩,⟨(R u82 Z910 82),(R u98 (R u65 Z1694 65) 98),Z2696,Z3916⟩⟩,⟨⟨⟨Z184,Z4032,Z184,Z184⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z1948 98),(R u126 Z3220 126)⟩,⟨⟨(R Z510 u66 66),Z4108,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1305 18),(R Z2193 u59 59),Z3589⟩,⟨Z720,(R (R Z1469 u31 31) u61 61),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3813⟩,⟨Z952,Z1754,Z2795,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4051 u93 93),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1199,(R u112 Z2039 112),Z3328⟩,⟨⟨Z542,(R (R Z4128 u109 109) u117 117),Z542,Z542⟩,Z1355,Z2232,Z3637⟩,⟨(R u15 Z783 15),(R u126 Z1541 126),(R u98 (R u82 Z2587 82) 98),Z3858⟩,⟨(R u18 Z985 18),Z1791,Z2904,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3997 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R u98 Z1839 98),(R Z3015 u121 121)⟩,⟨⟨Z399,(R Z4074 u117 117),Z399,Z399⟩,Z1229,Z2083,Z3489⟩,⟨⟨Z613,(R Z4160 u117 117),Z613,Z613⟩,Z1406,(R Z2297 u61 61),Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1654 u95 95) u128 128),Z2665,(R Z3902 u93 93)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4019,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R u34 Z1910 34),Z3117⟩,⟨⟨(R u65 Z437 65),(R Z4093 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1259,(R u98 Z2157 98),Z3546⟩,⟨Z638,Z1436,(R u63 Z2396 63),Z3789⟩,⟨Z917,(R u98 Z1731 98),Z2710,Z3922⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4037,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1178 u71 71) u119 119),(R u7 Z1971 7),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u15 Z517 15),Z4112,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u82 Z1322 82),Z2200,Z3595⟩,⟨(R u15 Z725 15),Z1500,Z2511,Z3829⟩,⟨Z963,Z1765,Z2870,Z3941⟩⟩,⟨⟨⟨Z275,(R (R Z4055 u93 93) u109 109),Z275,Z275⟩,Z1210,(R u112 Z2045 112),Z3339⟩,⟨⟨Z554,Z4141,Z554,Z554⟩,(R (R Z1367 u31 31) u59 59),(R u112 Z2250 112),Z3644⟩,⟨Z791,(R Z1547 u93 93),(R (R Z2619 u55 55) u59 59),Z3866⟩,⟨(R u82 Z1007 82),Z1796,(R (R Z2910 u119 119) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4005,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1075 u93 93) u117 117),Z1852,Z3086⟩,⟨⟨(R Z403 u71 71),Z4079,(R Z403 u71 71),(R Z403 u71 71)⟩,Z1233,(R Z2112 u109 109),Z3496⟩,⟨Z617,Z1413,Z2329,Z3739⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1658 u128 128),Z2679,Z3907⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4023,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1119 82),(R u34 Z1922 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4097 u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1286 u93 93) u121 121),(R u98 Z2163 98),Z3560⟩,⟨Z671,Z1440,(R u63 (R u15 Z2402 15) 63),Z3799⟩,⟨Z934,(R u98 Z1737 98),(R (R Z2724 u55 55) u61 61),Z3926⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4042,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1182,(R (R Z2006 u71 71) u111 111),(R u63 Z3271 63)⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,(R u82 Z1329 82),(R Z2218 u111 111),Z3614⟩,⟨(R u15 Z737 15),Z1506,(R (R Z2539 u117 117) u121 121),Z3837⟩,⟨Z967,Z1772,(R Z2880 u55 55),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u15 (R u7 Z302 7) 15),(R (R Z4060 u93 93) u117 117),(R u15 (R u7 Z302 7) 15),(R u15 (R u7 Z302 7) 15)⟩,Z1214,(R u112 Z2052 112),Z3432⟩,⟨⟨(R Z561 u79 79),Z4145,(R Z561 u79 79),(R Z561 u79 79)⟩,(R (R Z1389 u95 95) u123 123),(R u112 Z2256 112),Z3682⟩,⟨(R u112 Z816 112),Z1619,(R (R Z2642 u119 119) u123 123),Z3881⟩,⟨(R u82 Z1011 82),(R u34 Z1801 34),(R (R Z2933 u59 59) u61 61),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4009,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1082 18),Z1872,Z3091⟩,⟨⟨(R u1 Z414 1),(R Z4083 u109 109),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1239,(R u34 Z2125 34),Z3517⟩,⟨(R u15 Z622 15),Z1424,(R u126 (R u112 Z2367 112) 126),Z3756⟩,⟨(R u82 Z903 82),(R u34 (R u1 Z1668 1) 34),Z2690,Z3912⟩⟩,⟨⟨⟨Z158,Z4028,Z158,Z158⟩,Z1130,(R u98 Z1938 98),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,(R u18 Z1296 18),Z2174,Z3577⟩,⟨Z705,Z1446,(R u112 Z2479 112),Z3805⟩,⟨Z940,(R u98 (R Z1745 u66 66) 98),Z2757,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4046,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1191,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3319⟩,⟨⟨(R u15 Z529 15),Z4122,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1341,(R (R Z2222 u111 111) u123 123),Z3620⟩,⟨(R u15 Z778 15),(R Z1525 u62 62),(R u34 (R u18 Z2561 18) 34),Z3847⟩,⟨(R u18 Z974 18),Z1780,(R Z2884 u55 55),Z3950⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4065,(R u7 Z310 7),(R u7 Z310 7)⟩,Z1218,Z2060,Z3458⟩,⟨⟨Z588,Z4149,Z588,Z588⟩,Z1394,(R u112 Z2262 112),Z3688⟩,⟨Z820,(R Z1628 u31 31),(R (R Z2646 u119 119) u123 123),Z3885⟩,⟨Z1025,Z1824,Z2965,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3994,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,(R u98 Z1836 98),(R u126 Z3003 126)⟩,⟨⟨(R u15 (R u7 Z320 7) 15),Z4071,(R u15 (R u7 Z320 7) 15),(R u15 (R u7 Z320 7) 15)⟩,Z1226,Z2074,Z3465⟩,⟨⟨Z607,Z4156,Z607,Z607⟩,Z1402,Z2269,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),Z1644,Z2655,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4014,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u18 Z1094 18),(R (R Z1903 u109 109) u117 117),Z3111⟩,⟨⟨(R u1 Z424 1),Z4090,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1251,(R u98 Z2151 98),Z3539⟩,⟨(R u15 Z633 15),Z1430,(R u126 Z2374 126),Z3784⟩,⟨(R u82 Z912 82),(R u98 (R u65 Z1695 65) 98),Z2697,Z3918⟩⟩,⟨⟨⟨Z185,(R Z4034 u93 93),Z185,Z185⟩,Z1156,(R u98 Z1950 98),(R u126 Z3221 126)⟩,⟨⟨Z512,(R Z4109 u117 117),Z512,Z512⟩,(R u18 Z1306 18),(R Z2195 u59 59),Z3591⟩,⟨Z721,(R (R Z1470 u31 31) u61 61),(R (R u112 Z2487 112) u128 128),Z3817⟩,⟨Z960,Z1755,(R u126 Z2799 126),Z3936⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4052 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1200,Z2040,Z3333⟩,⟨⟨Z546,(R Z4129 u109 109),Z546,Z546⟩,(R (R Z1363 u31 31) u59 59),Z2233,Z3639⟩,⟨(R u15 Z785 15),(R u126 Z1542 126),Z2594,Z3860⟩,⟨(R u82 Z997 82),Z1792,(R (R Z2906 u119 119) u128 128),(R Z3956 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3998 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R u98 Z1840 98),Z3071⟩,⟨⟨(R Z400 u71 71),Z4075,(R Z400 u71 71),(R Z400 u71 71)⟩,Z1230,Z2086,Z3491⟩,⟨⟨Z614,(R Z4162 u121 121),Z614,Z614⟩,Z1407,(R Z2299 u61 61),Z3735⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1655 u95 95) u128 128),Z2671,Z3903⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4020,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1113 82),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4094 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1260,(R u98 Z2158 98),Z3553⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z1437,(R u63 (R u15 Z2398 15) 63),Z3791⟩,⟨Z922,(R u98 Z1732 98),Z2719,Z3923⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4038,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R Z1979 u55 55),(R u63 Z3235 63)⟩,⟨⟨(R u15 Z518 15),(R Z4114 u109 109),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u82 Z1323 82),Z2205,Z3596⟩,⟨(R u15 (R u7 Z726 7) 15),Z1501,Z2512,Z3830⟩,⟨Z964,Z1766,Z2871,Z3942⟩⟩,⟨⟨⟨Z287,(R Z4057 u93 93),Z287,Z287⟩,Z1211,(R u112 Z2046 112),Z3341⟩,⟨⟨Z558,Z4142,Z558,Z558⟩,Z1375,Z2252,Z3651⟩,⟨Z794,Z1606,(R (R Z2620 u55 55) u59 59),Z3868⟩,⟨(R u82 Z1008 82),Z1798,(R Z2911 u128 128),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4006,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1076,Z1854,Z3087⟩,⟨⟨(R Z404 u71 71),Z4080,(R Z404 u71 71),(R Z404 u71 71)⟩,Z1234,(R (R Z2115 u109 109) u121 121),Z3498⟩,⟨Z618,Z1414,Z2336,Z3741⟩,⟨(R u18 (R Z900 u2 2) 18),Z1659,Z2680,(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4024 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1120 82),(R u98 Z1932 98),(R Z3123 u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4098 u121 121),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1288,Z2166,Z3572⟩,⟨Z687,Z1441,(R u112 Z2472 112),Z3800⟩,⟨Z935,(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4043,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1184,(R (R Z2007 u71 71) u119 119),(R u63 Z3273 63)⟩,⟨⟨(R u15 Z524 15),(R Z4119 u117 117),(R u15 Z524 15),(R u15 Z524 15)⟩,(R u82 Z1331 82),(R (R Z2219 u111 111) u123 123),Z3616⟩,⟨(R u15 (R u7 Z739 7) 15),Z1508,(R u34 (R u18 Z2551 18) 34),Z3840⟩,⟨Z970,Z1777,(R Z2881 u55 55),Z3946⟩⟩,⟨⟨⟨(R u15 (R u7 Z305 7) 15),(R Z4061 u93 93),(R u15 (R u7 Z305 7) 15),(R u15 (R u7 Z305 7) 15)⟩,Z1215,(R u112 Z2054 112),Z3434⟩,⟨⟨(R Z563 u79 79),Z4146,(R Z563 u79 79),(R Z563 u79 79)⟩,(R (R Z1390 u95 95) u123 123),Z2257,Z3683⟩,⟨Z817,Z1624,(R Z2643 u119 119),Z3882⟩,⟨(R u82 Z1012 82),(R u34 Z1802 34),(R (R Z2934 u59 59) u61 61),(R Z3985 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4010,Z88,Z88⟩,(R u18 Z1083 18),Z1875,(R Z3092 u59 59)⟩,⟨⟨(R u1 Z417 1),(R Z4084 u109 109),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,(R u34 Z2131 34),Z3521⟩,⟨Z628,Z1425,(R u112 Z2368 112),Z3763⟩,⟨(R u82 Z906 82),(R u34 (R u1 Z1669 1) 34),Z2691,(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z159,(R Z4029 u117 117),Z159,Z159⟩,(R u7 Z1132 7),(R u98 Z1942 98),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z497,(R Z4104 u109 109),Z497,Z497⟩,(R u18 Z1297 18),Z2179,Z3578⟩,⟨Z706,Z1452,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3806⟩,⟨Z941,Z1746,(R Z2779 u62 62),Z3932⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4047 u121 121),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1192,Z2011,Z3323⟩,⟨⟨(R u15 Z530 15),(R Z4125 u109 109),(R u15 Z530 15),(R u15 Z530 15)⟩,Z1343,Z2223,Z3632⟩,⟨(R u15 Z779 15),Z1538,(R u98 (R u82 Z2577 82) 98),Z3848⟩,⟨(R u18 Z981 18),Z1781,Z2897,(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u15 (R u7 Z314 7) 15),Z4066,(R u15 (R u7 Z314 7) 15),(R u15 (R u7 Z314 7) 15)⟩,Z1222,Z2064,Z3460⟩,⟨⟨Z590,Z4150,Z590,Z590⟩,Z1395,Z2265,Z3697⟩,⟨(R u112 Z821 112),(R Z1629 u31 31),Z2647,Z3886⟩,⟨Z1027,(R u98 Z1826 98),Z2968,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3995,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1044,(R u98 Z1837 98),(R u126 Z3004 126)⟩,⟨⟨Z392,Z4072,Z392,Z392⟩,Z1227,Z2076,Z3467⟩,⟨⟨Z611,(R Z4158 u117 117),Z611,Z611⟩,Z1403,Z2273,Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),Z1646,Z2656,Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4017,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1103 82),Z1905,Z3112⟩,⟨⟨Z429,Z4091,Z429,Z429⟩,Z1254,(R u98 Z2152 98),Z3540⟩,⟨(R u15 Z634 15),Z1432,(R u126 Z2375 126),Z3786⟩,⟨(R u82 Z914 82),(R u34 (R Z1729 u2 2) 34),Z2699,Z3920⟩⟩,⟨⟨⟨Z187,Z4035,Z187,Z187⟩,(R (R Z1176 u71 71) u95 95),Z1955,(R u126 Z3222 126)⟩,⟨⟨(R u15 Z513 15),Z4110,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u82 Z1316 82),(R Z2196 u59 59),Z3593⟩,⟨Z722,(R (R Z1471 u31 31) u61 61),Z2488,Z3823⟩,⟨Z961,Z1763,(R Z2802 u117 117),(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4053 u93 93),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1202,(R u112 Z2042 112),Z3335⟩,⟨⟨Z547,(R (R Z4130 u109 109) u121 121),Z547,Z547⟩,(R (R Z1364 u31 31) u59 59),Z2239,Z3641⟩,⟨Z788,(R u126 Z1545 126),(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u82 Z998 82),Z1794,(R (R Z2907 u119 119) u128 128),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4002,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1071 u93 93) u117 117),(R u98 Z1841 98),Z3082⟩,⟨⟨(R Z401 u71 71),(R Z4076 u121 121),(R Z401 u71 71),(R Z401 u71 71)⟩,Z1231,Z2094,Z3493⟩,⟨⟨Z615,Z4163,Z615,Z615⟩,Z1411,(R Z2300 u61 61),Z3737⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1656 u95 95) u128 128),Z2673,Z3905⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4021,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4095,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1264,(R u98 Z2160 98),Z3555⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),Z1438,(R u63 Z2399 63),Z3792⟩,⟨Z924,(R u98 Z1735 98),(R (R Z2721 u55 55) u61 61),(R Z3924 u93 93)⟩⟩,⟨⟨⟨Z194,Z4039,Z194,Z194⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z1985,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u15 Z519 15),Z4116,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u82 Z1325 82),Z2211,Z3602⟩,⟨(R u15 (R u7 Z729 7) 15),Z1502,Z2513,Z3833⟩,⟨Z965,Z1768,Z2872,Z3943⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4058 u93 93),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1212,Z2047,Z3405⟩,⟨⟨(R Z559 u79 79),(R Z4143 u117 117),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1381,(R u112 Z2254 112),Z3654⟩,⟨Z814,Z1617,Z2630,Z3875⟩,⟨(R u82 Z1009 82),Z1799,Z2922,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4007 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1077 18),Z1866,Z3088⟩,⟨⟨Z405,Z4081,Z405,Z405⟩,Z1235,Z2117,Z3500⟩,⟨(R u15 Z619 15),Z1420,Z2338,Z3742⟩,⟨(R u82 Z901 82),(R u34 (R u1 Z1663 1) 34),Z2681,Z3910⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4026,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z1121 82),(R u98 Z1936 98),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R u18 Z1290 18),Z2170,Z3574⟩,⟨Z694,Z1442,(R u112 Z2474 112),Z3801⟩,⟨Z936,(R u98 Z1740 98),Z2753,Z3928⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4044,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1187,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3317⟩,⟨⟨(R u15 Z525 15),Z4120,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u82 Z1332 82),(R Z2220 u123 123),Z3617⟩,⟨(R (R u15 Z747 15) u31 31),Z1512,(R u34 (R u18 Z2557 18) 34),Z3841⟩,⟨(R u18 Z971 18),Z1778,(R Z2882 u55 55),Z3948⟩⟩,⟨⟨⟨(R u15 (R u7 Z308 7) 15),(R (R Z4062 u93 93) u121 121),(R u15 (R u7 Z308 7) 15),(R u15 (R u7 Z308 7) 15)⟩,Z1216,(R u112 Z2055 112),Z3439⟩,⟨⟨(R Z564 u79 79),(R Z4147 u121 121),(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1392 u95 95) u123 123),Z2259,Z3684⟩,⟨(R u112 Z818 112),Z1625,(R Z2644 u123 123),Z3883⟩,⟨Z1021,(R u34 Z1810 34),(R (R Z2935 u59 59) u61 61),(R Z3986 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4011 u121 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u18 Z1087 18),Z1882,(R Z3093 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4087,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1245,(R u34 Z2134 34),Z3524⟩,⟨(R u15 Z630 15),Z1426,(R u126 (R u112 Z2369 112) 126),Z3765⟩,⟨(R u82 Z907 82),(R u98 (R u65 Z1689 65) 98),Z2693,Z3914⟩⟩,⟨⟨⟨Z172,Z4030,Z172,Z172⟩,(R u7 Z1135 7),(R u98 Z1943 98),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z498,Z4106,Z498,Z498⟩,(R u18 Z1299 18),Z2185,Z3579⟩,⟨Z716,Z1453,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3809⟩,⟨Z948,Z1751,(R u126 Z2793 126),Z3933⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4048,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1196,Z2021,Z3325⟩,⟨⟨(R u15 Z531 15),(R Z4126 u109 109),(R u15 Z531 15),(R u15 Z531 15)⟩,Z1344,Z2226,Z3633⟩,⟨(R u15 Z780 15),(R u126 Z1539 126),(R u98 (R u82 Z2583 82) 98),Z3849⟩,⟨(R u18 Z982 18),Z1789,Z2898,Z3953⟩⟩,⟨⟨⟨(R u15 (R u7 Z315 7) 15),Z4067,(R u15 (R u7 Z315 7) 15),(R u15 (R u7 Z315 7) 15)⟩,Z1223,Z2065,Z3462⟩,⟨⟨Z597,(R Z4153 u117 117),Z597,Z597⟩,Z1399,(R u112 Z2266 112),Z3703⟩,⟨(R u112 Z822 112),(R Z1630 u31 31),Z2652,Z3895⟩,⟨Z1032,(R u98 Z1827 98),Z2969,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R u98 Z1838 98),(R u126 Z3010 126)⟩,⟨⟨Z394,Z4073,Z394,Z394⟩,Z1228,Z2077,Z3488⟩,⟨⟨Z612,(R (R Z4159 u117 117) u121 121),Z612,Z612⟩,Z1404,Z2281,Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),Z1649,Z2664,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4018 u93 93),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1107 82),(R u34 Z1906 34),Z3113⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1256,(R u98 Z2154 98),Z3543⟩,⟨Z637,Z1433,(R u63 Z2394 63),Z3787⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1730 98),Z2707,Z3921⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4036,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z1958,(R u126 Z3223 126)⟩,⟨⟨Z516,(R Z4111 u121 121),Z516,Z516⟩,(R u82 Z1319 82),Z2198,Z3594⟩,⟨Z723,(R (R Z1473 u31 31) u61 61),Z2499,Z3826⟩,⟨Z962,Z1764,Z2859,Z3938⟩⟩,⟨⟨⟨(R Z244 u71 71),(R Z4054 u93 93),(R Z244 u71 71),(R Z244 u71 71)⟩,Z1205,Z2043,Z3337⟩,⟨⟨Z548,(R Z4131 u109 109),Z548,Z548⟩,(R (R Z1366 u31 31) u59 59),Z2243,Z3642⟩,⟨Z789,(R u126 Z1546 126),(R (R Z2616 u55 55) u59 59),Z3864⟩,⟨(R u82 Z1000 82),Z1795,(R (R Z2909 u119 119) u128 128),(R Z3958 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4004,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1074 u93 93) u117 117),Z1850,Z3085⟩,⟨⟨(R Z402 u71 71),Z4077,(R Z402 u71 71),(R Z402 u71 71)⟩,Z1232,(R (R Z2111 u109 109) u121 121),Z3495⟩,⟨⟨Z616,(R Z4165 u121 121),Z616,Z616⟩,Z1412,(R Z2302 u61 61),Z3738⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1657 u95 95) u128 128),Z2678,Z3906⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4022,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),(R u34 Z1917 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4096,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1283 u93 93) u121 121),(R u98 Z2161 98),Z3559⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),Z1439,(R u63 (R u15 Z2401 15) 63),Z3795⟩,⟨Z926,(R u98 Z1736 98),(R (R Z2722 u55 55) u61 61),Z3925⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4040 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2005 u111 111) u119 119),(R u63 Z3269 63)⟩,⟨⟨Z521,Z4117,Z521,Z521⟩,(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3613⟩,⟨(R u15 (R u7 Z735 7) 15),Z1503,(R Z2538 u121 121),Z3835⟩,⟨Z966,Z1769,Z2877,Z3944⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4059 u93 93),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1213,(R u112 Z2051 112),Z3408⟩,⟨⟨(R Z560 u79 79),(R Z4144 u117 117),(R Z560 u79 79),(R Z560 u79 79)⟩,(R Z1388 u95 95),(R u112 Z2255 112),Z3670⟩,⟨Z815,Z1618,(R (R Z2641 u119 119) u123 123),Z3880⟩,⟨(R u82 Z1010 82),(R u34 Z1800 34),Z2932,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4008 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1081 18),Z1867,Z3089⟩,⟨⟨(R u1 Z411 1),Z4082,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1236,(R u34 Z2122 34),Z3505⟩,⟨(R u15 Z621 15),Z1421,(R (R Z2355 u48 48) u62 62),Z3745⟩,⟨(R u82 Z902 82),(R u34 (R u1 Z1666 1) 34),Z2682,Z3911⟩⟩,⟨⟨⟨Z146,Z4027,Z146,Z146⟩,Z1129,(R u98 Z1937 98),(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨Z460,Z4100,Z460,Z460⟩,(R u18 Z1293 18),Z2172,Z3575⟩,⟨Z695,Z1444,(R u112 Z2476 112),Z3803⟩,⟨Z938,(R u98 Z1742 98),Z2756,Z3929⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4045 u117 117),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1190,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3318⟩,⟨⟨Z528,(R Z4121 u121 121),Z528,Z528⟩,Z1337,(R (R Z2221 u111 111) u123 123),Z3619⟩,⟨Z777,Z1514,(R u34 (R u18 Z2560 18) 34),Z3842⟩,⟨(R u18 Z972 18),Z1779,(R Z2883 u55 55),Z3949⟩⟩,⟨⟨⟨(R u15 (R u7 Z309 7) 15),(R Z4063 u93 93),(R u15 (R u7 Z309 7) 15),(R u15 (R u7 Z309 7) 15)⟩,Z1217,(R u112 Z2057 112),Z3456⟩,⟨⟨Z565,(R Z4148 u121 121),Z565,Z565⟩,(R (R Z1393 u95 95) u123 123),(R u112 Z2261 112),Z3686⟩,⟨(R u112 Z819 112),(R Z1627 u31 31),(R (R Z2645 u119 119) u123 123),Z3884⟩,⟨Z1023,(R u34 Z1811 34),(R (R Z2938 u59 59) u61 61),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4012 u121 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u18 Z1088 18),(R (R Z1899 u109 109) u117 117),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4088,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1247,(R u98 Z2145 98),Z3536⟩,⟨(R u15 Z631 15),Z1427,(R u112 Z2370 112),Z3771⟩,⟨(R u82 Z909 82),(R u98 (R u65 Z1692 65) 98),Z2695,(R Z3915 u121 121)⟩⟩,⟨⟨⟨Z173,(R Z4031 u121 121),Z173,Z173⟩,(R u7 Z1141 7),(R u98 Z1944 98),(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨(R Z507 u66 66),Z4107,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1303 18),(R Z2191 u59 59),Z3582⟩,⟨Z719,(R Z1468 u31 31),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3810⟩,⟨Z950,Z1752,(R u126 Z2794 126),Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4050 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1197,Z2030,Z3327⟩,⟨⟨Z532,(R Z4127 u109 109),Z532,Z532⟩,Z1349,Z2231,Z3635⟩,⟨(R u15 Z782 15),Z1540,(R u98 (R u82 Z2586 82) 98),Z3854⟩,⟨(R u18 Z983 18),Z1790,Z2901,Z3954⟩⟩,⟨⟨⟨(R u15 (R u7 Z317 7) 15),Z4068,(R u15 (R u7 Z317 7) 15),(R u15 (R u7 Z317 7) 15)⟩,Z1224,Z2067,Z3463⟩,⟨⟨Z598,Z4154,Z598,Z598⟩,Z1400,(R u112 Z2267 112),Z3716⟩,⟨(R u112 Z823 112),(R Z1631 u31 31),Z2653,Z3896⟩,⟨Z1038,(R u98 Z1828 98),(R Z2990 u62 62),Z3992⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
