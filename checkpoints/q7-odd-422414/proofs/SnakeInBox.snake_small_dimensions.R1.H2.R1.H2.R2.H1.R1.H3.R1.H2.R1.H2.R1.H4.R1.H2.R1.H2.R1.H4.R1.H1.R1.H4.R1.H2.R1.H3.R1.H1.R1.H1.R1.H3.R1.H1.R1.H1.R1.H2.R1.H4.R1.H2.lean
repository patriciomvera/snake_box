import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2404632 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 101716906541208) (lf 1777873) (lf 3408255)) (node (lf 48930482233367) (lf 56630151012359) (lf 68727060930605) (lf 1015843)) (node (lf 1368103) (lf 12322848423588720590862) (lf 3350935) (lf 14362214486)) (node (lf 3288670225) (lf 12617996332616565440534) (lf 3342675) (lf 3288670225))) (node (node (lf 1400975) (lf 4094124077) (lf 893029) (lf 15369109520)) (node (lf 14698127515) (lf 7047094345) (lf 64329148424243) (lf 12214362166)) (node (lf 3825606697) (lf 114912858316945) (lf 3309861) (lf 1876080)) (node (lf 133602945179827) (lf 12691760790363645214744) (lf 3514795) (lf 133602945179827))) (node (node (lf 113811198713999) (lf 4228341815) (lf 127008761233574) (lf 10201374744)) (node (lf 10805764239) (lf 120410416455883) (lf 68727329415221) (lf 15369453626)) (node (lf 102816082665643) (lf 133605361361107) (lf 3359035) (lf 16241279088)) (node (lf 12685058197) (lf 12765570287955625000986) (lf 3506539) (lf 12685058197))) (node (node (lf 46732801122323) (lf 811075) (lf 1630362445917470794) (lf 126454307012636)) (node (lf 1319057) (lf 7315628109) (lf 68727329366109) (lf 1015875)) (node (lf 11879686315) (lf 14295916693) (lf 3227973) (lf 11879686315)) (node (lf 1515577) (lf 68725718491165) (lf 3375481) (lf 1515577)))) (node (node (node (lf 4765048839) (lf 11584834534455804051498) (lf 1859683) (lf 3539327)) (node (lf 101715631349911) (lf 118211393167559) (lf 130307833233580) (lf 13825851470)) (node (lf 10847144904496058220550) (lf 114363102478534) (lf 3547567) (lf 14630559834)) (node (lf 97318457409680) (lf 118211661586583) (lf 3473751) (lf 97318457409680))) (node (node (lf 1663147) (lf 68723570860061) (lf 1941733) (lf 133050571571216)) (node (lf 14698373275) (lf 14564270279) (lf 1666395090623021106) (lf 12214640694)) (node (lf 11879653543) (lf 14027399313) (lf 3309863) (lf 1876088)) (node (lf 133053390684339) (lf 14564384921) (lf 3359079) (lf 133053390684339))) (node (node (lf 13892968591) (lf 4228259873) (lf 62129454243881) (lf 10201464856)) (node (lf 10738647182) (lf 14698520779) (lf 68727329169461) (lf 133053390143546)) (node (lf 12550791339) (lf 133055538430163) (lf 3506491) (lf 16241361010)) (node (lf 11437260579666835947558) (lf 121510733439131) (lf 3408241) (lf 11437260579666835947558))) (node (node (lf 116560313385109) (lf 1745097) (lf 130307900334283) (lf 10469965852)) (node (lf 319523) (lf 14832771277) (lf 1711436585663037500) (lf 15369617486)) (node (lf 15906250925) (lf 14832803989) (lf 3293511) (lf 15906250925)) (node (lf 3825655833) (lf 14832853149) (lf 3473785) (lf 3825655833)))) (node (node (node (lf 110511187435657) (lf 103916399648923) (lf 106994141370980030466244642) (lf 11678122000)) (node (lf 1269787) (lf 117661570236615) (lf 62129454063665) (lf 1876142)) (node (lf 127005875364007) (lf 1712209) (lf 3244315) (lf 14630649946)) (node (lf 32439284441139) (lf 118211594469526) (lf 3359067) (lf 32439284441139))) (node (node (lf 112710479126669) (lf 8389107741) (lf 1612345848116297766) (lf 10200834072)) (node (lf 85837127663781805736280084) (lf 15638077641) (lf 134156727894226) (lf 133053121708086)) (node (lf 11879653513) (lf 63227757764691) (lf 3326251) (lf 15435956326)) (node (lf 7852204085) (lf 1794139) (lf 3506535) (lf 7852204085))) (node (node (lf 7674638247921714299016) (lf 1441185969646010416) (lf 66528037642281) (lf 11678220316)) (node (lf 2214830105) (lf 15772278987) (lf 134705476960436) (lf 14362001475)) (node (lf 1053944579064430763) (lf 6241820755) (lf 3408193) (lf 1053944579064430763)) (node (lf 101717107957911) (lf 120960977617050) (lf 3539313) (lf 101717107957911))) (node (node (lf 30238247673863) (lf 1876181) (lf 129758144315562) (lf 12482723875)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 778303) (lf 133054732320846)) (node (lf 96218744414351) (lf 48934106587207) (lf 3359055) (lf 96218744414351)) (node (lf 3825639449) (lf 6376087639) (lf 3375485) (lf 3825639449)))) (node (node (node (lf 1269901) (lf 103366643761306) (lf 133056612303075) (lf 113259361976336)) (node (lf 1286299) (lf 5436416071) (lf 1657386792259289136) (lf 16241770610)) (node (lf 1384489) (lf 62127843418129) (lf 3178789) (lf 15436914790)) (node (lf 63225878470707) (lf 48934106505241) (lf 3490139) (lf 63225878470707))) (node (node (lf 11745239183) (lf 103916332482716) (lf 127558852821190) (lf 10201096216)) (node (lf 8117414157133615939724) (lf 50033081294923) (lf 2007157) (lf 113262180548666)) (node (lf 1400875) (lf 63228026183699) (lf 3359031) (lf 15704391786)) (node (lf 12685058227) (lf 51133398278171) (lf 3359083) (lf 12685058227))) (node (node (lf 3422773267) (lf 1441184869865881632) (lf 128108407095464) (lf 113260167282716)) (node (lf 10805813393) (lf 6241755211) (lf 1693419988130267224) (lf 15704342595)) (node (lf 7315234859) (lf 7852433429) (lf 3522881) (lf 7315234859)) (node (lf 101167352135846) (lf 68725718605909) (lf 3506547) (lf 101167352135846))) (node (node (lf 118209782161559) (lf 56630151028807) (lf 68727060930667) (lf 1876003)) (node (lf 1482925) (lf 52232238784587) (lf 3227907) (lf 14362124374)) (node (lf 96768768655502) (lf 52232641470487) (lf 3490127) (lf 96768768655502)) (node (lf 8120639513) (lf 1810649) (lf 3473789) (lf 8120639513))))) (node (node (node (node (lf 1543626759) (lf 1531963) (lf 1777825) (lf 3441023)) (node (lf 84626873552489231146975240) (lf 56630687883271) (lf 110016824868412175078228012) (lf 12215238710)) (node (lf 56628540153895) (lf 12322848423038629232654) (lf 3416479) (lf 133055269191766)) (node (lf 7583703081) (lf 119311441748167) (lf 3359063) (lf 7583703081))) (node (node (lf 1663119) (lf 4094124061) (lf 958565) (lf 126453501706256)) (node (lf 120409073885339) (lf 7047159881) (lf 1666395641519816786) (lf 113261912113206)) (node (lf 7046897705) (lf 14027448521) (lf 3326245) (lf 16241279077)) (node (lf 133603213631667) (lf 14564384981) (lf 3162467) (lf 133603213631667))) (node (node (lf 1433743) (lf 4228358201) (lf 1908841) (lf 15369175064)) (node (lf 10403111055) (lf 129206509478091) (lf 68727597867093) (lf 126456320278586)) (node (lf 11745468587) (lf 133605361377491) (lf 3391803) (lf 983152)) (node (lf 16443220149) (lf 12765570287955624935450) (lf 3539307) (lf 16443220149))) (node (node (lf 29139004497941) (lf 630857) (lf 1630362445917470762) (lf 128653330300956)) (node (lf 10805813401) (lf 14027432139) (lf 68727329366077) (lf 117661569302606)) (node (lf 12684992683) (lf 14832836821) (lf 3293509) (lf 12684992683)) (node (lf 3825655861) (lf 12839352759550854397980) (lf 3408249) (lf 3825655861)))) (node (node (node (lf 13745036271623) (lf 11584834534455804051482) (lf 63229100089443) (lf 83572547584016)) (node (lf 119307280507017) (lf 127007486189767) (lf 130307430383788) (lf 14362722390)) (node (lf 100617059377319) (lf 114363102478478) (lf 3383707) (lf 15369715802)) (node (lf 97318457376912) (lf 118761685926086) (lf 3490135) (lf 97318457376912))) (node (node (lf 909820593553129612) (lf 4094074909) (lf 2007269) (lf 9664659472)) (node (lf 14698373275) (lf 15638012103) (lf 134706483716275) (lf 15369420854)) (node (lf 12416524455) (lf 941365585509941392) (lf 3424553) (lf 1015909)) (node (lf 1482805) (lf 119311441666201) (lf 3408231) (lf 1482805))) (node (node (lf 1187857) (lf 4094107697) (lf 66527500755017) (lf 133051108442136)) (node (lf 10335993998) (lf 15772262603) (lf 112434528969722038816768052) (lf 12483231802)) (node (lf 129205167055019) (lf 133055538446547) (lf 3522875) (lf 1015928)) (node (lf 11437260579666835947542) (lf 120410684874907) (lf 3441009) (lf 11437260579666835947542))) (node (node (lf 116560313417877) (lf 1876169) (lf 129207851638955) (lf 10469998620)) (node (lf 352291) (lf 15906513101) (lf 1711436585662906428) (lf 126457662455886)) (node (lf 15906349229) (lf 16443416725) (lf 3162443) (lf 15906349229)) (node (lf 8120639543) (lf 14832803997) (lf 3539321) (lf 8120639543)))) (node (node (node (lf 109962438246537) (lf 846779546229620890) (lf 133606435250403) (lf 100065222246416)) (node (lf 50029725442067) (lf 126457663258823) (lf 1657386792527921232) (lf 15436464230)) (node (lf 100067236446375) (lf 62127843434573) (lf 3326235) (lf 133055537627226)) (node (lf 63225610018867) (lf 1777753) (lf 3391835) (lf 63225610018867))) (node (node (lf 1171471) (lf 103916399599773) (lf 1612345848116068390) (lf 11678187544)) (node (lf 121508719763613) (lf 15638143177) (lf 134156727894194) (lf 12214796342)) (node (lf 15637815465) (lf 63228026200147) (lf 3162419) (lf 133056342933606)) (node (lf 7852236853) (lf 52233044189267) (lf 3539303) (lf 7852236853))) (node (node (lf 7674638256168252850316) (lf 1441185969646010400) (lf 108807456308923179341512744) (lf 100066027552796)) (node (lf 2214830097) (lf 15772377291) (lf 66528306077785) (lf 14630469699)) (node (lf 1417261) (lf 6241853525) (lf 3440961) (lf 1417261)) (node (lf 101717107859607) (lf 120960977551514) (lf 3359091) (lf 101717107859607))) (node (node (lf 47832447000599) (lf 125358554317000) (lf 1062978719843958954) (lf 13825064995)) (node (lf 1417385) (lf 8707854109071898132620) (lf 25636356158) (lf 13825409102)) (node (lf 792729753094504590) (lf 52232775721031) (lf 3408207) (lf 792729753094504590)) (node (lf 8120639541) (lf 6376087631) (lf 3391869) (lf 8120639541)))) (node (node (node (lf 1400973) (lf 102816283967642) (lf 1876069) (lf 117657408552976)) (node (lf 12550643867) (lf 5973286983) (lf 1990771) (lf 1425528)) (node (lf 3288670247) (lf 62127843385361) (lf 3195173) (lf 15704342629)) (node (lf 92487031301390908245950482) (lf 66526426882073) (lf 3244381) (lf 92487031301390908245950482))) (node (node (lf 13892722831) (lf 103915929829532) (lf 127558852821158) (lf 113259898847256)) (node (lf 8117414155484147122316) (lf 58829979623499) (lf 68727597867123) (lf 117660227125306)) (node (lf 58827831877675) (lf 102157552558725185994768402) (lf 3408183) (lf 133056611369066)) (node (lf 16443154611) (lf 52232909905995) (lf 3391851) (lf 16443154611))) (node (node (lf 5570256915) (lf 581699) (lf 1925227) (lf 117658213859356)) (node (lf 1319069) (lf 7315497035) (lf 1693419988130267192) (lf 917571)) (node (lf 4094042157) (lf 14564368595) (lf 3547567) (lf 4094042157)) (node (lf 101167352135830) (lf 68725718605901) (lf 3309941) (lf 101167352135830))) (node (node (lf 14429905047) (lf 56630687899719) (lf 62129722712141) (lf 15704342563)) (node (lf 1876141) (lf 52232238784583) (lf 3285391) (lf 15369683030)) (node (lf 96218677297294) (lf 12617996333166656897094) (lf 3244369) (lf 96218677297294)) (node (lf 101717107875993) (lf 1810641) (lf 3539325) (lf 101717107875993))))) (node (node (node (node (lf 4764852231) (lf 33539064487963) (lf 1712289) (lf 3473791)) (node (lf 84628054252200188107210772) (lf 98530627489893313900199942) (lf 130307900154029) (lf 12483674170)) (node (lf 56628540137479) (lf 114912858300615) (lf 3449251) (lf 14362280022)) (node (lf 7583703057) (lf 119311441748119) (lf 3408215) (lf 7583703057))) (node (node (lf 1400987) (lf 8389107771) (lf 1876195) (lf 128652524994576)) (node (lf 1532059) (lf 7047028745) (lf 1666395641519816754) (lf 117659958689846)) (node (lf 7046766601) (lf 14027448465) (lf 3162407) (lf 16242221170)) (node (lf 102266796671155) (lf 119311441764505) (lf 3309923) (lf 102266796671155))) (node (node (lf 1695887) (lf 4228358193) (lf 66528037642343) (lf 126454038577176)) (node (lf 10738679958) (lf 13893214411) (lf 68727597867061) (lf 128655343566906)) (node (lf 129204361732267) (lf 119861130461395) (lf 3440955) (lf 1015920)) (node (lf 1499191) (lf 12765570287405265141786) (lf 3244397) (lf 1499191))) (node (node (lf 46731190542357) (lf 11953940565911115726914) (lf 1630362445917274154) (lf 10469900316)) (node (lf 10805813393) (lf 14832738507) (lf 68727329235005) (lf 119860592590926)) (node (lf 15906218155) (lf 16443449557) (lf 3342661) (lf 15906218155)) (node (lf 66524279136309) (lf 14832853205) (lf 3424633) (lf 66524279136309)))) (node (node (node (lf 22541666230281) (lf 11584834534455803985946) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 7969822190145161576596) (lf 127008023060679) (lf 62129722695761) (lf 14631157850)) (node (lf 127005338443943) (lf 114363102445710) (lf 3424537) (lf 126458467762266)) (node (lf 97318323159184) (lf 118761685926038) (lf 3539287) (lf 97318323159184))) (node (node (lf 13758505101) (lf 8389107765) (lf 1892455) (lf 9664692240)) (node (lf 1286173) (lf 13490512009) (lf 134706483585203) (lf 128655075131446)) (node (lf 15637749927) (lf 1728595) (lf 3162411) (lf 1876092)) (node (lf 3825639475) (lf 14564368537) (lf 3424615) (lf 3825639475))) (node (node (lf 114910844690577) (lf 4094107681) (lf 66527500754985) (lf 10201530392)) (node (lf 1318945) (lf 129207314800843) (lf 112434676543674628493180980) (lf 12483264570)) (node (lf 15772016811) (lf 1744981) (lf 3350935) (lf 15772016811)) (node (lf 11437260579666835849238) (lf 120960977617098) (lf 3457393) (lf 11437260579666835849238))) (node (node (lf 1237015) (lf 1745101) (lf 129758144512202) (lf 1425443)) (node (lf 417827) (lf 14027432077) (lf 1711436585126035516) (lf 128656685744206)) (node (lf 15906218125) (lf 1761367) (lf 3244363) (lf 15906218125)) (node (lf 66524279136297) (lf 14832738461) (lf 3187075) (lf 66524279136297)))) (node (node (node (lf 109962438312073) (lf 103366643826858) (lf 128658297356515) (lf 102264245534736)) (node (lf 50031738724379) (lf 126458200129735) (lf 1657386792527921200) (lf 15704899690)) (node (lf 126455515512999) (lf 62127843434569) (lf 3490077) (lf 14630715482)) (node (lf 32439150206995) (lf 66526426882133) (lf 3440987) (lf 32439150206995))) (node (node (lf 43431850270727) (lf 103916332548268) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 134156727763122) (lf 12214829110)) (node (lf 12416524425) (lf 63228026216531) (lf 3277107) (lf 15436021862)) (node (lf 93091568025198314593337364) (lf 52233044189259) (lf 3309929) (lf 93091568025198314593337364))) (node (node (lf 7674638256168252850312) (lf 1441185969645944864) (lf 108807751456828358694338600) (lf 102265050841116)) (node (lf 2214797329) (lf 1679437) (lf 66528306077753) (lf 1876035)) (node (lf 3288703019) (lf 7852466261) (lf 3473729) (lf 3288703019)) (node (lf 100617327796375) (lf 120410617757850) (lf 3391859) (lf 100617327796375))) (node (node (lf 12282175639) (lf 1630279) (lf 129207784521898) (lf 14362001443)) (node (lf 1482921) (lf 1695823) (lf 3162371) (lf 13825441870)) (node (lf 96768768688294) (lf 52232775720983) (lf 3440975) (lf 96768768688294)) (node (lf 3825541145) (lf 6376054863) (lf 3416479) (lf 3825541145)))) (node (node (node (lf 1663117) (lf 1548349) (lf 827491) (lf 119856431841296)) (node (lf 14698127515) (lf 7047028807) (lf 64329148555347) (lf 1425532)) (node (lf 3825541159) (lf 12396576851988690042896) (lf 3227941) (lf 15705350250)) (node (lf 92487031319405306755432466) (lf 66526426865689) (lf 3211615) (lf 92487031319405306755432466))) (node (node (lf 11745239183) (lf 516155) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 10805797015) (lf 58829979639883) (lf 66528306159701) (lf 119859250413626)) (node (lf 1342104577746755618) (lf 120410953392339) (lf 3424567) (lf 15704457322)) (node (lf 12685090997) (lf 50033349713947) (lf 3441003) (lf 12685090997))) (node (node (lf 5570453523) (lf 614467) (lf 59930564976683) (lf 119857237147676)) (node (lf 10805780625) (lf 6241787981) (lf 1693419988130136120) (lf 16241279043)) (node (lf 7315267629) (lf 14832804051) (lf 3178821) (lf 7315267629)) (node (lf 101167352037526) (lf 68725718605853) (lf 3342709) (lf 101167352037526))) (node (node (lf 117659959230615) (lf 56630687948871) (lf 62129722712109) (lf 16241279011)) (node (lf 1876149) (lf 12322848423588720623686) (lf 3293443) (lf 126458199326806)) (node (lf 1450033) (lf 12617996333166656897046) (lf 3162451) (lf 1450033)) (node (lf 833265998702641304) (lf 14832771233) (lf 3359103) (lf 833265998702641304))))) (node (node (node (node (lf 2617434119) (lf 33539064422427) (lf 120960776274080) (lf 3506559)) (node (lf 84628054252200188107210760) (lf 98531217821732469624815622) (lf 130307833233612) (lf 1425475)) (node (lf 10846928731713944436742) (lf 114912858267791) (lf 3482023) (lf 14362312790)) (node (lf 97318524526737) (lf 119311441649815) (lf 3424599) (lf 97318524526737))) (node (node (lf 1663131) (lf 68723570860085) (lf 1908965) (lf 9664593936)) (node (lf 1794203) (lf 14027399367) (lf 1666395641519685682) (lf 119858981978166)) (node (lf 89464347826477860678582280) (lf 14027432081) (lf 3211559) (lf 983141)) (node (lf 133053122248883) (lf 14564384969) (lf 3342691) (lf 133053122248883))) (node (node (lf 13892968591) (lf 4228325425) (lf 62129454243913) (lf 128653061865496)) (node (lf 10738679950) (lf 129207314784459) (lf 66528305913909) (lf 12483166266)) (node (lf 12550774955) (lf 133055269994707) (lf 3473723) (lf 16241328242)) (node (lf 31339772796951) (lf 121510733439179) (lf 3375473) (lf 31339772796951))) (node (node (lf 117108525703317) (lf 1679561) (lf 1630361895557480490) (lf 133051376877596)) (node (lf 10805780625) (lf 15906480331) (lf 1711436585663037532) (lf 13825253454)) (node (lf 12685025453) (lf 16443482325) (lf 3211591) (lf 12685025453)) (node (lf 3825655849) (lf 14832853197) (lf 3449251) (lf 3825655849)))) (node (node (node (lf 40133852274697) (lf 103916399648939) (lf 106994141352965631956762658) (lf 9663963152)) (node (lf 7969822190145161576584) (lf 127008023109831) (lf 62129722695729) (lf 1425509)) (node (lf 127005875314855) (lf 113813011087502) (lf 3522841) (lf 128657491050586)) (node (lf 1466419) (lf 118761685827734) (lf 3342681) (lf 1466419))) (node (node (lf 13758603405) (lf 8389107757) (lf 1612345848116297798) (lf 85772107743256)) (node (lf 51129505521691) (lf 14564335817) (lf 133605898215603) (lf 12214730806)) (node (lf 12416589993) (lf 50033618231379) (lf 3244331) (lf 128658296356966)) (node (lf 4094107701) (lf 14564270233) (lf 3457383) (lf 4094107701))) (node (node (lf 7674566190327676371080) (lf 3825606689) (lf 66528037642313) (lf 10201563160)) (node (lf 18143888220177) (lf 14698537163) (lf 134706483601589) (lf 13825065027)) (node (lf 15772115115) (lf 5973385299) (lf 3375425) (lf 15772115115)) (node (lf 101717107957927) (lf 990912328639266970) (lf 3482023) (lf 101717107957927))) (node (node (lf 30238247673875) (lf 1876173) (lf 129758144512170) (lf 12214255651)) (node (lf 811043) (lf 15906611405) (lf 14020088509751603462204) (lf 13825343566)) (node (lf 8707709976289488486540) (lf 52232775721043) (lf 3342667) (lf 8707709976289488486540)) (node (lf 66524279136281) (lf 995415378645057692) (lf 3219847) (lf 66524279136281)))) (node (node (node (lf 1171597) (lf 103366643826842) (lf 133056343867619) (lf 9664225296)) (node (lf 1270046982634954770) (lf 1646665) (lf 1657386792527724592) (lf 1425520)) (node (lf 126456052383911) (lf 62127843434513) (lf 3522845) (lf 14630748250)) (node (lf 63225878454323) (lf 66526426882121) (lf 3473755) (lf 63225878454323))) (node (node (lf 1187983) (lf 103916332548252) (lf 127008828350631) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 1663051) (lf 133605831098546) (lf 12482797626)) (node (lf 15637881001) (lf 50033618214931) (lf 3391797) (lf 15436054630)) (node (lf 12416622771) (lf 51133398278219) (lf 3342697) (lf 12416622771))) (node (node (lf 3422740499) (lf 1441185969377509408) (lf 108807751488355205353373736) (lf 10469531676)) (node (lf 10805813401) (lf 5436448843) (lf 66528305946681) (lf 15435874371)) (node (lf 4094009387) (lf 7852499029) (lf 3506497) (lf 4094009387)) (node (lf 828762948696850582) (lf 1810525) (lf 3424627) (lf 828762948696850582))) (node (node (lf 14429659287) (lf 47834058006599) (lf 1941613) (lf 14630469667)) (node (lf 1876137) (lf 44535523139655) (lf 3195139) (lf 119861129461846)) (node (lf 96768768688270) (lf 48934106488855) (lf 3457359) (lf 96768768688270)) (node (lf 8120639529) (lf 1576312102422495310) (lf 3441021) (lf 8120639529)))) (node (node (node (lf 1269903) (lf 4094124085) (lf 860261) (lf 9664503824)) (node (lf 12550643867) (lf 5973352521) (lf 64329148555315) (lf 102266795671606)) (node (lf 7046766631) (lf 14027448525) (lf 3260709) (lf 917605)) (node (lf 102816619602099) (lf 66526426767385) (lf 3318163) (lf 102816619602099))) (node (node (lf 13892722831) (lf 516151) (lf 127558852591782) (lf 119856968712216)) (node (lf 10805797007) (lf 12175256455500821782594) (lf 66528306159669) (lf 12483076154)) (node (lf 1342130966025822242) (lf 133605092925651) (lf 3522871) (lf 15704490090)) (node (lf 16443187381) (lf 12765570287955625001034) (lf 3457387) (lf 16443187381))) (node (node (lf 15944596496403) (lf 680003) (lf 58830516477995) (lf 15369207836)) (node (lf 1319065) (lf 7315529805) (lf 1693419987324829752) (lf 983107)) (node (lf 7315365933) (lf 16443416787) (lf 3195205) (lf 7315365933)) (node (lf 100617260679318) (lf 68725718556701) (lf 3252619) (lf 100617260679318))) (node (node (lf 1253401) (lf 47834057990151) (lf 68727060930637) (lf 983075)) (node (lf 125356406571176) (lf 12322848423588720623630) (lf 3326211) (lf 128657222615126)) (node (lf 7583703085) (lf 12617996333166656798742) (lf 3195219) (lf 7583703085)) (node (lf 101717040857256) (lf 1810593) (lf 3383707) (lf 101717040857256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18423a6c3430715 0x984217474f830a 0x12b41c6475184b6 0x3bc21844ad83b6) (w 0xabc139475381d2 0xc3c153830a8eab 0x1d6613a842e8eaf 0x16a23adc74f0931)) (q (w 0x1dc1c6475d8bfe 0x1d862ff854e8ebf 0xc2a3b1c0210615 0x14242ac43218642) (w 0x1d9604882168ab3 0x154c3b3c5e70bc9 0x17942f385ca8ed3 0x1db60c282568ed7))) (q (q (w 0x9ca3b7c4130871 0x8fc34143ab8756 0x1dce22284d88ee3 0x13ca3bac60709e5) (w 0x17843bbc50b0bfa 0x1dee2ff85e08ef3 0x1df628285e509b9 0x17823bfc5ff0bf9)) (q (w 0x1dcc21787818eba 0x17fc2a04783888a 0x158c2cf85208a83 0x13723c2c26501e2) (w 0x1da412b47878ef2 0x141c2d7478989ba 0x76a3c6c4350f17 0x1dfc2f0478f8256)))) (q (q (q (w 0x1de63bc87728eff 0x14e23c8c5e109b5 0x1d40ed477b8ef6 0xf323cac63d0f27) (w 0x7840ed4797859a 0x1e6e09684588f33 0x1d523cec3430799 0x171a3aac30d05c6)) (q (w 0x1e862fe879f8bfe 0x31a3d1c0230619 0x29c1e947a5804e 0xa523d4c2cf0f4f) (w 0x17123abc30f0eae 0x3c4241851d0bbe 0x17160a5817a8907 0x8523d5c1a303b5))) (q (q (w 0x88c33247ad8346 0x1ec613a837a8f5f 0x1a7a3d9c10103bd 0xc3a3dac23d047e) (w 0x4dc0ec47558eaa 0x1ee6087843f0f6f 0x1a123adc4450eb5 0xc9418647bb847a)) (q (w 0x1efe07080c88f7b 0x66c28c85ed0a65 0x1ec065419b81e2 0x1f060f581c88a67) (w 0xcfc1c683650961 0x1f1611282508f87 0x13a23e3c1bf09a1 0xe3a3e4c4c5044e))))) (q (q (q (q (w 0x16a23e5c2a7055e 0x1f3e24987cd8f3e 0x1f4626f876b0929 0x1d923e9c479088a) (w 0x15042a74765843a 0x1f5e2ef85608fab 0xf8e1f182650b36 0x3222cdc1110875)) (q (w 0x1dc35247d980ee 0x31a3edc0c500ea 0x10c34147dd8092 0x1f8628585f08fbf) (w 0x15da3f1c23d04a9 0x16842bc47e58b9e 0x14f6282853c8af3 0x1f9e2f985f50aa1))) (q (q (w 0x17fc2c847e984aa 0x1fb62fa85428fd7 0x1fbe04f80a10d79 0x9ca3f8c7eb0be1) (w 0xa3c18447f38646 0x1fce1f387f28feb 0xeaa3fbc60309e5 0x12437243a5874a)) (q (w 0xfd437b43ab8d1a 0xc7c13947f987e6 0x1a941f886a68ff7 0xfd405386f68ffb) (w 0x17fc29c47ff87e6 0x200e3b484dc9003 0x734402c8010a9d 0x20262f38586900f)))) (q (q (q (w 0x1784405c5ff0b05 0x203e2e78604901b 0x5da408c8090ae9 0x7ac38241438286) (w 0x4440ef48138d4a 0x205e2fa85f2902b 0x5da40cc045018d 0x13ec29a481b8092)) (q (w 0x3fa0cec51f033a 0x157413244fb8df6 0x14d639680fe8a3f 0x140607885010a45) (w 0x31a291c04702f5 0x10ac259481d8086 0x852410c425103f 0x86a411c217004a))) (q (q (w 0x2a406548258042 0x1140218688904f 0x20ae02180ca9053 0x52c238482d814a) (w 0x20c602480ca905f 0x15c2419c41308dd 0x17d42c948358bfe 0xc3241bc5850b27)) (q (w 0xb3c1e64839851e 0x20f6088817a9077 0xc3418582950052 0x88c335483f808e) (w 0x1d842fe4841844a 0x8c43b0c4f304aa 0x1b0c11186609087 0x211e0a4817a908b)))))) (q (q (q (q (q (w 0x212632882310d39 0x12c2425c4450865 0x5da426c4250856 0x2146023884f8292) (w 0x1732429c5a10c0d 0x11c420c48558a0e 0x5ac2384857804e 0xbac245485982c6)) (q (w 0x17fc2dc485b8852 0x175a42ec5e10b73 0x17fc2e945d78bce 0x21863f3825290bf) (w 0x2196118886389d6 0x171a433c5b90be1 0xcf4139486990be 0x1f863f085d290d7))) (q (q (w 0x178426f486d89d6 0x13ac28285f690df 0x6f410b45058bca 0x205c2f14871836e) (w 0x21ce26d84e70bc7 0x82a43ac0a9018d 0x21de12987d58faa 0x146427ac5ed09e9)) (q (w 0x137243cc0f10002 0x17d42ea487b897a 0x13741ba81ca90fb 0x142c28185e10a76) (w 0x140e27885d30baa 0xdbc0e5877b09b9 0x13c428184a706f2 0x17542fa85aa86df)))) (q (q (q (w 0x75a1bcc4a9086a 0x205c2e441d7831e 0x14ee25d84a68a07 0x174e0f481eb0c99) (w 0x152a2eac1eb0d05 0x1b406545098a12 0x105e21284168ef7 0x21fe012802708e9)) (q (w 0x2206010802308e9 0x137a1b7c4bb06dd 0x1e7c2b84883888a 0x141e28385548f3f) (w 0x21de278822310ed 0x95c283c5070b99 0x66443b4885892e 0x221e0cc84a890ef))) (q (q (w 0x72a444c0a707a9 0x16fa445c253100a 0x223e2a3888d8b9e 0x22460b1816702ed) (w 0x82a449c12902ed 0x17d42dd48958332 0x83444784628b77 0x225e2848208911f)) (q (w 0x15742bec5ed0af9 0x15aa44cc2650676 0x99415f855d0bda 0x226e25d86f48ad7) (w 0x1db23f9c3e50fe5 0x1d3c34b476d89e2 0x227e23c84ec913b 0xe3414483a304e5))))) (q (q (q (q (w 0xaa414948a18722 0xe3a451c391071a 0xf52452c3a70512 0x11e424b48a78686) (w 0x22ae2f385ac9153 0xc3a3c7c78f0229 0xf9c1e948ad851e 0x22c600f830a915f)) (q (w 0xf32459c3e704e5 0x9406348b587ce 0x12418548b782ee 0x22ee20280c89173) (w 0x9ca45ec0f90319 0x31245fc3a3074e 0x3cc10048c18806 0x23161ae82729187))) (q (q (w 0x22ca463c03f0e9d 0xe6c26e48c987ca 0x62c07981889197 0x62e278888e8313) (w 0x31a447c3070191 0x21b425348cd87fe 0x2332436c1990452 0x233e05383d50046)) (q (w 0x31a468c3050715 0x9c18548d3880a 0x5340bd48d5919a 0x1fee19187fa91af) (w 0x45246cc049061d 0x1e3c0ef48db8256 0x1ba41f9870a91bb 0x142c2f884ec91bf)))) (q (q (q (w 0x238e1f9868c91c3 0x99400084f50ab9 0x17c007800b09eb 0x33c042808700ca) (w 0x1964718688801f 0x1c52067c1c309a1 0x1a8a471c6f307e6 0x18fa472c6a707e6)) (q (w 0x77a473c63b07e6 0xfc437148e98346 0x1ba2475c7f90dca 0x1a2a476c6fb07ea) (w 0x86a477c68907ea 0x130c3c248f18346 0xfd437f48f3898a 0xfd430c48f58dda))) (q (q (w 0xfd437748f78c36 0xfc435e48f98e02 0x66434c48fb8d76 0x153c28585390396) (w 0x1a32285c4f104ae 0x18fa29cc68b07e2 0x18ca47ec63d07e2 0x13c40e5868303d2)) (q (w 0x11e41ee84ec91ff 0x1c041f887109203 0x241607080c69207 0x70c11d4907806e) (w 0x105621284149213 0x12c2485c3430719 0x1f543f1490d86ce 0x1fec16683088fab))))))) (q (q (q (q (q (q (w 0x104c349827d0d12 0x95a487c2750d22 0x3c2402c1cb100a 0x5dc44e419d833a) (w 0x68c25b491182fa 0x245621b84169227 0x180248bc4bb0f0d 0x246627983bf0b26)) (q (w 0x10fa48dc2b909e9 0xf3248ec2b1054e 0x94a48fc3d1004e 0x200c12949218462) (w 0x248e05482169007 0x1642492c77109e5 0x86a470c3bf11c2 0x11ae05483d508d6))) (q (q (w 0x52493c47908c1 0x1f5c2bd4929855a 0xa7c1a7831d04ca 0xcdc19784f4863b) (w 0xebc1d6827289eb 0x125412284f28af7 0x17fc2d085c70c0e 0xefc47085910b32)) (q (w 0x16fc2e785968b23 0xaf42dfc467077e 0x1f5e449817a8c0f 0x137a449c0271161) (w 0x322458c63303f2 0xb0419040dd81ba 0x11240c184948643 0x158c2cf852101e2)))) (q (q (q (w 0xd540d9822f04ca 0x171c2f884e709da 0x24ae0d184b28367 0x94c34c87710f76) (w 0x8b425c81b10982 0x24b6167830a8983 0x130611684c109d1 0x23c2497c21d0431)) (q (w 0x2ec3284931829e 0x139c27483dd043a 0x13cc429858a8177 0x24ce30084f290a7) (w 0x18062f985f50c01 0x24de273893589e6 0x18ca2b2c56504c9 0x17c42744939811a))) (q (q (w 0x24f620484749277 0x16ba49fc07b0719 0x111421784f3101e 0x1ec450480f8d2e) (w 0x1e431949418d22 0x250613689409287 0x122c3c181651279 0x136a49ec6910d2e)) (q (w 0x16a42ff85e10baa 0x59423a8409085e 0x9d434b848b088a 0x1a4425c83650716) (w 0x137a4a2c69304da 0x1a5c222842f0f02 0x11406547818d26 0x25263f384ec928f))))) (q (q (q (q (w 0x13ca4a5c045061d 0x203c349494d8c0a 0x1f3e3e7842e901f 0xc2c1888697088a) (w 0x22fc1c58275008a 0x1a6c4a284b10812 0x9b423b86911282 0x90c27949418d26)) (q (w 0x12e426d869d09d2 0x250414a894a8487 0x1a4445f838a9283 0x334062494584da) (w 0x253e2d0858a9297 0x2546279860109d9 0x24f24a9c3dd0ca1 0x13ca49ec26d0972))) (q (q (w 0x181424a8247848e 0x16bc2ff85cf0b8e 0x1e04222842f0b52 0x12c420486930d2e) (w 0x9f41f98477127a 0xa4c4a2868b0d36 0x1a4c34689410d12 0x17c43028242927b)) (q (w 0x16bc2ff85cf0bc2 0x11d4204842f0b52 0x1a5c245844502ca 0xfcc13684770d22) (w 0x6cc34e42438d12 0x1844073840707ae 0x124c18883170626 0x10bc2d485ff0b8e)))) (q (q (q (w 0x1a3c3368687088a 0x102434b89558726 0xe6c31982430962 0x9f423b893d072e) (w 0xa4c4a2868b0d36 0x1a4c34689410d12 0x24f606f807c8487 0xa4a121c8890485)) (q (w 0x200a4a0c38b05a2 0x33406d88490ee2 0x13d24a2c0c70baa 0xc0c22583db0006) (w 0x1364273837f06f6 0x17842f885870aee 0x18142ff85e70b9e 0x112e13e85fd0c06))) (q (q (w 0x68c22587bb09e5 0x1a240118027128a 0x1a3c336868705a2 0x12e425b82b708ee) (w 0x1a7434686930d36 0x101a225c4690962 0x15cc17e831101be 0x9c05d85f30bea)) (q (w 0xb44344827d003a 0x14e4225839b0c66 0x12e415b84770d1a 0x1a741b3836b06ca) (w 0x1a4c23484b10d36 0xd944a082d30d16 0x2ee12184690962 0x90e3b9876b0925)))))) (q (q (q (q (q (w 0x14fa1b5c0cd018d 0x72c304844b8ab6 0x8c063446989e6 0x1d6c3d0892489eb) (w 0x91427445878d36 0x172c2fb84f3092a 0x1dcc2f285e70c06 0x12e43498697088a)) (q (w 0x136a122c69d0d36 0x17ce2ea89250efe 0x1806279860109d1 0x1a123bfc2290415) (w 0x7540894945842a 0x255e20984590876 0xe344ab80f30915 0x12dc1b2869104da))) (q (q (w 0x255e05d84130962 0x11d421c82d10521 0x2566079816508b2 0x9b44ab848b0826) (w 0xe2a05dc0bb0d22 0xe4c1c549578526 0x257614a830892b7 0x12524afc0450615)) (q (w 0x16a42ff85c7118e 0x102434d8445085e 0x1a4c34b802108ea 0x231e184830b04ea) (w 0x1a444b0c1bb09a1 0x9f41c6868a92c7 0x16b426f842f0726 0x1b42ff85e70bc2)))) (q (q (q (w 0x249423485fd0c06 0x111434185d50ee2 0x194406c80b892cb 0x82c3a783dd0122) (w 0x17c42a5849509da 0x18242ff855b0b8e 0x8f411284f30bfa 0x6840d18685046a)) (q (w 0x102434d844512ca 0xbc40c789630962 0xfcc34e86930d2e 0xbac24288c70d12) (w 0x1a4413982e705de 0x17ca242c4770176 0x7622f9c4450972 0x3d42f98963822a))) (q (q (w 0x12d434d87c709a2 0x231c34483f3090a 0x1a5c17582e708ee 0x1a4405d82730d26) (w 0x76407a8114890b 0x12141e6868c8be7 0x2ec13982ef05ce 0x258425b44858d22)) (q (w 0x258620988c78962 0x2ee34880bb090a 0x121610e82251289 0x19424a2c1a30f75) (w 0x180c492409d813a 0x7bc26f85e50bce 0x1e8427949658d06 0x1eec05288c08f43))))) (q (q (q (q (w 0x17942f3860309e6 0xea431981f909be 0x18ca1c2c393070a 0x1d3c0fc85e581ce) (w 0x178424a84df12cf 0xa4c1c749698b8e 0x25b6492807b12d7 0x1d3c0d980e512a5)) (q (w 0x25a42498495053e 0x25b42fe85ff0b8e 0x1a241f98385080e 0x1a1c1a1868d12be) (w 0x1a5c222868f0cda 0x15721c2c2d50d26 0x254e13285a30bda 0x10bc18a84c30822))) (q (q (w 0x17842d884930ee6 0x162c2ff85a10b8e 0x9f4222837b0b06 0x169420887ce8b17) (w 0x158c308859f062e 0x101c132863301ce 0xe4c1cb83950736 0x1a24477827d0b16)) (q (w 0x1a741c2868b12ba 0xb5417382ef05d6 0x126c347866d0d0e 0x2ec196847708b6) (w 0x1a4c34d8697088a 0xf7406d8650870b 0x11144ae82b70b22 0x1a6c19f85390d2e)))) (q (q (q (w 0x101c23b832d0d26 0xd741a0868d0d3a 0xe1405d827306b6 0x202c4b4458b8d22) (w 0xadc470459186f6 0x1944424847507ba 0x18cc4aa80e30812 0x9f42c883970736)) (q (w 0x122c0b2858b0d12 0x1a5c22284070d3a 0x1a3419f85390d16 0x9cc1ad835d0682) (w 0x1a4c34d83850d22 0x162e23b80bb065a 0x5ac2c387ad0f75 0x1a4424584f302ca))) (q (q (w 0x173c30283250d2e 0x111418884930b9a 0x254a2c3c4770d2e 0xdec15c8411072e) (w 0x1a2413e82fd0f9e 0x17fc2c485710b0e 0x124c2e685c70b9e 0x14e4345858b0622)) (q (w 0xd341a0833f0d1a 0x1a5c222838504e6 0x1a44347866d0d0e 0xcb423b845b0936) (w 0xae6349869b0176 0x18421c2c445085d 0xadc23a458781ce 0x1646087843a8b17)))))))) (q (q (q (q (q (q (q (w 0xbbc23a802507a5 0x17361a0827305ce 0x1a322b0c56104c9 0xa4421c45cd8b9a) (w 0x11023e7c4430f5b 0x24ca3cdc4390f36 0x8342a1c5430bea 0x8401280ca92ab)) (q (w 0xe2413982e708ea 0x104c05d8691067e 0x25be0e1821692db 0x25b41d883450175) (w 0xae434884130f36 0x9b44ac848a92e3 0x104c3cd896d12e2 0x1a442e682b90d22))) (q (q (w 0x2ee15c84130176 0x1fec15cc2c312b9 0x29406245cd84e6 0x22d616388b492b3) (w 0x2a43dd496d8d1a 0x25ce2b1826492e3 0x11c24bac1f90c65 0x25de161831f0ec6)) (q (w 0x102434d81f90f01 0x25923c0c691118e 0x1e0413a839100f6 0x1a5c34d844507e6) (w 0xea4319896d0d26 0x25dc34489570726 0x1e0634882730176 0x12d43e385f309a1)))) (q (q (q (w 0x13cc3b887bb0346 0x10bc2d785cf0c0a 0xfc42e6868904fa 0x1a4c34b869b088a) (w 0x1a2c34888c70812 0x1a44139896d0f02 0x7e406882528b5f 0x10d408f84568be7)) (q (w 0x16842cc4457885e 0x1e064a287708b33 0x11b24a2c0ab07a9 0x1de434b49659282) (w 0xe8c4ab496d8d26 0x1e04407497791de 0x1a4c34d827d12f3 0xddc26f497b8d16))) (q (q (w 0x25f634185d50396 0x82409c82d108e1 0x25f40d18685044a 0x156c2f0853f0a96) (w 0x13cc2fe86090bfe 0x25e434b84450f02 0x1a2429fc18f0d26 0x1a2c34d80bb12f6)) (q (w 0x1a742588409096a 0x25ee014846c8a97 0x37c4ac497d88de 0x1dc4319895980ea) (w 0x1e0c407839b0f76 0x1a2413e897d0812 0x139a4bfc6970d26 0x9944c0c47f07b6))))) (q (q (q (q (w 0x17fc2f685f10aba 0x10441cb85fd0b46 0x1e0429f896d09e6 0x126c347866d0d0e) (w 0x1dc229fc69708b6 0x7622aec7bb12b2 0x10c40f085d50202 0x179c2f085ad09b6)) (q (w 0x16b62fe86030bfe 0x41c0ec81190401 0x167c21885290202 0x9942ff85630b52) (w 0x11fc2f0827b0506 0xe6c12284d90f06 0x249411f855d0c66 0x12dc20485ad09e6))) (q (q (w 0x1a5c222897f0a7e 0x2ec347866d0d0e 0x12e4349869b069a 0x152c2d7869d099e) (w 0x150c10542458d16 0x12d4204897884f7 0x12ac4b244cf8962 0x14a603d87708957)) (q (w 0x12ac25b8409101e 0xe341c58275099e 0x1a6c2d780bb0746 0x1a4c1c286968957) (w 0x17540fc89428a7f 0x91625582448a87 0x1e5c344827d099d 0x101a255c69307ca)))) (q (q (q (w 0x133e18883170b0e 0x181424c824709b5 0x17fc2e785c70bc2 0x111417e85710aee) (w 0x1842123c6930d2e 0xc4418b840701c2 0x1a4c13e8697048e 0xf343cb82b70d12)) (q (w 0x16bc2a584b906ce 0x1a2c122868d0d36 0x91c1b284aa848f 0x1a3434d85af0d16) (w 0xb4c1e64247848a 0x91c4ab83630957 0x91e2d782450d1a 0x1a3412382cd1111))) (q (q (w 0xf943cb4245848a 0xc2a2a5c539048f 0x11c4012802111a6 0x25dc2a583a31282) (w 0x9162d780bb048a 0x25ea2a5c27d05f9 0x9142b1c8330826 0xa3c1c542458176)) (q (w 0x15de05d85628ae3 0x200a2c3c01f0191 0x1b43d945ad83f2 0x160c2d4837d0862) (w 0x7e426f85e10bfe 0x1dc42ae86330736 0x102434d8697088a 0x1a4c19687810966)))))) (q (q (q (q (q (w 0x914348827306be 0x2ec257897c8abb 0x203c34d4583848a 0x16be349827d0b53) (w 0x173e18883250eb5 0x171c2e787a312b9 0x17f440785ff04ea 0x1a2434b84f30d36)) (q (w 0x14e4349868b0b5e 0x15742c184b30812 0x914348827306be 0x1f1a2aec5390d16) (w 0x10ac26845838856 0x1166213845889a3 0x121a245c4290915 0x10a424444878852))) (q (q (w 0x33e1b380ce8913 0x114a09fc0eb027d 0x108c2664453883e 0xa1e12d8286899b) (w 0x115215fc25d057d 0x108c2654455883e 0x41e07481068997 0x4f219dc25f0675)) (q (w 0x3a4084413d81d6 0x42612d828481d3 0x1032142c0ef081d 0x3bc208440d81de) (w 0x104602188d6881f 0x1f022d7c23d0f89 0x3b40cd45fd847e 0x66e02288d481db)))) (q (q (q (w 0x246a18ec25f0639 0x13f400045ff84ba 0x13fe27f800089fb 0x227bc4f70001) (w 0x1464078400189f2 0x146628d80f089f3 0x3c228dc51d01e1 0x14ac09340f18a42)) (q (w 0x6d629b81b4824f 0xfda132c55f04c9 0x182427943f78b3a 0x6d62fa81b489e7) (w 0x49a286c5e70a19 0x168428a41278bce 0x143e2ad850e8a2b 0x168a28bc55b0a2d))) (q (q (w 0x17b4292451d8bda 0x14962f6852c8a43 0x13da295c5ef0afd 0x17bc28c44f78bde) (w 0x9962f782648a33 0x146a000c5df0001 0x177c2b0451b8bbe 0x14de2cf85688a5b)) (q (w 0x25ca27ec59f09f9 0x1534289455b8b3e 0x14c62a685308a27 0xa1227fc54d09fd) (w 0x984206428584c2 0x103e130840e881b 0x1032142c41d0509 0x1074207440d883a))))) (q (q (q (q (w 0x10662128418881f 0x215a067c42b019d 0xd042ae454d804a 0x1a441228273067e) (w 0xd1429488dc8abb 0xf4a2afc7810ee2 0x157c1f382c712e2 0xe542ad456184da)) (q (w 0x15fe1bd8569872e 0x1fdc20788090b4a 0x1a1c347869b101e 0xb54196845b0936) (w 0x9f4122855d0ac2 0x14e434585cd0d12 0x157413686930d22 0xc7c161895e8b3b))) (q (q (w 0x1d6a2cfc3f30d12 0x11b22d0c311064e 0x17fa165c4af0596 0xefc1e086510126) (w 0x19b434783d707da 0x138c27281b28b47 0x168c20380cd04a6 0x150c26f84db06aa)) (q (w 0x9d413c8281071e 0xb2c2598409101e 0xcb433686870d1e 0x164c3bb844505aa) (w 0x1d9c27985591266 0x253442a85a10fee 0x1a4c34b859f0ac2 0xe4c1d488b08367)))) (q (q (q (w 0x177e13a83088b47 0x1a2420482c3101e 0x168c16581b30966 0x168422287f70ece) (w 0x1a4c34b894d10aa 0x17520d9c59f0ac2 0x160c26d8543095a 0x1d9c2d181b30972)) (q (w 0x1a5c34d84450fee 0x158413686930d3a 0x1574122859f0176 0x16a20d9c68d0b3a) (w 0x23bc163846d0812 0x1a2c2e6846d121e 0x15840d98343058e 0x9b412280bb0d22))) (q (q (w 0x18ca0d9c5770aba 0xaf42a542cb81be 0x124c23c869c895b 0x1a6c0d98695088a) (w 0x164c2b9454b8d2e 0x158604a877e8abb 0x1254274824b09b5 0x1ddc42a88170bc2)) (q (w 0x23fa2bbc94d1266 0x136c34185eb0896 0x1b42a1807b00ee 0x11e42bb85390f86) (w 0x63c25c8781088a 0x12c434e86970d36 0x9cc3498415096e 0x16760d986950d22))))))) (q (q (q (q (q (q (w 0x1a4c4a688550a95 0x17943a7454b8622 0x21544b484950736 0x152c4a68777080e) (w 0x1a6c3c08479088a 0x14e4259869d0d2e 0xcfc1ad835f0d16 0x1a4c20a859d06ba)) (q (w 0x1a4413981b30d2a 0xd041f2891e8a97 0x152e34882730a96 0x24822cec22304a5) (w 0xa7c3c2459f83f2 0x16a60fc82568b47 0x153a067c0cf1045 0x1d941e045e78eee))) (q (q (w 0x24cc2f8859309d6 0x1e8424b45ed8eee 0x81e10384648bdf 0x7722fac0450619) (w 0x7842ea85430202 0xa7c14c84df0866 0x60c28083450aca 0x130c249849502fe)) (q (w 0x171c2f0878b098a 0x1a3c3bb894d0aee 0x180e222866d0d0e 0xc7c02282c50615) (w 0x157c30183f30d12 0x1a5c34d88c708f2 0x1054348868d0d3a 0x9b40d986950d26)))) (q (q (q (w 0xf4a2afc54b05aa 0x25c43bb46038592 0x16841e988ef0b8e 0x18161f382e3063e) (w 0x3c2304c9710c05 0x12542b4817f0306 0x15dc2e38969098a 0x19b4343868f0eee)) (q (w 0x1dfe160895c8ecb 0x253c203839306f5 0x23bc13e87750eca 0x1814304877f0d12) (w 0xcb41a184450d16 0x231c34b869b08f2 0xb542af83e70d3a 0x1054348854b04da))) (q (q (w 0x152e0d986950d26 0xc0a2afc09b016d 0xd7448646059022 0x12cc1af84b68eff) (w 0x1e5e41b83c486bf 0x25323d1c5710d11 0x1a5434b8927111a 0xcfc48f868c8f67)) (q (w 0x1f0634488ef07e6 0x1f0e1a0833f0a71 0xaf42768867124d 0x1dfc34688490812) (w 0x11e41eb83e507d6 0x26c10b47c58d3a 0x12e4274821d1092 0x1e043dd85f9096a))))) (q (q (q (q (w 0x11e449387b3111a 0x1f1e34b86950d3a 0x1e0425c84430aed 0x10241af84b10f5a) (w 0x1a7423c869b0f8e 0x1a72408c6970d2a 0x10ea42bc5290f66 0x15dc341844303aa)) (q (w 0x12e40c7806d08d2 0x215c204835f0962 0x20441c685290a86 0x1a6c48f868d057a) (w 0x1a243e2869d08f2 0x152c34882730d2e 0x2d242bc1b30d2a 0x86c32880db0036))) (q (q (w 0xf141df809107ba 0x1ecc2e087bb0b32 0x1a5c20484af124e 0x1e6a433c32d0d2a) (w 0x1a3415e88670522 0x1a441a0833f06c2 0x1a5c34487c50d3a 0x22260d986950a96)) (q (w 0x1a341d182bd1021 0x1f14444891f10ae 0x152c0d986950d12 0x204634b869104e6) (w 0x12d427687811269 0xf5c1f583671092 0x4e424243678d3a 0x16e440b846309d2)))) (q (q (q (w 0x125a42bc5c70b92 0xc4419288898e9e 0x10dc06081de9163 0x22c420383090616) (w 0x12e43e382b710ae 0x1dc425b84b50812 0x1a5434e84790f02 0xadc4af48578d2e)) (q (w 0x1ddc2e388b111a7 0x235634b869d08f2 0x114446bc22f0a01 0x169c25c857709d2) (w 0x102414284b10982 0x153c24d866d0d1e 0x1f1a260c7770be2 0x101c06684c111aa))) (q (q (w 0x215c3bb85c71162 0x11e41b3869b085a 0xd9e34a869d0d2e 0x12c420488d30f8d) (w 0xd961b3840106ca 0xc2c20280a5018d 0xd7c0228867056e 0xd7434e87810f76)) (q (w 0xd941a0868d06c2 0x13a426a825286cf 0xaec09c8765090a 0x1024257886708c6) (w 0x17c42a7869708f2 0x1a544a6888d0eee 0x212412a42bb819a 0x39c07184c18e9e)))))) (q (q (q (q (q (w 0x9d41bd839b0c66 0x101c06682bb0f36 0x153c2e388091162 0x1a2c1b387770fee) (w 0xcfc1ad83610d1a 0xd94196834106ba 0x1a44139854b1022 0x1a5434e84790d36)) (q (w 0x1f0215dc6970366 0xd9634a86890f8a 0xd8c1f285710a71 0x1d9641d853886cf) (w 0xd9c3b283a30ae1 0x1a5c15d87c306ca 0x1a44139854b0366 0x13b43f883c28577))) (q (q (w 0xd9611483dd012a 0x102417e82750f35 0x1a443ba87b30af2 0x1144227878486cf) (w 0x1f0642a84968ecb 0x212425a832d11c1 0xaec1eb83ed019e 0x9d4204879a819f)) (q (w 0x20d42dc82fd08c2 0xc9c3a784970b8e 0x141c12c47c38622 0x21240fc8317092e) (w 0x36c31986110e9e 0x101c06680df01c2 0x1a4415e80cf0f86 0x11e43dd869b0f02)))) (q (q (q (w 0x1a542a582bb0d2e 0xb944af40cf8366 0x11441c47c5863e 0x1f1442b83450f8f) (w 0x6cc0678689063e 0xec415d826d0a96 0x16e42048460819f 0x13b419685f1118e)) (q (w 0xf5c1f6884911c2 0x22123e2c26d0d22 0x18443a781f9062e 0x33407180e50c66) (w 0x15643a782549023 0xf7427685fb01c2 0x33440886511092 0x11e43e187c5080e))) (q (q (w 0x1a4415e86970d36 0x6cc34a82bb0a96 0x21244a847c3819e 0x25423e2c3d707da) (w 0x2046328884907ba 0x7e441cc5e704ad 0x394319874f10af 0x1a6c408886781c6)) (q (w 0x11e43e28407019a 0x1f0c344831f0d2e 0x6cc34a82bb019e 0x1f0e20487ce819f) (w 0x2d405c81c100d1 0x14a42c388c080d3 0x208a05ac403068a 0x2d425a84d10386))))) (q (q (q (q (w 0xaec13687bb0f02 0x13a205ac0cf0762 0x8c44a841c18a06 0x224c10c47c587ba) (w 0x89423186850272 0x231c2768409043a 0x9d41bd832d076e 0xadc15e86890612)) (q (w 0xcb43d847cf8d22 0x204620488c70f36 0x205c4a787cf124e 0x1a2c49987750b76) (w 0x1f3e34b84790d22 0x9b4017c02f00d1 0x2641d483f90806 0x10043e286510f9e))) (q (q (w 0xe4c15d826d0a96 0x1a5434b8479019e 0x10fa05ac0b50366 0x9d422180cf8202) (w 0x1f3e09d87848f8b 0x254205ac0b50d39 0x221634a869708f2 0x11823ccc18f0f31)) (q (w 0xf9c30448d38b76 0x17be23c85ee8c13 0xc9c34b874f0d3a 0x18240d986950622) (w 0x235615d80b50d1a 0xa1418a82bf08c1 0x14042d3856f0aca 0xf7c26a817f0926)))) (q (q (q (w 0x13a412a81f703e6 0x1944424892109da 0x11e433686870d1e 0x23cc27448ff8d3a) (w 0x125c242818302fe 0x118423182f70272 0x1a2420484af04ee 0xdec13a83090f36)) (q (w 0x1a3c34883cd065a 0x11e434d866d0d0e 0x20443d942778d2e 0x1a2c3488277056e) (w 0x171c49988170b76 0x1a743ba894f0eee 0x38c47f42778d2a 0xe6c2038633019a))) (q (q (w 0x153c2e382770726 0x24cc3bb85bb102e 0x152c216849b0d16 0x18241f382d504da) (w 0x1a6c15d80b50d1a 0x6cc34a869711aa 0x894051868484ef 0x204649082530ca2)) (q (w 0x7e440880d10139 0x204620487b2813b 0xd0c1e688c7056e 0x6cc348869d04ee) (w 0x1a3430483e704da 0x1f1a05ac2bb016a 0x14e41f98689063e 0xd0c47741b38d1a))))))))) (q (q (q (q (q (q (q (q (w 0xf9c171831f079a 0x23bc160895e84ef 0xd0c16483cc8583 0xf9c13b82c10593) (w 0x152c15d80b50366 0xd41408300816b 0xf0c19c85fe8367 0xefa13bc3f30782)) (q (w 0x9d417e42818aba 0xb0603a808c8577 0x136c0f081f90c66 0x17dc3bb87670ee2) (w 0xffc42484eb0be2 0xda41b1869d07ae 0x1a7434c84bb07d6 0x111405a869104e6))) (q (q (w 0x25da19cc6930d2e 0x9cc1ae83390336 0x156412943398d22 0x15763f883c08a97) (w 0xce634d83fb0671 0xe022ffc5290eed 0x1e6c062827500da 0xf0425180910812)) (q (w 0xe32304c691066a 0x217c304868b0bfe 0x13ac2f8880b0fd6 0x12ec1eb83ff1092) (w 0x1a7405a86990d36 0x1a341f5835d06c6 0xce4348827307ca 0x14e41f987a28bff)))) (q (q (q (w 0x11dc4be47a38d1a 0x128c273840911ab 0x16543f585d70be2 0x1e8c2ff45958782) (w 0xf941ae83630672 0x15ca19cc69104e6 0x11e425682bd11a6 0x1a244be86950816)) (q (w 0xaf447043638d1a 0x157427544ad88f2 0x18222aec229012a 0x17c440587eb10be) (w 0x18263f283028bff 0x234e2fd855904b1 0x13ac2b084a10781 0x124c3cf82fc8943))) (q (q (w 0x21f40c784a68ac3 0x15822f6c9330bda 0x11dc24581650b16 0x105c222827d12fa) (w 0x158634486970d26 0x1e6c2d282750afd 0x253c2518409081a 0x10b4499877510fa)) (q (w 0x8c42ff84ea8aff 0x162e34d84bb07ba 0x17fe3dd809b120d 0x1ddc2bf85f11301) (w 0x15842c586510bfe 0x1a1c34786910656 0x12ec19a845b0d2e 0x1a6c05a86990d3a))))) (q (q (q (q (w 0x21543ad45618622 0x162c27586930bf2 0x12ec34b83dd0462 0x26c40c479f8d36) (w 0x2da479c7bb11c3 0x7e410e863300ce 0x11b205bc25704aa 0x139c15b840908ee)) (q (w 0x217c40b83bf0946 0x23fe2a785510fd6 0x2dc112809b0d09 0xb042ea40b784aa) (w 0x238434285af03c2 0x2dc06a863300ce 0x101c19286110d3a 0x194447985e711e6))) (q (q (w 0x1584192874f0f3e 0x1a4413984070622 0x1a6434e86970672 0xb2a033c69b016a) (w 0x23fc3a7825903f2 0x194442483dd01c2 0x12ec03380cd01b6 0x1a6434d83350d3a)) (q (w 0x13aa033c697016a 0x12ec1ee82310fd2 0xcb40488594816f 0x1ddc294838d018a) (w 0xf7411884eb0be2 0xedc15d838a8583 0x121427442bb865a 0x25f423b848b02ca)))) (q (q (q (w 0x129c251818f0812 0x1d9426d42cb8d3a 0x150c116822f08fe 0xaec1c684eb09ce) (w 0x21f42bc82cb065a 0x24cc3ba85e10be2 0xb0432885ff0eee 0x1a1c34786890656)) (q (w 0x1a44139834d0cda 0x1a6434e84bb0d2e 0xce42038311016a 0x14a4447838e8577) (w 0xd3606980b68583 0x11d4242c1650915 0x105c2cac46d0ac3 0x17561c58571060a))) (q (q (w 0x7842a181f91271 0x8742af8684911f 0x223c2f382510b5e 0xd3432885d506c2) (w 0xc94308874f0582 0x1a4413984070576 0x19c34586970672 0x1a6c05a86990d3a)) (q (w 0xf7447f82588577 0x21243a781f9065a 0x384319838d0ca2 0x12ec06f852901b6) (w 0x18ca1a6c0cd0d3a 0x17ec07385590b3e 0x8c405b84eb0e9e 0x2de06684bb07ba)))))) (q (q (q (q (q (w 0xd3405b88670ca1 0x1a2c34e82bb019a 0x2d434c869b00ce 0x1e6c34940678d2e) (w 0x1a4c2c586508577 0x1a6419583630bfe 0x1a7434b83b1016a 0x1e7c328434d8622)) (q (w 0x1a641a6832511e6 0xd36188869d016a 0x22c41b0c7ad0d25 0x15dc2e38443088a) (w 0x1a5c345834d0eee 0x2d434c869d0976 0xdc195434d8d36 0xb0629482c10192))) (q (q (w 0x1a241b1c2bd06cd 0x171c22288b10d26 0xd3416087770aee 0x106419c84070622) (w 0x2d434c84bb090e 0x1a5c34e84790d36 0x13ba160c0670d2a 0x1d3c12c83dd0fce)) (q (w 0x3840fc86511092 0x1a7406f863301b6 0x12ec23c82c1019a 0x1a6c03386950d3a) (w 0x19e34b80b50d32 0x236a160c1f9122d 0x1a0c0ed81df0f36 0x1cc13a818f0812)))) (q (q (q (w 0xdec25384a300da 0x1784405885f06fa 0x1a740fc84bb09ba 0xeb431983930d36) (w 0x19c1d1868b066a 0x2d434c869104e6 0x8c428284dc80cf 0x13621a6c4bb07ba)) (q (w 0xf4a1b3c4a30f86 0x13d64b884ef89ea 0x1a2c2a9839b0ef9 0xf44424833d04b2) (w 0x25c40fc80db0976 0x18cc066874f0d3a 0x1a6427a80e101be 0xce43488273016a))) (q (q (w 0x217449344f58d2e 0x141625d840b0ee6 0x19c34684f50d35 0x157e05483d289eb) (w 0x1a522c5c5e70139 0x13a423b847908da 0x1a741e580a11092 0x9d413e82ba8143)) (q (w 0x2841e942bb8d22 0x102415d82fd056e 0x15e448f832d0946 0x1fdc3ba85f10bae) (w 0x12ec34b86890eee 0x286188869b0d3a 0x1ecc3cd840b0d25 0xaee18286950832))))) (q (q (q (q (w 0xaea182c1a903b1 0x1a6434882b7059a 0x13d434e80a10f4e 0xce420380b50d32) (w 0x247a050c0670d1a 0x259c42142bb867a 0x153c06d86511242 0x33434b869b0eee)) (q (w 0x1a5423c86008797 0x1a2c1e580a08b3f 0x1a44139869d0576 0x13d4033868d0672) (w 0xf442c5869c8143 0x2841ad83ad0c66 0x9cc033868d09ea 0x19e34d83390d22))) (q (q (w 0x102c18582d10d29 0x1d7442a853f0b9e 0x11426d85e10bd2 0x1a7413a85430976) (w 0x1a4c222838b071a 0x1a2434b85390f46 0x1f62050c68d07e6 0x9c18743ad81be)) (q (w 0x11406380c90712 0x36c05b86508797 0x1a5c050869d0796 0x1a3429c83f30d12) (w 0x29c06340a189e2 0x24b21e5c045016f 0xf2e02283cb080a 0x28415d84f591de)))) (q (q (q (w 0x20ec47740a18d32 0x2841d1835b0a72 0x1a4413980b500ce 0x1572033c69b0672) (w 0x11fc3c240a187ba 0x10643cd42bb8902 0x14fe11885ac8673 0x124a2a1c7a10925)) (q (w 0xcd4345455d88f2 0x165616685948b5b 0x12861ee80950941 0x95c2e7c5070931) (w 0x8c43f489008bab 0x173c12a45e989e2 0x1d3c2d486328b9f 0x16a607280cd01c6))) (q (q (w 0xd9a2ffc18f042d 0x25b43fb85d70ece 0x180634880fe86cf 0xa1a3bec2bd1231) (w 0xcb41df4005800a 0x1e7e09c8832850f 0x114424c812109b5 0x1e9e23c84e68f47)) (q (w 0x3243d6c01f0189 0x1f661a4838a8f87 0xbf23f4c077071d 0x11b2002c2ff000a) (w 0x1e41c742ff8826 0xb7416c82fc9067 0x217601183d29077 0x13a2433c2d307a5))))))) (q (q (q (q (q (q (w 0x3c4240849702b6 0x169420684a5035a 0x1e8c26c844f0ab6 0x1d9c2eb84bb122e) (w 0x215449988170fee 0x17419d47a3929a 0x217c447c4a50946 0x236e1a1891e9163)) (q (w 0x238617082d908c1 0x9122dbc5010b6d 0x23ce348896104d2 0x3123d3c4bb0f4d) (w 0x2ac43348ff8152 0x594133848a9203 0x104c17f84750176 0x9d4221876e8177))) (q (q (w 0x1104155843a921b 0x69e0dc81a68557 0x86248cc21b0432 0x24960a7891b813e) (w 0x22d2496c54f04ad 0x13aa49cc26d068e 0x19441148941926a 0x1a6c25d83d707d2)) (q (w 0x250c1a384aa9287 0x1a6449c806704d2 0x168420344ab8d3a 0xd9c2bf83930d26) (w 0x1a5c06d894d10aa 0x1a3c348806705aa 0x1a6c25d82f50d0e 0x1a2c346833508b6)))) (q (q (q (w 0x175c40b82ca86cf 0xd9c13387f71266 0x1a3419a869d0976 0xd9e328869b0d16) (w 0xcd434e84bb0142 0x28634d868b0d1a 0x129c1e0820509d5 0x24cc2eb8593102e)) (q (w 0x2841eb82058fee 0x1a2c255868d066a 0x1a6c34e86990976 0x11e411284e88143) (w 0x1a6c34c84bb0d2e 0x28434a8933102e 0xdea050c6850d3a 0xd444b684d9121a))) (q (q (w 0x13ac23f83e3072a 0xa5c343868f09d2 0x1a4a255c697016a 0x15fe13e84430872) (w 0x20ec2498275121e 0x1a3c27083e30626 0x2d414b82690d0e 0x7dc2d744e18762)) (q (w 0x123c26d490d8306 0x14040f982511287 0x120423f83df0aca 0x1a3c27484eb0956) (w 0x2d414b866d0d0e 0x135424a44ab8d2e 0x1594280817f0b5e 0xaec27684e107c2))))) (q (q (q (q (w 0x243425584c50986 0x205c2bc8855044a 0x25342ac88090ece 0x13cc3fb89330eea) (w 0x19b4343868f0d2e 0x2d414b868b0d36 0x9d42bf44ab8762 0x238441d84930812)) (q (w 0x2bc3f144e18626 0x140409d817f041a 0xd5c27083e30aca 0x894486888509d2) (w 0x215434b84790f92 0x14242dd88170af2 0x24cc3ba894d0ab2 0x1a3c255869509e6))) (q (q (w 0x1a2c34d866d0d0e 0x2841d880b5052e 0x203a255c6850d3a 0x1f8a270c69304fa) (w 0x231a2bfc2250bce 0xadc143483b865a 0x1402143c0bb11e6 0x1f2424a81530236)) (q (w 0x169c4be84770916 0x1114204840f0866 0xa1c34984e104fa 0x1a6c336868f08b6) (w 0x126c342868b0d3a 0x1a3405080b504ce 0x164c3fb88ab0956 0x253442a8933102e)))) (q (q (q (w 0x81c1e1411b8d2e 0x1a5444282bd08f2 0x1a34342869d0236 0x24cc2dd85930956) (w 0xd14479411b8d2e 0x1a6c22d840f09c2 0x1694134849b0d16 0x1a1c34783d90ab6)) (q (w 0x1a3434e811b07b6 0x28405a82970956 0x119409d80f0840f 0x1a5415e84790f92) (w 0x1a6c336890d040e 0x16ec27985590d0a 0x156c34b8933102e 0xf6c343868f07b2))) (q (q (w 0x12ac346869d0236 0x28605080b5052e 0xdea08dc4091075 0x11141b0420784fa) (w 0x106423c85770886 0xd8634c84bb0d2a 0x17b41eb83dd06cd 0xd8449c868d066a)) (q (w 0x28434582f500ce 0x1a7434c84bb0d2e 0x25d448b43618d36 0x10ce1c983af06cf) (w 0x1e8c15b837105f9 0x128c1968331079a 0x10e423c847f0812 0x1d6c3a78693092e)))))) (q (q (q (q (q (w 0xc4419482b1054e 0x1a2c33686870d1e 0x1dd42bc87f70bae 0x1a6c25d894d10aa) (w 0x19443a788428663 0x38e06680e301ce 0x101a160c39b0581 0x18cc07184330662)) (q (w 0xcc634d868b0582 0xf5c1f4884909d5 0x1a5c49988170662 0x1a6c34e86990976) (w 0xca4444433186c2 0x1a54267840708f2 0xcd42f682cb07ae 0x18cc07183310d1a))) (q (q (w 0xd8413384330582 0x1a7434d86990976 0x1fdc2eb80a10d16 0x253442a8933102e) (w 0x21242f940e38d2e 0x34c26042c18ca2 0x1792165c6110ca2 0xa12165c2cb0582)) (q (w 0xaf427c87b30a3a 0xa1c2768695045e 0x131426186930576 0x137c3c3844508a2) (w 0xe4c1d7863303f2 0x1a6c33686870d1e 0x164c3fb87670d3a 0x126c34b8933102e)))) (q (q (q (w 0x1a52143c0b5052e 0x204421c433188f2 0x111415b86930ede 0x7e404e84df07a6) (w 0xebc15482b30c66 0x27605a86970726 0x1a4c24b876f0661 0xac4153875b0e9e)) (q (w 0xcc605a83110652 0x156c128817f01e1 0xf642728451098a 0xa1c26f878707b6) (w 0x274319868d03f2 0x1a3c2038393075e 0x1a7434d866d0d0e 0x1fdc3b384f30ab2))) (q (q (w 0x27605a82970d2e 0xaec0fb818304a1 0x13b427584c50986 0x1df408d8926850f) (w 0x46e49985bb057a 0x1a3408d89250d29 0xa1c10e884907d2 0x1a1c347869107ae)) (q (w 0x156434e869b0cda 0x1a5c499881709e6 0x2d414b82690142 0x16a416540a181c6) (w 0xcc4050809d0597 0x156434e869b01c6 0x1a5c4a6885509e6 0x12ec19a85ec813b))))) (q (q (q (q (w 0x2ec1e389608143 0xac420340bb8d22 0x11fc24940e38566 0xbac20343618626) (w 0x18cc20483a908da 0xf4c196858b0946 0x175c25d82c7116a 0x102425143718fee)) (q (w 0xe2c349832d0872 0xc4419482a70eb6 0x19c45f80e3080e 0x175c42a82cb06e2) (w 0x13cc3fb894d0ab2 0x12ec04e86910d2e 0xdc634d869d0d32 0xd9e1c983a906cd))) (q (q (w 0x14dc1e982b70009 0xc4434280f10146 0x8b42228451089e 0x101c1128849045e) (w 0x11e416584e90aee 0x205c2bc83670d2e 0x13cc49987750ab2 0x19b434783710d2a)) (q (w 0x1a6425d809d06da 0x2502002c69b0d3a 0x141eb83e91092 0x1a6c34e86990976) (w 0xef41db8276800b 0x113c25180350666 0x1264204830105fa 0x18443a7846d04ea)))) (q (q (q (w 0xc9c17582e30fb2 0x1a64336868f04da 0x1f6201ac3110d1a 0x1a5213bc269054e) (w 0x168401a869306c6 0x101c188827700ce 0x164c2bc88550596 0x25341b385590bae)) (q (w 0x13cc3fb89330eea 0x1a6425d809d0d2e 0x14346869b0d3a 0x9a414687d8806b) (w 0xd8c20b897c86c7 0x212423b83ed00ce 0x1e9c27584e70d2a 0x1a5c4998367102e))) (q (q (w 0x12ec002803507ae 0x27434e869b0d32 0xd63d08330800b 0xcc620385e70595) (w 0x1a7434d8697006a 0x27400280b5074e 0xa34204880e806b 0xd0c3a688c704ea)) (q (w 0xe9c134869b0d22 0x24943424371816a 0x1a54143821d044a 0x24cc08d8559102e) (w 0x1a1c347869109e6 0xfbc1eb82970cda 0xdc4346826704d2 0xd405a869b0d2e)))))))) (q (q (q (q (q (q (q (w 0x1634e809d000a 0x128a01ac1a31045 0xd1c48f409d881a 0xdc60d181d88237) (w 0x12121dec1390411 0xf1e236847505de 0x10ce28d852f027d 0x10ea236c0a710cd)) (q (w 0x6dc0d444858226 0x94a255c1df03ba 0x8943f144c1844a 0x13e4292813c899f) (w 0x1fdc2eb84a2827b 0x139609f820c89c3 0x14de134826d00cd 0x214c103c335040d))) (q (q (w 0x16864a982848b17 0x10ba2f2c1a3042d 0x158a2f6c4090f16 0x254c20745f388ee) (w 0x1d6e1a284b08e9f 0x13e23bec1a312c5 0x177a3c3c40f0a3a 0x8a425047a1856e)) (q (w 0xdec3d083be8943 0x10e23d1c80b0fd6 0x26406347b3851e 0x9a414487d89023) (w 0xb3444983d28fb3 0x210e25d84ea9077 0x14022b3c2650acd 0x10c2433c17f0306)))) (q (q (q (w 0x1e8a226c44d0206 0x4540ee47a3866a 0x23ce15b830a9113 0x132a49cc2d10615) (w 0x249a2edc55b0bb6 0xb0c1844951857e 0xae613382b892a7 0x1a44139833f0489)) (q (w 0x25663d2830e848b 0x17d24b1c893018d 0x12e425a49658512 0xb9617288c492cf) (w 0x28605082050d09 0x222a102c18f0965 0xd6c1a448c58332 0x10e4159879a92d3))) (q (q (w 0x25c64a785d88567 0xf124b9c33506f9 0xc3415b828f0b5a 0xdec34545ad8616) (w 0x16b413a828f0772 0xee62cc894f061a 0xdea1d2c3a50fd1 0x1e9c34a45ad866a)) (q (w 0x19c3d182c30be2 0xc2c14782a90d16 0x1a4429b87fb0f7a 0xec34d83930d2e) (w 0xe4c34d84bb12da 0x1a4429b87fb080e 0x1e8e002868901ca 0x2d4154803b0f79))))) (q (q (q (q (w 0x101c34e87a30d32 0x39434885370ff6 0x1e8e34680050d12 0x12ec4b683b90ee9) (w 0x1ef415480b50d32 0x1434485370ff6 0xee61c9869b0d22 0xee23f4c4bb1005)) (q (w 0x1a7434687a30076 0x1a4429b87fb080e 0xee6002868901ca 0x1ef419082a900cd) (w 0x1fec20383b90076 0x1a2407286910a6e 0x17c41434321800a 0x1e8e3bb854f0773))) (q (q (w 0x11fc271831d12d9 0x126424a8287077e 0x153c2e385f10b32 0x11143bb877502fa) (w 0xab415b869300aa 0x1a3c3de830b0516 0x14dc3fd866d0d0e 0x12c34880050d12)) (q (w 0xec14b869b0d2e 0xfb41f480670d1a 0x1a24072832107ae 0xe02025c69d000a) (w 0x1a6a02ac3bf106e 0xb0c20c40e586ce 0xab6133879b0612 0xab413a88530b59)))) (q (q (q (w 0x7e43c442ad8936 0xab42bd863301aa 0xe4c4b680e50d16 0x1434485370ff6) (w 0xab634d84bb0d22 0xcd434d84bb0141 0xfb403387d90d16 0x126c156840707ae)) (q (w 0x1434485370ff6 0x1a3444e86110d22 0x18cc06a88568143 0x1fec2fa42ad875e) (w 0x1434486910a6e 0x10241a288c6863b 0xc7413a828b101e 0x28434c80b512ca))) (q (q (w 0x1434485370ff6 0x1a7434d804b0d22 0xc762f385a88143 0x28634d86970142) (w 0xe4c1a887b10d15 0xb741f180e50872 0x125c3d38693080e 0x110c222844f0b52)) (q (w 0x153c2e385f1129e 0x10643bb87750aee 0x1a1c347849b0976 0x1434485370ff6) (w 0x11e434d80ad0d22 0x1a6a072c6970d2a 0xc7420342ad855a 0x39434c80b5055a)))))) (q (q (q (q (q (w 0x2841d883e91076 0x184434b889d0d36 0x1a2429b87fb0096 0x12e34e8691000a) (w 0x194434683dd1281 0x1a6c25d804b1092 0x167c34b40a18d3a 0x19c145841681cb)) (q (w 0xb341f38309078e 0x12ec05080e51076 0x1fec24d869b1092 0x1a4400286890a6e) (w 0x203a050c04b0d3a 0x2ec2ca8409121e 0x18cc2f382c08177 0x1a6405a804b075e))) (q (q (w 0xcc2072c69b0142 0x1a2429b87fb07de 0x2d41338691000a 0x1a6c34b80a10d32) (w 0x1d32156c0e50096 0x2ec41d42898512 0x99c34885370ff6 0xab4144868b0d36)) (q (w 0x28434c80b501ca 0x101a050c0050d12 0x13cc1eb85590596 0x1fec07280a1110a) (w 0x1a4400286890a6e 0x212434d86970d3a 0xe6c34d40058096 0x2861ad891e8097)))) (q (q (q (w 0xaea05dc0750191 0xf02072c4c50986 0x104c3cd4289812a 0x6e409480fe855b) (w 0x86c0bd81771122 0x1dc43da81490432 0x1a0c3ef81768253 0x1f7c09442c182fa)) (q (w 0x53423841298d56 0xc7601b88108597 0x11dc23c84710d59 0xcc60fc86b28643) (w 0x11d21b3c14b0435 0x1ff449943c18826 0x133c068863500ee 0x13b42fd88170ab2))) (q (q (w 0x210435783dd0642 0x194c35387b50d6a 0x9401380a70d3e 0x1ad21f1c0a50132) (w 0x94160459f87ba 0x16a611484ec8583 0x184c3df82c107c5 0x114415d42c18fbe)) (q (w 0x252426743e3889e 0x94013869f0642 0xb043578185014a 0x8c405386a70b3e) (w 0xc8604c86530d6a 0xc8404c80d30ca5 0x11fc27642c18582 0x53c10d432187c2))))) (q (q (q (q (w 0x13fc0ca869f0b3f 0x20c0da800b031e 0x126426983e300c6 0xe7c1ce8565092e) (w 0x22a43568321001e 0x1b4354866f0d42 0x154c2868551102e 0x7e412c855510aa)) (q (w 0x61406f86350d66 0x33407086130d5e 0x36c32986b50462 0x1f7c16080cb018e) (w 0x1a9c2f484f28017 0xc2c49c82cf0d5a 0x4a400583170d46 0x7e40c282590ab2))) (q (q (w 0x184c32986350462 0x37c35a86b30d5e 0x334070840501b6 0x2e3ef82c1018e) (w 0x94a007c5071151 0x9ca041c1f3045a 0x3fa094c3ed07d6 0x12ec25142c18d56)) (q (w 0x1f5c08b817a8643 0x3b2283c14d022f 0x36c063405d80ba 0xc322d6c09b0a1b) (w 0x202c43745e78092 0x9f430282068bd3 0xcd43cb82068c0b 0x14c0988928840f)))) (q (q (q (w 0x1040bc466d809e 0xbfc20985608cdf 0x1a9e0cc84a48ac3 0x222a354c8690925) (w 0x8ea3c4c4f103d2 0x1e5e0b381b98372 0x86a3d8c2230f11 0x1f660bd87bd83aa)) (q (w 0x20123fec0a50195 0x52410c480583d2 0x20de4038256901f 0x12dc25881bb0349) (w 0x214e01281169077 0x94a42bc02502f5 0x6ec25b4807900e 0x12da0ddc3430962))) (q (q (w 0x6ee1a181bb034a 0x2012434c1491231 0x3c267480589e2 0x10c2994885830a) (w 0x243e08881dc9117 0x201e27885d3100d 0xc2c1478029022d 0x7a441b430d861a)) (q (w 0x24a602289589233 0x10e4220812d0225 0x88c06987e29283 0x25b606a876c92b3) (w 0x11024bac2ef0915 0x6a40ed4977851e 0x12ac08a80f50256 0x25ee20584a292f3))))))) (q (q (q (w 0x4224bfc47708e1 0x129a084c25b0ace 0x6640e4456790fa 0x109c3d987189303) (w 0x5b40154983884a 0xd741e9402b82ca 0x25164a28985868e 0x13a21b7c19906dd)) (q (w 0x89c10445e38bc6 0x1c5a113c2410322 0x1ec2120c7130976 0x5bc07f47b18332) (w 0x261e23c84e882df 0x34c44284750e1d 0x5ec32e88fb086e 0x9c04c80a5052a))) (q (w 0x187438b8929004a 0xc4419283231206 0xfc41d580c711d6 0x31c44985390ff2) (w 0x23ac3fc83f10756 0x52b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1787965338231652358),(2,11677712446),(5,1490998),(7,11843372707404541722672),(21,1067464173972308110),(23,66498742421617752537251992),(26,133603280773303),(37,95663485018137),(42,232760536037201907819716591638),(46,282280555164959807612756787240),(50,119860593279071),(51,13691846830),(52,66498742218954119836795020),(65,11806479223652149010464),(78,111838699131638170830815314),(80,120960977674453),(90,16309092526),(91,14698152078),(93,100616052613262),(103,127558852591655),(110,84122707042446),(113,128107870232736),(114,20771641895413477735266988153133924386),(116,1324114368224616454),(118,282280554095039643588122443794),(120,14905419600110310195234),(131,1324087979945549830),(132,247614002861602096447494873094),(139,1035927981598785678),(141,1089992070801309908),(147,127243279689435022388150280),(148,125359158263965),(158,30225285546889652440727586),(159,163834346438699),(161,96768768712846),(183,584376614251204040031496110220),(196,11879694480),(197,267427390867306544109615136794),(205,14832763087),(206,2312442300355490579888528234397714),(211,133053592027315),(217,100949106390483070995275783),(218,126034796609696959604080660),(220,103915862720668),(221,8966135553749580988598),(224,1661896989761962044),(235,828762947891413043),(258,134156727894067),(259,2332732148481149351820365128089626),(275,11585118260682304167978),(288,1089990964712218714),(289,299616552525281457371286798416),(290,8966176083946465984686),(291,1058466323251216591),(306,14499591248083033849922),(315,8929206035155875668169),(317,3468267142023601340442),(320,12359741918334014865482),(322,194621209362531),(323,4237577169922119083631047376055497164075794466),(324,104575551798932480008347677),(330,981902377249136727),(341,127008761258150),(342,8966176092744169619654),(345,1040456873416532166),(348,8671005660219488985293),(349,20771479616325677961960456857401491490),(351,1486237360290627659),(352,819754099772031030),(356,1094495670428688589),(357,129758144315567),(370,1026942225236975816),(383,1094504467595583690),(386,8929061902373466046630),(390,7933036814229268979854),(398,10738704529),(400,13651153631026661310546),(408,100059383775257),(412,8929278100997123145926),(413,12470404365078758055954),(422,37783396492986990253768733),(431,133605831123122),(432,13577366650333038239821),(433,8929264583050610270409),(434,37782916783065480691146781),(435,1058448728716075162),(437,10335928353),(439,309521584070567438007828676663),(440,1094477526137757862),(444,34760417784597621097512998),(450,13208413754460270772294),(466,1026938926232289433),(469,119856364732494),(470,14429659278),(476,4594389093098609053895618868417870948171481122),(478,11585325427914766245938),(480,1094503917571096746),(483,129207784677578),(485,1794255),(497,20771641885508748347590385332159676450),(507,1765463286772056142),(518,194620672491619),(519,194621209395299),(520,15772016806),(522,15705358563),(523,16242229475),(524,16242262243),(537,32040223802813787805122594),(549,3547447),(550,13208413748962376736809),(553,13282160193960348811304),(554,13282196222757367775272),(555,7302553858654636807934968194465862),(556,15638003880),(564,3468267139824309649430),(565,8670992152169519997106),(566,15772385499),(577,2515288693821595256373964144181282),(578,8560329705972183711912),(579,15906717900),(580,15906717868),(581,15906472108),(592,63145348290970495287153816260730904605),(597,1089973376687325334),(598,2535581007247571375893920432644156),(608,11806479191216354689056),(613,13724918087124272185396),(614,13724936101522781667380),(615,1441220604195110944),(616,16443408564),(624,4280162592940142247998),(626,777516413555769102302796152858),(631,120960977207450),(633,28991799358),(634,120410885963871),(635,1769950939722170374),(636,14315123789751604543522),(637,963869287847886934),(638,1823994135250616326),(639,1842008533760098310),(640,15089887040847405711394),(641,3121521),(642,309521584070648513799190675530),(643,1058472368484507790),(644,3547451),(645,4908773955931540738810859256807446),(646,10537353358),(647,3547417),(649,3350811),(650,3514653),(651,3547421),(652,14499591230488700059682),(653,14647165183078376472610),(654,3187043),(655,14315123807345938333762),(656,3186983),(657,113811198918822),(658,3186987),(660,118209178165311),(661,3219795),(662,14647165200672710262850),(664,3350827),(665,118209782169742),(666,98967590600828),(667,1745070),(668,119861130149983),(669,13651153631026661179442),(670,3449143),(671,309521584107429387212148678681),(672,3383611),(673,4169450606599028211774),(677,1950092727538876448),(678,1090000867498418331),(684,3547457),(685,14942313105852063088706),(686,13577366650333239771216),(687,120960977551547),(688,1094503917571113162),(689,133606502392039),(690,15052993570294320398402),(691,1878064824006098994),(692,122408203798455938494070850),(693,247615211787421711076870914114),(696,1040450275608510671),(699,309521584107542002496432750654),(700,3514703),(701,125358889861273),(702,3187027),(703,4612109390881181007904),(705,16443408569),(707,10738688150),(709,284757342343890301735884415038),(712,1044962122311065769),(713,3416411),(714,1058470171944542412),(716,3514715),(717,1044962122311065775),(718,11806195462790361382941),(719,129205167079578),(720,282281160255261593010564563010),(721,16617155289764583561958767352223170594),(724,14020088505352482938909),(726,12550643854),(727,1441220604195176496),(731,13318999609771288756258),(732,3383659),(733,3416427),(735,264948790558054204299589271594),(738,1058448728514674830),(742,71032878431571747421151432),(743,34155991687202664849211424),(745,10201014327),(746,34155991687202664580775968),(747,3449203),(749,2434178864865468816033824912195636),(751,114363102478407),(753,1697925786780926012),(754,1094478076094898330),(755,114363102445743),(756,1544801199621603384),(758,1914154643182379078),(759,37783101309054662612598832),(761,133606435250285),(762,13960339654),(766,1396182408629731366),(767,103366643630131),(768,98967724851368),(769,120960977576090),(770,2332732148481149351820365128089614),(771,264948790558054204299589312554),(772,15680155844453767626766),(822,62871485144761566481203340),(823,932341891634348177),(851,13651113095330338922551),(852,1670897591410032720),(934,1094495120471548102),(935,282282369181081207639739269186),(936,196819561537603),(937,196819561537571),(938,8412692695292820635790),(939,1035945575932575886),(940,1612398074985767010),(941,9003105606939157643476),(942,3383655),(943,118761685926041),(944,423372453860212768),(945,114363102478507),(946,20106865608529699711243525526577840162),(947,3449209),(948,3088705),(949,3088753),(950,11806425166162566578193),(951,1094503917638443206),(952,12215238719),(953,13872496542763753201752),(954,28723363902),(955,27716730942),(956,36574286196931022201487422),(957,10335928343),(958,73450729886136926427529384),(959,133605831188693),(960,133602676686911),(961,36574286196931022469922886),(962,2028448957264014187371642338213922),(963,282282369181081190045405478946),(964,28714202072861757489225750),(965,3481959),(966,1914086473058533414),(967,8486326530506415726742),(968,1855549574715605048),(969,101167352135833),(970,7896035226496384286744),(971,103915862761628),(972,100615380738099),(973,1040456873416392902),(974,1094495670428688586),(975,1094504467595583531),(976,114363101438023),(977,170161290326065380217912093907499444830242),(978,13624410254),(979,114852565094406983399596124),(980,14765744335),(981,1094477526137757846),(982,10738647183),(983,85769423659067),(984,284754923200816826941062717462),(985,1044962122311327951),(986,12483739711),(987,1049439330438029478),(988,1040440377856114857),(989,12483674175),(990,6899906535768877908119),(991,10067517582),(992,1914091971287842864),(993,1310870),(994,127000640020519),(995,127008023118031),(996,14020088512500382261301),(997,118211527385238),(998,3023207),(999,145657470096019569166547312004427082432546),(1000,36574175493949131160223792),(1001,309521583996834513706558095408),(1002,18740564079055466381180954),(1003,96218677321870),(1004,56524034363538295227605134),(1005,720660613042978870),(1006,113811198836890),(1007,12214984758),(1008,3121523),(1009,1441184870067208224),(1010,3481935),(1011,3121473),(1012,309521584070535899066608844832),(1013,3383643),(1014,3416379),(1015,86322065391674),(1016,3121499),(1017,1026942225773895887),(1018,1040449725382910154),(1019,28186492990),(1020,119861129502799),(1021,125358554357967),(1022,12550586510),(1023,117658146824271),(1024,3383607),(1025,36574286084318489246892064),(1026,28714017582901922745229334),(1027,45942686296976130216034326),(1028,3449175),(1029,3383639),(1030,3088727),(1031,103366643802266),(1032,10738704526),(1033,117659958689849),(1034,1040432131183337622),(1035,3416445),(1036,13892845722),(1037,113811266068650),(1038,11745362074),(1039,133606032556210),(1040,16309330098),(1041,12617998514),(1042,102816283836559),(1043,120409073827982),(1044,1171534),(1045,11745312918),(1046,12550791318),(1047,1062978718233223343),(1048,113811198787734),(1049,972895730301067417),(1050,3383631),(1051,18740416487087378012569622),(1052,423372453591777312),(1053,1094498968359354550),(1054,1040432130981970062),(1055,7896143326083057901743),(1056,10469482555),(1057,14020088512500852293692),(1058,1035930179346415677),(1059,102816082608270),(1060,11678220349),(1061,13208413754460270542886),(1062,16309330130),(1063,102816149790862),(1064,113812004274351),(1065,1035927981598662798),(1066,3481969),(1067,96218408771726),(1068,129206173802669),(1069,15906513068),(1070,120960977158287),(1071,3383667),(1072,1715905546915610656),(1073,37783211921947516931080224),(1074,37783211921947516662448157),(1075,15089945614031377539106),(1076,1089973926376104090),(1077,8412701704141611303112),(1078,309520072913279406173699104797),(1079,1855549573910167608),(1080,102816753819802),(1081,37783396497499936804012088),(1082,120409073909902),(1083,284754923200821343185275166746),(1084,247607957051759260403119570950),(1085,13872496542212319518776),(1086,3416435),(1087,15772434587),(1088,15772434575),(1089,13872496541113814548536),(1090,37783101309046964621672465),(1091,13651108582383788974135),(1092,8486331036854822174870),(1093,118209782341786),(1094,3481963),(1095,916177787583101432530488442964),(1096,103915594293390),(1097,13960339611),(1098,94904919870141509616984090),(1099,15975159623998677336106),(1100,2028463815567242959403672777801746),(1101,927808051544481870),(1102,11678122033),(1103,14020088508102268911676),(1104,8412683686994054316182),(1105,1035946125889749142),(1106,118211393167510),(1107,1094495120404332698),(1108,13577366650333239574576),(1109,3449191),(1110,1040449725315760270),(1111,120410282213530),(1112,1022640630961644136171813126228),(1113,1026942225773920456),(1114,129207314825421),(1115,96768768606350),(1116,114363102478511),(1117,14026981518),(1118,99517681959056),(1119,125358889951436),(1120,14563885206),(1121,101716906582168),(1122,284744949599716521992184397846),(1123,1094500068944937170),(1124,125359158419656),(1125,13872496542762007986201),(1126,14832320654),(1127,14832853202),(1128,7969961829225159319755),(1129,1715904447135481888),(1130,15772434541),(1131,123617277192007761833295906),(1132,113813011087535),(1133,133605428519127),(1134,1035928531555958934),(1135,125908712800351),(1136,1630361895557636173),(1137,119860592836703),(1138,981897980679020598),(1139,981897978665754648),(1140,1094477526070509718),(1141,119861130412127),(1142,125908444364895),(1143,117661570023519),(1144,1094477526070542490),(1145,114363101986891),(1146,1053959974374162527),(1147,963883579619401744),(1148,117661569515615),(1150,981902376712265752),(1151,120409073909910),(1152,129207382007995),(1154,10335953038),(1155,1261713),(1156,134702859387036),(1157,1094495120471548054),(1158,11806479223655571611689),(1159,1040432681274695830),(1160,93468153200689),(1161,1094498968359362743),(1162,133056142303399),(1163,37783396492988639521259576),(1164,18740379562068535241023510),(1165,103366643761309),(1166,127007620407462),(1167,14765744338),(1168,11806479191216153165853),(1169,120409141239986),(1170,129205234262173),(1171,13356005721448725102666),(1173,1099011914909311159),(1174,1855517135095595040),(1175,102815746965565),(1176,1094503914618151066),(1177,27918057534),(1178,25569247294),(1179,4612208495364099768382),(1180,129206576603278),(1181,1855551773738893372),(1182,117659959304343),(1183,118761685926071),(1184,1040455772025569454),(1185,113643491678320666631143473),(1186,8929210537655118815386),(1187,13892796566),(1188,1445724207111176252),(1189,10335993889),(1190,28454928446),(1191,3514711),(1192,7343049354730934353507200694599756),(1193,1058460275534569670),(1194,3468267142023601274906),(1195,8486475169637500305608),(1196,1441184319573041169),(1197,118211594469465),(1198,8486466158589753508040),(1199,13960339658),(1200,8966176092744169717970),(1201,114363102134414),(1202,118211460325577),(1203,133604757094517),(1204,133055538471123),(1205,8486475169637231820950),(1206,11806425166162566520849),(1207,1103484725191131290),(1208,3039575),(1209,103367400751576146292432918),(1210,15906611372),(1211,1040455773166624934),(1212,8929260061856581927062),(1213,13651113095330943262802),(1214,15839617250),(1215,129206173646957),(1216,93695994050526330485137446),(1217,125908511481958),(1218,8929210537655722918042),(1219,14020088509751939129404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404632,get4 s2404632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fa440189670e25 0x1c5c38a82310736 0x1c5247dc3f109e2 0xd141f888fb03f2) (w 0x1f40ea883f04d2 0x9c01480cb02f6 0x14e43fc83ab0616 0x36c32e80cd11d6)) (q (w 0xa5406f88fd07e2 0x95c3b4888280fb 0xeae27881f90736 0x1f614a840500f9) (w 0x17e049805f0161 0x11d2049c40b0949 0xc02058c46f05ce 0xc5c24c429584fa))) (q (q (w 0xb1e16388ae85cf 0x14e6112889709e5 0x86a3fcc72501fd 0x7c0bb48978152) (w 0x23ee0528218915f 0xd2247ec8af0431 0x227a1aec3c906ba 0x8c406983dd11a6)) (q (w 0x178e2f184da91a7 0x160a481c479088a 0xa422c1c4b306be 0x104c21d49298556) (w 0x26260de821492cf 0x262e097812b02e9 0x5060a088910431 0x2a4c6c0df0189)))) (q (q (q (w 0x1f7c063498f847e 0x8fc4c680750112 0x26260db89888113 0x2636097812b02e5) (w 0x1d44c8c0df0191 0x2656021898f1327 0x26544cbc0a50f75 0x63445740898112)) (q (w 0x224070820101f2 0x4ac00f80c9004a 0x1eea4cac07b0f76 0x7c012899502f6) (w 0xa124cac7bb1116 0x266e28089998b4e 0x1ed24cec2bd05f9 0x6f41094995932a))) (q (q (w 0x7f64c681fd036e 0xefc13a86090b2d 0x26360a489948c13 0x7f23efc23f0fbd) (w 0x263405280430a66 0x86a0fec089132a 0x1dc44ca81cf014a 0x36c11d498d83fa)) (q (w 0x3140db820101e6 0x2240ef89950422 0x8460fe877100f6 0x8624cfc5370691) (w 0x84447d49a18152 0x129a108c995131a 0x84065498d90be 0x1dc410889a380f6))))) (q (q (q (q (w 0x7f64ca80a503fa 0x84627882810605 0x1cea140c89b0de1 0x12ec314489b8976) (w 0x8410c49958c5a 0x229a4d2c0a5018e 0x1f7c06349a78046 0x26a611f82c08fbf)) (q (w 0xfba3efc0a50fbd 0x9ca1f7c26704d2 0x168a4d5c3270652 0x56c09081af05ba) (w 0x125427484e70926 0x262c010817882b7 0x12522d1c12f0256 0xaf41e149ad888a))) (q (q (w 0x26c605183d0935f 0xc2a2a1c4790a85 0x8e24d9c3250082 0x253211bc23701f2) (w 0x15211cc40b0f1a 0xe6c31b478d866a 0xac422c49b58d96 0x9a4136832a936f)) (q (w 0x1f863f084e89373 0xc324ddc02102e9 0x26ec0bc430d808e 0x25cc4b884a89377) (w 0x2942994971866a 0x26fe021884e937b 0x1f24e0c23f0d49 0xfec0cd407d86da)))) (q (q (q (w 0x25ce1f889728337 0x9da2a6c4250a99 0x21344634277855e 0x176e21185da918f) (w 0x1ec22c5c3f30b15 0xfcc30347b181a2 0xaee21082ba8c0f 0x152103c3f3040d)) (q (w 0x107c1f1405587e2 0x39621080e487c7 0x24622bfc23d0afd 0x8f429c4919847e) (w 0x18161fa86048a73 0x1e32469c18511a5 0x88c3b0478d87e2 0xd7c26884b29387))) (q (q (w 0x26ce16689b289a3 0x1dea4e2c8650d99 0x102c218477b8066 0x272623d8784938f) (w 0x2408349cb88fa 0x1bd413e8736939b 0x22be01288ae939f 0x274621d82ab08b1)) (q (w 0x9f422285e906fd 0x11143a549d389e2 0x10c40849d58e6e 0x22de02188b693af) (w 0x41a4ecc0750189 0x16dc22a49db8a4e 0x16de00c804e88ab 0x122a4eec03d0f7d)))))) (q (q (q (q (q (w 0x1d1a058c46f0162 0x3fa4efc733088a 0x24a422049e18e52 0x24a616887568883) (w 0x278e38184bb0e0d 0x76a4f2c2bd08cd 0x1e40ed49e783fa 0x27ae19a84a293d3)) (q (w 0x1cb24f6c39d0211 0x27be39487250976 0x109407f49f181fe 0x27d60cf80fe93e7) (w 0x27de31483170de1 0x27e63a284bb0e81 0x136a0abc1570279 0xd0c25849fb888a))) (q (q (w 0x27fe118889e93fb 0x140e44f85031151 0x86c10c823313e9 0x280e1cd89729403) (w 0x11ba502c4770929 0x2742503c0b102d2 0x4440ec41338266 0x77408789f49413)) (q (w 0x24d44214a0b83b6 0xf8c1cb84d8926b 0x1ec4874a0d8576 0x1f863f084a4941f) (w 0x26264c4898b13e5 0x284611281990fc1 0x20da4b7c96f1255 0x6142e7483789e2)))) (q (q (q (w 0x173e27880d30462 0x8c4509c5d310c5 0x285e0218632942b 0x239c1e483890196) (w 0x66c31d83f50c7a 0x28560668a149433 0x269410e80d31425 0x12ec4368637142a)) (q (w 0x241c30584f10c9a 0x28641c7807b0c6a 0xcb41e483430c96 0x22fc32783e90c5e) (w 0x18f432188e707ce 0xf5c0cd863b07ea 0x21b60cd88e7119e 0x12467c71d01fd))) (q (q (w 0x4e40ba4a138f76 0x260611e8980942b 0x119250cc71901fd 0xabc3a64a1b856e) (w 0x8f44a642af854e 0x9ee11e827a943b 0x23f4237817d1409 0x12042744a058296)) (q (w 0x12cc2d384b90a02 0x82250fc409081e 0x122a510c23d027e 0x120424a42f185e2) (w 0x8400b816e9447 0x28962d7873e82df 0x20e24a4c9490b5d 0x68c25a483983d6))))) (q (q (q (q (w 0x230e07c88c2944f 0x28a603a80490191 0x1e1e25d84c50f0d 0x235a515c0cd116d) (w 0x281c4df48d7845a 0x101c1eb87a2945b 0x954188829f019a 0x13cc42a85590932)) (q (w 0x1d3a3d1c393129a 0x12ec261829f08fe 0x215426d8499092a 0x9442a985550ece) (w 0xd4c14f82ba8e9f 0x215427584e90932 0x28be2a88555102e 0x28a43ed87ff0dc5))) (q (q (w 0x28bc12a80cd0fff 0x7e426b81f30c7a 0x1d3c0f581f71026 0x19d437c86d10f46) (w 0x1da412844d78e0a 0x12043c3474f89be 0x1d9c42a8773092a 0x1da622285530aaa)) (q (w 0x25343c388551445 0x3343ff84450ef2 0x7e431e876904aa 0x1d3c0f581f71026) (w 0x111433a86f909ae 0x23f226bc7010e0a 0x89435d814b140e 0x102426b874f843a)))) (q (q (q (w 0x135e34587070dfe 0x17ac2ac8a2b04a5 0x19d437c878709b6 0x22da3b4c7070e0a) (w 0x39e0fc863d01ce 0x1a2c0c2861b0ed2 0x11140be817f0306 0x135e26b87010e0a)) (q (w 0x102426b874f0e0d 0x28b226bc68b0dfe 0x24ac4f147698296 0x1da434547a38972) (w 0x8f4511c6bb0fff 0x135e20486ff09ae 0x87435d80cd1349 0x1c1c12885af04ae))) (q (q (w 0x82c04887da9453 0x33425c84b3031e 0x28ae11284cf09d2 0x28ac35d80750f55) (w 0x7ac40981f90c7a 0x142440b8a2903c2 0x12542e885c90ab2 0x101a514c7070e0a)) (q (w 0x334517c3d70726 0x1d9c12984ed09be 0x24cc3fb8559102e 0x14241de4a3189e6) (w 0xec2fd83bd82ee 0xc4c16e86e3113e 0x17ac01d83bc9467 0xa7c18a88830dc6))))))) (q (q (q (q (q (q (w 0x3c40c78a330ab6 0x12e426284c30966 0x178c33a86f90da2 0x11e422286bb044a) (w 0x38401e88748077 0xef6518885111d6 0x87443ac14911f9 0x1114188803b077a)) (q (w 0xf40bb403b88f2 0x824518c139077b 0x4044dd4a33844a 0x1e8c35285fd146b) (w 0x12cc0c78a330d76 0x14243b384db0972 0x124c2e885cb0896 0x1c1c23c84450076))) (q (q (w 0x5fc0c1861b01ce 0x1114514817d030a 0xee38384790e0a 0x102c38184090d16) (w 0x4e450d4a3789ae 0x10602081770616 0xd1250dc8670bb9 0x28dc3804a398156)) (q (w 0x28e651c8216946f 0xd7c51c81c309a1 0x270449581a31226 0x28dc489c23d0d76) (w 0x102426b840b0e06 0x28de0fb84da89af 0x8240a981390161 0x5340584a399442)))) (q (q (q (w 0x24340f9850102a6 0x102433a86f90b5e 0x135c20685a70dfe 0x13a251dc7050e02) (w 0x1c1420484bb11aa 0x287c2288a36947b 0x12cc26884b90356 0x28e40c78a3d0e06)) (q (w 0x154c2a088170ece 0x1be451d854f0aa2 0x14c437f84090cea 0x1c0426b840d0b4e) (w 0x1a2c35d82250e0a 0x287e37f84090ffe 0x2c23edc0990fb5 0x8240d2813901f2))) (q (q (w 0x196a058c4b3031e 0x95410e8231124a 0x7cc4a187c8946f 0x5fc0c188670f0e) (w 0x19d437c87010e0a 0x287c26b840d0b4e 0x154c3b38551102e 0x10243ff86fe9287)) (q (w 0x1a923ffc9430d76 0x89c21d818f0f6e 0x13ec284810d1472 0x136c09c81450bd6) (w 0x102423b848f08de 0x169c29886ff0dfa 0x1c0434584d7081a 0x644352410d8356))))) (q (q (q (q (w 0x110c284859b1472 0x4343e485e30bf6 0x5fc433878703e6 0x19d437c8701121a) (w 0x14c437f86fd0812 0x287c3ff8705044a 0x1a2c26b840d0b4e 0x14c608889ba821b)) (q (w 0x1bfc204810d1445 0x1e1e24d8304821b 0x16823dbc7db0cb5 0xa8416e83570976) (w 0x22a444f84e9092a 0x12ec4cc45a188f2 0x16843e484e910ce 0x1b44112870108f2))) (q (q (w 0x205c26b86750df2 0x1c142aa88550aa2 0x168438047db821a 0x205c26b86f90da2) (w 0x1c142aa88550aa2 0x13144cd47ff821a 0x60c27489438976 0x1c044ccc47902fe)) (q (w 0x135c33a86f90ffe 0x4343828551102e 0x1fbc2ff84a68fff 0xb742b283d906a2) (w 0x169c14287a70976 0x125422784510a02 0x1592253c4791152 0x136c16c8353089e)))) (q (q (q (w 0x1e9c25d846509ba 0x169c47e82850272 0x5f412588670d16 0x196c3808479094e) (w 0x8741168231045e 0x1c143ed86bb0ffe 0x217c40b876710aa 0x15442a985550b72)) (q (w 0x19d437c86d10a9e 0x28aa2ffc10d09ae 0x16844f185d10a12 0x102437c86d109d2) (w 0x7ac23c822509ae 0x43438281f90c7a 0x1a2a2d0c5ff0b5e 0x215424a84430b36))) (q (q (w 0x204c2d087db8bf2 0x135c37e84090b5e 0x168608684790bfe 0xa140c888670b4d) (w 0x1a9440989810bfa 0x112c4dd81010222 0x1a2c38289990bf6 0x1be438085a102fa)) (q (w 0x43426b86fd0cea 0x13a22d0c6bb044a 0x94440987a30fb6 0x1c1426b86fd0812) (w 0x43423c85ff0b42 0x73403689dc8b4f 0x110c21d81010f47 0x14c435288130bc6)))))) (q (q (q (q (q (w 0x186c4a185fb0896 0x60c0bf89990d16 0x11e42d3817d030a 0x102433a86f90e02) (w 0x43438284d70dfa 0x250c2288a288b4f 0x102433a86f913c6 0x135c2d3822f0e0a)) (q (w 0xe823edc10d08f2 0x1a942c781cd0102 0x10ec2cd85010202 0xd4c221844f08a2) (w 0x1be412684dd09b6 0x135c37e84090cea 0x166c08881328103 0x1d9c04041338a62))) (q (q (w 0x1b4425384e70b96 0x1c1410186750df2 0x95c38087db08f2 0x102437e81331026) (w 0x8b411782310cb6 0x4342d085a7043a 0x217c40085ff09ae 0x9cc14588ea8103)) (q (w 0x101c1f583ed07d2 0xc4422183930872 0x1d9c454849509ba 0x2042fc85f710aa) (w 0x1f6c23c87050eee 0x204c12b80cd0e02 0x1bec20486fd0266 0x4342d382310cb6)))) (q (q (q (w 0x28ba040c5ff09ae 0x137427382038622 0x171c2f085f11152 0x204c12b80cd0102) (w 0x1bf420487db0266 0x11e426b85ff0e0a 0x206345810d0e02 0x2040be88750d15)) (q (w 0x2062d085a7043a 0x72c290800701d1 0x20438340078bfa 0x2704099868a8103) (w 0x20426b86fd0812 0x12544f181c08103 0x1d3c4be84771452 0x1c1409986fd088a))) (q (q (w 0xf5c1e686f681d3 0x1e9c19683bb056e 0x217c40b897b124e 0x171c2e485770b72) (w 0xec24a870313c6 0x20407486ff08f2 0x1c1409986fd088a 0x2c44f1403b8e0e)) (q (w 0x89a058c6bb0972 0xd4c15d846f0272 0x1374227845108ee 0x2c426d84e909d6) (w 0x154c2a088170ece 0x1aec128854f0aa2 0x19d436887690e9e 0x1d92074c7050d4a))))) (q (q (q (q (w 0x1f2424a813b0986 0x215423188e109d2 0x15442aa85b9102e 0x8942d789490a9e) (w 0x113c2b5410d88f2 0xed416c84c305f2 0x227c27488a9092a 0x1ddc40b8855124e)) (q (w 0x153c2a885550b72 0x246a0e0c47904a2 0xb662dc84630272 0x4f623c813d08c5) (w 0x112c0e4818f1045 0x10ec080813d0b86 0x110c22284510dfa 0x196c16c85c7092a))) (q (q (w 0x8741168231045e 0x11e408686bb0382 0x1be436880e90dfe 0x1c1435280810cea) (w 0xee01d88130e0e 0x1254074c4d509d1 0x8be06d89a4827b 0xbe626d84e30929)) (q (w 0x87411882d90cb5 0x11e407481c085b3 0xee01d868a81d3 0x148a1d0c0470b89) (w 0xd441f143bb829a 0x210c1f5c4e909b6 0x15442a988170ece 0x65c0ec81e104a2)))) (q (q (q (w 0x278c25184a5031e 0x1b4420981110e06 0x1c1c11280810cea 0xbec2f386e283b3) (w 0x18f217dc2750622 0x7e40ee83ed80ea 0x17442ac825103c2 0x10c408082fb0932)) (q (w 0x76437e8445070a 0x1d7404082250eee 0x766383870510be 0x23ac196818f08d5) (w 0x278c1d084a3094a 0x20420981110e06 0x23a406185c48743 0x68c21883670202))) (q (q (w 0xe8437e8417088a 0x217c3ae80810eee 0x1bfc0ec86bb0e0a 0x278c35340c38d16) (w 0xbec24c41d98e06 0x104c37e8445070a 0x16bc2aa885503b2 0x2043bb87051026)) (q (w 0x1a9442f875d0076 0xfac27543a18e0e 0x15442a988170ece 0x64c10a821d04a2) (w 0x278c25184a5031e 0x20433a86d10e06 0x8bc32d42158e0e 0x94410e8231045f)))))))) (q (q (q (q (q (q (q (w 0x12642e8855907d7 0x1bf4222838505f6 0x2043bb82150826 0x1c140a5885f0eba) (w 0xe8435d88130e0e 0x1a2c06186a50076 0x2262061c6ff0076 0x208a10ac3b306a2)) (q (w 0xd460d18255043a 0x4340e082d90d75 0x20433a86f90da2 0x243a086c70508f2) (w 0x7e431e868b00ea 0x1c1408681e11026 0xec061845b082a 0xf7c3db40c38e0e))) (q (q (w 0x126414f84d8821b 0x140408683e30aca 0x210c27482e10902 0x1b44209870313c6) (w 0x43638386750df2 0xa1c14b82d112b9 0xae42bd840707ae 0x19d437d86f90da2)) (q (w 0xd4c3b941c18e0a 0xc5414380e50576 0x125418881c10dc6 0x43437e84450932) (w 0x24340fc81f30c7a 0x1be4368870503d6 0x17842e3803b0cea 0x133c06682250be2)))) (q (q (q (w 0x1c1c061854f0b5e 0x334126810c8383 0x7e431e81f703e6 0x204c3838a37038a) (w 0x153c01d870507d6 0x30c2f885e10b8e 0x1bfc0e086bb0e0e 0x7e41f687aa821b)) (q (w 0x1c1412881e11026 0x30c01d854f082e 0xa7c12682f8853f 0x171c38284450bc2) (w 0x204a126c6fd0186 0x105c126825706a2 0x1c1c0e086bb021a 0x1bfc061854f0076))) (q (q (w 0x8c411786ba8077 0x1254074821d044a 0x1be4368870708f2 0x30c2f885c70102) (w 0xef201dc03b0e0a 0x123c3c840c38296 0x204c0ec8a1110be 0x1c0c38380810d4a)) (q (w 0x178a074c70513c6 0x39c383870511aa 0x4cc37e8445021b 0x1a2c0be89e301d2) (w 0x1c1401d81850c36 0x31a0e0c707044a 0x33404881d9807a 0x13e40c78006845f))))) (q (q (q (q (w 0x136c25c84c50966 0x1e7a003c7670a7a 0x8bc274820d08ee 0x15142fb82530162) (w 0x19d437c80070aa6 0x1c1c35d82250d16 0x17f2003c6a5085a 0x12cc2a2818f0a7a)) (q (w 0x1aec11284b90162 0x1e8a058c6a50e0e 0x2c427485fb0896 0x110c247843b0202) (w 0x4cc3528813000e 0x186c345818302fe 0x894382803b030a 0x1e35d81c10e0e))) (q (q (w 0x9361c289cd0861 0x148451085470f16 0x146c27c818f0a5e 0x111425c84c50966) (w 0x936222824c853f 0x1be40e2829f0219 0x5fc0be80810cea 0x61430d868b0306)) (q (w 0x70438382250076 0x43638284450dfe 0x832058ca350161 0x142409c8253045e) (w 0x11dc2f5846f0ab2 0x204c05885e309b6 0x1c37e8445021a 0x186c345817d0382)))) (q (q (q (w 0x1c1437f803b030a 0x1e38386bb044a 0x28cc076805909c9 0x148412685b30a12) (w 0x5f428d84f90a5e 0x8940c2861b0d16 0xec0bf81830e0a 0x16637c86750102)) (q (w 0x8bc0808a150419 0x14243ae82530862 0x136c2f585e10ab2 0x5f40408059098a) (w 0xec0c2861b0d16 0x39c3828445044a 0x14c437e84170936 0x186c345817d038a))) (q (q (w 0x1aec382803b030a 0x124a02cc0070e0e 0x394143856505ba 0x1314261829b10ce) (w 0x1d9c1c284db09be 0x21543c58559102e 0x287427989330fee 0x2c622282250306)) (q (w 0xbec14d80e50925 0x1d9c42a83851106 0x153c2a985550eba 0x111404086750da2) (w 0x40433786e281cf 0x2041c2843104f2 0x142427240ed888a 0x5f407280ed0b66)))))) (q (q (q (q (q (w 0x5fc262851b0a5e 0x60c0738253045e 0x20438280b1044a 0x186c36886f90cea) (w 0x3b601d868b030a 0x10c4080803d02f1 0x220a086c4450102 0x178427684930406)) (q (w 0x16ac3ae88170b8e 0x94c06680ed021a 0x1a2c0c1817d01ce 0x111411281850c36) (w 0x3a420986fd0162 0x16440980070dfe 0xec38287070d76 0x1b4437c86750102))) (q (q (w 0x17843ae810c8163 0x1bf422280b109b6 0x16440980e90826 0x1a2c0be86bb000e) (w 0x1bfc01d81850c36 0x1a2c0be80c30e0a 0x1bfc01d81850c36 0x1660a68176800f)) (q (w 0xf442740b19102 0x223451884628187 0x1a2c0be8081143a 0x11e401d81850c36) (w 0x24448240e7800e 0xf40bb81390316 0x20423c822501ce 0x61430d868b02fa)))) (q (q (q (w 0x1e38380070076 0x186c345817d0185 0x1c35d803b030a 0xee01c8142800f) (w 0x2c2061c88d08c5 0x1c38040b1940e 0x7840fc8794800f 0xd9a073c0071382)) (q (w 0x8f435d81a3014a 0x3a6003868b1382 0x1a2c4e081110821 0x105c51640ed800e) (w 0x1aec0a580e901da 0x3a6003868b047a 0x1d446181491311 0x105408888e906e2))) (q (q (w 0x270411e86bb1226 0x1e4a076c0070d16 0x52410d410d8112 0x240a0c5c1a30287) (w 0x1f8437e818f01ce 0x1c0c20c89e30266 0x1c0438280ed08f2 0x270434580e90dfe)) (q (w 0x1ff2040c0070102 0x10c0bd40e782e2 0x203a076c10b01d3 0x8c432d81718136) (w 0x874003823d0d76 0x1e34587070102 0x20623c80c31439 0x32a061c0911061))))) (q (q (q (q (w 0x61417341c18122 0x12dc1af83448407 0x13b422e83c2845f 0x9e620982aa849b) (w 0x942143c23d1129 0x12fc252429b8a9e 0xa7e2d280f1081a 0x11c215cc58303b5)) (q (w 0x164216cc16102d2 0xd542664137826e 0x19aa17cc4db09be 0x1217dc6670976) (w 0x7ac32943518ee2 0x27e04f8a0086ab 0x85c10d81630475 0x96c12f838086bf))) (q (q (w 0x6060c082568743 0x18d21dec18702ed 0x3c2198c5d30662 0xb4c23841f583ea) (w 0x1994118874487d7 0xc16087830487db 0x176a035c06b0119 0x66413d445d8542)) (q (w 0x4288809688d7 0x1bb423c86ee8003 0xd561aa8668894b 0xb0616081eb13c1) (w 0x1c2433b86d30f09 0x9f42058378894f 0x12ce0b5846e86f3 0x3fa0b0c16101fd)))) (q (q (q (w 0x9f439844cd8e42 0x135631080fe899f 0x5961e0816505fd 0x274217fc4a50de9) (w 0x129427643c1839e 0xb3c3fa44d78dea 0xacc3cd89b706c6 0x10b414789830f66)) (q (w 0xc1607a830489c7 0x21ba21cc4270871 0x144622284e58eee 0x26b21e0c3c10b05) (w 0x1894313851b88f2 0x27e404945218c5a 0x226a049c7410e72 0x12ec4c3452388f2))) (q (q (w 0x1cc439b87330e5e 0x150632f80fe8a5f 0x20622a2c2cf12bd 0x9c0b245478132) (w 0x2204214853301fe 0x7740d0810f12fa 0x596209807b03b6 0x2da2b5c0451271)) (q (w 0xdc3d24583806e 0xdc03d80c88b1f 0xf0620983c08b23 0xbc22d0c07b0f85) (w 0x1ec4f3416d82da 0xee0c3803a85e3 0x8320c3c23d0415 0x8f4104420b847a))))))) (q (q (q (q (q (q (w 0x8361fa82948413 0xc7214ac3f31339 0x67c4b740d981b2 0x115620f8454863b) (w 0x8520abc0eb02ad 0x8fc41c421584be 0x16ce11e89548b4f 0x270a250c23d0941)) (q (w 0xfcc4d745db847a 0xfc61f889708bff 0x1cc230dc0231289 0x26f2049c7430126) (w 0xc5c35c40bf817e 0x26d435d46538c2a 0x1af41ee86548cdf 0xdc4d585b68ceb))) (q (q (w 0x9f438645b7920e 0x832353c37f12e6 0xe84368420d862e 0x275425d89de8743) (w 0x1b8e1cd86488d77 0x1bde37e839b0c89 0x14ba37dc4bb0c9d 0x136a297c7370452)) (q (w 0x11c49446ff82b6 0x1d9618d855a8e9f 0x136c08e81af02ad 0x1d9c218846309d2) (w 0x172c3ae85b9102e 0x12ec24a85c70b92 0x1a5422284790816 0x1a6c34e86930d32)))) (q (q (q (w 0x42208ec6970d1e 0x26f2084c4310012 0x111450c41578086 0x172626689f109b6) (w 0x14be361852f0cc1 0x255a2e5c3190ec9 0x1d961a188b5117e 0x138a0adc2bb02b5)) (q (w 0x4b63d98977025a 0x6d2271c3dd0dc9 0xe402c406380c6 0x105418e84d08ee3) (w 0x23a218ec1a31262 0xc72268c1a30f1e 0x5a442d431d814a 0x11c0bb84710616))) (q (q (w 0x3220b4c14d05a2 0x1e4603a878f8086 0x1e4e33d86d90575 0x276206ec03d01b9) (w 0x1d743ac4795814a 0x29402187d88eb3 0xbe650d82f88f3f 0x276216cc2d90319)) (q (w 0x9f437847a381ae 0x9a41ad896a8f4b 0x1d8a1a4c8a30692 0x1e94399435b8052) (w 0x6023b1c97306fe 0x534058418183ee 0x268401489448163 0x1eae16989448f4b))))) (q (q (q (q (w 0x1d5a3dbc07b0691 0x26823e1c027003e 0x61a3d2c7a51346 0x155c2a482530f32) (w 0x1e6627887d48a93 0x1ee23eac0db0191 0x21043cc47b98346 0x10bc4f684de8fb3)) (q (w 0x153c2a9875d0ece 0x17543b683190636 0x7e42788445030a 0x1f6e03e80068633) (w 0x1f8638683f30dd5 0x1fbe38883f30ddd 0x9023fec3f30c39 0x1952120c28107e6))) (q (q (w 0x251a3ffc4f1138a 0xeac3794813814e 0x208e1fa86eb0c76 0x33447b8185000e) (w 0x23bc053881d120e 0x20e61e588f900ea 0x20e427a80a71055 0xf341f288c689eb)) (q (w 0x228a41cc343059e 0xd0c41c884f80f6 0x1ffc42088629073 0x22d445f893e8fff) (w 0xd0c4268839082a 0x7e42ea483989ea 0x1ec3ed486f888a 0x13c443748759072)))) (q (q (q (w 0x1fec19f88a090df 0x22e405a4895863e 0x14cc0648027080a 0x1f6c43a88a5008a) (w 0x100c2c348999072 0x21ba2c3c8751182 0x239c48887d90ca6 0x24404c8025019a)) (q (w 0x14cc06489910f7e 0x1bd2329c8e30fde 0x26b429080e505ce 0x21543a9875109b6) (w 0x154c2aa875d0ece 0x5bc12b81190a9e 0x36c473823703f2 0x227406280cd01be))) (q (q (w 0xdc021801f0312 0x63c0d084450ca6 0xae418e848711c6 0xe3c1498267052e) (w 0x1f8446f84f10b0e 0x226443a87db0fde 0x21fc299416f9072 0x1f6c0b781899102)) (q (w 0x9c16c416f9072 0x20ac0a680ed02ee 0x12bc46e804313ba 0x1f6c451816f082a) (w 0x3b641c889910ea 0x1d9c2e385f10dfd 0x249c1ce85bd0b72 0x102c23c84450a0a)))))) (q (q (q (q (q (w 0x8de055894482df 0x256a149c98507a9 0x25ec26c8275065a 0x1d7442f8767070a) (w 0x111420585f10bee 0xc7646883cc85b3 0x1ca41e6c2d90f4d 0x1c9438e872d13de)) (q (w 0x139a243c7190e42 0x1c944f7872905b2 0xf3216cc72d08f2 0x7e43ff43cd8976) (w 0x1e843c144e789e2 0x1c744f7840b0a0a 0x11e412145058e4a 0x111438e872d13de))) (q (q (w 0x11e4354897a8487 0x161e1fa863a8a43 0x1c14329c3f50de5 0x29c42e80ca8d53) (w 0x2222382c07b0dff 0x1e940dc80f31186 0x36c445897911ba 0x1ec05380c501be)) (q (w 0x1f6c27ac0ed09ea 0x25e420288b88ea3 0x14cc4de80c9004e 0x3b43a8807b008a) (w 0x1d443db88ea8ea3 0xd32076c0ed09ea 0x29c301434d83f2 0x180e118880289eb)))) (q (q (q (w 0x18ec32c84bb0a7d 0xfd437886f50de6 0x33406f80db000e 0xe6c329453f89e2) (w 0x1c2c3853f000e 0xfcc35e453f81be 0xfcc37a45878d72 0xf742d446538e2e)) (q (w 0x1c5e37286590d72 0x1f6a159c4390565 0xa144a844398796 0x172c29685a50ada) (w 0x215426b88a907c2 0x113c26185b9102e 0x200c2a785510aaa 0x6143b687e90fa2))) (q (q (w 0x23dc0fc839b0462 0x36c070863b0cb2 0xec427880cd01be 0x1b3c37388f911d6) (w 0xfd437a84a511ea 0x135e05384ee850b 0x11b414244ef91d6 0x23ac076842d09de)) (q (w 0x29c40e88ee89df 0x1bcc27783ff0a5b 0x10e4475800707ea 0x10e43e380ec8873) (w 0xce61c1833889df 0x3141ff87050871 0x15b621c807b014e 0x1d461f983170c39))))) (q (q (q (q (w 0x1c5a3c1c7fd0c31 0x221435e4717894a 0x1c5c1f983170e1e 0x1064099899e8e2f) (w 0x3b403d8403071a 0x8ea3d0c56d0872 0x864238819f02d6 0x53c05280230436)) (q (w 0x24540c447a7937a 0xe3c3d087a70956 0x10e403d80db0806 0x20920c4c4390b42) (w 0x1e864de81a3014a 0xf0238bc7170fdd 0x4de2098165026e 0x7e43b687e70e2d))) (q (q (w 0x37c07088e70f06 0x4dc2d080cd01b6 0x238c32981890f42 0x15b43f7843901da) (w 0x19720b2c4ef026f 0x15c21e0c65907e6 0x260c3fd88bf067e 0x260c44a4439885a)) (q (w 0x10b409b800700f6 0x15b403e818902ca 0x13c446240ed81da 0x596080843c826f) (w 0x626278886109d1 0x22d42f0832d1319 0x10f61c988bf09ba 0xe3442f832d0a75)))) (q (q (q (w 0x4dc129806d0a9e 0x89421e8407019a 0x7ac25d84f10332 0x1c641218720826f) (w 0x10f616782368487 0x9ca277c17d02e9 0xf1a2b6c3a70e52 0x15c63bf88c705ca)) (q (w 0x184c34f83171109 0x1abc35a86a30d5a 0x27e41f688028c27 0x1ab606d80cd09e2) (w 0x180a38bc4950e85 0x180e27886530482 0x13b40a983dd094d 0x138a0a9c4770912))) (q (q (w 0x122624b84ed0ea2 0x131424484790f25 0x1e0c0c282310986 0x8c44d286cc89c7) (w 0x1f023bfc21d1082 0x26542aa8317030a 0x13c440182530502 0x1e86069860a8f27)) (q (w 0xe0c18b82b30485 0x247c39086e90c42 0x10641c984f5117e 0x13d42b647a78b06) (w 0x236c3d347c18746 0x34430147a78f82 0x1f4606c83c08f83 0xbe1e08099005d))))))))) (q (q (q (q (q (q (q (q (w 0x1374228844f09c6 0x205c3b3885509be 0x25b42a885530aaa 0x100c1d183930f06) (w 0x1fbc32983a911ce 0xbca271c8df117e 0x113c0a9858f005a 0x205c3b384df08a2)) (q (w 0x130c26285510aa6 0x8c4068880304a6 0xea4473839309e2 0x237c45f82d50ca6) (w 0x1f4420184e30fde 0x174c3d388e309c6 0xea4076800b0806 0x1094214897c82a7))) (q (q (w 0x54c27a88bf09c7 0x25841c1876e8f4f 0x237c1d183930c06 0x23941d488e703de) (w 0x110c3f088e301da 0x154c3b384df1106 0xe4c27880d11242 0x23941d488e703de)) (q (w 0xbc32988e301da 0x237c45f84030fde 0xe8c1d481530f4e 0x54e1f9870e805f) (w 0x1e9e3f784a508f2 0xba0a9c1530dd9 0x7ac005402f87f2 0x148c3c947d981da)))) (q (q (q (w 0x33427882311006 0x12fc4e547db81c2 0x113c26e887b092e 0x17543b3885508a2) (w 0x25b418b85530aaa 0x1cac31686f5030a 0x1d2439f86810dc2 0x33427886ad0fb6)) (q (w 0x50c36346ad81c2 0x17f44c080a7031e 0x102c229811f0d2e 0x156c2be85b5111e) (w 0x136c0c482e10a3e 0x1c7c39c89f91086 0xec41b687410db6 0x1034447873a823f))) (q (q (w 0x62428e857d08f2 0x107c26984450a3e 0x12ec4fb849285c3 0xb82229c4db0a46) (w 0x11e423f82e18db2 0x47c22984d30312 0x217c40b876710aa 0x15442a985551002)) (q (w 0x13c449082310a9e 0x17f208fc3b106da 0x4042ad80f10326 0x125c21d847b08fa) (w 0x215422189d508a2 0x153c2aa85d51002 0x1bd40c2896d062e 0x1b8439587450c5a))))) (q (q (q (q (w 0x47c3a4873f0d02 0x13c4356839d073e 0x47e20c80e1019a 0x11e411884bb0311) (w 0x191c32786490c96 0x47e06f80cd023e 0x25b428fc317001d 0x18343178663030a)) (q (w 0x148e332866b0cb2 0x242c2bec0bd07a1 0x384291811f0686 0x101c00580db01be) (w 0x47e01787d901da 0x1d7c1e4c3c90189 0x334068864300ee 0x27f411889ef10c6))) (q (q (w 0x1094215872d0cbe 0xf9c1f283e904e6 0x1f64278811f07ae 0xda4459411f805e) (w 0x1dc06f808d080e 0x1ca407681e10662 0x24840c2851e811b 0x3843a186690c56)) (q (w 0x13c420380cd01b6 0x1cf43a5808d1192 0xbc08f86f30e52 0xb1c43583d0811b) (w 0x1d0409b86c70152 0x80c4ca411f8e42 0x1e4c0c484d30502 0xe321b4c0e1019a)))) (q (q (q (w 0x10944be451f8afa 0xda423b84f504e6 0x8c4490855510aa 0xcf406687d909e2) (w 0x2c08f84070a3e 0x47e017808d01da 0x4dc16380a90ca9 0x47c32f866704e6)) (q (w 0xcf406d80ed0016 0xbc04684070a3e 0x2a443b86cc823f 0x19ac13982c70122) (w 0x1f6408f872d0e92 0x36c06680ed0016 0x234203851f067a 0x101c28f8343005e))) (q (q (w 0x138c139411f805e 0x23408f83e707ca 0x47e27a8272811b 0x1ca4203851f067a) (w 0xbc04687291192 0xaec0c98062811b 0x114436986770e26 0x136c1ce839f07ba)) (q (w 0x8c4120860309d6 0x154c3b38551102e 0x23940f584f11242 0x81209bc65301da) (w 0x259c3f042058826 0x1164093844d0202 0x169408c800d081e 0x173c1cf85cb0576)))))) (q (q (q (q (q (w 0x1b3c33983e309be 0x61407688e503d6 0x1fbc23c84210ece 0x1314261849b0f4e) (w 0x19dc1f1411991c6 0x4641f982030da6 0x1fbc47184c3098a 0x11142b187e08233)) (q (w 0x1e9c09b811909b6 0x1d9c42a848908ee 0x154c2aa875d102e 0x24840c2854f0aa2) (w 0xf0447387830462 0x36c06f80e10fde 0x7ac2788407019a 0x194c47180ed11ca))) (q (q (w 0x37208cc08d005e 0x239c3c180b500ee 0x156449080d101a6 0x13c4118889f0bf6) (w 0x1dc06e8064826f 0x34406988e70f06 0x1fbc09b824110c6 0x23940f584f102a6)) (q (w 0x8c41eb88e301da 0x194c08c81290782 0xb2a1f3c08d11be 0xb9413980b505de) (w 0x15c42098957067e 0x23446f8119005e 0xd7406242e587ce 0x239c177c0770ebe)))) (q (q (q (w 0x90443180cd01a2 0x4a41e0823105ca 0x7ac329811907ae 0x23447288df11c6) (w 0xbe07684f1005e 0xeaa046c341123d 0xa1431d88f7030a 0x23e406680df01c2)) (q (w 0x232408f411987ea 0x47e01788eb11da 0x23ac47688c9011a 0x12e4102408d805e) (w 0x61440187891046 0x23dc11880730736 0x37c07086590c76 0xfd427880cd01b6))) (q (q (w 0xfd437a420583d6 0x2842034285800e 0x23240038119023e 0xbc35488ed11d6) (w 0x47e1cd863a8143 0x1bd41b789010d71 0x2c1fa81eb0de2 0x1aa404680a1000e)) (q (w 0xbc47688eb1192 0x234c311402f81da 0x34406a860c811b 0x37c19889208143) (w 0xb9607684f1019a 0x27e439d88d30e25 0xbee17d84bb132a 0x198423c844510e5))))) (q (q (q (q (w 0x218c11883ed0cc6 0xc321aec4f105f6 0x1c448c43ab81da 0x18840c28319020a) (w 0x33406f80e10c86 0x1c607686ab0836 0x1c3439b808d0cc1 0x3b418680b4811b)) (q (w 0xf741ae40b5805e 0x19943a28711020b 0x15643b6860c861b 0x136c2f185eb0462) (w 0x153a17dc47905f6 0x102c4b685e70eb2 0x1d24327862d0d3a 0xc34046844505f6))) (q (q (w 0x1cfc082870e811b 0x1d0a046c08d0cc6 0x1cf4334862b11a6 0x234082c7150e96) (w 0x3842e987c7016a 0xbc06680db01be 0x101a17dc0ed0016 0x34c18643198336)) (q (w 0x232186c6650c4e 0x3b400581eb0142 0x258c2e9803f020a 0x101c09482ef10da) (w 0x4b417d80ed0016 0x23605a8419005e 0x27e2082c7a10c5d 0xbbe26e84df0d76)))) (q (q (q (w 0xf9e31380d50c91 0x191c32787d30c89 0x11344b68610889b 0x13c444e825707ce) (w 0x3241c3875487cf 0x15641f343878746 0x106409682ef0bd6 0x1a6c076800b0ba6)) (q (w 0xea41d58387007e 0xbc05a808d0726 0xe0c426403f85f6 0x28bc282408d8632) (w 0x1f1c2fa808d090e 0x1ca439689830e42 0xfe01782fb007e 0x265431688650c19))) (q (q (w 0x15ac01f408d89e2 0x23243d4403f805e 0xbbe017803f016b 0x17841a9840b1161) (w 0xb64282872513de 0x27f446787b30b92 0x1cb439085950582 0x9bc21387291306)) (q (w 0x109407b842b01f6 0xfdc29580ed01fa 0xbbc1b682f50762 0x49a01fc02f007e) (w 0xba006c00d0206 0xfc003807d016a 0x121416788b8824f 0x1c03e802f01da))))))) (q (q (q (q (q (q (w 0x109c07b8425007e 0xb3c4ae4127824e 0xfc003807d024e 0xfcc389402f805e) (w 0x10c032403f8de2 0x49e1ff83ef1022 0x122415584130f4d 0x201c40b88550202)) (q (w 0x8c40c285510aaa 0x3841e087831242 0x49c20380cd01b6 0xa341d2838f00da) (w 0x9ac13384f106c6 0x238c3ec80ed11ca 0x194c01788eb074e 0x3407242d98fde))) (q (q (w 0x1b3c33984db0912 0x1d4440b876710aa 0x6142a885530aaa 0x1e0c49082310b9e) (w 0x37c07083c111ce 0x239427880cd01b6 0x101a006c44501da 0xb643f0800d024e)) (q (w 0x1f6414b86530fde 0xbc47583a711c6 0xbc4b28006801b 0x140a006c00d00fa) (w 0x27e42754127830a 0x18aa16cc74507da 0x80c17f42ef811a 0x23416c89ad088a)))) (q (q (q (w 0x155442a8551102e 0x21ba046c4f104ae 0x142c08e42fb830a 0x20dc08082ab02f6) (w 0x3041e980291222 0x384066806d017a 0x3b400580df0662 0xd0c37f841907fe)) (q (w 0x11b41d383ff0a3e 0x2f6017800d07fe 0x86c34d808d0a5d 0x15440c78941102e) (w 0x34412b88050712 0x84291889d07aa 0x10642c180430046 0x21b405388cd134e))) (q (q (w 0x13c403680770662 0xfa41eb80ed0016 0x3061e4838c811b 0x205c42a849505b1) (w 0x1c5a08ec5510aaa 0x95c2aa811d10aa 0x44c21f84430142 0x11c423b848b01e6)) (q (w 0x22740108389082e 0x233445383d5078e 0x29c2c182d3103a 0x1dc046833110da) (w 0x101c1eb83e90182 0x3b427883a7017a 0x236006802f04ce 0x23e205ec119000d))))) (q (q (q (q (w 0x3b4003800b040a 0xfd432c40c18d52 0x30405e41138cb6 0x14fc04682850d52) (w 0x442db40bd811a 0x34c436801191ee 0x156412980c181a2 0x23e40f5889f0bf6)) (q (w 0xfa4089877f0016 0x9a407684f107ae 0xa14354802f04d6 0x2f4006808d11ea) (w 0x20dc06788228233 0x18ec03980d5030a 0x16dc47b40cf87ea 0xad415481eb019e))) (q (q (w 0x1c00588f9075e 0x464067c40701c6 0xbc135826901da 0x38e05e808d0d52) (w 0x1d9c27683e309bd 0x13142a88553102e 0x34440189210986 0x9e208cc4f10736)) (q (w 0xe1441b86eb0202 0x16941b98375081e 0xf8c2ad818309be 0x1d9c276847f01ca) (w 0x130c262875d102e 0x218c2a785510aa6 0x126c14b84f11242 0x1b3c37381eb08b6)))) (q (q (q (w 0x42072c3f50ce6 0x46443680e501a6 0xfd40f586cf0ce6 0x1dfc003800b11f2) (w 0x3b41eb83e90226 0x1aa4017826b04d2 0x38c0468285017a 0x9a407680cf001a)) (q (w 0x234354802f04d6 0xfd43784011817a 0x30443140cf8e06 0xfa408982310fb2) (w 0x9ac13484f107ae 0x12ec05e800d005e 0xf4205ec08d0d52 0xdbc35c80a9068e))) (q (q (w 0x1c00583f503d6 0x3b400880cf017a 0x1aa4006802f04d2 0x1bf2008c08d050a) (w 0xffc3d4408d9046 0x622006c011001a 0x66c00840bd8462 0xaa402287548183)) (q (w 0xbc1358269080e 0x36060800d0022 0x3b435283f50d45 0x18ec1fa863c8023) (w 0x3061018624805f 0xbea067c4f110c9 0x32071c00d0622 0x3c4b640e587f6)))))) (q (q (q (q (q (w 0x1e0c2e9800f830a 0xc4406f80e111ce 0x44e07688e5001a 0x60c0bf844f094d) (w 0x131442a88a90926 0x15541ee83e107be 0x8c449081370312 0x3418884f101a2)) (q (w 0x3b447281ef11d6 0x34188800e8233 0x1e0c08c87d0801f 0x3b447281ef001e) (w 0x54c3f787a711c6 0x1dc3d683ac8233 0x46409bc8e7023b 0x1fbc329811311d6))) (q (q (w 0x34405e411982a6 0x3c3c187d1017b 0x4dc07688e503de 0x1e9c08981190482) (w 0x1fbc47188eb0ca6 0x3c3f7411382a6 0x7bc00683290f06 0x194c47180ed11ca)) (q (w 0x54c47583a511ce 0x44c153826711be 0x38c3974113801a 0xc9418687428233) (w 0x1cf209bc00d0226 0x17544ea800f06ba 0x28409b82ef030a 0xc4407684f10662)))) (q (q (q (w 0x1fc0068113064a 0x3418f843882a7 0x3c08c873c8313 0x13c40c285d513aa) (w 0x1fc198800d0622 0x1014006411981da 0x31c052883a840b 0xc1c102827981da)) (q (w 0x1fec45f833f0716 0x62420a800d063e 0x7bc00742a98226 0x1c7439687210c42) (w 0x3b415487290d56 0xaa60068113064a 0x61413c80cd0ba9 0x19241988045088a))) (q (q (w 0x1dc32686450c16 0x13c43fd8895067e 0x34192831101da 0x4c04742798312) (w 0x7fc1d4807701be 0x9e407e80f70c86 0x34191832501da 0x44c0c484150552)) (q (w 0x18b41ee860c8313 0x4dc0a981190c3a 0x44c19280cd01b6 0x3b403f8331001a) (w 0x44c2a3813682a7 0x46606a8118826f 0x188c1e683b502dd 0x187c3168629132a))))) (q (q (q (q (w 0x183c30b86250c3a 0x4b419281190c56 0x3408981890832 0x3b41988153026e) (w 0x44c0c48419025a 0x90c2b6407f80fe 0xc441c983a3117e 0x3420c812d063e)) (q (w 0x19242e988d282a7 0x18fc32386350c16 0x36c06f862f0c9e 0x34089832501da) (w 0x1d0c0f5813682df 0xf341d98520826f 0x191c32584450976 0x193432786450c7e))) (q (q (w 0x3420c812d0622 0x90e089818900fe 0x90c1d283070759 0x1064096831f026e) (w 0x1fc0b7800b001a 0x4de07681130312 0x4e0098077011d 0x3f407b864303fe)) (q (w 0x54c03f816f026e 0xc8c19280ed0312 0x1f40038113001a 0x7a4118862e80ff) (w 0x17442ac876d04aa 0x3418884f11152 0x232448f408f830a 0x1fc00682af0686)))) (q (q (q (w 0x189c06980ce8227 0xf941f489ab0cca 0x27e426b800d07ae 0x3b4357874303d6) (w 0x1c84102807f0226 0x221436441378e8a 0xb820a9c6290e76 0x113c23f847907be)) (q (w 0x114c3ed83691086 0x8c4066807f0762 0x38406f80db0a46 0x1cf4047862a82df) (w 0xc44309815302de 0x153c42f80cd001a 0x154c3b38551102e 0x148c172855510aa))) (q (q (w 0x37c06d80ed0662 0x69c10d408f81c2 0x2a41e980291342 0x3407683fd011e) (w 0x23e09b836d00fe 0x18a439d800f0c95 0x3c25d873c82a7 0x148c0a982ef019e)) (q (w 0xe9443683310142 0xfa446489ab054e 0x3b41eb82e907ca 0x44c09b807f001a) (w 0x54e26b807e819f 0x23e089808f019e 0x21b440381650231 0x34c3bf83a500da)))))))) (q (q (q (q (q (q (w 0xac415387cb0c5a 0xfa446489ab0cd6 0x341fe82e907ca 0x33e07686b500fe) (w 0x14040c9822b00c5 0x125c23e847b0aca 0x175442a845109a6 0x6141ce85510aaa)) (q (w 0x18b4356896d073e 0x37c070866b0c9e 0xc4427880cd01b6 0x1b84340873f001a) (w 0x1ad40f587490e56 0x33c0a9406381da 0x23c3a580630832 0x160a031c1370226))) (q (q (w 0x9bc195808f81c2 0x1fc006806304d6 0x33e3f9800c80c7 0x9cc45f833d0639) (w 0x33c0068323063e 0x31a067c06300fe 0x1a44089c04910a6 0x1ecc38c840b00e2)) (q (w 0x1c7439089fd0ff2 0x10ac07d84270e52 0x33c07e842501ee 0x1fc076806305ea) (w 0x8c4093406386da 0x174c00788f680e3 0x4406f80e1005e 0x23e447a80e502a6)))) (q (q (q (w 0x1ea4031828500c6 0x1222007c0e500fe 0x38c0c287e10be6 0x154440b800f0f06) (w 0x13c4490855510aa 0x3b447288e303de 0x463f7865301a2 0xcfc4ab84131075)) (q (w 0x100400889ab0652 0x237c00680ed0782 0x194c4758225001e 0x235424b40118b0e) (w 0x15543f088550826 0x3543b680e3030a 0x23940f7800d0622 0x18e471800f01da))) (q (q (w 0x1fbc03180d90f05 0x85429d40118022 0xe7c21083e110be 0x2f4273854f00de) (w 0x34449087b10f82 0x194c03e84f10782 0xfc0cc824103de 0x1be2c380ed11ca)) (q (w 0xbb43cc809100d1 0x26e419580d5030a 0x1fbc473800d0f06 0x1bc13b80d901b6) (w 0x23ac329800d044a 0x4401f819911c6 0x3b447280e511ce 0xb4c3ce40118b0e))))) (q (q (q (q (w 0x101426b403f801e 0x394008806f801a 0x1fe05289068023 0x239c3f780630f06) (w 0x38c04640638022 0xa9c06a81850ede 0x9cc47c88f70562 0xbc35483411356)) (q (w 0x39401f83d111da 0x3403180a9058e 0x192017c00f0022 0x9cc17182eb105e) (w 0x23ac13b88df001e 0x1fc4dc403f801a 0xbc008800d007e 0x3b40d3859e807f))) (q (q (w 0x341fe89a5001e 0xbc01f806f0152 0x5a412240118022 0x3c0068323063e) (w 0xd04123402f8022 0x16542b084250b9a 0xbc003807d059a 0x44191831f001e)) (q (w 0x105c43f402f801a 0x11416880c7115a 0x1c0068405001e 0xbe017801100fa) (w 0xbc2ca84250169 0x44191831f001e 0x4744754011801a 0x2642017c01101be)))) (q (q (q (w 0x1dc01fc0df0f5a 0x37c29640638022 0x4601780630022 0x1ea2017c063000d) (w 0x1f42ca84250fe6 0x34008831f005e 0x5dc002400d801e 0x412007c00d02fa)) (q (w 0x34432a40118142 0x8f4260402f8c6e 0x18fc068865c80c7 0x1be0c2862480cb) (w 0x73203ec00d0959 0x17fa03fc1ed0206 0x249a046c89f0fe2 0x111410140a1857a))) (q (q (w 0x2f60068350816b 0x231c067c4090141 0xc5c03840e38b72 0x3b60068a1281cb) (w 0xe341c7832d0c11 0x340024105801a 0x5f410e88fc800b 0x1bca08cc25704a6)) (q (w 0x341bd41278502 0x54e00683c2826f 0xdfa0b2c00d077d 0x341c04169801a) (w 0x626006837c82df 0xc020c9c00d0789 0x3417e41a7801a 0x816006830283d3)))))) (q (q (q (q (w 0x11a210ac00d122d 0x343bb422b801a 0x90e00685768483 0x1fda122c00d09e5) (w 0x344994247801a 0x9ce006877484df 0x128213bc00d1299 0x341b24279801a)) (q (w 0x6ce00681b28503 0x15fa142c00d0b7d 0x3429c42a7801a 0xa2600682888553) (w 0x8e2155c00d0a85 0x342704239801a 0xac600685da855f 0x24da15ac00d0ef1))) (q (q (w 0x3449a42cd801a 0x9ee006827a85b3 0x2872170c00d0b4d 0x3404042e3801a) (w 0x936006824c8103 0x1d82172c00d0bdd 0x342d942e9801a 0xbb6006846a85d7)) (q (w 0x1a9a177c00d0a21 0x3427242fb801a 0xbfe00683a085fb 0x64a006c00d0ec5) (w 0x166413943018122 0xc1e4a781688607 0x592186c32d02dd 0x3740024319856e)))) (q (q (q (w 0xc760518a0081bb 0x1a620fac1f103e9 0x1f7c364431f8086 0x2942cf4323847a) (w 0x9042ac83b88653 0xcae11e8225048a 0x8ac39d818f0651 0x1ac419181eb05ca)) (q (w 0x26c06287a300da 0x1b74391832b0d92 0xa5c3a483d70cfa 0x199c0948741030a) (w 0x27dc066872501a6 0x18a43a087470336 0x17c44bf85a88253 0x1b24191873b0482))) (q (w 0x2943898075011a 0x163c0648091004a 0xf5c01b89070b06 0x4a406c86670462) (w 0x1bc2046c749019a 0x2363a0808d0336 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,19949415999091713996111878),(2,1425470),(3,1753174),(5,1490998),(6,846824135369716858559388114966),(7,93468018327601),(8,85772108693537),(9,534855084113614949259534344336),(21,1067464173972308110),(23,837755302798901281),(26,133603280773303),(29,11745468561),(31,1253526),(32,896331460222980056011221336171),(37,95663485018137),(42,27808651550416138681237526),(44,129204428857486),(46,282280555164959807612756787240),(47,703177750965524787600633831443),(49,1441220604195176480),(50,981870490875019297),(51,13691846830),(52,66498742218954119836795020),(53,534854176828936409132123234454),(55,1053921485226065969),(56,37783101309053563100700689),(62,309519165923766794971811274812),(63,93696215596104448922165270),(64,4612194984015730008106),(65,11806479223652149010464),(68,12416393279),(70,1089992616127119393),(71,1794193),(73,13651680614313188261938),(78,111838699131638170830815314),(79,8412557571358597644445),(80,109412398870107956041179215),(88,15772434607),(90,13577348635934461648913),(91,14698152078),(93,100616052613262),(94,1491118),(95,968376736504094875),(96,111229809129352856005836879),(97,113811198754843),(103,109416162059945487457017935),(108,1286289),(110,84122707042366),(113,8377236869248049215002203036278863),(114,37783101309053563033591825),(115,842269349062697110),(116,11745444006),(118,1523886),(120,14905419600110310195234),(130,534855082268526168386226962446),(131,1324087979945549830),(132,487301631484064890391735115939970007236679),(134,100617260572735),(137,1035941725963935904),(139,1035927981598785678),(140,96720965439677298788204576),(141,1089992070801309908),(142,14429716633),(143,7600743172038122463310),(147,133054732345422),(150,1089998118585032911),(153,127008761110703),(155,1540279456911474758),(158,7708226811039945284971416212938800),(159,163834346438699),(160,842269349196808334),(161,102816284008602),(169,1558296054712582170),(171,118210050842799),(173,2329668603827925542803029412029136331589442111276283396130),(176,1026919682966642856),(178,1558296054712647754),(180,1540279456911376406),(182,1941645),(183,1540278906820018198),(184,103366643802269),(192,11806461176816637050897),(195,1414163272303001626),(196,1540279456911474710),(197,1094477526070583450),(201,1558295504352788506),(206,2312442300355490579888528234397714),(211,1504246261309030414),(217,12322888955985366491143),(218,126034796609696959604080660),(220,103915862720668),(221,8966135553749580988598),(224,10067492891),(235,828762947891413043),(236,96218006110353),(244,1504246261309063238),(250,14905419602859089215513),(254,14429921343),(257,1657386792259280913),(258,1504245711217672206),(259,284757342233196325944452268058),(260,1414163272303001642),(261,1414163272302936090),(262,100949475365900790123339790),(264,227808473316528056540720521230),(266,4612231017210124419128),(275,11585118260682304167978),(277,279253966913945622),(279,1094498968896454834),(283,1089991520709853371),(284,4243233078742872473638),(288,3383358),(289,37783396497502685851615294),(290,3539006),(291,3440702),(294,7708172341677700124820318760296474),(306,14499591248083033849922),(311,3407934),(313,3506238),(315,3473470),(316,940939013525403965817992208413),(317,32989308665882),(320,4612172457219889520669),(322,32342381650910976496189482),(323,11585073225236054728730),(324,12765561280206010277917),(329,1089991520709853338),(330,12322906976431257542726),(333,1855517135364096048),(335,549957784193497929607120731413282958934050),(339,68723436552224),(340,68723436568618),(341,4612194984016132833342),(342,8966176092744169619654),(343,522480785270915134),(344,32438814507037),(345,127008761389254),(346,4464634545523806371902),(348,1094498966547349654),(349,2535581007851665260734022372622370),(351,1486237360290627659),(352,819754099772031033),(355,129207314784410),(356,1094495670428688589),(357,129758144315567),(358,563013732344234046),(364,4612231017210392854588),(368,66524144861216),(369,3473467),(370,4612194984014522073136),(371,13577312602188029493265),(372,34088887386144),(373,32989308600346),(374,517946946456313882),(375,4464621029226359275576),(376,118209782366271),(380,511805285337479961771746383858466466177058),(381,846820508149126327687409426454),(382,544992735422562360),(383,188030850195478),(384,1558330689328922698),(385,2842686),(386,8929264565456276480169),(387,1932092624492609558),(390,1540347076876484630),(396,1558357077675171922),(398,68916852234211894783967389),(399,16241516658),(400,13651153631026661310546),(404,15772115122),(408,12215058489),(412,599233709697994210938191503560),(413,12470404365078758055954),(420,8929260079450915717270),(422,37783396492986990253547545),(426,100066027577372),(429,13960339627),(431,842272098311438490),(432,13577366650333038239821),(435,1058448728716075162),(437,10335928353),(440,1094477526137757862),(444,284758551601733291994249576486),(450,13208413754460270772294),(477,129206509232294),(478,788225053955334286),(485,1794255),(497,2535600816102142132265419658395682),(501,129758144454826),(504,34760233285634986286137366),(518,194620672491619),(520,15772016806),(522,15705358563),(523,16242229475),(524,16242262243),(537,32040223802813787805122594),(542,1089991520709894331),(544,1040455773099507878),(549,3547447),(554,297137347494716228791800496162),(555,7302553858654636807934968194465862),(558,2434178864865653283477311055216692),(566,15772385499),(577,2515288693821595256373964144181282),(581,15906472108),(594,1053955570891857998),(597,1089973376687325334),(601,1058470169930997930),(613,13724918087124272185396),(614,98967590600816),(615,1035889492785487943),(616,8966153550553756844182),(618,810742502202146832),(631,96218677297201),(635,1769950939722170374),(636,14315123789751604543522),(637,963869287847886934),(638,1823994135250616326),(639,1842008533760098310),(643,1058472368484507790),(644,3547451),(646,10537353358),(647,3547417),(649,3350811),(650,3514653),(651,3547421),(652,14499591230488700059682),(653,111225787635561995961163824),(654,3187043),(658,3186987),(660,118209178165311),(664,127005875372207),(665,118209782169742),(666,98967590600828),(667,1745070),(669,13651153631026661179442),(670,3449143),(672,810742502202245148),(674,14698545359),(675,13892845725),(676,1059731987518835362877464117274),(677,1950092727538876448),(678,133056746512539),(684,3547457),(685,14942313105852063088706),(686,13577366650333239771216),(687,120960977551547),(690,15052993570294320398402),(691,1878064824006098994),(692,122408203798455938494070850),(693,15772287183),(700,3514703),(701,125358889861273),(709,34760417753075723381891134),(711,13624410257),(712,118209782218897),(713,3416411),(716,3514715),(717,1044962122311065775),(718,11806195462790361382941),(720,14429905056),(721,12416573609),(726,12550643854),(727,1441220604195176496),(733,3416427),(738,1058448728514674830),(747,3449203),(751,114363102478407),(754,1094478076094898330),(755,114363102445743),(756,1544801199621603384),(758,1914154643182379078),(767,12765628834750780792858),(768,98967724851368),(770,284757342233196325944452268046),(771,32342381650910976496230442),(781,8929210537654111912079),(822,62871485144761566481203340),(823,963872585039945786),(826,8043618171438351753274),(881,684613671330717783),(891,8486466127797655748697),(893,684613671666475032),(898,120960977658039),(934,1094495120471548102),(935,1058472370632253615),(937,196819561537571),(939,1035945575932575886),(941,9003105606939157643476),(942,3383655),(946,601709891971126388097375912136),(947,3449209),(948,129207784399023),(949,3088753),(952,129204428857489),(953,13872496542763753201752),(957,10334953487),(958,73450729886136926427529384),(960,133602676686911),(962,2028448957264014187371642338213922),(963,6863017558368784269427),(965,3481959),(966,34760011924705551143452694),(967,11745362070),(968,100617059303577),(970,102816619430041),(971,103915862761628),(973,1040456873416392902),(974,1094495670428688586),(975,842273747377668247),(977,100615851294873),(978,8929210523360460988570),(981,8929282597998741119130),(983,85769423659067),(986,12483739711),(987,8929260079450915717303),(988,8966158060200966676649),(989,12483674175),(990,6899906535768877908119),(991,10067517582),(993,126458200187035),(994,127000640020519),(996,14020088512500382261301),(998,3023207),(999,145657470096019569166547312004427082432546),(1002,10537320590),(1003,96218677321870),(1006,113811198836890),(1007,102816552321087),(1009,1441184870067208224),(1010,3481935),(1013,3383643),(1014,3416379),(1018,1040449725382910154),(1021,125358554357967),(1028,3449175),(1029,3383639),(1030,3088727),(1031,103366643802266),(1032,10738704526),(1033,14698537110),(1034,1040432131183337622),(1035,3416445),(1036,13892845722),(1037,113811266068650),(1038,11745362074),(1039,133606032556210),(1040,16309330098),(1043,120409073827982),(1044,1171534),(1045,11745312918),(1046,12550791318),(1048,113811198787734),(1049,972895730301067417),(1050,3383631),(1054,1040432130981970062),(1055,7896143326083057901743),(1056,10469482555),(1057,14020088512500852293692),(1058,1035930179346415677),(1059,102816082608270),(1060,11678220349),(1061,13208413754460270542886),(1063,1035946125889749175),(1064,113812004274351),(1066,3481969),(1067,96218408771726),(1068,129206173802669),(1069,15906513068),(1071,3383667),(1075,15089945614031377539106),(1076,1089973926376104090),(1080,102816753819802),(1084,247607957051759260403119570950),(1086,3416435),(1087,15772434587),(1088,15772434575),(1091,13651108582383788974135),(1093,118209782341786),(1094,3481963),(1096,103915594293390),(1097,13960339611),(1098,8966144558749409992854),(1099,120409074057386),(1102,11678122033),(1103,14020088508102268911676),(1105,1035946125889749142),(1108,13577366650333239574576),(1109,3449191),(1110,1040449725315760270),(1111,11812593819),(1114,129207314825421),(1115,11812593824),(1116,114363102478511),(1117,14026981518),(1118,99517681959056),(1119,125358889951436),(1123,133605831114962),(1124,125359158419656),(1125,13872496542762007986201),(1131,15089999657227509891106),(1132,113813011087535),(1134,1035928531555958934),(1136,1630361895557636173),(1140,1094477526070509718),(1144,1094477526070542490),(1145,114363101986891),(1149,12617998506),(1151,120409073909910),(1155,1261713),(1156,134702859387036),(1158,11806479223655571611689),(1159,1040432681274695830),(1160,93468153200689),(1162,133056142303399),(1166,127007620407462),(1167,14765744338),(1169,120409141239986),(1170,129205234262173),(1171,13356005721448725102666),(1173,1099011914909311159),(1174,1855517135095595040),(1175,102815746965565),(1176,1094503914618151066),(1180,129206576603278),(1181,1855551773738893372),(1182,117659959304343),(1187,13892796566),(1189,10335993889),(1191,3514711),(1193,1058460275534569670),(1196,1441184319573041169),(1200,8966176092744169717970),(1204,133055538471123),(1209,12618090910408166268950),(1210,15906611372),(1216,11437499272096421175334),(1221,101716571013289),(1223,1491007),(1224,10268885134),(1225,12282175630),(1227,11678212159),(1229,282281160255261575416230772770),(1232,120409141239978),(1236,819754099772031039),(1238,13577348635934797389872),(1240,990912328639144093),(1241,1058466322848276625),(1242,837753099548024890),(1245,11812593830),(1246,118210050842766),(1247,12550799535),(1251,13208386729564038815782),(1252,153825742750172195952898288667683769876514),(1255,1035941172315086919),(1257,2454451367623817491130021256298518),(1258,126452159619177),(1259,11745362077),(1260,100616052621465),(1261,1765440743427858438),(1262,11745280145),(1263,1089997561312190569),(1266,13355924648408021327914),(1268,968375087236792473),(1269,13651113095330339184727),(1271,16242221173),(1272,1089970077414260853),(1273,124806650757288),(1274,8412557571359201657000),(1275,8929151952371149840465),(1277,13872496542763753201720),(1278,1099011914909573335),(1279,14020088508102268911645),(1281,103367622207080622914215958),(1282,911194901644717342652514574440),(1284,1040432681274720431),(1285,69823878640316744065187990),(1286,4192710258614144095408718211193115768867061794),(1287,1040449723772100783),(1291,10201718808),(1292,1035926881885814886),(1296,94911671576630870917136428),(1298,11806970107764993884208),(1299,1099011913835569335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ec17980cd0b1d 0x1c9404680cd080e 0x234203857b005a 0x9ba016c725019a) (w 0x22c0644129902e 0xb40b68037009e 0xb604680cd080e 0xee245803b0d31)) (q (w 0x22e11e80a50d91 0x9423a873b05ca 0xec48380270a9a 0xb419383110e92) (w 0x22bc002402d8e82 0x764016817d0492 0x3340168249000a 0xee120829a805b))) (q (q (w 0x264066831f018d 0xb431480d30cce 0x34406c8666805b 0xb432580d50c52) (w 0x2361968a26805b 0x8ea0b6c80d1195 0x1e5c0b9419b87d2 0x280c25d816c82e7)) (q (w 0x1f5c0a080fe82db 0x2a430d42498292 0xa6e15e8210852f 0x1f7a179c4bb1195) (w 0x1e5c0bb431f8b42 0xc9e19a81928647 0x8da195c0470009 0xcc0e042378052)))) (q (q (q (w 0x5420e0c605040e 0x9044964207846e 0xcf619a816e846f 0x46219fc5d7048d) (w 0x61424b41198296 0x5160a283bc8683 0x9121a8c56704dd 0x223413b43538a96)) (q (w 0x11e4120893a86bb 0x8b402b819c86c7 0x112c12981c9039a 0x9140c1817f0ab2) (w 0x15e41394057846e 0x72609484ec833b 0x8b618a83130ac9 0xc4e069822305d1))) (q (q (w 0xc1e13e830704e5 0x7221b2c185054d 0x12ec16641c9844a 0x13340de81da86d3) (w 0xdbe085872113ea 0x7840ed818f0125 0x9142eb855904a6 0x189a049c21d048e)) (q (w 0x94e33280d313ba 0x9f41ee83350535 0xcc14b86ef0e22 0x55c06588310e02) (w 0x11bc39c82530126 0x2944788741082e 0x5ac0b182330cca 0x1d14088873106de))))) (q (q (q (q (w 0x774049c0a5101e 0x262c0b384cc8467 0x52404981bd02ea 0x7c40741758466) (w 0x24c0a4817502f6 0x5d615e81c08127 0x24a0e0c12f1375 0x9ca049c1490f3e)) (q (w 0xd742334233929e 0xa6e0f586ca84a7 0x1b621b7c1390551 0xdce12e826108c2) (w 0x72427483570995 0xdd612085f1044a 0xdee168814d08e9 0xcf21bec14f11f5))) (q (q (w 0x114423433d84fa 0x3a60a480e886ff 0x16421c0c14b08dd 0x21c407f438781c2) (w 0x13bc00243898256 0xe7608884408717 0x251a1cfc07302d1 0x23cc0b243a180ea)) (q (w 0x1b44b985850b26 0x1a4429b87fb066a 0x36c328804b07ba 0x1a1424d843d0d1a) (w 0x1a2c319869d047a 0x1a0c02280c700f6 0x23c4202835a82cb 0x11406381650d32)))) (q (q (q (w 0x251c341823d0d0a 0x1a0c34489970742 0x22440c64165847e 0x1e3436442138426) (w 0x63400384b70282 0x5ec1a2841503aa 0x9a4145881b0fae 0x1ec013883f06b6)) (q (w 0xadc024823d00da 0xec42f382751172 0x24c11e86c68283 0x54c3f585f113fe) (w 0xadc0a088310122 0x20c20a9c45b1172 0x1ef435e418d9126 0x9c1ad854502f6))) (q (q (w 0x12411e8153031a 0x151438741539172 0x504416418d8ad6 0x63411e856b0d8a) (w 0x53441e414182a6 0x54e024807b0e9e 0x1b1a145c0491176 0x1c630a86c500e2)) (q (w 0xdfc3eb81d50425 0x20b442880a50292 0xc4414580710427 0x1244c7823d0282) (w 0x124109407182ca 0x1c13a830c8283 0x23641e7806d1016 0xb3c40985c71116)))))) (q (q (q (q (q (w 0x19d40c288a9014e 0x50430a86c50d8e 0x263c0b2823d0622 0x50435e421387ae) (w 0x263c11e82130a8a 0x22ec0c6421382ca 0xf74109845b02a6 0x594024898f00e2)) (q (w 0x29432a4071815a 0x12411e87dd1022 0x36c0a08654831b 0x263c038823d031a) (w 0x8f4366407182ca 0x5944c780710282 0x9441e87c280e3 0x12403d89070283))) (q (q (w 0x22bc0268892831b 0x63441880490192 0x1364c7816500e2 0x13435c882d02c9) (w 0x211c35c4071847a 0x1340b28829047a 0x1c405281490f7a 0x5944c7804d0d72)) (q (w 0x27cc40f404d847a 0x68c47881630712 0x77c2f281bd0256 0x132038c1a303b6) (w 0x2a43d5412b8422 0x63611e859c82cb 0x10ca108c9d30099 0x8f4189421381d6)))) (q (q (q (w 0x72611e81c88517 0x1e9200fc01f0281 0x2941244141814a 0xb3e11e85488493) (w 0x832124c0430491 0x7e4365419d833a 0xa6c34f420d8c6e 0x1abc0f587428537)) (q (w 0xc4e0c282e8861b 0x210432a82310d99 0xdfe13e8136868b 0x8121d0c4cf0ddd) (w 0x1f341c243a58066 0x55410943ab935a 0x4a444f41558412 0x1b7c4e4873c8253))) (q (q (w 0x111422484470cfe 0x82624c8497083e 0x84e13e840b0709 0xd021d6c2230cb1) (w 0x4242174341862e 0x25411182ea8213 0xece0fc862e875f 0xb5e16b82df08c1)) (q (w 0x11ca1dac893128d 0x5ba1dcc1b902d6 0x27ac37c42338466 0x108c20e87090e46) (w 0x1d2428d873a877b 0x8ba1dfc7330e8e 0x13419543c18346 0xb2e16882ca8657))))) (q (q (q (q (w 0xbd4026874f0009 0x13a44868a0c85a3 0x5dc0be82a68787 0xf1e1728662878b) (w 0xecc1aa80cd0175 0xece334825104aa 0x9440be88b70009 0x9141a98559019a)) (q (w 0xbdc232435586aa 0x212c09c84790926 0x19840078663088a 0x40408880390ee2) (w 0x5f40c289bb0c1a 0x16ec12085c70cd2 0xbde13b878b04de 0x156417b80430765))) (q (q (w 0x141aa866b048a 0x241c07a88bc85ef 0x3d60528249137e 0xbdc11e86550ca2) (w 0x3d41a242498cbe 0x92632f82490ca2 0xbde124832b0cb1 0x10dc20483ab0cc1)) (q (w 0xeec1bd800f08ee 0x134334814d0596 0xb2e13a82490cb2 0x18341658185078d) (w 0x19441858311064a 0x196433582f7061e 0x1952165c249009a 0xdac15382e9125e)))) (q (q (q (w 0x8c013866b001e 0x92402682cb0052 0x87401a83448493 0x92612486648597) (w 0xbde128848f09d1 0x212a0d6c1ad053d 0x1fc08182fd06ee 0x914225844503da)) (q (w 0x40e23c828080ff 0x1a6a0f6c0911295 0xa063288633069a 0x1a5a14fc8430d35) (w 0x83412c430f80fa 0x27942e18559064b 0x4e40a486c5005e 0x10c165817d107a))) (q (q (w 0x13411e80751376 0xb2e08884190812 0x2242d181a10401 0x1064165890f102a) (w 0xb2e4c781110822 0x4e40e1808d0509 0xd405288f106be 0x1a5402682bd0346)) (q (w 0x1eec34c83dd0826 0x263c20482cb0ca2 0x68c17883c0811b 0x1102142c7bb0d32) (w 0x444165c04d05ea 0xd360fe8a0e8657 0xa141aac1110882 0xbd41d8898f011a))))))) (q (q (q (q (q (q (w 0xbd41aa408d809a 0xc3c34a4355809a 0x19441ee868b066a 0x12cc4fa430f9092) (w 0x43c194837d029e 0xb2c187835f8d22 0x2341aa87bb009a 0xe4c1d48280861f)) (q (w 0xf7402682bd020a 0xd7c34a41058ca2 0x7744de8033020a 0x1eec18781fd00f6) (w 0xe42082c08d06aa 0x77448a838f12d2 0xc62140c1fd00f6 0xdf42ec88590b32))) (q (q (w 0x76c505818f0952 0x1eec0e78328861f 0x1784179869a8633 0x77c0c784a910be) (w 0x78404486330632 0xf742128409061e 0x1a2c19a84190ca2 0x126c08287bb0502)) (q (w 0xfc2187c08d0762 0x18cc194818f0096 0x1a2c187806d00ea 0x10241d887bb0502) (w 0x23424d81050832 0x126c20884188097 0x234082804b0222 0xd52025c23f0016)))) (q (q (q (w 0x10440c5808d8832 0x1b1a082c1110136 0x144c13f81e9045a 0x16642ff80970002) (w 0xcbc19b85c10af2 0x20f409c860713ca 0xaf419584090086 0x1afc338804d0d8a)) (q (w 0xd34003823d0d6e 0x2b408881050822 0x23c401085ac8003 0x27a04bc7bb0136) (w 0x1ec50580f3028e 0x36c062409f83fa 0x5b2056c7bb0136 0x1a2c319869b03f2))) (q (q (w 0x31404b8698818b 0x1e8c04f80ad00da 0x434887bb0136 0x1a2000c98f0096) (w 0x14dc2d687a3002e 0x5e3dd809b01b6 0x5c034c0db13ad 0x12c4c7800107ae)) (q (w 0x12e02185ac8003 0x15204bc0e70435 0x76202ac12b0ef6 0x37c4ec409f81c2) (w 0x22ac0508456818b 0x15cc2ba85b50b76 0xe641cd82050ab6 0x102c06581750066))))) (q (q (q (q (w 0xcd402a83d907b6 0x39e02682bd04fa 0x5ca082c27d0f19 0x294407821b03aa) (w 0x20b403480430292 0x1852095c23f0016 0x7c443c416d81c2 0x6cc12c84490902)) (q (w 0x614173834100be 0x37c30a8637062e 0x145c41a885501c2 0x17ec2f885f90ab2) (w 0x1adc35f8671009a 0x3c20b9c0cd047a 0x111c22485650992 0x15640fa825882eb))) (q (q (w 0x13fc0ba82030ba2 0x6cc0c2804d09fa 0xc5c28a857900be 0x155c192405f809a) (w 0x185431b818500be 0x1afc33880e101be 0x11fc066823d0d6e 0x5cc27584ed0902)) (q (w 0x19d432a80010d86 0x4ac03483450762 0x8f409586c7047a 0x1a606f866e80bf) (w 0x1b1c108806d0f1d 0x1c365866f041a 0x1b0c3da805f0b42 0x5ce095823d0002)))) (q (q (q (w 0x17c0b987910f69 0x1e5405e405f8256 0x1a2a095c05f0f76 0xbd419683351146) (w 0x37c0954173809a 0xde41be86948257 0xd24079868b0476 0x63c0cf8101022a)) (q (w 0xec40b981db03ba 0x1a4c05e804d05ea 0x11ca0b9c49b0f76 0x205c0a784ed08ee) (w 0xadc15e85850d2a 0x9f419a805502de 0x13403685290d16 0xf7442487bb0d26))) (q (q (w 0x126c20b805f0ca2 0xee41be41758002 0x39c15b86950042 0x1a2c13e833500aa) (w 0x32c0b988dd03fa 0x13424d841702ea 0x1eec0008693017a 0x18cc1ee86870d1e)) (q (w 0x15602f86510256 0xa14478814f0829 0x39e3dd80bd0d32 0x17c00083b100aa) (w 0x15602f87bb014a 0x13417a87b70d15 0x4ae073849b017a 0x17c05e83d7002d)))))) (q (q (q (q (q (w 0x87414f401780aa 0xaf440b8695124a 0x1b40b781050b0a 0xcd4026869304fa) (w 0x15404d80e70256 0xec4000805f0f76 0x17c02a80ad002e 0x5e209887e8003)) (q (w 0x127c02ac5dd06e9 0x89c23182a910ce 0x1424171888d08f2 0x8f41128363048a) (w 0x8f4433805480bf 0x127c22e849480ab 0x89c23182a900be 0x1424171888d10aa))) (q (q (w 0x8941b18357048a 0x11e40e482dd047a 0x26c15087ce8137 0xb9424a81e705ba) (w 0x156417188550b5e 0x8941b18357048a 0x26e23c81c9047a 0x4dc379812d000d)) (q (w 0x15e422f849d03d2 0x5a2056c49b129e 0xcec27e81a70006 0x249c1db805b057e) (w 0x111c39a80ad0952 0x19fc2b2829d0546 0x253c2bc87270dbe 0x21f4171888d04e6)))) (q (q (q (w 0x8941b1835704de 0x1b2c23c81c9047a 0x1152001c5810ade 0xc13188e10816) (w 0x724171888d0922 0x1b2c23c805510ce 0x60c33f817f01e2 0x206c37940038e4e)) (q (w 0x106400182ab045a 0x4e424d8199050e 0x17c4338055000a 0x1b7c33f809b02fa) (w 0xd5c12285090e4e 0x72411e822506c6 0xe365873d08f2 0x72c13d806d03d9))) (q (q (w 0xc0f1819100c6 0x8f4122844b0ab2 0x15a001c6cb044a 0x1ac408081eb00c6) (w 0x277c34c859b0876 0x1c8c33e82ab0886 0x15643a3845b0832 0x8b43784055848a)) (q (w 0x18a412180410986 0x61424888670d32 0x1c8c36e867d02fa 0x842020c31108f2) (w 0x1a6202bc1f90736 0x8f4364821b0292 0x1b24407869880b7 0x15c325405f847a))))) (q (q (q (q (w 0x1b403a87330e8e 0x1c0c02180cb107a 0x1a6410786b102ae 0x8f4364805f047e) (w 0x16e3a0808b00b6 0x1c8c33e824b05f1 0x22e16f848280bf 0x95c24a849903ee)) (q (w 0x19f4110821f00be 0x1b2202fc05b0e46 0x1a64222805f140a 0x275a02fc21d08b6) (w 0x3d434c409b81ae 0x9404f40ad8e4a 0x27dc01c83c50d32 0x2b4364802d0d32))) (q (q (w 0x7ac0e640398e92 0x26ec2cd81010d62 0x15740be844313be 0x1d1c34c805b1152) (w 0x1cec20c82e310aa 0x112c0368039017b 0x1b243a4805b048a 0x11444cd4039815a)) (q (w 0x5dc0be8495135a 0x119449381390276 0x1c8c33e830b056e 0x1f24171888d10aa) (w 0x16c12085f108f2 0x1a62082c6990e92 0xc4405e412d8092 0x1cec01c812d020a)))) (q (q (q (w 0x112c3a4874700da 0x16c05686c9048a 0x2f60f781cc8073 0x1b243a4802d054d) (w 0x5f402c4105815a 0xe40218699020a 0x14c435840398d32 0xa9c1a9817d03d6)) (q (w 0x1d24112869900b6 0xe6c1cf40598d92 0x4b60db8814820b 0x16c08c80630d91) (w 0x4660f5802d0d32 0xb405680590e8d 0x26c4163833880b3 0x1d02056c3a70146))) (q (q (w 0x5ce016805b00aa 0xb844fd84c50081 0x1784446805503d6 0x90413b87490e8e) (w 0x1ccc016805b0e82 0xd4a02ac73b00b2 0x17840f5811900be 0x16c120854f0b8e)) (q (w 0x1543a08733005a 0x1563a38059082e 0x2884020c04102e5 0x13e40ed8525031e) (w 0x18c486817f03c2 0x1c8c33e8225054e 0x9dc44682450a12 0x1d243a380830072)))))))) (q (q (q (q (q (q (q (w 0x1d04120854f005a 0xe602d80550d62 0x1da439d8041077d 0x1d1c04180390d92) (w 0x1d2420b802d0d32 0x223412085c70a9e 0x16c02c874104ee 0x193437d82b4805b)) (q (w 0x231c2f682768073 0x19142228039005a 0x254c3fa82750706 0x190c45f83930586) (w 0x18ec026864d0746 0x22fc162863a8073 0xe0c46340418c86 0x1fec02083090746))) (q (q (w 0x10541d186430c76 0x1e2c2ef83848083 0x18ec3fd804d04ee 0x15632683a30c86) (w 0x40414c838b0411 0xe14230813902b2 0x223408482530862 0x12f415b85c70f16)) (q (w 0x1541208277097e 0x102c3248445056a 0x19043228041005a 0xb54326839306da) (w 0x191c321804d117e 0x1024493864e8083 0x9dc44686490566 0xadc1478647009a)))) (q (q (q (w 0xe8c3fd80410fea 0x1922020c6430c76 0x18ec3fd80410072 0xb1a01cc3a30c86) (w 0x431b863f0152 0x193c25d82b5047a 0xcc2020c64d005a 0x193c00082ef0b42)) (q (w 0x1043b2863f0806 0x190c45f83a70726 0x1934322803905ea 0x147404e40418c92) (w 0x57c1f184f90666 0x235c2b240558976 0x6bc02a836907b2 0x175c32086390c62))) (q (q (w 0x1562278123048e 0x12041f1855b0359 0x15427584e907b2 0x12ec32086390c62) (w 0x91c2eb82410be2 0xaca02ac44f0246 0xcb41c184a30812 0x136402a863f116a)) (q (w 0x90412385e10bae 0xe4c01684bb042a 0x116c32188bf05aa 0x19243268041085a) (w 0xab41c1896080ab 0xe8c1d3864300aa 0xc7a020c64f0082 0x15611e86370806))))) (q (q (q (q (w 0x1f9414a40418082 0xc5c3cd827704ea 0x16444680ce80b3 0xe94336405984ee) (w 0x28420482b304ea 0x9dc15e87e5111a 0xc632786490062 0x17c419680e30059)) (q (w 0x8c44ff807d06d2 0x182a02dc47907ba 0x16c317803100b2 0xe8c32188bf074e) (w 0x100402a80390c9a 0x191c32786490806 0xd0c05640318082 0x12ec1b140599362))) (q (q (w 0x894164802d00b7 0x190c45f80590c6e 0x19241fc80550c9a 0x18fc02086470c9e) (w 0xd7423040598062 0xd0c15b88c70812 0x8c402d802d0f3a 0xc431f80590492)) (q (w 0xfe4327864908f2 0x191c32683a300aa 0x219c4d640318082 0x171c0d884c30aca) (w 0x90417e82b5062a 0x18e431884790556 0x22fc16a83930c82 0x10401c86470c86)))) (q (q (q (w 0xc4322864d088a 0xc602a86490c9e 0xe6319864301e9 0x18bc020c1850561) (w 0x192404f850d0c16 0x15631980390c6e 0x154066881d0c65 0x193c15e810280ab)) (q (w 0x22b400b863b0c8e 0x18bc31f86370c92 0xbb40168633022e 0x9404c862f0446) (w 0x15404880a7004e 0x5e01c86370c6a 0x1fac14483dd0c9d 0x18bc0c289590a9e))) (q (q (w 0x264305832d0c7e 0x14cc1c3838d014e 0xe431b801700f6 0x5e50b80310c92) (w 0xcd431f839b0e29 0x2072018c16902de 0x93c17e4039814e 0x171c22783150932)) (q (w 0xaec09e40558482 0x219c12881f303ee 0x436640598aca 0x1f625d82ae80bf) (w 0x11fc166409d866a 0x78c0aa40a187b6 0xb2056c1210332 0x126c0d440cf8686)))))) (q (q (q (q (q (w 0x3d60d0802c81c7 0xb2081c4b10059 0x104c0164109896a 0x48e24d84188233) (w 0xd1a09ec4af0059 0x126c1a541558936 0x5be0d1802c82b3 0xb20b9c49b082d)) (q (w 0x24c401641758f02 0x60e474802c82ef 0x46a0c5c74d0059 0x1d6c016411b8936) (w 0x67e3be802c8323 0x12aa0d0c1bb0059 0x126c43441a38936 0x6a64fe802c834f))) (q (q (w 0x27c20d6c49b13dd 0x24ac01641af8936 0x6ce1b8802c8363 0xb20ddca270059) (w 0xae401641cb845e 0x78e24d830483b3 0x320f3c49b052d 0x2254016400d8936)) (q (w 0x7c624d834883db 0xb20a0c49b0281 0x126c0934035806a 0x59624d8164824f) (w 0x81a0fac8f10059 0x179401642078936 0x1c6038802c8413 0xa4a107c8210059)))) (q (q (q (w 0x1ee401642218936 0xb6268802c844f 0xef2046c49b0119 0x1ebc363422d8936) (w 0x8ee1818192845f 0x86c021804b0645 0x12e05281490432 0xf74114824d0415)) (q (w 0x10c283420b812a 0x8a604c882a8433 0x93600b80d10491 0x1e3c06689d700ee) (w 0x4346424f819a 0x1af2128c69d000a 0x271a02fc23d00be 0xcb40814257888a))) (q (q (w 0x98e08c87688207 0x9fe32180d10cbd 0xa0626a80d30a81 0xa1631580d30cd1) (w 0x48a0d3c0a5034d 0x52441e41238b8a 0xd420d3c1a70092 0x24f440e4289866a)) (q (w 0xe72147c82d014a 0x10c14781110246 0x16b40dc4123834e 0x81c4d0889703ce) (w 0x9440b2812304a2 0x7940ad41238246 0xad44fd8395072e 0x111436a86790836))))) (q (q (q (q (w 0x215413788170ece 0x91c455807f04ee 0x56e025800480ff 0x66c40741a78d82) (w 0x6c413880a90236 0x1b0421281570856 0x3dc4d48601047a 0x1cb208dc0fb01fa)) (q (w 0x46e08d870b0002 0x894396415b82b6 0x10ac21281908337 0x65c1e1419184e2) (w 0x1d9c40b854f07b2 0x9bc12082d906a2 0x46c36a8679048e 0x14d40d78721066a))) (q (q (w 0x1c2c27d87290322 0x3dc0ad86c10336 0x197a0c8c0fb01fa 0x18840c2828b0452) (w 0x1ec08d800513ba 0x56c0c886c10e42 0x65e02d871c82b7 0x3ec07b80fd0581)) (q (w 0xa4e036894a83cb 0x3dc13583a90025 0x8dc0c287208027 0x1884009864301aa) (w 0x79408d80db01b2 0x56c07e80f703fe 0x6340d340138322 0x3f407b8281034f)))) (q (q (q (w 0x9ae32f811b01f6 0x9142ac81e5034d 0x4c32f811b02b6 0xea403b806a834f) (w 0x9ac07081a704fe 0x9142ac81910026 0x7fc0f2811b04e2 0x4e0ad80fd01ee)) (q (w 0x46c360819b06a5 0x27a2035c72903d6 0x7840fc864301c6 0x6a4394811b06a6) (w 0x1b040cd84250856 0x65a071c0fd0026 0x10a400287210702 0x38c29a811b0e52))) (q (q (w 0x1094009842b0352 0x56e07d80f701fa 0x85c196818f06a1 0x197c1f480a31362) (w 0x6bc0ad821d0462 0x3f407b80e30a6a 0x10ac0d4811b01f6 0x197a051c4250026)) (q (w 0x874118800502e2 0x14d40f2811b06a6 0x28c355806b80d6 0x28e07d80f701fa) (w 0x3f407d81c500d5 0x9c40aa406b81ee 0x56e1f489b081c7 0x10ac0d880e3123d))))))) (q (q (q (q (q (q (w 0x4a43904171884a 0xf5c00283810e3a 0x56c32f823102e2 0x10940d8853501c6) (w 0x4c08d84290856 0x3dc07e80fb0146 0x1ba2071c06b0d56 0x212c38e827d1366)) (q (w 0x61426a872904ae 0x22ac3c387210202 0xd4c12382e903c2 0x109c212859b1432) (w 0x1ac35580130236 0x28c27d86c10336 0x38c07b80fd01f6 0xba2035c11b000a))) (q (q (w 0x38c360819b0236 0x9ec048809e8147 0x14390818509aa 0x1ac107818f0146) (w 0x3dc07186c10336 0x1ae08d80fb01fa 0xf4c32f801d0171 0x24406683d7015e)) (q (w 0x63c0cd81c904f6 0x6c410786c1046a 0x11e4035842b084a 0x3ec07b85350e3a) (w 0x76009872101fa 0x7dc0f983951419 0x19e426d82b50486 0x46c12387670daa)))) (q (q (q (w 0xdbc237409f888a 0x83c00e86c1031e 0x1ca404f81ad0362 0x10ac21285350e42) (w 0x3f407d84fb0852 0x1b447f401d81ee 0x83c0c781a50456 0x1c8204fc6ab01fa)) (q (w 0x1ca404f81af00fe 0x46c00e86ab03ca 0x4c29a806b019a 0x3dc07e80fb09f6) (w 0x260414786c0803b 0x79421d809f0202 0x7438c859b0d56 0x3340098427084a))) (q (q (w 0x46c123853d00d6 0x4c127806a8027 0x622009c11b000a 0x63c0e5401d8bd2) (w 0x1fe00980fe80d7 0x7b204fc0131415 0x4c46440a38026 0x2e6009831c815f)) (q (w 0xe22071c01302c1 0x1cc05e40138026 0x97c1308320817b 0x97c130888681ef) (w 0x97c130807c81f7 0x974061819280fb 0xcfc07d40c384be 0x94c10c86d881f7))))) (q (q (q (q (w 0x97402481170272 0x13434381c504c2 0x1b4061404985ea 0x96c13982330b32) (w 0x3f617a804d04be 0x1b7a07dc23d01f5 0x96c12388ab070a 0x1b6c36b823d04c2)) (q (w 0x17141b940ff8d6e 0x7a40808033091a 0x22342178435040a 0x91c13b88ab0fca) (w 0x1a1c130825d04b6 0x12436786db0dae 0x9ca024c23f01fe 0x2ac36940ff847e))) (q (q (w 0x9741b380910326 0x249c37040ab84be 0x1b6413b888d022f 0x98412e80ab0237) (w 0x3fc2cc823f0db6 0xcfc25440ab8d0e 0x97c13080ab031e 0x3ec35b40ab847e)) (q (w 0x143432b40ab8156 0x64c07dc091012a 0x18e20adc25f04ba 0xbfc03680731322) (w 0x56c36981a10da2 0x46407f8599129e 0x12405582630d6e 0x1a1a039c1c50d0e)))) (q (q (q (w 0x124055811906f6 0x81401980728093 0x97412d80490d9e 0x97408d80ff0af2) (w 0x12611f86db04c2 0x62c14680af123d 0xfe448f4073819e 0x60a039c0cf00e6)) (q (w 0xb8c17f86b700da 0x249c2de888d1012 0x1b8409981190db2 0x1cc34381110db6) (w 0x124350826104ba 0x16ac2dd811680e7 0x98412e825b070a 0x1b5c36c86df0db6))) (q (q (w 0x5bc44b40ab80e6 0x1e2c17186b70296 0x1b6c05586df070a 0x124350826104b6) (w 0x1ce34380730dae 0x27a055c0cf109d 0x20540a88035037a 0x1c2057c0f501f2)) (q (w 0x9bc03685930602 0x97c12e825b0466 0x1b4c00080490d42 0x46436c40cf80e6) (w 0x22341c289270dae 0x2440c985970f16 0x97412d807103b2 0x5bc36d825f04c2)))))) (q (q (q (q (q (w 0x1b8436f80490d42 0x1b4403d80730da6 0x12435086e1019e 0x33c07e80ec819f) (w 0x1b3c36880730da6 0x195c11182ce81f3 0x8a404880cd0b32 0x1ec44580c90186)) (q (w 0x1cc36980cf0d6e 0x12435080f90d9e 0x1b3c34380470d0e 0x1cc07d86d2808f) (w 0x97411d80cf0d6e 0x33c35b823d04be 0x12061c0730da6 0x195c11e80db13ae))) (q (q (w 0x164c12f8193012a 0x30c01982050ae6 0x1b4c12e825b008e 0x11e06786b700e6) (w 0x31409b839b0c71 0x1b4c2ec80a9129e 0x97c12d800101ee 0x1adc0ab86d1008e)) (q (w 0x1243508687047a 0x11c36f86e100fa 0x11e04986c68003 0x3b2024c0d10319) (w 0x1a5a039c14d029e 0x1b1a023c23d008e 0x9441e86c30422 0x324106866f00da)))) (q (q (q (w 0x1b2c2d080070176 0x1eec11f869f103a 0x1f63dd8043047a 0x16342ac834504b1) (w 0x137c3b582028127 0x8f4365820d088a 0x8f403440a9809a 0x5f4049816880d3)) (q (w 0x77c13e817900da 0x6dc00380690086 0x1eec02681fd0402 0x83406d86c3019a) (w 0x8f434f807d01be 0x15c3634093847e 0x774036807b000e 0x8fc34f86c30126))) (q (q (w 0x1b2c03e80df0c6e 0x9d44254093847a 0x171c03d875d071e 0x2a4101839300d2) (w 0x1b2c0498101088a 0x185406f86c3009a 0x1a7c023807d01c2 0x232049c23f047a)) (q (w 0xb6c3c240c38822 0x57c152812506b2 0x214231846709ba 0x22342f08259010e) (w 0x162440585590a1e 0x19c40c4801d0b1a 0x1b1436580cd0d7e 0x1c0d5813902fa))))) (q (q (q (q (w 0x2bc036807d00d2 0x215c29984410812 0x83431b804d05ea 0x20f407180f5021a) (w 0x104404689bb0086 0x1a7c04987bb0222 0x76000823d047e 0x6fc00e832d0211)) (q (w 0x23407180f51412 0x10c20889bb107a 0x8f434f80930222 0x17a00ec7bb047e) (w 0x20f442b802907aa 0x8fc34f810b0086 0x17e11e801d0f76 0x1c3378211008d))) (q (q (w 0x1b403a807b041a 0x1a7c00e810b03ba 0x8f436587bb047e 0x21611e86c300d3) (w 0x1f411e80a902d9 0x7ec0fe866f008e 0x7402f86c3010a 0x17e11f823d0d3e)) (q (w 0x1eec00e810b0381 0x1f611f823d0d3e 0x1a611e86c300d2 0x283c0f1813d0595) (w 0x17c03e80691412 0x1a7c3dd801d0216 0xf4a00ec23f047a 0xa412880b707fe)))) (q (q (q (w 0x5bc0fa8a090042 0x19a02fc01d014a 0x59c134826d0a62 0x48c0aa81590282) (w 0xbca02fc01d00be 0x18cc34d876703f2 0x209c4ff80750bee 0x79c34a83d70ca2)) (q (w 0x1a740b2891f0172 0x3cc02f814704a2 0x19e345801d0246 0x19e03381110185) (w 0x70c3de814700fd 0x76c0878035014a 0x19c0dd816f0366 0x17e023801d00be))) (q (q (w 0x11c434a80e5008d 0x18440b5865107ae 0xdc0a080b90abe 0x14cc128869d0046) (w 0x5d40798147017e 0x1684178804b013e 0x74026805f00f6 0x3cc05981b88047)) (q (w 0x4ac08a87050282 0x12c0ee802d017e 0xdb403d85a105e2 0x209a016c023003a) (w 0x32a02fc01d03ce 0xcd41bc86951102 0xb4345805f0d1a 0x2940b9804d0d26))))))))) (q (q (q (q (q (q (q (w 0x8c46e818f003a 0x1a34103889680bf 0x10d42d8894f067a 0x75419486950816) (w 0x454079805f00da 0xb4345827d003a 0x40402680230d26 0x18cc02b804680bf)) (q (w 0x77434d806d00ea 0x1a4c016868b00be 0x2cc484402d8046 0xa40d880c707a6) (w 0x39c0fa84150042 0xd407980a502ee 0xb4011801d033e 0xb600e882d0047))) (q (q (w 0x75401181430039 0x3a400e80a5005a 0x72011c023003a 0x7f4003402d814a) (w 0x52400e40358046 0x35444e825880bf 0x163402885590c22 0x9d41488169123a)) (q (w 0x1fc0978135044e 0x824438806d043a 0x13417a812300e2 0xd401681fd03c2) (w 0x51c01180890c66 0x6e02f801d0036 0x1c42f0875d0425 0x15c222806d09be)))) (q (q (q (w 0x8c0f0801d009a 0x11c01a839b005a 0xd41cd801b0d26 0x1a5401180890c66) (w 0x1a6c02f801d029e 0x94200dc02100be 0x8c0fe801d03ce 0xb400e81f50196)) (q (w 0x86c00e40218036 0xd40e88020806b 0x86011802d0036 0x8c10d81d11059) (w 0x84016801d0036 0x74c0e780968037 0xb400e80230036 0x248c0b180128043))) (q (q (w 0x73c010803504a2 0x74011802d0036 0x14009c23f0016 0x4c1178352800b) (w 0x76009826e8037 0x952010c01301b9 0x4c0e640238026 0xd60098214805b)) (q (w 0x902023c0130455 0x4c121404d8026 0x15e009824480a3 0x9ca02fc013048d) (w 0x4c13b40678026 0x1c6000856880d3 0x99203ec0010ac9 0x427b407f8002))))) (q (q (q (q (w 0x21e009858a810b 0xaaa041c0130105 0x4c11c40898026 0x24e00982b4811b) (w 0x8da04bc01305d1 0x4c0c0409f8026 0x2be00983068153 0x672059c01306c5)) (q (w 0x4c18940b78026 0x2fe00983528173 0xbda007c013001d 0x4c05040c38026) (w 0x400980588143 0x166009809c8003 0x15202dc01300b5 0x4c11940558026))) (q (q (w 0x31e0098128813b 0x2f201dc0130075 0x4c14440bd8026 0x32e06986648027) (w 0xd12067c17d012d 0x2074052c0a50132 0x35604f803b019a 0x4040ea808d0395)) (q (w 0x1ec383801f139e 0x1cfc39b80a70192 0x94021883d082a 0x7c0668096803f) (w 0x9402180a502f6 0x125200fc8af02fa 0x155442a874513aa 0x11dc05280cd0046)))) (q (q (q (w 0x9c457847102fa 0x8e0128043107a 0x2ec32780d1012d 0x10c05280990cd6) (w 0x7c01188af02fa 0x3540f5874a803f 0x22bc0be801f0d6a 0x8e0bd8004803f)) (q (w 0x1dcc1bf84b90205 0x1840ca81b4804f 0x146410f81f3098e 0x41c293808500fe) (w 0x1fe0a683ea80c3 0x29c021802b12e9 0xae236807f05a6 0x1f203fc12d121d))) (q (q (w 0x14c4002407d90ce 0x514002408582fa 0xf601e800481ab 0x12021c0430009) (w 0x4bc07140dd93ae 0x372070c17902f6 0x4c400a40e3819a 0x4200ac04f00a6)) (q (w 0x13e06680e3023a 0x932029c9dd0009 0x1efa072c04f01b2 0x13c01b80e500ee) (w 0xe001874a809f 0x136a03bc0b10009 0x207400240b18186 0x39608880048187)))))) (q (q (q (q (q (w 0x2b2016c1010059 0x153c15380630496 0x18e00e87ed009a 0x44403f80e1121d) (w 0x1260fc804880ff 0x1acc3a58225050d 0x1fe03f8004815b 0x1c9c35980630e95)) (q (w 0x3860f0809e80c7 0x2161a28085012d 0x1b32007c025001d 0x1b2c36286c700b6) (w 0xc340f58002804b 0x38607081dc80b7 0x39e09d815d08c5 0x26b424c815f0115))) (q (q (w 0x11140f981f70496 0xe1400489da8117 0x102c12b80e70a32 0x192432086310c8a) (w 0x11ec24940098c8e 0x4040eb40e785ae 0x9d4196884b0a76 0x1c03c8833071a)) (q (w 0x11fc24080f100e2 0x78414d820d03ee 0x175c26d80510106 0xe4c2a785e11156) (w 0x24c026805f088a 0x1afc33886c30d8e 0x108427440798976 0x28c49c40838846)))) (q (q (q (w 0x1cd419e87148127 0x1c1cb805481d3 0x13140584055809e 0x20434040b183e6) (w 0x20607580ef0cf6 0x137a075c11f0de5 0x86400240ed83de 0x3c6089800481df)) (q (w 0x3ce05382d30441 0x1b2a01cc0390009 0x1872076c63701da 0x3d6316860d0416) (w 0x1b2c3a582790e29 0x185418b808881ef 0x25ca044c6cd0d72 0x16940388035038e))) (q (q (w 0x1640508013081a 0x1b3436586bd0976 0x4e033894f0d8e 0x1201ac4110009) (w 0x20ac00240599376 0x2863b8800480e3 0x1207cc81b0009 0x12c00240fb82a6)) (q (w 0x26e04d80048097 0x1207ec8570009 0xac002401f803e 0xae0278006800b) (w 0x3b408287c50179 0x2f63658637136a 0x3ba06bc0d70a8d 0x36430a40ed838a))))) (q (q (q (q (w 0x3fe0c2809e81df 0x2fc0c280ef0689 0x1b2c14d86c705c2 0x36c06e40ef838a) (w 0x2fc0f580628207 0x3bc0818345038a 0x40401a406388b6 0x4160718062806b)) (q (w 0x185448380a70025 0x1afc082865501a6 0x18c015842d08b6 0x210413d401381da) (w 0x7ac02382930122 0x24448340478332 0x38c0238285015a 0x18c0e280570a12))) (q (q (w 0x34c31640138026 0x46403b40478cd6 0x188a009c01301da 0x1f2031c73706ca) (w 0x1544d68361098a 0x1b2c14d844513f6 0x17842e386bf0ce2 0x2bc04e834f009a)) (q (w 0xd0430a805300da 0x1b0c07886b904fa 0x1b3423c80cd038a 0x1342e386c50d8e) (w 0x1de077802b0026 0x29c0528675018d 0x1b34362881901ae 0x1b401680fc80fb)))) (q (q (q (w 0x14c483803d005b 0x1ae41a08615013b 0x71414d80bd00fa 0x4c36286cd08f2) (w 0x1784225894f00ee 0x13402b80670b8e 0x3bc01580cd0d8e 0x2fc08183448057)) (q (w 0x1de00981c500b6 0x206203ec0db0a8d 0x11406f8991005a 0x24409f82ea805b) (w 0x2c427c89070a4a 0x894486817f00de 0x20438d873f144a 0x1342f885e10a9e))) (q (q (w 0x15c225809c814b 0x1541f08000813b 0xd5c0c286190c1a 0x2cc058803b0106) (w 0x26c1a28047018e 0x16c052809d005a 0xc0158081038a 0x17c42f085c70a9e)) (q (w 0x1dc02b844b009a 0x37400840018026 0x16c0668001013a 0x60098077038a) (w 0x33431380dd0195 0x16c000809d0007 0x603b8013038a 0x1bc15340138016))))))) (q (q (q (q (q (q (w 0x3ec064402b8e7e 0x1f0c061402d8086 0x3fa01dc04f019a 0x11e3638615041a) (w 0x5c124804901ed 0x18fc024865c802f 0x1d5c15b83270e2a 0x16642f88017000e)) (q (w 0x19c02685590a12 0x2443ea83cb00ae 0x26440298047128e 0x5e009804501f6) (w 0x3ec00b809305a1 0x2a00bc013008a 0x400b80cd005a 0x7e44c98008802f))) (q (q (w 0x3dc04b812103e6 0xd141248025017e 0x16642f888ab0b76 0x13402f801d0a12) (w 0x1f41e5805700ce 0x5c0098001008a 0x1ec05183b48013 0xa406780f8802f)) (q (w 0x1f41a280170eae 0xec0098009008a 0xd6c20288188013 0x394022802301fa) (w 0xba004c0090026 0x29c03840178132 0x82011c1f100f6 0x394011402180ea)))) (q (q (q (w 0x8e004807b0346 0x27a012c04300fd 0xa615380970116 0xb636580790d99) (w 0xbe009802301e5 0x49c37a84a500a1 0x1a43c584450426 0x18ac1b2874a8077)) (q (w 0xbc031802b0076 0x8c0038009005a 0x7c2016c08f0026 0x24016801300f6) (w 0x1b0c05a8614805f 0xee00486cb0d72 0x11143a988550051 0x212a014c0690f16))) (q (q (w 0x61430c827d006a 0x1a43c5845b0052 0xc6c14180608053 0x12641c280e702be) (w 0x102c12b89ad012e 0x186437681850152 0x215400e80090002 0x1d4c02b8559111a)) (q (w 0xd6034878b088a 0xa401a82130181 0x1e2c42a8009088a 0x1f54334402980d2) (w 0x61405b828b0066 0x2401486f30c56 0x26c322402980a6 0x27c04b81f9108a))))) (q (q (q (q (w 0xa439a8623030a 0x1a442a80530076 0x1b94075800c8053 0x3a437b82fa801b) (w 0x1d4018800d04fa 0x1c116802900da 0x17c4a785d7005e 0x4c004802d00ce)) (q (w 0x1640be80e0801b 0x1d437180ae8053 0x234080802900da 0x1c1d080f30e72) (w 0x2437780130046 0xa600687430e62 0x1b41cd803f0c91 0x8c003833d010e))) (q (q (w 0x19c4a780290e22 0x3437787310e86 0x25a006c0090026 0x2e2011c185108a) (w 0xa60048619075a 0x2400080ab0015 0x1b142228088805b 0x1404780090d96)) (q (w 0x18ac0208668805f 0x10c4c9860a8063 0x111401382030736 0x21542f0894f0062) (w 0x1a402680670052 0x36c01c4027882a 0x1c013802e8053 0x4c0028029011e)))) (q (q (q (w 0x188a002c00d005a 0x23c01480050046 0x192405380c4800b 0x1d0c014801b03f2) (w 0x1600080050d5e 0x28403980431221 0x40c1a2809702fa 0x19bc10684de800f)) (q (w 0x1114029802100f6 0x8e36586c30076 0xac3f1818501e9 0x15c2848559068a) (w 0x19c2cc804d0be2 0x241c01e800e804f 0x8c1a280270fc6 0x15c2ac806910aa))) (q (q (w 0x14003804d0bc2 0x172007c0130206 0x7cc0c9827b0276 0x48415e8095075e) (w 0x1c443a187390fc6 0x6c38f86c70dde 0x40c007822f0cca 0x166402b85590002)) (q (w 0x14004800700ce 0x40c0424005801a 0x52002c013000a 0x11c4245885b04ce) (w 0x3542c780730032 0x1e01e8021120e 0x9240328279003d 0x1d9c3f688170046)))))) (q (q (q (w 0x17c00e88550b32 0x40c010806900ce 0x140058907011e 0x1ac0c340098002) (w 0x7400b87ed068a 0x1054081808f0012 0x241c0108091000e 0x1400580cd009e)) (q (w 0x10c05d40078002 0x2c06681030022 0x1e00380050002 0x241c072803d01f9) (w 0x26000800b000e 0x40c00880750049 0x1400580070012 0x34432440078002))) (q (w 0x36401b86650176 0x2c0038003019a 0x258001000a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1963 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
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
  intro h23 h32 h55 h59 h61 h67 h69 h73 h79 h95 h96 h97 h112 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404632 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z1446 u96 96) u124 124),(R u128 (R u112 Z2478 112) 128),Z3882⟩,⟨Z572,Z1765,Z2768,(R Z4015 u126 126)⟩,⟨Z917,(R Z1983 u55 55),Z3328,(R Z4120 u120 120)⟩,⟨(R u32 Z1199 32),(R Z2196 u59 59),Z3706,(R u32 Z1199 32)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u32 Z1502 32),(R u34 (R u18 Z2560 18) 34),Z3911⟩,⟨(R u69 Z653 69),(R u34 Z1811 34),Z2922,Z4036⟩,⟨(R u18 Z981 18),Z2041,Z3495,(R Z4146 u120 120)⟩,⟨Z1265,(R Z2245 u48 48),Z3763,Z1265⟩⟩,⟨⟨Z336,(R u63 Z1566 63),(R (R Z2646 u119 119) u123 123),Z3932⟩,⟨(R u79 Z755 79),Z1880,Z2972,Z4058⟩,⟨Z1051,Z2096,Z3589,(R Z4162 u120 120)⟩,⟨(R u82 Z1331 82),(R Z2299 u61 61),Z3808,(R u82 Z1331 82)⟩⟩,⟨⟨Z469,(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3955⟩,⟨(R u112 (R u79 Z812 79) 112),(R u34 Z1922 34),Z3194,(R Z4101 u126 126)⟩,⟨(R u82 Z1103 82),(R u98 Z2152 98),Z3635,(R u82 Z1103 82)⟩,⟨Z1394,Z2349,Z3858,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1469 u61 61),Z2488,Z3886⟩,⟨Z597,Z1777,(R (R Z2801 u120 120) u126 126),(R Z4022 u23 23)⟩,⟨(R Z940 u23 23),(R (R Z2005 u111 111) u119 119),Z3339,Z4125⟩,⟨(R (R Z1232 u96 96) u120 120),Z2211,Z3721,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1510,(R u98 (R u82 Z2586 82) 98),Z3915⟩,⟨(R u79 Z660 79),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z4042⟩,⟨(R u82 Z997 82),(R u112 Z2055 112),Z3505,(R Z4150 u124 124)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u112 Z2256 112),Z3784,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u79 Z346 79),(R u32 Z1614 32),Z2654,(R Z3936 u120 120)⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R u69 Z1887 69),Z2984,Z4062⟩,⟨(R u69 Z1063 69),(R (R Z2115 u73 73) u97 97),Z3595,(R Z4166 u126 126)⟩,⟨(R Z1363 u59 59),Z2309,Z3827,(R Z1363 u59 59)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R u98 Z1736 98),Z2732,(R Z3959 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),(R (R Z3199 u61 61) u64 64),Z4107⟩,⟨(R u82 Z1115 82),(R u98 Z2161 98),Z3649,(R u82 Z1115 82)⟩,⟨(R u32 Z1400 32),(R u112 Z2359 112),Z3862,(R u32 Z1400 32)⟩⟩⟩,⟨⟨⟨Z185,Z1479,Z2513,(R Z3900 u23 23)⟩,⟨Z618,(R (R Z1794 u67 67) u97 97),Z2878,(R Z4027 u23 23)⟩,⟨Z961,Z2011,Z3445,(R Z4129 u120 120)⟩,⟨Z1236,(R (R Z2222 u111 111) u123 123),Z3733,Z1236⟩⟩,⟨⟨Z288,(R u32 Z1516 32),(R (R Z2616 u55 55) u59 59),Z3920⟩,⟨Z694,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z4047⟩,⟨(R u82 Z1008 82),Z2067,Z3525,(R Z4154 u120 120)⟩,⟨(R u18 Z1303 18),Z2276,Z3791,(R u18 Z1303 18)⟩⟩,⟨⟨Z402,(R (R u32 Z1628 32) u64 64),Z2665,(R Z3943 u23 23)⟩,⟨(R u32 Z789 32),(R u69 Z1894 69),(R (R Z3017 u124 124) u126 126),Z4081⟩,⟨(R Z1071 u81 81),(R u34 Z2122 34),Z3615,(R Z1071 u81 81)⟩,⟨Z1370,(R (R Z2325 u111 111) u125 125),Z3832,Z1370⟩⟩,⟨⟨Z520,(R u98 Z1742 98),(R (R Z2750 u119 119) u125 125),Z3985⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R u63 Z3246 63),Z4111⟩,⟨Z1167,Z2172,Z3680,Z1167⟩,⟨(R u32 Z1406 32),(R u63 Z2394 63),Z3873,(R u32 Z1406 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1497 u95 95) u125 125),(R (R Z2539 u81 81) u97 97),Z3906⟩,⟨(R u79 (R u69 Z646 69) 79),(R u34 Z1800 34),(R (R Z2884 u55 55) u64 64),(R Z4031 u23 23)⟩,⟨Z970,Z2027,Z3488,Z4142⟩,⟨Z1248,Z2232,Z3739,Z1248⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1550 u96 96) u126 126),(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨Z721,Z1854,Z2965,Z4053⟩,⟨Z1023,Z2083,Z3572,(R Z4158 u120 120)⟩,⟨(R u82 Z1319 82),Z2283,Z3801,(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z423 1),(R (R u32 Z1632 32) u64 64),(R (R Z2699 u120 120) u124 124),Z3949⟩,⟨(R u79 Z805 79),(R u34 Z1910 34),(R (R Z3092 u59 59) u64 64),Z4093⟩,⟨(R u18 Z1083 18),(R u34 Z2137 34),Z3619,(R u18 Z1083 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2335,Z3840,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z548,Z1752,Z2755,Z4002⟩,⟨(R u82 Z910 82),Z1960,Z3321,Z4116⟩,⟨(R (R Z1180 u95 95) u119 119),Z2183,Z3686,(R (R Z1180 u95 95) u119 119)⟩,⟨(R u32 Z1413 32),(R u128 (R u112 Z2473 112) 128),Z3877,(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1447,(R u128 (R u112 Z2480 112) 128),Z3883⟩,⟨Z586,Z1766,Z2778,(R Z4017 u23 23)⟩,⟨Z926,(R Z1984 u55 55),Z3331,Z4121⟩,⟨(R u32 Z1200 32),Z2198,Z3716,(R u32 Z1200 32)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u32 Z1503 32),(R u34 (R u18 Z2561 18) 34),Z3912⟩,⟨Z654,(R u34 Z1813 34),(R (R Z2933 u59 59) u61 61),Z4038⟩,⟨(R u18 Z985 18),(R u112 Z2042 112),Z3496,Z4147⟩,⟨Z1274,(R u112 Z2250 112),Z3765,Z1274⟩⟩,⟨⟨(R u79 (R u69 Z340 69) 79),(R u32 Z1607 32),Z2647,Z3933⟩,⟨(R u79 Z761 79),Z1881,Z2977,Z4059⟩,⟨(R u69 Z1052 69),Z2102,Z3591,(R (R Z4163 u120 120) u124 124)⟩,⟨(R u82 Z1332 82),(R Z2300 u61 61),Z3809,(R u82 Z1332 82)⟩⟩,⟨⟨Z471,(R u34 Z1719 34),(R (R Z2722 u55 55) u61 61),Z3956⟩,⟨(R u112 Z816 112),(R u98 Z1932 98),Z3195,Z4103⟩,⟨(R u82 Z1107 82),(R u98 Z2154 98),Z3639,(R u82 Z1107 82)⟩,⟨(R u32 Z1395 32),(R Z2351 u48 48),Z3859,(R u32 Z1395 32)⟩⟩⟩,⟨⟨⟨Z146,(R Z1470 u61 61),Z2499,Z3895⟩,⟨Z600,Z1778,(R (R Z2805 u120 120) u126 126),(R Z4023 u23 23)⟩,⟨Z948,(R (R Z2008 u111 111) u119 119),Z3341,Z4126⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3722,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z244 69),(R u32 Z1512 32),(R u98 (R u82 Z2587 82) 98),(R Z3916 u124 124)⟩,⟨(R u69 Z664 69),(R u98 Z1828 98),Z2947,Z4043⟩,⟨(R u82 Z998 82),(R Z2060 u120 120),Z3510,(R Z4151 u126 126)⟩,⟨Z1288,Z2258,Z3786,Z1288⟩⟩,⟨⟨Z353,(R u32 Z1617 32),Z2655,Z3937⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u69 Z1888 69),Z2989,(R Z4063 u124 124)⟩,⟨Z1064,(R (R Z2116 u73 73) u97 97),Z3596,(R (R Z4167 u124 124) u126 126)⟩,⟨(R Z1364 u59 59),Z2320,Z3828,(R Z1364 u59 59)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z1737 98),Z2745,(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),(R (R Z3200 u61 61) u64 64),Z4108⟩,⟨(R u82 Z1120 82),(R u98 Z2163 98),Z3661,(R u82 Z1120 82)⟩,⟨(R u32 Z1401 32),(R u112 Z2368 112),Z3864,(R u32 Z1401 32)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1494 u95 95),Z2525,Z3901⟩,⟨Z625,(R (R Z1795 u67 67) u97 97),(R (R Z2880 u55 55) u64 64),(R Z4028 u23 23)⟩,⟨(R (R Z964 u67 67) u81 81),Z2014,Z3449,Z4130⟩,⟨Z1239,Z2223,Z3735,Z1239⟩⟩,⟨⟨Z300,Z1534,(R (R Z2619 u55 55) u59 59),(R Z3922 u23 23)⟩,⟨Z713,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),(R Z4048 u124 124)⟩,⟨(R u82 Z1009 82),Z2070,Z3553,Z4155⟩,⟨(R u18 Z1306 18),Z2277,Z3792,(R u18 Z1306 18)⟩⟩,⟨⟨Z403,(R (R u32 Z1629 32) u64 64),Z2670,Z3944⟩,⟨(R u32 Z791 32),(R u69 Z1898 69),Z3085,Z4083⟩,⟨Z1076,(R u34 Z2128 34),Z3616,Z1076⟩,⟨Z1375,(R (R Z2326 u111 111) u125 125),Z3833,Z1375⟩⟩,⟨⟨Z522,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2751 u125 125),Z3993⟩,⟨(R u82 Z906 82),Z1955,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z4112 u124 124)⟩,⟨(R Z1176 u95 95),Z2175,Z3682,(R Z1176 u95 95)⟩,⟨(R u32 Z1407 32),(R u63 Z2396 63),Z3874,(R u32 Z1407 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1499 u95 95) u125 125),Z2541,Z3907⟩,⟨(R u79 Z647 79),(R u34 Z1801 34),Z2912,(R (R Z4032 u23 23) u124 124)⟩,⟨(R u18 Z971 18),Z2030,Z3489,Z4143⟩,⟨Z1259,Z2233,Z3745,Z1259⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1552 u96 96) u126 126),(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨Z722,Z1860,Z2966,Z4054⟩,⟨Z1032,Z2086,Z3574,Z4159⟩,⟨(R u82 Z1323 82),Z2287,Z3803,(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 (R u1 Z1663 1) 34),Z2700,Z3950⟩,⟨(R u112 (R u79 Z807 79) 112),(R u34 Z1911 34),(R (R Z3093 u59 59) u64 64),(R Z4095 u120 120)⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3620,(R u18 Z1087 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2337,Z3848,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u79 Z557 79),Z1754,Z2756,Z4007⟩,⟨(R u82 Z912 82),Z1963,Z3324,Z4117⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2191 u59 59),Z3691,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1428,(R u128 (R u112 Z2475 112) 128),Z3879,Z1428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1453,(R u128 (R u112 Z2481 112) 128),Z3884⟩,⟨Z588,Z1768,Z2789,(R Z4018 u23 23)⟩,⟨Z937,Z1985,Z3333,(R Z4122 u124 124)⟩,⟨(R u32 Z1202 32),Z2200,Z3718,(R u32 Z1202 32)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u32 Z1504 32),(R u98 (R u82 Z2577 82) 98),Z3913⟩,⟨(R u79 (R u69 Z658 69) 79),(R u34 Z1815 34),(R (R Z2934 u59 59) u61 61),Z4039⟩,⟨(R u18 Z986 18),(R u112 Z2046 112),Z3498,Z4148⟩,⟨(R (R Z1282 u73 73) u81 81),Z2253,Z3773,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u79 (R u69 Z341 69) 79),(R u32 Z1608 32),Z2652,Z3934⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),(R u69 Z1882 69),Z2978,Z4060⟩,⟨Z1053,(R (R Z2112 u73 73) u97 97),Z3593,(R (R Z4164 u120 120) u126 126)⟩,⟨Z1341,(R Z2302 u61 61),Z3813,Z1341⟩⟩,⟨⟨Z472,(R u34 (R Z1729 u2 2) 34),(R (R Z2724 u55 55) u61 61),(R Z3957 u120 120)⟩,⟨(R u112 Z818 112),(R u98 Z1936 98),Z3196,Z4104⟩,⟨(R u82 Z1109 82),(R u98 Z2157 98),Z3641,(R u82 Z1109 82)⟩,⟨Z1398,(R u112 Z2356 112),Z3860,Z1398⟩⟩⟩,⟨⟨⟨Z158,(R Z1471 u61 61),Z2511,Z3896⟩,⟨Z614,Z1780,Z2871,(R Z4024 u23 23)⟩,⟨Z950,(R (R Z2009 u111 111) u119 119),Z3434,Z4127⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3724,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u69 Z277 69),(R u32 Z1513 32),Z2594,(R Z3917 u126 126)⟩,⟨Z671,(R u98 Z1829 98),Z2948,Z4045⟩,⟨(R u82 Z1000 82),Z2064,Z3517,(R Z4152 u126 126)⟩,⟨(R u18 Z1290 18),(R u112 Z2262 112),Z3787,(R u18 Z1290 18)⟩⟩,⟨⟨Z399,(R u32 Z1618 32),Z2656,(R Z3938 u124 124)⟩,⟨Z777,Z1892,Z2990,(R Z4064 u126 126)⟩,⟨(R u69 Z1065 69),Z2117,Z3613,(R u69 Z1065 69)⟩,⟨(R Z1366 u59 59),(R (R Z2323 u111 111) u125 125),Z3829,(R Z1366 u59 59)⟩⟩,⟨⟨Z512,(R u98 Z1739 98),(R (R Z2747 u119 119) u125 125),(R Z3981 u23 23)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1944 98),(R (R Z3201 u61 61) u64 64),Z4109⟩,⟨(R u82 Z1121 82),Z2170,Z3665,(R u82 Z1121 82)⟩,⟨Z1403,(R u112 Z2370 112),Z3866,Z1403⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1495 u95 95) u125 125),(R (R Z2537 u81 81) u97 97),Z3902⟩,⟨Z628,(R (R Z1796 u67 67) u97 97),(R (R Z2881 u55 55) u64 64),(R Z4029 u23 23)⟩,⟨(R (R Z966 u67 67) u81 81),Z2017,Z3456,(R Z4131 u124 124)⟩,⟨Z1241,Z2226,Z3737,Z1241⟩⟩,⟨⟨Z307,(R (R Z1548 u96 96) u126 126),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z719,(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),(R Z4049 u126 126)⟩,⟨(R u82 Z1010 82),Z2076,Z3559,(R Z4156 u124 124)⟩,⟨Z1311,Z2278,Z3799,Z1311⟩⟩,⟨⟨Z404,(R (R u32 Z1630 32) u64 64),Z2671,Z3945⟩,⟨(R u32 Z794 32),Z1905,Z3086,Z4088⟩,⟨(R u18 Z1077 18),(R u34 Z2131 34),Z3617,(R u18 Z1077 18)⟩,⟨Z1381,(R (R Z2328 u111 111) u125 125),Z3835,Z1381⟩⟩,⟨⟨(R u79 Z544 79),Z1746,(R (R Z2752 u119 119) u125 125),Z3995⟩,⟨(R u82 Z907 82),Z1958,Z3317,(R Z4113 u126 126)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2177,Z3683,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 Z1411 32),(R u63 Z2399 63),Z3875,(R u32 Z1411 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1500,(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨(R u79 Z648 79),(R u34 Z1802 34),Z2920,(R (R Z4033 u23 23) u126 126)⟩,⟨(R u18 Z972 18),(R Z2033 u48 48),Z3491,Z4144⟩,⟨Z1260,Z2239,Z3752,Z1260⟩⟩,⟨⟨(R u79 Z334 79),(R u63 (R u32 Z1557 32) 63),(R Z2644 u123 123),Z3929⟩,⟨(R u79 Z751 79),Z1866,Z2968,Z4055⟩,⟨(R (R Z1044 u5 5) u23 23),Z2091,Z3575,(R Z4160 u124 124)⟩,⟨(R u82 Z1325 82),Z2294,Z3805,(R u82 Z1325 82)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1666 1) 34),Z2710,Z3951⟩,⟨(R u79 Z808 79),(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64),Z4097⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),Z3632,(R u18 Z1089 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2339,Z3849,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1763,Z2757,Z4011⟩,⟨(R u82 Z914 82),(R Z1979 u55 55),Z3325,Z4118⟩,⟨Z1182,(R Z2193 u59 59),Z3697,Z1182⟩,⟨(R Z1441 u96 96),(R u112 Z2476 112),Z3880,(R Z1441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1455,(R u112 (R Z2483 u111 111) 112),Z3885⟩,⟨Z590,Z1770,(R (R Z2800 u120 120) u126 126),(R Z4020 u23 23)⟩,⟨(R Z938 u23 23),Z1991,Z3335,(R Z4123 u126 126)⟩,⟨Z1211,Z2205,Z3719,Z1211⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1507,(R u98 (R u82 Z2583 82) 98),(R Z3914 u120 120)⟩,⟨(R u79 (R u69 Z659 69) 79),(R u98 Z1826 98),(R (R Z2935 u59 59) u61 61),Z4040⟩,⟨Z995,(R u112 Z2052 112),Z3500,(R Z4149 u124 124)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u112 Z2254 112),Z3774,(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u69 Z342 69),(R u32 Z1611 32),Z2653,Z3935⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1886,Z2981,(R Z4061 u120 120)⟩,⟨(R u69 Z1057 69),(R (R Z2114 u73 73) u97 97),Z3594,(R Z4165 u124 124)⟩,⟨Z1344,Z2307,Z3826,Z1344⟩⟩,⟨⟨Z498,(R u98 Z1735 98),(R (R Z2726 u55 55) u61 61),Z3958⟩,⟨(R u112 Z821 112),(R u98 Z1937 98),(R (R Z3198 u61 61) u64 64),Z4106⟩,⟨(R u82 Z1113 82),(R u98 Z2160 98),Z3644,(R u82 Z1113 82)⟩,⟨(R u32 Z1399 32),(R u112 Z2357 112),Z3861,(R u32 Z1399 32)⟩⟩⟩,⟨⟨⟨Z159,Z1478,Z2512,Z3898⟩,⟨Z616,Z1789,Z2872,(R Z4026 u23 23)⟩,⟨Z952,(R (R Z2010 u111 111) u119 119),Z3439,Z4128⟩,⟨Z1235,(R (R Z2221 u111 111) u123 123),Z3732,Z1235⟩⟩,⟨⟨(R u69 Z282 69),(R u32 Z1515 32),(R (R Z2615 u55 55) u59 59),Z3918⟩,⟨Z675,(R u98 Z1836 98),Z2958,(R Z4046 u120 120)⟩,⟨(R u82 Z1007 82),Z2065,Z3521,Z4153⟩,⟨(R u18 Z1299 18),(R u112 Z2267 112),Z3789,(R u18 Z1299 18)⟩⟩,⟨⟨Z401,(R u32 Z1623 32),Z2664,(R Z3939 u126 126)⟩,⟨Z788,(R u69 Z1893 69),Z3001,Z4079⟩,⟨(R u69 Z1069 69),(R u34 Z2119 34),Z3614,(R u69 Z1069 69)⟩,⟨Z1369,(R Z2324 u111 111),Z3830,Z1369⟩⟩,⟨⟨Z515,(R u98 Z1740 98),(R (R Z2748 u119 119) u125 125),Z3983⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1948 98),(R Z3203 u64 64),(R Z4110 u120 120)⟩,⟨Z1126,Z2171,Z3670,Z1126⟩,⟨Z1404,(R Z2380 u126 126),Z3868,Z1404⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R (R Z1496 u95 95) u125 125),(R (R Z2538 u81 81) u97 97),Z3904⟩,⟨(R (R Z639 u5 5) u15 15),Z1799,(R (R Z2883 u55 55) u64 64),(R (R Z4030 u23 23) u120 120)⟩,⟨(R (R Z967 u67 67) u81 81),Z2021,Z3458,(R Z4132 u126 126)⟩,⟨Z1242,Z2231,Z3738,Z1242⟩⟩,⟨⟨(R u79 (R u69 Z328 69) 79),(R (R Z1549 u96 96) u126 126),Z2636,Z3924⟩,⟨Z720,Z1852,(R (R Z2964 u123 123) u125 125),Z4051⟩,⟨(R u82 Z1011 82),Z2077,Z3564,(R Z4157 u126 126)⟩,⟨(R u82 Z1316 82),Z2281,Z3800,(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z420 1),(R (R u32 Z1631 32) u64 64),Z2673,Z3947⟩,⟨(R u79 Z804 79),(R u34 Z1906 34),Z3087,Z4091⟩,⟨(R u18 Z1081 18),(R u34 Z2134 34),Z3618,(R u18 Z1081 18)⟩,⟨(R Z1388 u95 95),Z2329,Z3837,(R Z1388 u95 95)⟩⟩,⟨⟨(R u79 Z545 79),Z1751,Z2753,Z3997⟩,⟨(R u82 Z909 82),Z1959,Z3319,Z4114⟩,⟨(R (R Z1179 u95 95) u119 119),Z2179,Z3684,(R (R Z1179 u95 95) u119 119)⟩,⟨(R u32 Z1412 32),(R (R Z2404 u15 15) u48 48),Z3876,(R u32 Z1412 32)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u32 Z1501 32),(R u34 (R u18 Z2557 18) 34),Z3910⟩,⟨(R u69 Z652 69),(R u34 Z1810 34),Z2921,Z4034⟩,⟨(R u18 Z974 18),(R u112 Z2039 112),Z3493,(R Z4145 u120 120)⟩,⟨Z1262,Z2243,Z3756,Z1262⟩⟩,⟨⟨(R u79 Z335 79),(R u63 (R u32 Z1560 32) 63),(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨(R u79 Z752 79),(R Z1874 u5 5),Z2969,Z4057⟩,⟨(R (R Z1046 u5 5) u23 23),Z2093,Z3579,(R Z4161 u126 126)⟩,⟨(R u82 Z1329 82),(R Z2297 u61 61),Z3806,(R u82 Z1329 82)⟩⟩,⟨⟨Z460,(R u34 (R u1 Z1668 1) 34),Z2719,Z3954⟩,⟨(R u112 (R u79 Z810 79) 112),(R u34 Z1917 34),(R (R Z3096 u59 59) u64 64),(R Z4099 u124 124)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3633,(R u18 Z1094 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2348,Z3854,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z565,Z1764,Z2767,(R Z4013 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R Z1982 u55 55),Z3327,Z4119⟩,⟨(R u32 Z1197 32),(R Z2195 u59 59),Z3699,(R u32 Z1197 32)⟩,⟨(R (R Z1442 u96 96) u124 124),(R u128 (R u112 Z2477 112) 128),Z3881,(R (R Z1442 u96 96) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
