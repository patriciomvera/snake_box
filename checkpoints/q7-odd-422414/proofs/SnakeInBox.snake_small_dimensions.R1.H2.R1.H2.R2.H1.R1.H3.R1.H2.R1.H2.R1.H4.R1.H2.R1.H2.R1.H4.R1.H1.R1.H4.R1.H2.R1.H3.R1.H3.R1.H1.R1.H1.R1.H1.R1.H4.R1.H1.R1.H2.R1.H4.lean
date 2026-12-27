import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2387161 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1335354) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046832169) (lf 12322848423038629232654) (lf 1657386792259289136)) (node (node (lf 5301739535) (lf 126457662455886) (lf 5301739535) (lf 5301739535)) (lf 3288702993) (lf 14832804051) (lf 3457297)) (node (lf 47832447000599) (lf 3825639449) (lf 51133398278219) (lf 3490127)) (node (lf 1288081172622131214) (lf 118211393167559) (lf 1908965) (lf 3416479))) (node (node (node (lf 9597689991) (lf 16644333688) (lf 9597689991) (lf 9597689991)) (lf 10994466657705893576714) (lf 62127843434513) (lf 8121131123)) (node (node (lf 927820697673220230) (lf 16107044954) (lf 927820697673220230) (lf 927820697673220230)) (lf 63225610018867) (lf 119311441748167) (lf 3309861)) (node (lf 819738705199775878) (lf 33539064487979) (lf 6510321749) (lf 3539291)) (node (lf 53328528744465) (lf 5973352521) (lf 127558852821158) (lf 9664151568))) (node (node (node (lf 92919001391241) (lf 117659958689846) (lf 92919001391241) (lf 92919001391241)) (lf 11879686315) (lf 132505178595473) (lf 136904835801273)) (node (node (lf 7674638256168252850316) (lf 131956831289446) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094074901) (lf 66526426882121) (lf 3408183)) (node (lf 7969822190145161560200) (lf 499757) (lf 778331) (lf 3457383)) (node (lf 1859747) (lf 50033081278475) (lf 132506789404841) (lf 10201096216))) (node (node (node (lf 11476787339) (lf 15435874362) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 50033618214931) (lf 3187075)) (node (lf 14161240211) (lf 1396146674501828630) (lf 123709622509769) (lf 3506497)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 123709622460577) (lf 3473779)) (node (lf 88858040197222780681601030) (lf 15906480331) (lf 1941613) (lf 10469531676)))) (node (node (node (node (lf 1204363) (lf 737315) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 114363102478534) (lf 132506990739632)) (node (node (lf 3154239495) (lf 14362034262) (lf 3154239495) (lf 3154239495)) (lf 7583703057) (lf 16443449557) (lf 3522841)) (node (lf 3691175943) (lf 8120639513) (lf 12765570287955625001034) (lf 3408215)) (node (lf 2214830097) (lf 118210990497927) (lf 57731273482311) (lf 3359103))) (node (node (node (lf 10134610055) (lf 117659421818926) (lf 10134610055) (lf 10134610055)) (lf 11611234443) (lf 53331750363153) (lf 7852679221)) (node (node (lf 82209907429036952849072136) (lf 15369764960) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878437907) (lf 118761685926086) (lf 3162411)) (node (lf 84628054252200188107210772) (lf 11584825526706189451290) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 123705863938201) (lf 14564270279) (lf 1908841) (lf 123154966773776))) (node (node (node (lf 900812294652502150) (lf 15369420854) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 132506252353737) (lf 1121530463204868280)) (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 12148170901) (lf 53332287332377) (lf 3522871)) (node (lf 50031738724379) (lf 4094107681) (lf 1843297) (lf 3244397)) (node (lf 1482915) (lf 113813212455051) (lf 136905372803241) (lf 123155503644696))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 792729753094504590) (lf 102158438002440724053245970) (lf 3293443)) (node (lf 117108257235091) (lf 828762948696850582) (lf 119311441666201) (lf 3195205)) (node (lf 6936696433977169445004) (lf 1745101) (lf 123709823778976) (lf 3252619)) (node (lf 100616656707719) (lf 14027432077) (lf 16175177933) (lf 123155772080156)))) (node (node (node (node (lf 1105927) (lf 1876003) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 113813011087502) (lf 1085497268139327664)) (node (node (lf 96216999387275) (lf 126458199326806) (lf 96216999387275) (lf 96216999387275)) (lf 97318524493969) (lf 1761367) (lf 3408159)) (node (lf 84023517546404981246148614) (lf 101717107875993) (lf 1810525) (lf 3178841)) (node (lf 6509830169) (lf 127008023044231) (lf 1612345848116297766) (lf 3473791))) (node (node (node (lf 13355901063) (lf 15369355310) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 123709085573325) (lf 2039929)) (node (node (lf 97317584773263) (lf 136354475212896) (lf 97317584773263) (lf 97317584773263)) (lf 98968060313746) (lf 118211594469526) (lf 3457327)) (node (lf 119307280507017) (lf 1414162721943142426) (lf 121510263619740) (lf 3539297)) (node (lf 123156108083344) (lf 15638077641) (lf 66527500755017) (lf 9664610320))) (node (node (node (lf 5033287691) (lf 136351656640566) (lf 5033287691) (lf 5033287691)) (lf 8707709976289488486540) (lf 8855446076609906966728) (lf 7852499005)) (node (lf 5570224147) (lf 16443187381) (lf 66526963769369) (lf 3440955)) (node (lf 6107127819) (lf 175925887434784) (lf 53332287299617) (lf 3408241)) (node (lf 1482925) (lf 5436448843) (lf 1941731) (lf 131951596797976))) (node (node (node (lf 95118293082253) (lf 16107044931) (lf 95118293082253) (lf 95118293082253)) (lf 96768768655502) (lf 14363025554) (lf 3482023)) (node (lf 117108525703317) (lf 101167352037526) (lf 136903762026649) (lf 3162439)) (node (lf 8117414155484147122316) (lf 1630279) (lf 13060754226330580041762) (lf 3449251)) (node (lf 127005875298439) (lf 1695823) (lf 1974385) (lf 131951865233436)))) (node (node (node (node (lf 2617368583) (lf 16107462768) (lf 2617368583) (lf 2617368583)) (lf 8560118009301034123400) (lf 53331750412361) (lf 1666395641519816754)) (node (node (lf 113811198713999) (lf 15033172058) (lf 113811198713999) (lf 113811198713999)) (lf 132503030800529) (lf 12617996333166656897094) (lf 3522847)) (node (lf 118207768879239) (lf 136901614182553) (lf 53332555816989) (lf 3391835)) (node (lf 2214830105) (lf 1646665) (lf 128108608643239) (lf 85771570872336))) (node (node (node (lf 84122371432583) (lf 136351119769646) (lf 84122371432583) (lf 84122371432583)) (lf 4094042157) (lf 132505178595529) (lf 1693419988130267224)) (node (node (lf 114910844690577) (lf 933989) (lf 114910844690577) (lf 114910844690577)) (lf 3557187605) (lf 48934106603545) (lf 3162419)) (node (lf 7969714099905612644488) (lf 4094124061) (lf 6510338127) (lf 3309923)) (node (lf 811043) (lf 15638012041) (lf 108807456308923179341512744) (lf 10939990040))) (node (node (node (lf 9597722763) (lf 737338) (lf 9597722763) (lf 9597722763)) (lf 26941189316623) (lf 1728595) (lf 208914994659388)) (node (lf 10403111059) (lf 31339772796951) (lf 103972048137830297449857048) (lf 3375425)) (node (lf 10470252690) (lf 614467) (lf 12986944728738332016672) (lf 3539313)) (node (lf 1368103) (lf 7315529805) (lf 1859787) (lf 10940022812))) (node (node (node (lf 1171471) (lf 13825163342) (lf 1171471) (lf 1171471)) (lf 3288719401) (lf 6241853525) (lf 3162383)) (node (lf 1677910035) (lf 3825655849) (lf 136903761928345) (lf 3195211)) (node (lf 2214780943) (lf 47834057990151) (lf 860261) (lf 3187075)) (node (lf 3288670247) (lf 43435743043599) (lf 62129454063665) (lf 11678277678))))) (node (node (node (node (node (lf 1138823) (lf 13825064995) (lf 1138823) (lf 1138823)) (lf 3825541129) (lf 114912858300615) (lf 132507057660081)) (node (node (lf 43433863553039) (lf 131955220676686) (lf 43433863553039) (lf 43433863553039)) (lf 7583703085) (lf 16443416787) (lf 3522833)) (node (lf 3691175955) (lf 8120639541) (lf 51133398278171) (lf 3244369)) (node (lf 1288081172219478030) (lf 127007486189767) (lf 1941733) (lf 3441021))) (node (node (node (lf 10134560903) (lf 11677417518) (lf 10134560903) (lf 10134560903)) (lf 10994520700901422022666) (lf 62128917192781) (lf 66528306159701)) (node (node (lf 927837190414786698) (lf 933978) (lf 927837190414786698) (lf 927837190414786698)) (lf 63225878454323) (lf 119311441748119) (lf 3326245)) (node (lf 963870385950048390) (lf 33539064487963) (lf 6510321741) (lf 3244381)) (node (lf 6509830169) (lf 7047094345) (lf 1044962122311188646) (lf 113259361976336))) (node (node (node (lf 110511187435657) (lf 12214550582) (lf 110511187435657) (lf 110511187435657)) (lf 12684992683) (lf 132506252353741) (lf 136905574121688)) (node (node (lf 7674638256168252850312) (lf 15435972710) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852236853) (lf 48934106505241) (lf 3424567)) (node (lf 1269787) (lf 499741) (lf 6376054863) (lf 3178857)) (node (lf 10773348927599370633250) (lf 12175202411205714526218) (lf 136904835915977) (lf 113259898847256))) (node (node (node (lf 13624270987) (lf 16107044922) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 63227757748243) (lf 3195139)) (node (lf 14161436819) (lf 1396146674501730326) (lf 136904298930391) (lf 3522881)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 123709823844560) (lf 3539315)) (node (lf 88859811120682653817520134) (lf 13758980237) (lf 7584194637) (lf 113260167282716)))) (node (node (node (node (lf 1335435) (lf 1335386) (lf 1335435) (lf 1335435)) (lf 11342766217) (lf 936862535504150670) (lf 1085497268139327664)) (node (node (lf 5301723143) (lf 123159664394326) (lf 5301723143) (lf 5301723143)) (lf 91882494582086001678942224) (lf 16443482325) (lf 3391773)) (node (lf 5838659591) (lf 94300641405253634983526424) (lf 12765570287955625000986) (lf 3424599)) (node (lf 270365) (lf 127008023109831) (lf 57731273252903) (lf 3383707))) (node (node (node (lf 11208351879) (lf 11677679662) (lf 11208351879) (lf 11208351879)) (lf 11745452171) (lf 62128917192721) (lf 112434528969722038816768052)) (node (node (lf 79724190736521) (lf 126458870415456) (lf 79724190736521) (lf 79724190736521)) (lf 92484965266054652776169490) (lf 972895731106496662) (lf 3244331)) (node (lf 84628054252200188107210760) (lf 1414163272303001642) (lf 123709890928797) (lf 3440993)) (node (lf 123705863938193) (lf 15638012103) (lf 66528037642343) (lf 15369109520))) (node (node (node (lf 1138699) (lf 126456051843126) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 123709085524113) (lf 136904768684216)) (node (node (lf 3422724115) (lf 16643981426) (lf 3422724115) (lf 3422724115)) (lf 16443154611) (lf 66526426865689) (lf 3211577)) (node (lf 3959644179) (lf 4094042145) (lf 53332555800657) (lf 3309933)) (node (lf 1417385) (lf 13893197963) (lf 8855486620552901755048) (lf 10201374744))) (node (node (node (lf 7453250302387237781643) (lf 737347) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96768768688294) (lf 118211795902611) (lf 3326211)) (node (lf 99516339626131) (lf 101167352135846) (lf 136903762043033) (lf 3227973)) (node (lf 8117288054694580748428) (lf 1876173) (lf 123709555343520) (lf 3375481)) (node (lf 127005875314855) (lf 15906611405) (lf 16175177901) (lf 10469810204)))) (node (node (node (node (lf 1006706695) (lf 15435874339) (lf 1006706695) (lf 1006706695)) (lf 12416524425) (lf 1712209) (lf 64329148424243)) (node (node (lf 113809185431691) (lf 131955757547606) (lf 113809185431691) (lf 113809185431691)) (lf 132503030849705) (lf 48934106587159) (lf 3440927)) (node (lf 100615582834835) (lf 136901614297257) (lf 53332555817045) (lf 3211609)) (node (lf 270353) (lf 963883583378350214) (lf 1612345848116068390) (lf 3506559))) (node (node (node (lf 13356032135) (lf 126455514972206) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 132505178595533) (lf 66528306077753)) (node (node (lf 114908697043081) (lf 15436914790) (lf 114908697043081) (lf 114908697043081)) (lf 1482805) (lf 1777753) (lf 3522863)) (node (lf 119307280490633) (lf 1548349) (lf 53332690034767) (lf 3162467)) (node (lf 319523) (lf 14027399305) (lf 66527500754985) (lf 136349106503696))) (node (node (node (lf 2885902347) (lf 548922) (lf 2885902347) (lf 2885902347)) (lf 1433647) (lf 8265082710607389065360) (lf 7315628093)) (node (lf 3422773267) (lf 16443220149) (lf 66526426767385) (lf 3506491)) (node (lf 6107389979) (lf 175925887369248) (lf 12986944728738600517712) (lf 3441009)) (node (lf 1876141) (lf 6241755211) (lf 15906660555) (lf 10201481240))) (node (node (node (lf 112710479126669) (lf 933955) (lf 112710479126669) (lf 112710479126669)) (lf 96218677297294) (lf 1744981) (lf 3514795)) (node (lf 954862087250813074) (lf 100617260679318) (lf 136904298930377) (lf 3211591)) (node (lf 8117414157133615890572) (lf 47834058006599) (lf 126459139874978) (lf 3473785)) (node (lf 6715398561535624495238) (lf 44535523139655) (lf 62129722695761) (lf 10469916700)))) (node (node (node (node (lf 4764852231) (lf 933923) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 62127843434569) (lf 1666395641519685682)) (node (node (lf 113811198697611) (lf 827482) (lf 113811198697611) (lf 113811198697611)) (lf 1080961228892078224) (lf 12617996333166656897046) (lf 3178789)) (node (lf 118209782161559) (lf 833265998702641304) (lf 6241869909) (lf 3440987)) (node (lf 2214830097) (lf 5436416071) (lf 128108608413863) (lf 10939924496))) (node (node (node (lf 110510650499207) (lf 12214288438) (lf 110510650499207) (lf 110510650499207)) (lf 7315267629) (lf 114912858284177) (lf 1693419988130267192)) (node (node (lf 6493974569610265067656) (lf 1876082) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7852171315) (lf 53332287348809) (lf 3277107)) (node (lf 7969822190145161576596) (lf 499771) (lf 794719) (lf 3342691)) (node (lf 1368227) (lf 8560262142083443769480) (lf 108807751456828358694338600) (lf 95667712540696))) (node (node (node (lf 10403029131) (lf 15033172026) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 63227757764691) (lf 208914457788476)) (node (lf 12013723795) (lf 31339772698647) (lf 123709622509781) (lf 3408193)) (node (lf 10470252682) (lf 680003) (lf 123709890961617) (lf 3359091)) (node (lf 30239724199943) (lf 7315628109) (lf 15235375275) (lf 95667980976156))) (node (node (node (lf 1140973579) (lf 123159127523406) (lf 1140973579) (lf 1140973579)) (lf 3288719377) (lf 7852466261) (lf 3211535)) (node (lf 1677910023) (lf 3825655833) (lf 9150593986187843240136) (lf 3293515)) (node (lf 1812127759) (lf 98530627489893313900199942) (lf 893029) (lf 3219847)) (node (lf 3825541159) (lf 12322848423588720623686) (lf 1657386792527921232) (lf 12214255651))))) (node (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 114912858300559) (lf 132506789224625)) (node (node (lf 3154239499) (lf 13825359950) (lf 3154239499) (lf 3154239499)) (lf 3288670225) (lf 14295916693) (lf 3211543)) (node (lf 5838659603) (lf 3825541145) (lf 51133398212635) (lf 3162451)) (node (lf 1318945) (lf 113812943986823) (lf 2007269) (lf 3473789))) (node (node (node (lf 11208302727) (lf 11677491246) (lf 11208302727) (lf 11208302727)) (lf 96218878664843) (lf 53331750395921) (lf 66528306159669)) (node (node (lf 927837190414786694) (lf 16643981402) (lf 927837190414786694) (lf 927837190414786694)) (lf 32439284424723) (lf 119311441649815) (lf 3211559)) (node (lf 1253401) (lf 33539064422427) (lf 6510321693) (lf 3318163)) (node (lf 6509830161) (lf 7047028745) (lf 127558852591782) (lf 117657408552976))) (node (node (node (lf 756688309946753158) (lf 123157516910646) (lf 756688309946753158) (lf 756688309946753158)) (lf 15906218155) (lf 123709085556881) (lf 136905574121656)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416622771) (lf 66526426882073) (lf 3473719)) (node (lf 3959660571) (lf 12685050028) (lf 778327) (lf 3211625)) (node (lf 1384611) (lf 12175256454401242972170) (lf 136904835915945) (lf 117657945423896))) (node (node (node (lf 11476885643) (lf 933946) (lf 11476885643) (lf 11476885643)) (lf 97318524510351) (lf 63228026183699) (lf 3227907)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 123709622509721) (lf 3547567)) (node (lf 121508719730843) (lf 1745097) (lf 1013430876934635680) (lf 3309941)) (node (lf 100617059377319) (lf 14832771277) (lf 7584194605) (lf 117658213859356)))) (node (node (node (node (lf 1335443) (lf 15033172003) (lf 1335443) (lf 1335443)) (lf 15637749927) (lf 114363102478478) (lf 132506990543024)) (node (node (lf 5301985295) (lf 14362124374) (lf 5301985295) (lf 5301985295)) (lf 97318524526737) (lf 14832803989) (lf 3522845)) (node (lf 5838921751) (lf 101717107974297) (lf 12765570287955624935450) (lf 3490135)) (node (lf 2214797329) (lf 118211393151111) (lf 56631493189671) (lf 3408255))) (node (node (node (lf 13355835527) (lf 123156980039726) (lf 13355835527) (lf 13355835527)) (lf 783720904639398026) (lf 101553310987325458780586000) (lf 136905641074869)) (node (node (lf 88520417992841) (lf 131956428636256) (lf 88520417992841) (lf 88520417992841)) (lf 92487031301390908245950482) (lf 118761685926038) (lf 3309867)) (node (lf 119307280507029) (lf 1414163272303001626) (lf 123709890863261) (lf 3490145)) (node (lf 123705863905425) (lf 13490512009) (lf 62129454243913) (lf 126453501706256))) (node (node (node (lf 1812062219) (lf 131953610063926) (lf 1812062219) (lf 1812062219)) (lf 12684992653) (lf 132505178546321) (lf 1121530463204868280)) (node (lf 1812127763) (lf 12685090997) (lf 66526963769417) (lf 3359035)) (node (lf 6107127827) (lf 3825606689) (lf 53332555800609) (lf 3285391)) (node (lf 1482921) (lf 113263389532298) (lf 9150634525732254580904) (lf 15369175064))) (node (node (node (lf 86321394720907) (lf 15033172035) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 14363033811) (lf 3350935)) (node (lf 117108525670547) (lf 101167352135830) (lf 136904298930389) (lf 3293509)) (node (lf 8117414157133615939732) (lf 1876181) (lf 1013430876934635680) (lf 3408249)) (node (lf 100617059360903) (lf 14832738445) (lf 132507057627309) (lf 15369207836)))) (node (node (node (node (lf 1543577607) (lf 15436374118) (lf 1543577607) (lf 1543577607)) (lf 15637881001) (lf 53331750412365) (lf 63228563054643)) (node (node (lf 96216999387271) (lf 14362230870) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849681) (lf 48934106488855) (lf 3473695)) (node (lf 118207768879251) (lf 136901614297241) (lf 53332555817037) (lf 3342681)) (node (lf 6509830161) (lf 1035941177416278150) (lf 1612345298024710182) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 131953073193006) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3020251149) (lf 114912858316945) (lf 66528305946681)) (node (node (lf 114909770817677) (lf 16107044965) (lf 114909770817677) (lf 114909770817677)) (lf 3825639475) (lf 53332287348821) (lf 3178801)) (node (lf 101715631349897) (lf 4094124085) (lf 6510338139) (lf 3228003)) (node (lf 352291) (lf 15638143177) (lf 66528037642313) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 13825065018) (lf 5033385995) (lf 5033385995)) (lf 26941189349415) (lf 8855378520966094717072) (lf 208914994790492)) (node (lf 5570256915) (lf 16443154581) (lf 103971162662587912732344344) (lf 3522875)) (node (lf 50031738707987) (lf 175925618933792) (lf 12986944728738600517664) (lf 3457393)) (node (lf 1876149) (lf 7315497035) (lf 1941707) (lf 136349643374616))) (node (node (node (lf 918828891648401546) (lf 16643981379) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 5973385299) (lf 3547567)) (node (lf 954862087519248530) (lf 1515577) (lf 123709622395033) (lf 3342663)) (node (lf 2214813719) (lf 56630151028807) (lf 1876069) (lf 3506553)) (node (lf 8486285992611741450374) (lf 44535523139599) (lf 62129722695729) (lf 136349911810076)))) (node (node (node (node (lf 2617434119) (lf 1335410) (lf 2617434119) (lf 2617434119)) (lf 32438747504683) (lf 62128917192783) (lf 1666395090623021106)) (node (node (lf 113811198697607) (lf 1876058) (lf 113811198697607) (lf 113811198697607)) (lf 1466419) (lf 12617996333166656798742) (lf 3195173)) (node (lf 118209782145171) (lf 1116994424628740264) (lf 6241869901) (lf 3473755)) (node (lf 6509830173) (lf 5973286983) (lf 127008828350631) (lf 95667175669776))) (node (node (node (lf 92919001325703) (lf 12214362166) (lf 92919001325703) (lf 92919001325703)) (lf 7315365933) (lf 132506252353743) (lf 1693419988130136120)) (node (node (lf 7674566190327676371080) (lf 16643981413) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 4094107701) (lf 66526963769431) (lf 3309875)) (node (lf 7969822186296669536392) (lf 4094124061) (lf 6376087639) (lf 3359079)) (node (lf 1400995) (lf 1663051) (lf 136905372803303) (lf 100065759117336))) (node (node (node (lf 13624254603) (lf 827450) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 63228026200147) (lf 3129438)) (node (lf 14161207443) (lf 30239992635415) (lf 136903762043093) (lf 3440961)) (node (lf 10403070090) (lf 811075) (lf 123709890961569) (lf 3391859)) (node (lf 56628540203047) (lf 14027432139) (lf 1663147) (lf 100066027552796))) (node (node (node (lf 1140973575) (lf 13825253454) (lf 1140973575) (lf 1140973575)) (lf 7583703087) (lf 7852499029) (lf 3244303)) (node (lf 3691192343) (lf 8120639543) (lf 8265118743802991411352) (lf 3342667)) (node (lf 1288081172622163990) (lf 98531217785703672605851654) (lf 958565) (lf 3375485)) (node (lf 3825606697) (lf 12322848423588720623630) (lf 1657386792527921200) (lf 12215148598))))) (node (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 11879653543) (lf 114912858267791) (lf 132506990739664)) (node (node (lf 5301723147) (lf 136353267253326) (lf 5301723147) (lf 5301723147)) (lf 7583703081) (lf 14832836821) (lf 3490073)) (node (lf 47832446984211) (lf 8120639529) (lf 50033349713947) (lf 3359063)) (node (lf 2214830105) (lf 127008023060679) (lf 1892455) (lf 3539325))) (node (node (node (lf 13355786375) (lf 113261375242286) (lf 13355786375) (lf 13355786375)) (lf 11745468587) (lf 62128917192777) (lf 7852679253)) (node (node (lf 927837190347636870) (lf 15033213024) (lf 927837190347636870) (lf 927837190347636870)) (lf 63225878470707) (lf 118211661586583) (lf 3309863)) (node (lf 48932092846103) (lf 32439015923739) (lf 6241755165) (lf 3375457)) (node (lf 88521223381137) (lf 14027399367) (lf 127008761233574) (lf 9664413712))) (node (node (node (lf 900812294115631238) (lf 12214640694) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685025453) (lf 132505178579089) (lf 136905573990584)) (node (node (lf 1204243) (lf 16107061360) (lf 1204243) (lf 1204243)) (lf 12685058227) (lf 66526963769429) (lf 3506487)) (node (lf 6107144219) (lf 4094107697) (lf 778319) (lf 3342697)) (node (lf 1417379) (lf 13893214411) (lf 136905372803273) (lf 10201284632))) (node (node (node (lf 13624369291) (lf 16643981370) (lf 13624369291) (lf 13624369291)) (lf 96218744414351) (lf 102157552558725185994768402) (lf 3260675)) (node (lf 86321931657363) (lf 101717107859607) (lf 136903762043081) (lf 3178821)) (node (lf 121506572181645) (lf 1876169) (lf 123709823844512) (lf 3342709)) (node (lf 127005338443943) (lf 15906513101) (lf 13429734148748914294828) (lf 10469720092)))) (node (node (node (node (lf 89070240874630) (lf 15033720928) (lf 89070240874630) (lf 89070240874630)) (lf 12416589993) (lf 114363102445710) (lf 132506722107568)) (node (node (lf 81605370723237347941498886) (lf 15369683030) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849709) (lf 16443416725) (lf 3359007)) (node (lf 47832446984199) (lf 136901614297269) (lf 12765570287405265141786) (lf 3539287)) (node (lf 270361) (lf 127007486173319) (lf 1612345848116297798) (lf 3441023))) (node (node (node (lf 11208417415) (lf 11677769774) (lf 11208417415) (lf 11208417415)) (lf 1417261) (lf 101553901283135817486237712) (lf 134705476960436)) (node (node (lf 114908697059465) (lf 15033319520) (lf 114908697059465) (lf 114908697059465)) (lf 100617462112403) (lf 118761685827734) (lf 3440943)) (node (lf 101715631349911) (lf 1414163272302936090) (lf 123160135106764) (lf 3514795)) (node (lf 88521156264080) (lf 14564335817) (lf 62129454243881) (lf 131951059927056))) (node (node (node (lf 2885804043) (lf 12214747190) (lf 2885804043) (lf 2885804043)) (lf 15906349229) (lf 132506252353681) (lf 7852630109)) (node (lf 3422740499) (lf 12416622741) (lf 53332287234073) (lf 3391803)) (node (lf 3959644171) (lf 175925887434800) (lf 53332555735073) (lf 3375473)) (node (lf 1876137) (lf 1679437) (lf 9150666052578913616040) (lf 126454038577176))) (node (node (node (lf 112709673787531) (lf 1876035) (lf 112709673787531) (lf 112709673787531)) (lf 96768768688270) (lf 14228807826) (lf 3449251)) (node (lf 99516339658901) (lf 828762948696850582) (lf 123709622493337) (lf 3342661)) (node (lf 8117414157133615939724) (lf 125358554317000) (lf 1859683) (lf 3424633)) (node (lf 127005875364007) (lf 8707854109071898132620) (lf 1080994217999302828) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 16107044899) (lf 1543626759) (lf 1543626759)) (lf 15637749897) (lf 62127843434573) (lf 1666395641519816786)) (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 132503030833297) (lf 47834326425623) (lf 3490079)) (node (lf 100615582834823) (lf 136901614280857) (lf 6510321755) (lf 3359067)) (node (lf 794657) (lf 1035945575462789254) (lf 128108608643271) (lf 83572547584016))) (node (node (node (lf 40133852274697) (lf 11677876270) (lf 40133852274697) (lf 40133852274697)) (lf 7315234859) (lf 123709085573321) (lf 66527500640313)) (node (node (lf 114910844559501) (lf 16108003440) (lf 114910844559501) (lf 114910844559501)) (lf 4094074931) (lf 66526426882133) (lf 3211569)) (node (lf 6789122479188201341064) (lf 4094124077) (lf 6510338135) (lf 3260771)) (node (lf 417827) (lf 14564270217) (lf 66528037642281) (lf 10200834072))) (node (node (node (lf 5033517067) (lf 14362001466) (lf 5033517067) (lf 5033517067)) (lf 26941189349391) (lf 8855446076609772716176) (lf 208914994790460)) (node (lf 5570453523) (lf 1499191) (lf 103972048106303450790821912) (lf 3350935)) (node (lf 50031738707979) (lf 581699) (lf 12986944728738600452128) (lf 3482023)) (node (lf 1026919682631073954) (lf 6241787981) (lf 15906463915) (lf 10469269532))) (node (node (node (lf 918828892453707914) (lf 117661569302606) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719405) (lf 6241820755) (lf 3383707)) (node (lf 1237015) (lf 3825655861) (lf 136904298930329) (lf 3162443)) (node (lf 2214813711) (lf 56630687948871) (lf 827491) (lf 3539321)) (node (lf 8486322021408760414342) (lf 44535523106831) (lf 62129722499121) (lf 11677319203)))) (node (node (node (node (lf 4764917767) (lf 16643981347) (lf 4764917767) (lf 4764917767)) (lf 32438747488267) (lf 53331750412305) (lf 2007157)) (node (node (lf 783705509597364358) (lf 15435874394) (lf 783705509597364358) (lf 783705509597364358)) (lf 32439284441139) (lf 12617996332616565440534) (lf 3227941)) (node (lf 118209782145159) (lf 1116994424494424216) (lf 6241869853) (lf 3490139)) (node (lf 2214797329) (lf 7047028807) (lf 127558852821190) (lf 100065222246416))) (node (node (node (lf 110511187370119) (lf 113261912113206) (lf 110511187370119) (lf 110511187370119)) (lf 7315234829) (lf 123709085573265) (lf 1693419987324829752)) (node (node (lf 7674638247921714299016) (lf 16644874360) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852204085) (lf 53332287348761) (lf 3359031)) (node (lf 7969822190145161576584) (lf 499765) (lf 6376087631) (lf 3424615)) (node (lf 1466531) (lf 50033081294923) (lf 132506789404873) (lf 10201022488))) (node (node (node (lf 10403045515) (lf 1876026) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 63228026216531) (lf 3162371)) (node (lf 12013756563) (lf 1396146674501828646) (lf 119311441764505) (lf 3473729)) (node (lf 1286173) (lf 630857) (lf 123709890896033) (lf 3424627)) (node (lf 56628540137479) (lf 14832738507) (lf 129757540335786) (lf 10469457948))) (node (node (node (lf 3154255887) (lf 15369617486) (lf 3154255887) (lf 3154255887)) (lf 62125695688721) (lf 14564368595) (lf 3375377)) (node (lf 5838675991) (lf 66524279136281) (lf 9150562459341049888920) (lf 3457359)) (node (lf 1288081172622163982) (lf 98531217821732469624815622) (lf 1876195) (lf 3391869)) (node (lf 3288670217) (lf 12322848423588720590862) (lf 1657386792527724592) (lf 475171))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2336144827d0f39 0x221c299841d07f5 0x14ce46488b1114a 0x233e20e853907f5) (w 0x23461ab835d0b1d 0x16460d981b90b21 0x1802469c3af06dd 0x1e2c39e48d5919a)) (q (w 0x1a3e3c5868e91af 0x236e0be88d98db2 0x22c2357c7710d5d 0x1f3a46ec8ab0b56) (w 0x1e2c36c48df89a2 0x238e46c835291c3 0x232445684d10fa1 0x239e0a9817c91cb))) (q (q (w 0x22944338535032e 0x23ae030809e91d3 0x264476c4350819 0x1b8e33a86e291df) (w 0x237c45548f186aa 0x19cc37048df918a 0x1dba479c69706aa 0x1b7636e88f58ee2)) (q (w 0x216a47bc28906a9 0x13a41b748f982a6 0x1cae3b8872a91f7 0x18e247ec53b0ab1) (w 0x54c43048ff8b56 0x1a3c3934901913e 0x24163c9865c9207 0x242634b89078ce6)))) (q (q (q (w 0x1e2432e490b8302 0x24363b586778cee 0x1c9a487c78b0ed5 0x1e2c3c449118f16) (w 0x245632e89138e4e 0x1e2c36649178ab2 0x1bb439286a08d9b 0x18f248cc3610386)) (q (w 0x19c43a0491b921a 0x247e10482ec923b 0x1afa490c90d11fd 0x8342e7490f921e) (w 0x2496014840e9247 0x103c493c3dd11a5 0x24ae3c5874e9253 0x1974300892d8f12))) (q (q (w 0x10ec1b7492f8b56 0x19cc3ba4931886a 0x1a6633a86988eeb 0x19743ca815302fe) (w 0x24d60ee825c9267 0x1e5249bc27d06a9 0x1fc249cc65d0cea 0xdc4207493b8672)) (q (w 0xd4419c87e6927b 0x250607b82ec927f 0x68621581a10ab1 0x5fa4a1c119095d) (w 0x251e0cb894582a6 0x2352494c9290821 0x150444c48d58b56 0x64c3d449498a76))))) (q (q (q (q (w 0x18dc300494b832e 0x1d3c1aa8559129b 0x1ae24a7c6d90e4e 0x70c156869b0ef2) (w 0x254617e82de8d73 0x254e1d5859b0b99 0xd3a4aac3c90811 0xf9c30449578676)) (q (w 0xebc25749598c1e 0x24ac39e495b874e 0xe54219836e8e7b 0x1b3436c492b874e) (w 0x257e21e860692bb 0x1baa493c47f124d 0xd8439189618ed2 0x7bc2d045298a52))) (q (q (w 0x258e275864a8e47 0x1ca24b2c4f70c95 0x15aa4b3c77f0f02 0xc4409b4969887a) (w 0x1cb6397872c92d7 0x1d5c37f46e18dc2 0x25be224856a92db 0x1b0a380c72f0e01)) (q (w 0x240c2ab49718cde 0x1dfc3c086da92e7 0x1c5a4bbc35312eb 0x25e639387178f16) (w 0x1a444bdc7810d9d 0x202e405800e92fb 0x3a4bfc7170ef9 0x2004007480f901e)))) (q (q (q (w 0x26061c584089003 0x1b223c7c78f0cb9 0x137c47d49399272 0x260e33886b091f7) (w 0x5660ad800902b1 0x1afa0adc43106dd 0x1dd431e46bf8f16 0x261636e863c8eeb)) (q (w 0xb8c4c3c6bf0db1 0x262e3b8870a9313 0x1e2c383498d8d26 0x26464b88692931f) (w 0x1e423fec7fd001d 0x1ac632e86b10eae 0x19d4359499384c2 0x1dd63ba870c8d67))) (q (q (w 0x1dfa4cac1ef05e5 0x19cc34b49978f02 0x1a5e27586468ce7 0x22c2383c8e10e0d) (w 0x1a724ccc84505fa 0x1b2e0e186cb0ef6 0x75a4cdc31505d9 0xd82403c88f100e)) (q (w 0x19b4351499d8dce 0x1b841a9466d8386 0x6ec0df82f28d47 0x26864bd86c0933f) (w 0x1c244d1c7810e31 0x26961c0840e8e13 0xffc34ac96d0d29 0x1abe35786c2934f)))))) (q (q (q (q (q (w 0x1b0e41389a70301 0x103c2048063013d 0x10241ef836e9353 0x209a4d5c4310ad2) (w 0x150444449ad8a8e 0x7bc13949af8a8a 0xd4c47087889363 0x26ce1a188e18cba)) (q (w 0x26d63f9833910c9 0x22924dbc3430fb5 0x16ac2c949b98a82 0x26f647981809377) (w 0xc2e45e86cb0615 0x3a365c7f9001d 0x24ac30747f9933e 0x267e23584ac9257))) (q (q (w 0x6ec0fa49bf89be 0x270616582b083eb 0x270e43081450fdd 0x19123c9c72f0f25) (w 0x183a4e2c5810b0a 0x1d524e3c3af076a 0x147c44c49c98ce2 0xf9c2f749cb8fd2)) (q (w 0xda422b49cd8b06 0xe3c207445786ca 0x274613d8354939f 0x1b443afc7710ebd) (w 0x1d6e3c5875a8da3 0x19644e9c97506a1 0x1d743c086c093ab 0x275e10a83ba8d83)))) (q (q (q (w 0x1e0a4ecc76b0c7d 0x19be3b786590cde 0xd423b6c9970ed9 0x2574196476f8db2) (w 0x1de432f49db86a2 0x70c000869b13bb 0x1d763c0875c93bf 0xba24f0c2750c19)) (q (w 0x2174c1d9053a 0xe5a32fc6610cbe 0xc42074661874e 0x2796310861a93c7) (w 0x198620886610819 0x279e17d82fd0fa9 0x1b524f4c43906dd 0x188432c46758cea))) (q (q (w 0x7042bf85728dab 0x27ae366877c8ae7 0xd524f6c6710d89 0x16ac4ec49ef85fa) (w 0x1d5433886de93b3 0x1d564d082de8ce3 0x9ba4d0c5a90775 0x27b43a049f1840e)) (q (w 0x27b6153832c8e83 0x181a4f9c6750655 0x178430345bf8b7e 0x1c163bc870493eb) (w 0x158a37bc7790ded 0x9ec3d749f7887a 0x94c13e89f9906a 0x27e646689f893f7))))) (q (q (q (q (w 0xdba4fec29d05d9 0x12c4256838109b6 0x12b41d4839493ff 0xe042574a018962) (w 0xac2074a0389c2 0x1cfe3b8873e940b 0x10423b8c91f03e9 0x17c206491f8716)) (q (w 0x2826243836e940f 0x282e1f2895b095a 0xa6a506c3810811 0x136c2574a0f83a2) (w 0x249e49384ae9423 0x181c30682110b99 0x136c270836e8b9b 0x28561c684b09427))) (q (q (w 0x1abe17186af04b9 0x278250bc4f306dd 0x12041b749e18bc2 0x192c168862e9433) (w 0x1d041714a1b8c86 0x16a432547418b26 0x191c10a85ca943b 0x1cf42c94a1f8c86)) (q (w 0x10dc0ad473d8c02 0x288621e840882b7 0x3a3b8c77105e5 0x277437347b98f72) (w 0x277a373c3610002 0x159a14fc29f054a 0x3a4eec4ad0902 0x11241b741c5838a)))) (q (q (q (w 0x190c2c28a1a9447 0x15ac1f28566944b 0x15a41d78566944f 0x1a8e35185549453) (w 0x250a515c42b0ab1 0x9bc4fc494391f6 0x3fc0be4a2d84ea 0x16742b94a2f8a8a)) (q (w 0x28c615782ec8b3b 0x5fa519c7810d21 0xcec0c9832d12fa 0x246e310891a946b) (w 0x1e3251bc9150aa9 0x19742848a399346 0x1b9a51dc5350a2e 0xcba51ec3bf0782))) (q (q (w 0x138c2564a3f92fa 0x290e1a183509483 0x11524c2c98506a1 0xd942b185670356) (w 0xeb40244a4586d2 0x183a523c213004e 0x28cc38c4a498b7a 0x54c28688e70e33)) (q (w 0xd844b087029467 0x13bc1b7442d885a 0x16a4307496189ea 0xd5431f8a4b84ea) (w 0x13b450b4a4d8612 0x288e2218a22942f 0x5f2527c9030ab1 0x6243da4a51828a))))))) (q (q (q (q (q (q (w 0xe2c2584a538f2e 0x295e28b850c94ab 0x281a4f8c9f104e5 0x1e3432e4a0780ce) (w 0x241e483871e8f1b 0xf0c33586d70df9 0x24e41704a598002 0x1e463c8865c9273)) (q (w 0x1bfe20086ff0eae 0xb8252dc90902f9 0x1cac2aa4a5d9322 0x26340c0470b8e16) (w 0x293c0be472b8936 0x297e20e85fa949f 0x1c32530c4190ab1 0x239a3c9c65d0f26))) (q (q (w 0x149451b4a639212 0x299e3c0878c94cb 0x29a632a877f8efe 0x29ae0f4831105e1) (w 0xd82536c517146d 0x25d432d46ef8dde 0x1e24488855294df 0x1c36397870c9223)) (q (w 0x197419886750f29 0x1b2637286c88663 0x29c625480310959 0x1022539c4130811) (w 0x18ea53ac40d005a 0xcf41964a7785ea 0x29ee018841094f3 0x12a253ec6c905c9)))) (q (q (q (w 0xe5a53fca71072a 0x287a53ac40914ea 0x138c2b14a8189c6 0xbb401781f49507) (w 0x4340be4a8585d6 0xfac1f38562950f 0x24b6496865c9513 0x163a545c1ad0f75)) (q (w 0x3741764a8d8b56 0x1684104864a951f 0x7ac2d04a918b8a 0x1bae37583609527) (w 0x167c2d080330725 0x169a54bc5a9152b 0x248c2d34a99871e 0x299c36749238b3e))) (q (q (w 0x190a533c32f0d9f 0xef453a4a9b8b7a 0x1c9c0cb8556953b 0x19743c4878b153f) (w 0xe405e47898a2e 0x2a861e38a748f17 0x172a551c36f02b6 0x187c32c4aa5841a)) (q (w 0x2aa60d5879c954f 0x13dc24e80ff0f75 0x54c2864aab8966 0x1084554856c955b) (w 0x1bb41b04aa98826 0x2abe2a0865c8ddb 0x2ac6184819906a1 0x1972559c4e314fd))))) (q (q (q (q (w 0x1cbc38f49119222 0x2ad608682e08e3f 0x2ade41989211069 0xd42367c6cf0659) (w 0x244c2ab4ab98dba 0x155a489c517155e 0x28e42854915922a 0x121c2b54a398cba)) (q (w 0x10fc46a4aaf8ad2 0x233e1bb88ce91ab 0x196255dc38b0951 0x16f430349eb93d6) (w 0x2afe040817e957b 0x269e04089a702fd 0x2352560c0810f39 0x6fc15848d58826))) (q (q (w 0x7ce0dd81f28563 0x8b2317c5850c5d 0x6ec0fb422d837a 0x254e2c0895283ef) (w 0x173a2e5c5810b95 0x160c2f745cf8b02 0x27060df89c08bdf 0x16e2110c1b50441)) (q (w 0xd5c1bf45b98af2 0xf161ac83c486ff 0x88a1e1c3590785 0x15e42dd4223836a) (w 0x18ae2be862a8b77 0xaaa156c1b70559 0x6cc0f042ab836e 0x179e2bd85e683c3)))) (q (q (q (w 0x11a2233c35b08cd 0x6cc0f1446986b6 0xdf61ab837c83c7 0x15c21bdc35706f5) (w 0x4544df45718372 0x239e2a088e6937f 0x295a535c11714d5 0x14ec4a34a578a6a)) (q (w 0x1ae60db86b8928f 0x2912185c81f0615 0xd6452c4a458a56 0x28f61ac8a3c94b3) (w 0x293a561c53514d9 0x151c4d34a4f8a76 0x26ae1b189aa934f 0x2aaa489c53b1225))) (q (q (w 0x26b43614aab8a8a 0x26b60c688e68d87 0x2334c6690001 0x198c000466b8cd6) (w 0x199633280008cc7 0x70a000c6670001 0x1a740e146678d36 0x1a7634f81c28d37)) (q (w 0xd820e1c6a10385 0x1e5432e43618dd2 0x1a2e3c0868a8cbb 0x1a1a340c7570d01) (w 0x1b9434146878e5e 0x1a2637286888d07 0x1cca346c6e50d19 0x1de4378469f8ef2)))))) (q (q (q (q (q (w 0x19e63bc86788d43 0x1be2354c7790d51 0x1dec33146e58ef6 0x1a6e3bd869a8cc7) (w 0x1cd21b0c77b06c1 0x1da433246e98ed2 0x1a763b4869c8ccb 0x1cda375c7690dd5)) (q (w 0x1d3400046f18e9a 0x1be639286fa8003 0x1bb2334c7250cd1 0x1b5c33546ed8e4a) (w 0x6ee0dd800e8cd7 0x3a0e4c1c9001d 0x6f400741c18382 0x6fe0df800e837b))) (q (q (w 0x3a0e3c1c7001d 0x207400746d7902a 0x1c9640c800e8df7 0x3a397c7d9001d) (w 0x1e6c00747339042 0x1e00381d6801f 0x75a005c00b03ad 0xd742b8400d801a)) (q (w 0x8344a941d78aee 0x1cd62a28a868ae3 0x26aa39bc5411465 0x12dc376474d86d6) (w 0xdc420447578982 0x127c0bd84008ed3 0x268c4c5896d0a1e 0x1de63c6878f0f22)))) (q (q (q (w 0x18ea3bdc14914f1 0x1dac2fe8657068e 0x1e3433b89c9132e 0x940fa47818f22) (w 0x1eec0a98a2e8f2b 0xd4a3cdc1850352 0xd423ecc33b13f2 0x5243ed48158672)) (q (w 0x2066288852d0a16 0x183240ec3091485 0xe8448c482187d6 0x2adc29f882692a7) (w 0xd524d5c4430862 0x16cc48c4a338612 0x3743b845b18b62 0x19dc36c45b3800a))) (q (q (w 0x2a1e371835294f3 0x19b2562c1050cd5 0x26dc1a94ac78682 0x25fc2864ac9919a) (w 0xcf428f81490cb6 0xde41b986e69597 0x2b3e13a8352959b 0xd4a568ca7906a9)) (q (w 0x15bc54b4a6f94de 0x2b4e335873a952f 0x14b422281ab0ad1 0x2b5e0fe86b895ab) (w 0x2b661aa86dd0c7d 0x183430382750b52 0x3400386ca95b7 0x7642d246cb8016))))) (q (q (q (q (w 0x9d45434add8b52 0x2a1e2f0860d0e42 0x183c2f0827514dd 0x20aa537c5bd0c0e) (w 0x119451e4adf8a82 0x2b8e4bf850a95c3 0xd42572c77f0cb1 0x2b8c32c4ae794f2)) (q (w 0x18ea571c33d0292 0x25b42004ae985fe 0xc1cb840e95d7 0x184c2854aed80c6) (w 0x25ec4d186590ef6 0xcf433b878d0efa 0x2bbe411877b8292 0x1962578c7db106e))) (q (q (w 0x14445784af38c26 0x20c41b7882b0a56 0xd52578c82b0a82 0xc2407f849b0e0e) (w 0x6a446687bb098a 0x1262383c1850356 0x42c1fc8a3d0982 0x19cc52d817f020a)) (q (w 0x268c28789050e1a 0x25dc32c4af58f1a 0x25de310851f0686 0x6b4371881d0f75) (w 0x25dc32c88cd0f0e 0x614310851f0686 0x2bde07b84ae903b 0x250257cc1010935)))) (q (q (q (w 0xc2448d4941853a 0xd0c337863c95f7 0x28f2337c6210a3e 0x1caa57ec37906e6) (w 0x2bfe26280ff031a 0x2a5e30b8a970c71 0x2bd2580c1051479 0x20bc0d487db028e)) (q (w 0x126a57ac1850fee 0x1bb43a54b0381fe 0x2c1e11e8b058bce 0x1d1634d87450b71) (w 0x2bfa569cad303ad 0x242455f4aff8102 0x2c260c68a2e9213 0x1e72585c81d0fb5))) (q (q (w 0x19bc3ed81ab15fe 0x2bd43dd84c50612 0x2b04361466f88be 0x296c0a387db0356) (w 0xdc407b8827030a 0x19bc41484a9095a 0x1c1c585466f904e 0x2352361c83508be)) (q (w 0x20a455d8833125a 0x19bc4fb88350d86 0x19be2b184130ace 0x1b0e41a8a451615) (w 0xef42b785e10bbd 0x143c30b86570436 0x268c3ae8997065e 0x1e7455f869112f6)))))))) (q (q (q (q (q (q (q (w 0x54c19d86c3089e 0x209c0c288230c42 0x19bc22c85630ace 0xdbc2398af11072) (w 0x2962361c8371062 0x1ec03e80f907aa 0x5fc473850f0cae 0x1eec3478717132e)) (q (w 0xd4c0d486d90db6 0x20740a9833b0fb6 0x6143fb88230c42 0x23343ce83f10ace) (w 0x27dc41a8563087e 0x11cc33784590d86 0x20dc41c883106de 0x2b8a337c82b15e2))) (q (q (w 0x178c48c46c38a3e 0x2bec41b47078bca 0x13bc3dd84b31072 0x19be418836f0cde) (w 0x2356184833b1309 0x290a337cadf0cdd 0x242a496c64705ea 0x1bd41be4ac181fe)) (q (w 0x11642564ae38cd6 0x2bbe28f8aee95eb 0x13b441b8a450fb6 0x2c2e337883106de) (w 0x147c414879b0fb5 0x187c24186591566 0xbd432586470b7a 0x1df434c833b06a2)))) (q (q (q (w 0x61433b865d0db2 0x20c41b784ed0ace 0x208c585866f15e2 0xbd430f86468f37) (w 0xcec4704b0b8cb2 0x20d40c288cd161b 0x1802587c43f1046 0x2c3a338c3550ce2)) (q (w 0x158c2b3879b13ee 0x20c41b784ed15e2 0x19be56f882b0cde 0x1e6e0a3851f0a15) (w 0x16ca578ca270cdd 0x9d44bb45b381c6 0x233451987ba92ef 0x1eea519c1850352))) (q (q (w 0x6ac0d4879d15fe 0x28ce0d58a3295ff 0x207432e87db0dc6 0x18344bb87da903b) (w 0x110c2b183eb0a5a 0x2bc40c2881d106a 0x20dc41c882b0cde 0x2bc63af871a903b)) (q (w 0x20a422f86c31045 0x12c2587c8370c42 0x2bec3dd4b11805a 0x117c54b4afb89ca) (w 0x1d7c25989ab1052 0x20dc337878f11ea 0x14b458787da9357 0x188433789ab0ad2))))) (q (q (q (q (w 0x20dc41c8afb106e 0x207640e882b0966 0x154a365c8310d95 0x1cb424c850907e6) (w 0x1e34482898b1346 0x6c1bf43f38f1e 0x26ae0ec85a086ff 0x16e2488c41d1221)) (q (w 0x117c1f94a97840a 0x2c3e14b86ca87e7 0x16dc30081fd0c75 0x18ec2d581d69627) (w 0x70c15b82bd0c32 0x178c37687391626 0x131c32a86590bca 0x23d44cb89c9099a))) (q (q (w 0x1e343c889110ebe 0x145c20e86210f1e 0x20bc41287f71072 0x12a406e846e9223) (w 0x8f42f34b13895e 0x1d2431086550cb2 0x65c2ab84150dd6 0x1e344cb8825105e)) (q (w 0x2c5641c84c7099a 0x2c5258bc7490bcd 0x2c56482872d1222 0x18e432a85a913e9) (w 0x265c3c788f50c42 0x1cb42a984130f1a 0x20d441c8b15120a 0x15bc30c49119222)))) (q (q (q (w 0x244628b891093eb 0x2c561d583a70c0d 0xfea488c911106d 0x12ba1bfc3fd06fe) (w 0xf4c1fd4b198236 0x5c3354b1b87ae 0x2c761ff83fb00a2 0x2a5e31c8a970c79)) (q (w 0x119a4fac29d13e9 0x35e30c861701ae 0xf12233c1190961 0x2c7e1ff83fb00a2) (w 0x195a590c3e30179 0x19b43a34b238676 0x259e4b38554964b 0x862488c9111055))) (q (q (w 0xeac2d04b278082 0xe442574b298b4e 0x25ce4b9817c9657 0xbb2596c6d906a9) (w 0x288c2b44b2f81be 0x142c19186589663 0x1d7c4d189970c36 0x28a4288878f0f1a)) (q (w 0x1b0c3ed8aff103a 0x20dc310882b08be 0x2444416883907e2 0x255a191c8231052) (w 0x28f2361c287060e 0xddc24c481d8216 0x2bfe31a86589453 0x127c284814d1039)))))) (q (q (q (q (q (w 0x26dc5584b338a16 0x66c56449b78fb6 0x2a2a0cdc79d0fb6 0x66e519819b136e) (w 0x105e20b85e30bf5 0x26de59884db0acd 0x19ba519c4b315f5 0x2a2e2b184490886)) (q (w 0x2a2c41a819b0acd 0xc8c32e86e31466 0x20e441b8911105a 0xd941c38b128337) (w 0x196419d88228647 0x66c288878d132e 0x66e41c88370c42 0x186a488c0f715e9))) (q (q (w 0x75c30b4ab188b2 0x2bee488850a9593 0x196417a861f0c89 0x1ca4371899706a2) (w 0x29bc20985570e62 0x1a74355822094df 0x29be2de8a6e8d57 0x7ca59ac2a90c35)) (q (w 0x2cde2d0859f0066 0xbcc17882c50561 0xbd425986469673 0x114a59dc351146e) (w 0x1824303820f161e 0x118c082849e961f 0x2cfe2e3836e967b 0x2d0627384dd06dd)))) (q (q (q (w 0x2d0e27c84f106dd 0x286a527c0ff149d 0x16f454d8b458916 0x121c1f288d2968f) (w 0xd942e38a1a91a7 0x2d2e2f486069693 0xd4a5a6c33b06a1 0x19a43534b4f8676)) (q (w 0x1dc05f41e183c2 0xd941d88a1a80ef 0x22c33586fc8d4f 0x2cf41ff8b1f010e) (w 0x1d7c30b4b5186ee 0x2044de4b538f1e 0x2bee57d817c96ab 0xde420e8b1d093d))) (q (q (w 0x34c54d8a3d106a 0x75c30b861d0c3e 0x1bbc22f87f70b0e 0x20bc1df86ed0e72) (w 0x16a42c94b57904a 0x1d7c5ab850a96b3 0x28ec380870d0e3e 0x12ec25a89050f1e)) (q (w 0x20dc0cd845f07e6 0x2d5e416882b0a2e 0x17442f58a910d95 0x192c3168369161e) (w 0x20c42de8a9b1436 0x1a6438b8afa8d97 0x65c2ab87310e4e 0x1b2c41a841d02a6))))) (q (q (q (q (w 0xfc45ab88290646 0x20b441585170336 0x12d459946cb9046 0x117c1f983770976) (w 0x1c7c38687f7105e 0x2a4641b882b120a 0x116441a8b4914fd 0x54c3c4850b083a)) (q (w 0x241438f8a911052 0x145c41186cb1066 0x20ac0cd83f11062 0xc4c32546cb905a) (w 0x2a46020813e9067 0x1c7c41188191515 0x20c45a4866f120a 0x20dc22f819b0d96))) (q (q (w 0xda433748199056 0x33c58e4a8b86ca 0x1cec3768373093e 0xf040f043738e72) (w 0x33c0fc801d05ba 0xddc24f859307f6 0x185c30d837303ae 0x2aa430085fb0c9e)) (q (w 0x144428d851f0fb6 0x117c3fb8825105e 0x54c41140cf882e 0x1cfc3af80cf0a16) (w 0x1d3c380870d0e3e 0x16a433b89050f1e 0x20c440c8a1b106a 0x117c3658a8b0336)))) (q (q (q (w 0x11ba067c82b106e 0x16f45598395000a 0x269a0f0c3ab1516 0x11143ce882302a6) (w 0x61428885630826 0xf7c54142dd944e 0x2b543ec437387ba 0x1b64411877b0fb6)) (q (w 0x289c0c288370cee 0x19bc16e83f103c2 0xdc44188a1b0756 0x33c4148a8b1626) (w 0x33e41586cb0336 0x7862e581cd0c5d 0x2b8216ec3bd0a1d 0x68c561441788ba))) (q (q (w 0xfcc41484eb0f76 0x33c25988370336 0xbc21f9c82b0a2e 0x20b2320c6410b32) (w 0x117c51443f387e6 0x1dee5118b4a8d97 0x12cc482870d1605 0x20a422f84f70f76)) (q (w 0x33c0cd83f309c6 0x1b2a067c82b106e 0xcec537419b8f26 0x1b2e18a864687e7) (w 0x142a3ecc0710175 0x17a41b747f782ea 0x20961c5859e9033 0x20be20483a914e9))))))) (q (q (q (q (q (q (w 0x296437a835f06f9 0x7c02a80cd0cd6 0x126c24c85090a16 0x20d60cb8ac286bf) (w 0x25124d3c15314ad 0x33c413840d00f2 0x269e1de89a69453 0x269c51485510f11)) (q (w 0x241438f86731046 0x18b43234789906a 0xa2c34d86b6906b 0xe3449284ae8d37) (w 0x249604984108d6f 0x2a7a4d3c48306dd 0x20b433b87890826 0x267437b83c28f13))) (q (q (w 0x2a7e25f8af89453 0x20aa554c2870cd9 0x7c1be47898f12 0xd7a559c49b0932) (w 0xe04589435f88be 0x1842064ae186ca 0x2bee1b086f295f3 0x602554c2831551)) (q (w 0xad435c4b03821a 0x2c3e1de840c8d73 0x1d9637687650c55 0x1d92599c3df1411) (w 0x1022161c2c308f6 0xf2c2064b4b8756 0x196c161865496af 0x23b61e388ec8587)))) (q (q (q (w 0x16f44c083e10c0d 0xf1c2044b5b8866 0x27a621989e896bb 0x2a82506c4391419) (w 0x83c3074aa186c6 0xd8c1b484fa96bf 0x2d8e08688e696c3 0x18fa50cc3df1431)) (q (w 0x1c5c1af490d921a 0xd7e2aa8727131e 0x20aa5b2c6bb0555 0x1e2641687890a2e) (w 0x1692416c1f11531 0x11ba54cc1f1071e 0x37455d4b6788fe 0x29525b4c38b095e))) (q (q (w 0x248a5b5c0e101b2 0x18e25b6c59f076a 0xc643254b6f8ed6 0x17e41aa4b718b8a) (w 0x23d436c85590c7e 0x24143c786770e5a 0x2dce22f849a8ab3 0x20a25bac45f0931)) (q (w 0x1e40c78ac19582 0x284c1d487bb081e 0x15ac56a866f12c2 0x33c4138a8b02b6) (w 0x2dde3c481ab1062 0x2ada5bcc6211309 0xc24310838b15b6 0x1eec259883909fe))))) (q (q (q (q (w 0xea433783e1106e 0x2a2c0ad840d081e 0x33c41388310f12 0x20a43c98aaa956f) (w 0x103c1b88ab709c6 0x209c3c48a8b02b6 0x1caa3c9c831019e 0x20e2395c0ff08be)) (q (w 0x1cac41484e31466 0x1e441b84b30f12 0x6a43dd882b0f26 0x56c2b18569030a) (w 0x33c41387891516 0x19dc4ec47939062 0x258456087ba93b3 0xea420780791426))) (q (q (w 0x1e4c296866f0ad6 0x209c3c48a8b02b6 0x1eec0cf8831019e 0x2a2c0ad856b12c2) (w 0x1e7441880cf104e 0x1e243c9852d16ee 0x1424384849e833f 0x3fc39b88228f3b)) (q (w 0x103c1de83811052 0x209c545815b081a 0x1e243378831019e 0x1adc4d448238f76) (w 0x208c03c8ac10702 0x6142ae81a90f76 0x14b4337882b033e 0x2a2c0ad87930a22)))) (q (q (q (w 0x20c406788270f12 0x2bbc41540cf96ee 0x33e41b80cf0fb6 0xdba0cfc29d05d5) (w 0xfac303466f8916 0x10c450b478986de 0x1eee244862e8f27 0xf8c03a47db8c8a)) (q (w 0x208e0a4850a87c7 0x209e01780dd0375 0x88a415c38d095d 0x2382354c6670d52) (w 0x149435148318672 0xc244284a338686 0x2aae10d826e9517 0x2ade2da85b70e0d))) (q (q (w 0x196a560c4d1146d 0x53c3354adb8476 0xcfc1a84aef8296 0xafc32c4b778606) (w 0x199a15fc33f06a2 0x19a25bdc27704f2 0xdba5bec14d02a2 0x158c5bfc52d0a56)) (q (w 0xcd418083509703 0x9dc13c81c29707 0x23be1e388ee970b 0x2124006800b0ff9) (w 0x180c1374b87800e 0x2e26147826e8c07 0x9ca5c5c09b0821 0x29625c6c9f103ee)))))) (q (q (q (q (q (w 0xcc1394b8f80a2 0x13b43bd8a169723 0x15544bc85089727 0x143c384849892f3) (w 0x2e1e4248b868e13 0x25825cac43f0ad1 0x16ac56c4b9795aa 0x8340fb4ad984fa)) (q (w 0x2e6e1f585cc9733 0x5ac0b6824d00e9 0x51c2a0817e973b 0x2e8613a826c973f) (w 0x2e8e1c680970815 0x2e961c68097081d 0x190a5d3c1d904c1 0x78450f4b45968a))) (q (q (w 0x10e420441e19436 0x192630f86489437 0x17fa5d3c6b3174d 0x209c2574ba98bc2) (w 0x18141374bab8952 0x26264c483548c0b 0x6fa5d6cb67095d 0x249c2074baf81b6)) (q (w 0x2ec611989de924f 0x9ca5d9c1ef05e1 0x1da5dac1bd0376 0x1a45c6407783a2) (w 0x2ede207840d0716 0x7ca4c4c2fb1311 0x7ce2cf85a7041a 0xe3450a847f095d)))) (q (q (q (w 0x2eee22087a89773 0x2ef613e827b115a 0x169a3aac7550659 0xac41764bbf8716) (w 0x2ce40fa81cd0412 0x2f0e153861a9783 0xd5e1ab8afb06f5 0xb7a1bdc75d0c35)) (q (w 0x209445942df854e 0x295257dc57f0b02 0x249e1c5891f124e 0x2f161ae857713bd) (w 0x12ba5e3c38b0b49 0x18ea5e4c3b50756 0x9ec5a74bcb8c42 0x2f3e20985fe979b))) (q (q (w 0x195a587c413161d 0x16f42d0476d8eda 0x15ac295815a97a3 0x2ccc2b44bd38ace) (w 0x20664e3881897ab 0x25242b387930ad1 0x2f661d5839697af 0x1e8a5edc5c70c0d)) (q (w 0xffa5eec08d00fe 0x10843004bdf86ee 0x1ac6358826297c3 0x126a5f1c08d1215) (w 0x5143f14be5821a 0x5143f84be790aa 0x27cc32e4be990c6 0x1c37d49f38676))))) (q (q (q (q (w 0x20025f5c8bb0016 0x2fb642f800b000e 0x1c0de81bb04d5 0x345f64bef8016) (w 0x2fbe0068bee97db 0x18ea5f8c48108dd 0xe3c01a476d8eda 0xe4e594839297e7)) (q (w 0x9ca01fc03f0271 0x13443e34bf5844e 0x288c3074bf7914a 0x83c104827097f3) (w 0xdc4575871c97f7 0x14943f3471d8a12 0x18844514aeb8a2e 0x1c2e3858b7297fb))) (q (q (w 0x2ffe1b183650a61 0x159a4e5caeb1395 0xdba575c5110966 0x9c2600c4450896) (w 0x177a601c029005e 0xed45524c058ae6 0x192a603c6450c8e 0x18bc2448365154a)) (q (w 0xf5c4a94c09980e 0x17ec11c81fd057a 0x254e2fe86570caa 0x155a229c36908a5) (w 0x16ac2fe4c0b883a 0x10c09c4c0d84fa 0x30462de8608981f 0xdba609ca230ac5)))) (q (q (q (w 0x9d44784c15889a 0x2c4c002839491e3 0x17142d04c1788de 0x10fc04c840c9833) (w 0x219c26287be9837 0x307e1d885ce983b 0x308616580e30561 0x18161d886050b95)) (q (w 0x29fa611c2cb05d5 0x9aa612c4a90756 0x36c1584c2780c2 0x2eda614c2f105d6) (w 0x309c1384bb78136 0xd8c4b0896e984f 0x10f42278bdc92df 0x191424488189857))) (q (q (w 0x83413848198c96 0x1814207420d8422 0x13f4321460597b2 0xd9c2c2836d0b02) (w 0x30b61d6804697b3 0x30be426841d107d 0x502618ca130ad5 0x23441f4c3381de)) (q (w 0x1bbc042866a986b 0xf8e02e83e2986f 0x2ab2552c5811549 0x10e45ed4aad8a82) (w 0x2f6e2a28be48873 0x2e225b9c53d16e5 0x15043cd4b89844e 0x2afe2a38abe8f37))))))))) (q (q (q (q (q (q (q (q (w 0x2d225f2c5411289 0x151459e4b4986ce 0x15162a28b02967b 0x2f12581c53b1209) (w 0xda43a64bc58372 0x1d962be87648e9b 0x66a514c3591451 0xc5db419b8a7e)) (q (w 0x301e4e28c06976f 0x1c1a519c19d1465 0x14f438447078af6 0x1e7629e879c8e13) (w 0x1caa55bc579156d 0x15e42d8472b8a82 0x1de62a387788b63 0xd7a5a8c54716a1))) (q (q (w 0xc052435f8a6a 0x14dc54f40a38146 0x14de29e8b74814b 0x302a54fc4e715c1) (w 0x27c43024b758a72 0x199433e808e8c0b 0x2fb642f8bec93e3 0x2ce2588c0291621)) (q (w 0x18843ba4c0b83da 0x166c5cc47758a6e 0xddc2c94c398066 0x30f62ee826e9877) (w 0x30fe158800503e9 0x31062c085830c11 0x1c22621c395095d 0x1c262068371077a)))) (q (q (q (w 0x173e2d08b290b9d 0xda424084550ac5 0x9041164b2986ca 0x16ee59285ba988b) (w 0x278a169c2d30c89 0xb2c1764b25813a 0x16ac4654c478c8a 0x345da4c499186)) (q (w 0x2c00687329897 0x169a626c8bf000e 0xf2c33043938726 0x27245d44c4f8006) (w 0x22645b9888a9753 0x188444a4c51915e 0x309c01480a098a7 0x89c1354c5584e2))) (q (q (w 0x1e6c4bf865898af 0x1261dc804892ff 0x185a62cc11b05d9 0x14b45094c5b88be) (w 0x22fc31088ba98bb 0x1ccc3108bea98bf 0x317c003800b001a 0x2c00681c097d7)) (q (w 0x6ea630c57f000e 0x120c3174c63801a 0x319e31088c698cb 0x782634c62110a1) (w 0xec45a54c6b8916 0x16ac31d4b4b8b96 0x31be14a826e98db 0xc7a018c03105e1))))) (q (q (q (q (w 0x2aa4377431f824a 0x12c41d48a0898e3 0xa41784c73895a 0xebc3254c758056) (w 0x47417643b18762 0x31e60f782ea98ef 0x18e23bfc77f0da9 0x31ee3838ab70982)) (q (w 0x1f1a63ec2a705c1 0x2044994c7f8a82 0x3400381bc9267 0x320e15782ea9903) (w 0x2f94642c1450fcd 0x16f459b4c8782fe 0x32160a98c84966f 0x322608680fd0f89))) (q (q (w 0x1efa3a0c1dd0e81 0x2b064a4885b1582 0x5cc0b6805b00e9 0x32360a387de9917) (w 0x323e3df80ff10ad 0x32243de80ff1081 0x6340c887a89923 0x3256005800e9927)) (q (w 0x2c00680070dad 0x11043074c979166 0xddc04684009933 0x327613e83529937) (w 0xd42305c4410c15 0xb9264fc2fb031e 0x23443d42a5854a 0x31463868c509943)))) (q (q (q (w 0x328e13d807f1379 0x11a5e1c45f1785 0x190a057c3b3015e 0x1f3a652c5850b02) (w 0xbf45684ca7831e 0xd0c28f897e95a3 0x32a6288816e92ff 0x15ac13a8185169d)) (q (w 0x28841d583a90c1e 0x26bc34789449957 0x1e465588890db2 0xea42b58185081a) (w 0x223c511836f1442 0x1d2e3a585e6928b 0x1962510c5210dd9 0xcfc563454d8a9a))) (q (q (w 0x148c29086ee958f 0x32b656386569957 0x2882530c4cd14c1 0x45c1784a218a46) (w 0x18e2658c1f1195f 0x18cc32b4cb38746 0x1e420746338bfa 0x273e04b89ce996b)) (q (w 0x9ba546c39d1519 0x145c2ab4cb78456 0x2740f682709973 0x1df457f8a369977) (w 0x2bfe33b876f0cee 0x191265ec14f0cbd 0x13dc3234cbf8b7a 0x14ec19d8ae69983)))))) (q (q (q (q (q (w 0x79c60c4cc3832e 0x2c5e34e8b169833 0x278632d89e106a5 0x17843d2844f0c19) (w 0x14ec0cb8ae6998b 0x29d41b28944998f 0x10fc2b54945887a 0x30025cbcb971993)) (q (w 0x332e2b585670a56 0x1f94666cad512c2 0x14444fb4ccf8f4a 0x62c667888a99a3) (w 0x223c0c281970326 0x1b3a667c18f0f8a 0xa9c44489af02a6 0x215c19d8841112a))) (q (q (w 0x2f861448be09083 0x5fc19780791555 0x334e03c82709557 0x2aae34c86751555) (w 0x32e266ac1d904d1 0x30042b54cb98856 0x3366084865e99af 0x25ca66dc43112c1)) (q (w 0x337629d81530a2e 0x31c2091c0e70245 0x2aac32e4cdf8846 0x2e660158b989557) (w 0x75a411c5191045 0x187c5584ce18e76 0x2fe62e38bf89563 0x338e59884ed0acd)))) (q (q (q (w 0x159c2b484ef1801 0x339e15386ce99cb 0x33a636c86cd13d9 0x2c32675c5191229) (w 0x1b8c59d4ced84fa 0x111c55e4b3b8cba 0xfac1b74cef8bd2 0x32f24e3c60d138e)) (q (w 0x33c63338cbd8296 0x15aa66cc10319b1 0x14b40ad8cf3942e 0x14b450b4cf58a56) (w 0x186267bc5690ad6 0x1ce40e181d70c4a 0x33ee10e825c99f3 0x183a4e3c487138d))) (q (q (w 0x330c42b4cfd887a 0x145c3bf4cc39116 0x1334659891699ff 0x195c11d866d1956) (w 0x19dc586876b0efa 0x21a40cb833b0efe 0x222c4a48805111a 0x314c44a889710ae)) (q (w 0x225c66183070606 0xc3c18988069967 0xd8438984d69987 0x340e67688929a03) (w 0x183430785ed167d 0x2cfe2238c148bdb 0x34c35c45ed8bda 0x2cea069c32f0656))))) (q (q (q (q (w 0x10641fd46b9954e 0x1bf437783c506ea 0x1bf607b88e686eb 0x2a9e55581531111) (w 0xbac6138c03175d 0x2222555c1ef1766 0x19dc3be86b90a2e 0x215c19d888b1292)) (q (w 0xb2c60446b99966 0x65c35c4b3b980e 0x85454946b99116 0xbbe0ec82ee842b) (w 0x2382226c44d0b7d 0x13e432545bf84fa 0x1f1227cc3150b86 0xd440d58309199a))) (q (q (w 0x19dc14486d90f4a 0xcec35c888f161a 0xb341754a9390ae 0x8ec58b42c7858e) (w 0x314c3bf865707b6 0x2ddc1a88307112a 0x2c3433b86d90efa 0xcec402888d0be2)) (q (w 0x2bac490480590ae 0x225462981ad0efe 0x290c3d283090f8a 0x19dc3f282890db2) (w 0x20144498a93161a 0x224442b833b0d72 0xbd45554805912e 0xcec5a7835104ea)))) (q (q (q (w 0x215c4028a791123 0x201641489af1082 0x9d413d8cc50cad 0x224c33b8b0d0efa) (w 0xcec35c8c5319da 0x26bc402889710ae 0x18342ea8944900b 0x2a9a4a2c43d1542)) (q (w 0x215c58682750676 0x2345f24a43935e 0x251434c88771527 0x2c3413a865d1112) (w 0x290c41488570d72 0x20c01b80a8928b 0x21dc32b87a5160a 0x1a04209844f04ea))) (q (q (w 0x2af430489f7132e 0x146c28e86db0dbe 0x1f1411785eb0a22 0xc5466189d506a2) (w 0x190c325861f05ea 0x25142de88891726 0x223c44688690be2 0x201442b833b0d72)) (q (w 0xde52188291082 0x1a0621f81ab19ed 0x290c41480371a05 0xf3201bc9af10ae) (w 0x79461446b980c6 0x1f1650b85668f4b 0xda402c1ad19c9 0x288c67b4037999e))))))) (q (q (q (q (q (q (w 0x206430448298a56 0x21a631087f29033 0x2292447c45f13c9 0x9ec4f749458a2e) (w 0x2a9e1b885a49487 0x2e1437683d90cb5 0x9c40674aeb85ee 0x9d403c81d904b2)) (q (w 0x2e16142835484b3 0x29760868a5d0e69 0x199a603c5170cb1 0x91c6084c1585ee) (w 0x274139424f849e 0xee61dc804698a7 0x1692659c45f0f35 0x1f6c3254cc38b8a))) (q (q (w 0x121c1da84fc8fb7 0x2b921dac6470c8a 0xa6430744fd8a2e 0x9ba572c4410b92) (w 0x2a2c3de4cc5851a 0x76455349e793ce 0x2a9e04681809517 0x7941384ce581fe)) (q (w 0x2c64041e58522 0x1c7c249850a9903 0x340e1e98a588927 0x30da4c9c1dd1325) (w 0x119423a83d10112 0x1a64285850d173e 0x197451b89a30742 0x51c28c878d122a)))) (q (q (q (w 0x1bce379837c986f 0x232a682c2f513a1 0x22f440f87f5186e 0xdc429b4c3790ea) (w 0x24142498a5a9a0f 0x140c24d4493946e 0x241451b8a5b0e1a 0x342e20e89169a13)) (q (w 0x34363d982fd0f3d 0x1e9a687c1bb05d5 0xd0c3f84d118a2e 0x2e9e5d382f09a27) (w 0x2f0a68ac1530925 0x296a368c9ed0da2 0x2e9a68bcbe317ce 0x2e9e485865d01ee))) (q (q (w 0x2f9268cc1eb1851 0x2c34533867304ae 0x346e0a9833b120a 0x34762be85790c71) (w 0x19dc5d386d91a09 0xbd414e8c58974f 0x347e2de864a9a0b 0x2226444810d1085)) (q (w 0x199a690c673173d 0x2c1a101c65f0406 0x2c1e32a865907b2 0x348e25d8427122d) (w 0x24544d183d10a19 0x2fca692c5150f1a 0xe408b809703e2 0x1c0068c9497e7))))) (q (q (q (q (w 0xc002815c992b 0x94619982509a4f 0x5aa694c1531075 0x1fc5d34d2b80e6) (w 0x34b60778136974f 0x2a42687c1bf1a1d 0x1a140884a918622 0x1a16077813a8223)) (q (w 0x2e9a697c27d15a1 0x1b405e4ba784f6 0x6740d287989a63 0x143420b850a9a67) (w 0x16561bb8594882f 0x313269ac04f0cd1 0x4ea69bcb8705fa 0x5ca69cc4f101e2))) (q (q (w 0x6744184d3b81e2 0x34f62f48abc9063 0x34fe25d8419122d 0x3506153845f0c39) (w 0x226c404886b1231 0x82e10587949a87 0x9361a2824d02d5 0x5560aa81570cd1)) (q (w 0x1bba0abc45b0dcd 0x5e40bd866b1a4a 0x192a3cac0850112 0x12cc6834b5996b2) (w 0x2d0c4f48d3c9a0f 0xc542de864b09e2 0x117c3fb8b7289e3 0x34f61208c808fef)))) (q (q (q (w 0x21844318c6d10cd 0x351e04688549a8b 0x34220c4c1890fd1 0x202a684c4bf01fe) (w 0x3526006800b000e 0x352e452815310cd 0x219a6a4c89d1a91 0x1eac64a4d4d89a2)) (q (w 0x35366a687be992b 0x353e3e18be7145d 0x6460ca81910f2d 0x5a40b7848d01e5) (w 0x2dcc4c688e681e7 0xb9c25385a6832b 0x1e9c0a987a0891b 0x169e0c0817d00fe))) (q (q (w 0x354608e811f0381 0x354e442841f0f61 0x1fba6aac91b118d 0x24926abc86911fe) (w 0xc8c49149258796 0x161c1c58afb16da 0x34660e68d1896db 0x2c4a6aacd551191)) (q (w 0x35661c58abb0906 0x318a6adc38b095d 0x21e2631c00b000e 0x5f40468d4702a6) (w 0x51c42c4d5d8302 0x44c51841478fbe 0x27146048c289463 0x358601981f49abf)))))) (q (q (q (q (q (w 0x2a165428c3f1851 0x30fe52888e70fcd 0x358e3e884bf1125 0x35963df84bf10ad) (w 0x1f963da84bf0fc9 0x1226b3c6211241 0x840574049842e 0x2f7e2a18bde815f)) (q (w 0x1dea411c5351045 0xc3c623477b86d6 0x326e2a18c9a988f 0x32e2530c53914c1) (w 0xd9c3534cb98a6a 0x16ee2bc85ba8d4f 0x2c12594c47f1651 0x15ec58b4b058af6))) (q (q (w 0x2e5e0d38b96962f 0x33325fcc36517f1 0x150c6724ccd834e 0x328e0c98ca28a87) (w 0x25ca495cc411255 0x6dc14f453b8a76 0x17b60e985ec853f 0x1c2a4b9c54717c5)) (q (w 0x2714604470b8a6a 0x1bfe29f86fe97c7 0x242259dc9c51675 0x14f43fb49098a8e) (w 0x1fde62088188a7b 0x1a9a40cc36712dd 0x31044e346a7875e 0x17b614b85ec92df)))) (q (q (q (w 0x105a27ec53509f9 0x14fc49944178a7e 0xdd629c83748a6b 0x2eb2229c36508a5) (w 0x320229ccb11005a 0x3fc5284245848a 0x15ac55784fe8a7f 0x216428f87de89ff)) (q (w 0x61c0c687989267 0x13bc59849c794a6 0xddc44f4a538ace 0x321a588c49d16e6) (w 0x2f7a598c9050ce6 0x7bc2e74bad8842 0x215c25e885a8b9f 0x60008b6490af))) (q (q (w 0x2d96486891b1891 0x196c32b851f10d1 0x1ea25fec65717fa 0x313a0c4cd330312) (w 0x2d946aa4c098136 0x2bde1b88af696cb 0x16b62d785ad1231 0x2466137821b065d)) (q (w 0x99660282650819 0x1e6431d81271359 0x355c43487b50fce 0x26b649986d490d3) (w 0x254a3d2c1cd0f49 0x51419649538e0e 0x284c4ee4c49867a 0x2bd24eec4451802))))) (q (q (q (q (w 0x1fc5cf4af58966 0x2e7e42c87df0f42 0x2f9242bc85710cd 0x2192481ccb91206) (w 0x339643188611ace 0x2f2a65bc091196d 0x23943b587d30b56 0x2d9433b84d111be)) (q (w 0x97613e825c91bf 0x1f3c3e9862111fd 0x19dc184876b0fa2 0x68c3df48df91be) (w 0x237e2a488de8347 0x3014206824b1399 0x8ac1e5809b04de 0xcec31084fc91cb))) (q (q (w 0x13446a68bf70fa6 0x46c3fc48df91be 0x273656386ee8ff3 0x2c3431085f70cad) (w 0x2382699c8c30676 0x1bbc0e18aa9066e 0x1644490847d0dda 0x347469985ab11a2)) (q (w 0xc1c1818423084e 0x28dc3b5877d0e7e 0x19dc3c78b65122e 0x2382468cce5032e) (w 0x195c2d8823b032e 0xc0c29185210c72 0x2d943bf876b0efa 0x230443888170cee)))) (q (q (q (w 0x2d9619d88c718ce 0x259e28b8967180d 0x234667288d116c9 0x2d961a8833b10c9) (w 0x186a672c6350c42 0x186e4328d451a0a 0x13f432c85231a85 0x2c34361833b0506)) (q (w 0x131c5bb8ce50c36 0x12cc2568459099a 0x1b6425e80370236 0x1d7433b877d0ed6) (w 0x38c59c461b8f1a 0x18842a64ce585e6 0x2184461861b0676 0x1e3c3be873f1376))) (q (q (w 0x76425783710cee 0x46c25984ad19ca 0x234446f84bd006e 0xcec27e88a08a9b) (w 0x15362a6886318ce 0x1f4a30dc093189d 0x298c43c48d18612 0x24c5ab48df90aa)) (q (w 0x39c0d3813696af 0x12f42568036989f 0x19e44ce4c678966 0x35344738bf68cf3) (w 0x23a682c0f70236 0x296a33cc4270cf2 0x1fe43dc4d1d81ee 0x7140e4831e8ff3)))))))) (q (q (q (q (q (q (q (w 0x246218fc7f91a1e 0x5c69a47f98cea 0x33b441c49198386 0x34ce2a688671192) (w 0x109c23a82b518e1 0xd4451b8d250d9e 0x20c40a48ceb1046 0x19dc36c83390a32)) (q (w 0xc2a28cc9050e3e 0x28ac30081270b5e 0x208e3a787270856 0x19941de80d10a1d) (w 0x23c036867d00d6 0xcc410d88230f66 0x3dc00b82ed053a 0x26c474815317ca))) (q (q (w 0x34cc12982d707e2 0x241438f86730096 0x22f445285190fea 0xcd419b881f10ea) (w 0x1b641aa82f511c2 0x219c46488c50cee 0x144c2d646658a9a 0x10745ba86010a2a)) (q (w 0xcdc19a8665110e 0x22f443a881f11c2 0x231433b874f0e4e 0x153445288671192) (w 0x1a741598c4c8b5b 0x794137867d044a 0x22f440f83f1011e 0x1ecc048804b04a6)))) (q (q (q (w 0x34fc58088ce844b 0x2dd428989050e02 0x2fa332c6770e4e 0x12bc1ca895b075a) (w 0x342c2598665006e 0x3dc00b8225110e 0x24403688e917ca 0xa2414182870f66)) (q (w 0x14643fa85ad04ea 0x22f443a881f114a 0x219c48286731a66 0x2fe2a688c9118a) (w 0x232a112c42b0cf1 0x19841de850f08be 0x225c0a98be500f2 0x2294482871f0ce6))) (q (q (w 0x127a28cc54d10ce 0x12d42808a3d002e 0xddc5ef88cf16ea 0x221c20e8d0b1a7e) (w 0x22f440f88a50a32 0x225c05f8733018e 0x1c3438086770e4e 0x153446488c5120a)) (q (w 0x28dc57a850a8a03 0x163a28cc9050e3e 0xcd430a866d0b5e 0x299c1988469066e) (w 0x14402787050a1e 0x894377899d06ae 0x1cfc482871f084e 0x2e3c28742258f1e))))) (q (q (q (q (w 0x245c25984ad08b2 0x5c28c8513044a 0x3494339871f17ca 0x21d440f890514c6) (w 0x47424880c7117a 0xfc4452822582a6 0x28f2234c8c904a6 0xffc29983990116)) (q (w 0x22945898371072a 0x2dd423584b308f2 0x221c500841d1a16 0x2414393870108d2) (w 0x31c280811d0cee 0x34cc43380bf0e66 0x231445e881f0a92 0x146205fc54d1192))) (q (q (w 0x1b9a234ca5b01ee 0x345408581050a26 0x207c4528d2511d2 0x12c0a188bd10ea) (w 0x219c69189050ce6 0x50c2344501912e 0x229446480bf0a02 0x153445285170a9a)) (q (w 0x124e24988968a03 0xcc422f83350559 0x144027850f14ce 0x1bb437786bd0cd6) (w 0x124c5f2810b0a26 0x348c339871f11d2 0x207c44b89051a4a 0x31c0a188bd10ea)))) (q (q (q (w 0x2f92156c8a510ce 0x19cc28984270f2a 0x2414234891714c6 0x22f443a881f1072) (w 0x12b425980c70286 0x232415680d901c2 0x1ccc43388a505ae 0x11a605f854d0a02)) (q (w 0xfc423482530449 0xb5c45282ad1402 0x38406c88c51192 0x219c05f85010e66) (w 0x310a05fc1970a9a 0x366237836508fe 0x6de0db81b90c39 0x24aa112c06915f1))) (q (q (w 0xab653c835504ea 0x11a601b84bd1585 0x293468e81530f7d 0x1b643c788f50236) (w 0x2f0448b84130cee 0x2f0223fc009017e 0x19cc234847f1a0a 0x280223fc009120a)) (q (w 0xc1c5c240d981b2 0x14060d8816c8927 0x14ce01b84bd14d9 0x26c20686030bbd) (w 0x33fa2a6c22b0796 0x353426887d30676 0x153406c811b1586 0x2fc2b9847f0a66)))))) (q (q (q (q (q (w 0xef4539447f8012 0x15c417a82ac89a3 0x11ac0718ce518ee 0x2b0c2598c67095e) (w 0x11fc234831f023a 0x8ec2d842ad817e 0x2c345bb86390cae 0x1b6429086210676)) (q (w 0xf5c33b877d0ed6 0x350a18fc917146e 0x131c2668523060e 0x1dfc1a886570476) (w 0xcec586831f16ee 0x1b64404886b0c42 0x228c44f86770efa 0x2a3a156c2ad10b2))) (q (q (w 0xeb409e431f81c6 0x6c464544698752 0x14ce478873088ff 0x14621cbc469072d) (w 0x10141e644698a2e 0xab60cb82ac879b 0x24f228cc44116ad 0x118c0ab45718882)) (q (w 0x221c03c857082af 0x1c344b9890b093e 0xeb45764571920a 0x24c330840f017a) (w 0x12d44ce43ad8882 0x326c0cd8d3f077e 0x42c32f83ad110e 0x1f540d38571020a)))) (q (q (q (w 0x207c44b845f1a12 0x232c02588bd10ea 0x30dc03689050e02 0x3dc553404b918a) (w 0x12c28c888701b2 0x229405f8ba70f66 0x1ccc4828673032e 0x12e1568839055a)) (q (w 0x225c330845f05b9 0x15cc2a6873285bb 0x1ecc14a8cb6875b 0x221c4828673157e) (w 0x22944338153075a 0x2fc0258733032e 0x1e416e404b855a 0x54c339871f128e))) (q (q (w 0x229446588671606 0x65c23442dd855a 0xb744338153023a 0xb7615688a50096) (w 0x12d43bc881d093d 0x117c0cd8d3f06ee 0x219a1d6c9050e1a 0xc7c17a8cc70676)) (q (w 0xeb444b811d1402 0x207c46582dd110e 0x31c0cb88c5117a 0x12e15688a50096) (w 0xb762a0854710f1 0x227a18fc18f0f85 0x11bc50a43ad8a82 0xb74234cbb9000a))))) (q (q (q (q (w 0x22722a3c9af023e 0x1429c454d8a82 0x15c62f78c048a73 0x22822d6c5411015) (w 0x56c20445af8a82 0x180e4a484db094a 0x19962d583090ce1 0x1e9a33cc5411145)) (q (w 0x138c652467d8a82 0x1e144e48c0c8d3b 0x138457046bd8caa 0x1e5624281388f0b) (w 0x16b240ec33d0fc5 0x151c4aa84b1023a 0x2d72411c2dd135e 0x20c616e89af0942))) (q (q (w 0x2de447b833b0f41 0x2b6456f483985ea 0xf1c17a88391836 0x12944dd81d905e2) (w 0x235c418882306e2 0x18e43bb876b0dc6 0x56c2b481850c42 0x252425984db1426)) (q (w 0x19e42a682dd135e 0x29da411c3ad0b56 0x72c3a98a8511ea 0x17842f785fb03a2) (w 0x239420888eb180a 0xeb42d585470796 0x158c218843f0826 0x252416e85af1046)))) (q (q (q (w 0x2f022f7c6790c42 0x16b447285ef094e 0x158c0ad89af08d6 0x252416e85af1046) (w 0x19f22f7c54d0a8e 0x1994418c5af04fe 0x104c1d688e515be 0x61416e8563087e)) (q (w 0x4742d689490ace 0x12b408d8c7f0a8e 0x26bc2d788230bde 0x19964e388388bdf) (w 0x199460d8c450189 0x26ec0ec82f1148e 0x301437188d700c2 0x180c3bb876b06e2))) (q (q (w 0x14b41f583ed081a 0x284c59986390e9a 0x12cc272855b0aba 0x18631085ab1292) (w 0x2a2467282671809 0x10341b7811d0b66 0x252450c848108de 0x2b7c2f086bc84cf)) (q (w 0x8941e588e5180a 0x99c256811d0b5a 0x17bc28880610c42 0x19e44a487850a8e) (w 0xeb416e85af0a9a 0xcf443445b3935e 0x265c47a8b9f0daa 0x1d643a887530d32))))))) (q (q (q (q (q (q (w 0x239456f88310c02 0x47408d85ad138e 0x56c240852b095a 0x1842d98413087e) (w 0xeb42d585ef0a22 0x1e1433c854d0b5e 0x151c4a489af05ba 0x16ce5d48c0480c3)) (q (w 0x2c49b82290dbe 0xbd41898adf119a 0x18b42d78d5f11ca 0x2f5c0c2843f0826) (w 0x122c54184a90806 0x120c256811d0b5a 0xb743c28a8103c2 0x1844dc84e30a9a))) (q (q (w 0x1862a389af1292 0x8a630680b111d5 0x17be50985e90b99 0x252421e84e309c2) (w 0x180e2a689af00c2 0x46c2d68519035d 0x2e0413384ad023a 0x180c4b489f70f0a)) (q (w 0x10f42a389af0a9a 0x181a030c0611292 0xb72133c5810b06 0xeac1ca406180c2) (w 0x2eac0e08bbe8c07 0x284a332c38b16d2 0x103c031866516ba 0x252457d89810716)))) (q (q (q (w 0x26bc03085870a8e 0x10f416e46bd85ba 0x191a36fc6bd1292 0x123655d8b6d091a) (w 0x27241308add0c01 0x1843b187610d66 0x19c23a6c6bd0826 0x190c32385a905ea)) (q (w 0x1d3430b86211372 0x2e2c03c8adf1062 0x12342b785d9123e 0x159c2578459030a) (w 0x284c55d8d590cca 0x2bec1c585af0cf2 0x1b7c20985870a8e 0xb74218843f00c2))) (q (q (w 0x12364d789490d7a 0x1845b48bf11575 0x26bc35e89490ab6 0x3462030c48d05ba) (w 0x274c32b4215842a 0x1842a08842891b 0x17661e38a128a8f 0x13842ec89810bdd)) (q (w 0x1adc33245ef93ee 0x25244c083cb0bb2 0x235447b87a08d7b 0x61447f87770dc6) (w 0x2b7c47789490ad2 0x235c50989bb03ba 0x10243b582ff06e2 0x13942ec88ff18fe))))) (q (q (q (q (w 0x15344d789490966 0x216236fc2dd0a8e 0xd4419d85418a82 0xbf431d87770dc6) (w 0x16ac36f8565030a 0x17bc2d786bd075a 0x153416e89af1292 0x19e44dc86210a8e)) (q (w 0x26bc50989488bdf 0x23344f746df8a9a 0x151c01486650136 0x26bc16e838b095e) (w 0x16a4574474d830a 0x2eac4a185a518fe 0xe2c2a3854d0b5a 0x1b7c4d782dd16d2))) (q (q (w 0x247c3a685668b5b 0x1b8c3b585ad0796 0x116430b87630eb6 0x25245b68abb0ade) (w 0xb744dc8679135e 0x151a2d6c6df0b5e 0xa2433e46df85fa 0x18ec3b989c90c02)) (q (w 0x16b41d685ab05fa 0x10f421f84310b5e 0x26e431085ef0826 0x151c33c82dd1292) (w 0xbc09781208b5b 0x2da45df84af0c8e 0xb74030838b1ab2 0x17be4d7894909c6)))) (q (q (q (w 0x176c3388ba113f1 0x16640908029123e 0x190c17a812f0b52 0x2da42f784af0c8e) (w 0x138c030838b1ab2 0x16bc0c289af1292 0x20c439e45ef85ba 0x2d2c1068adf03ba)) (q (w 0x16bc2a382dd0b52 0x86c2d9420d875a 0x20c417186af0d8a 0xeb42d7854703ba) (w 0x89c5fd8c808b67 0xbd42d98adf171a 0x1534030820d0c96 0x100c4d7894909c6))) (q (q (w 0x29c407b8371080e 0x120c31689ff0952 0x10c40ad85ef143e 0x159c4fb8413087e) (w 0x16b42718a830d4e 0x153416e89af1292 0x26041e58664841b 0x26042e644038d6e)) (q (w 0x1502203c3df07d6 0x19543c386c918fa 0x1b7c2e680f70bc2 0x284c240840318e6) (w 0x144421e840706de 0x15343108547135e 0xb744dc8949041a 0x1b2407e82e0880f)))))) (q (q (q (q (q (w 0x23fc63f877705fe 0x26bc4a484b309ca 0x24444f245ad8a8e 0x1dac364875b05c2) (w 0x16b436f863b0eee 0x151c4d78541054e 0x16bc1d685ab0c42 0x101c4dc854d0d7a)) (q (w 0x25244d782dd0f0a 0x243c63e45ad8cf2 0x16ac2a086df0c76 0x282c55d80f7075a) (w 0x16b42ad815b0902 0x1e1431084070b5e 0xb744d7820d1292 0x19e44dc85470a9a))) (q (q (w 0x15066358a1e880f 0xfac2ef82250459 0x18bc1b781d107be 0x8a42ef422d8916) (w 0x8a61ef83eb081a 0x12a407b83710e81 0x8a41b78481095a 0x2b7c116864705ea)) (q (w 0xeb435b856b0a8e 0x16a416e84030ae6 0x26bc20384e3168a 0x8a64a4820d0a9a) (w 0xf7c1f582650c19 0x26414a8076845b 0x12400481af0636 0x12b4323812f0242)))) (q (q (q (w 0x8b41b784810916 0x1845a285c90452 0x15345c0820d0ad6 0x138c16e86b70806) (w 0x15044d78949080e 0x153416e820d0806 0x252420389af09c6 0x101c27182dd15c2)) (q (w 0x287a024c9af1292 0x56c240848b1576 0x138c024843d086e 0x26bc16e854d080e) (w 0x12aa024c949041a 0xc6c4e240618712 0x12a203bc1d5039e 0xb3c07a420d874e))) (q (q (w 0x2b4a07ac139027e 0x12433b422986ba 0xb760248b0c845b 0xd760168029095d) (w 0xeb60c9818b0f31 0x298c48580810f4d 0x101e02488df0092 0x12ae02481530a15)) (q (w 0xa2407e82fb16a9 0x6a40d587bf0f42 0x12aa2a3c049030a 0x1f222a6c8e70e32) (w 0x21ea0c8c1911926 0x65c44c455b832e 0x65c0c787c88b5b 0x16ce02489068b5f))))) (q (q (q (q (w 0x1ed22f7c18b0fcd 0x12451b4655831e 0x327c07e88da8ce3 0xd9429746778092) (w 0x9d416e467986c6 0x1abe0248afe8cfb 0x1ac602481dd0d61 0x1af636c868f1525)) (q (w 0x2e6a362c3e51041 0x17246a446df87ca 0x1d062e488328e7b 0x287a3a6c31518b1) (w 0xd743c54751994a 0x19560c586548ea7 0x1d6643c841d1141 0x250a3b0c1930f45))) (q (q (w 0x62c3f447738712 0xa541384777832e 0x39c08a81388f0b 0x208613e834e8f17) (w 0xd52411c1530659 0x124470483193ce 0x20e60248ae69067 0x2caa434c3090f8d)) (q (w 0x116438e48759806 0x1c7602484ad095e 0x330a44bc4e50ad5 0x121c53f41e783ce) (w 0x64c55f48cd8902 0x235604087a0919f 0x2b423c7c0490f1d 0x1ba43a448d78092)))) (q (q (q (w 0x1d260cb88b08dd3 0x28e246dc1971089 0x233460b48df8092 0x317419148e194fe) (w 0x1e466a48e996fe 0xd540c082e304ea 0x12437186990d92 0xbd414e89da91d7)) (q (w 0xbce0f78bb305e6 0x6020bec04902f9 0x12424c41818092 0x155602485548933) (w 0x60a0bfc04902fd 0x1240d041838092 0x1436024850c8343 0x1422285c0490a15))) (q (q (w 0x1242ab45098092 0x154e02485528aaf 0x127a24ec0490939 0x12424d449f8092) (w 0x143e024850e8937 0xff2478c049129d 0x1241ff43fd8092 0xfee02483fa87ff)) (q (w 0x242a200c0490801 0x1244de48f78092 0x242e02489b2920f 0x28d2351c0490d45) (w 0x12448d490f8092 0x24ae0248a509237 0x1e0249bc0491271 0x12432e47818092)))))))))) (q (q (q (q (q (q (w 0x1e36024878c8cbb 0x1e42482c0491209 0x12458f47918092 0xdfe024837e9273) (w 0xcc249ec0491639 0x12452d43318092 0x25260248aca928f 0xfca4a7c0491635)) (q (w 0x12453743f38092 0x33e02480ce92ab 0x245a4d7c0491565 0x1244f949178092) (w 0x26e60248a329367 0x24524dec04916a5 0x12449049158092 0x271e0248a689243))) (q (q (w 0x1dfa4e9c049190d 0x124367477f8092 0x276e0248cec8d9f 0x264a4f7c0491a29) (w 0x12412c49938092 0x27ce0248d2484b3 0x328a505c04914cd 0x12468d4a158092)) (q (w 0x28ae0248d2e943f 0x339a2dfc0490b7d 0x1244ec4a338092 0x28d60248b3093b3) (w 0x30fa51bc0491621 0x1242d34a398092 0x14fe024853e8b4f 0x345a486c0491219)))) (q (q (q (w 0x1246ae4a478092 0x296e0248a6494a3 0x259a156c0490559 0x12405f49678092) (w 0x29960248d0a817f 0x24ba2acc0490ab1 0x124531492f8092 0x25e6024897894c7)) (q (w 0x2412024c0490095 0x9bc067404b9a42 0x20e03c808314cf 0xc2534c70d0939) (w 0x29b620780318066 0x127a537c271019d 0xac0fb4a73931a 0x9ac5cc826e94ef))) (q (q (w 0x5f44738c8c94f3 0x304c36285309513 0x2a4e0408180951f 0x199229cc0290a71) (w 0x2bdc1ff4aa786ba 0x347c1688c649567 0x1b40b54acb9536 0x132426786ee95a3)) (q (w 0x2f9446c8b4c8993 0x9d455580ce899f 0xd4c64e835105ea 0xc3c611864695a7) (w 0x2b76049840e95b3 0x31da56fc96f0ad5 0x4744cf4ae7855e 0x155c1ed85fe933f))))) (q (q (q (q (w 0x2ba621187270e9e 0x269a415c11f1055 0x269e32586470b8e 0x155a576c08d07fd) (w 0x172a57ac4150a2a 0xa243d84af79792 0x2bfe0a2817e95f3 0x2c061878c23197d)) (q (w 0x11de23b80d50dcd 0x2ec2101c0150405 0x334029801d03f6 0x6040bf826104be) (w 0x7ee15e86990d66 0x7ac2e08311164d 0x2af41258a4883d7 0x2c362f58c108497))) (q (q (w 0xd4a2ddc2050b75 0x2c46371835503f6 0x3e409480c902f9 0x2c6e05b81728193) (w 0x60c58ec6990cb9 0x2c9e0c987b0963f 0x1fca595c0931a61 0x22bc45d818b199a)) (q (w 0x1b62593cb27032e 0x1e32598c34f045a 0xcec5054b4b932e 0x5ac09980c496a7) (w 0x86c5054b5580e6 0x2c9c0c787d296d3 0x2e1656188a296db 0xf322b6c9610ad9)))) (q (q (q (w 0x8e433643cd87ba 0x314c04d81be9733 0x2e7e1de850e9737 0x143a5d0c45f11bd) (w 0x1c642874ba788be 0x16f45c98a9a9753 0x2c0038c4a9757 0x2a825c4cb890017)) (q (w 0x10e44f4836f157a 0x2ec613580ce9543 0x126a5e4c3bd174d 0x235c3d9498d931a) (w 0x8dc1974bd78f3e 0x63c2a14237847a 0x1d56153875497e3 0x197a5fdcc1708d9))) (q (q (w 0x2bc42854c03809a 0x30360bd849e95e3 0x48a609c5c70c1d 0x8640a0813f005e) (w 0xa6418c804112c6 0x2f92017c5c90e82 0x2cb2091c1531752 0x1fc0bf4141845a)) (q (w 0xc6622f850a8433 0x5023a0c45f093d 0x1e447b4b2d85ea 0x28e45448858982f) (w 0x308e19988389473 0x262607e818f1311 0x1d3a33bc18f0ced 0x30fe3008c37845a)))))) (q (q (w 0x2a5654a83a70b3d 0x131626280ff0935 0x2532621c70d1209 0x25363c881411392) (w 0x3312622c2a7126d 0x63c5174c4b844e 0x3176386849e989b 0x502632c18b0fc5)) (w 0xc6b84fa 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,8412526041763293757582),(6,1026919682631073939),(7,657604719695413264),(23,616566985314505794458559389841),(24,109413756493959),(27,1753174),(31,65289410570967669760229511),(36,1117019163707097185),(37,50029926785038),(48,7969961829224621981831),(59,136904567079064),(65,792726998207307791),(81,113261375783055),(82,12618009843415447429145),(87,114910240563337),(95,9150666050926625734753),(100,86448526675474819022266387),(103,1425454),(105,52174511276858908223245567086349860904),(107,916177787583101432530488442964),(108,8486470661086043586694),(121,465519862336850895076083253388),(122,534854175943384603354314457224),(136,118477903405421912725274630),(145,3357676757270472687630),(160,3758489632),(163,10469457947),(170,122407096840672632358789126),(171,19109680895795185690677187267669344262),(172,1278107),(173,1026944424327389391),(190,157232310468630),(191,157232310468622),(192,157232310435854),(193,157231907782670),(196,123155772473377),(200,123155504037921),(202,34759975017706603835293718),(205,4243215057748501389391),(207,101167352037427),(208,12987016787981636935697),(209,83569393745953),(219,203417369329699),(221,91819019944070),(222,94018043199622),(223,98416089710726),(224,124804368777350),(225,14905419600110310195234),(226,92918531571846),(227,95117554827398),(228,99515601338502),(235,23757373539),(240,75264487744119319828267208),(241,10847144912192706764806),(242,824254950418817166),(243,1121523314097250473),(245,72846303851798961763590289),(249,8523413684433464967302),(250,1035923583082487942),(251,1035927981128999046),(253,71946493676245460195525294270208802830),(257,16616688727486171559200523809223426057),(261,126455515504777),(262,972895731106586825),(266,127008761110697),(268,1288055334098911249),(272,1342097980676988938),(273,1342104577746755594),(274,114363102224523),(276,3763581666092763922438),(278,413),(283,1414190210337841178),(290,1067478468093370536),(293,1121528813870252205),(294,66497893758800371213615252),(295,1121528813870096557),(296,8707655931444491026493),(300,3288653839),(302,1360149213027319846),(306,71335109796399563205386415),(307,16175112400),(335,2028404386284037923462673126735878),(338,11437247068317056942099),(341,11289668611578937106450),(342,9150620989088540336225),(344,12081062034),(351,1711543786435682336),(353,63140763971218915807341201539184787522),(355,103916131229862),(361,1121523863249158325),(366,3959816224),(367,11437499272096421175334),(372,828762946816860199),(375,828762948696719399),(377,571983612963129055019895357466),(389,614054529363309102598229131288),(396,12765664863547799822362),(399,113259898847265),(401,127008090284233),(408,32438948806682),(427,247614002861602096447494873094),(430,118761685377159),(431,156546838408199490898281799097936335093792),(432,14499591248083033849922),(441,1121520016703463627),(442,555396320173131399113672140928788847935498),(445,1878064824006098994),(446,12027736546106405347334),(447,827042477460455760500823244872),(457,8523413693231168536710),(459,569517102945257196904988704902),(470,10470162465),(472,136903225057464),(474,75264635291046463315312792),(476,1049431081818857606),(481,1486230763086635018),(482,1486237360156401674),(486,114912589373578),(497,111611974123661),(505,75264524642039040540368928),(509,1504246261309063238),(510,1504246261309063182),(511,1504246261309030414),(512,1504245711217672206),(513,1040450275608494287),(515,927820692035207190),(523,57491443542417847953778846112267059206),(534,2028478670243140771177216585777168),(540,1121528814205788361),(550,1085497268072161425),(553,1008923428546789520),(555,1080987070167130256),(563,968389381894381703),(564,118211392749703),(571,16617236416925606785221221818539524102),(575,4543804506497413293108400376414352),(582,522476934429868064),(585,1441218403963764753),(588,1540279456911474758),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(597,1558296054712647739),(610,1540297598853333017),(612,123314123386405014953541657),(615,409860005442093070),(616,113812741693515),(632,75264524642111066270523545),(636,1121523314298642585),(638,63778184716348),(639,74961702814824861019668632),(640,554663635456612089288302166160),(644,1558296054712647754),(645,1558296054712647706),(646,1558296054712582170),(647,1558295504352788506),(652,132505043869835),(660,2028478672963555933725056765018140),(665,194075681030176),(666,409871000759697425),(667,12618090910408166268998),(668,14429577351),(669,3579082725447983906838),(670,856757874586225719177231654945),(671,10551929455767185498137),(672,75264487744119320163844296),(673,10551929466763308433433),(674,1288077325875019790),(675,68008017912041894759055415),(678,3394610782212584636438),(681,1585320401323098192),(682,1585320401323098144),(683,1585320401323032608),(684,4464621025927824343072),(685,123159127375905),(694,68917073743773313178796185),(696,8855473095458623422634),(697,1884387),(712,196819561537571),(714,13208332681419566997542),(718,15235342503),(723,1288108661419540502),(726,15033122849),(727,15033630753),(728,2454431560583041301546289728946210),(729,347),(732,13282160193960348811304),(733,297137347494716231541116469282),(735,62126433886240),(741,1080992019110232232),(742,74962293209726508034818248),(743,74962256293718160435437736),(748,8412728726839155613899),(755,1639371844329504812),(758,1121528812594897041),(759,10469720097),(769,1049465170840576134),(770,576949579437753854169768378502),(773,8892393620597305114769),(781,1035945575932108939),(789,13724918087124272185396),(791,16443408564),(793,940945655496914586780666634288),(800,75264229494205337832972438),(804,1121523865061097589),(810,10470228001),(814,432),(815,14351864145614343323654),(816,8486466158039661658246),(817,14499438098204019736582),(818,8523368657784717525126),(819,14315123789751604543522),(820,14942159955973048975366),(821,15089733908562725388294),(822,15089887040847405711394),(823,1103507267864068296),(824,53332488683552),(825,3514655),(826,3547451),(827,32989040033817),(828,15034196169),(830,11878752288),(832,9187505493131348123793),(833,3547409),(834,65288783476248604570755222),(835,3514649),(836,3547417),(837,3416349),(838,3547421),(839,3383583),(842,2744607),(843,1121530462063755417),(844,3547423),(845,2271877479334687806636249575604240),(846,136904567431383),(847,3187043),(848,3187015),(849,3579082729847909646368),(851,16711819465),(852,247605539200120032794440384522),(853,247603725590029681966163705866),(855,544988887400284192),(856,463901001343385614),(857,3547439),(859,972895730972352647),(860,113263389532303),(862,11843219566322291957792),(863,3383607),(864,3039543),(865,1441218408795824169),(866,132505983885488),(868,3547447),(869,1121530462130856089),(870,3383611),(871,32989308665882),(872,287236849089221411937397956634),(874,1711434386572542012),(875,1035908187906162790),(878,3088705),(879,74962293182703810289180872),(880,2892097),(881,3547457),(882,3219787),(883,2028448957264014187361744988487686),(884,2990435),(885,14647165200672710262850),(886,14942313105852063088706),(887,15052993570294320398402),(888,3285347),(889,14462706763836066160646),(891,3187019),(892,3318091),(893,80273610948722),(894,1288112512663248928),(895,409871001766641678),(896,3514703),(898,3187027),(899,279807395206457740615961870370),(900,4219253764885110406635521900691482),(901,284755528881373903497283764246),(902,3514711),(907,3383643),(908,2842911),(910,534855082268526168386226962446),(911,3514715),(913,1044962122311065775),(914,1080944184179867760),(917,34759975017706602023297038),(918,3514721),(919,702641815480746012),(921,1116972981198831736),(922,1288077325875019802),(923,3394610777814538125334),(926,9187564044322738634842),(927,3449191),(928,12618090910408099020822),(930,2271889873848535090615370251567138),(932,136354475212833),(933,1819515829424324652),(934,1121514516997619865),(936,9187577558973267247304),(937,534855084408654759800486330503),(938,34758831188952601950732314),(939,122408203798455938494070850),(940,1080977166776877137),(941,3383667),(942,3416435),(943,3449203),(944,113259361976353),(946,297140974714950986839901093940),(948,114363102478407),(950,4464634542775094181944),(951,226503422312480),(952,8486326530506415587462),(953,8412683683695116361863),(954,36574249204355436173115448),(955,15033663521),(956,3357699279667998572614),(957,1085495068646342861),(959,66528171753532),(960,544999334170427496),(962,1085463728604979342),(964,72846340947973834312122568),(965,65289927079803932852248712),(966,416),(967,420),(968,424),(969,9187505493132019638479),(970,65289853522512868277403784),(973,190221619183645),(974,27808651550416138681237526),(978,101167352111273),(988,684627416971264024),(989,16443449524),(994,9187505493132220924064),(1004,53199119357155448965939336),(1005,136904768422068),(1010,7895909108658951888924),(1019,1121528813937164464),(1020,130872714015405558066536474),(1022,819735405792378934),(1024,80273610948666),(1026,1026944424863801489),(1027,963869287847886934),(1029,80273610948698),(1031,1008886590141939808),(1034,1441184320109936669),(1036,1085491218744606873),(1038,927827290380279867),(1040,1441214007192518703),(1041,1414180314800414770),(1042,1044962122311327951),(1043,116009685147786),(1044,75264524628598619060306077),(1045,972895730905047175),(1046,1040455772629557383),(1047,8486479672687237652682),(1048,11807033199947459985440),(1049,4026925088),(1050,1121515068766748853),(1052,4026990624),(1056,14362787926),(1067,1117015867252219962),(1076,83571004620857),(1082,8523368657782637453447),(1092,117659958722583),(1095,13651135613328006242354),(1096,11806956639305094094880),(1099,1013428127618302105),(1126,8486497687635838484680),(1127,157235464585233),(1128,83571004817465),(1129,125359158403281),(1130,79170139275279),(1131,66524144861216),(1132,2629919),(1133,123157516566561),(1134,9150621011627119288416),(1135,50583642456090),(1136,8486497688185728516296),(1137,157783945510944),(1138,1080990368299081867),(1139,1288079525166710806),(1140,8523422706478744264861),(1141,130872677099352133174820886),(1142,113813211979918),(1143,113813212225681),(1144,124523824041332732282142752),(1145,157783677075488),(1146,3449209),(1147,2147663886),(1148,123151745507355),(1149,1026940026482163865),(1150,1585320401054597152),(1151,13872496542763753201752),(1152,15435874331),(1153,34155733482323577669820430),(1154,428),(1155,252227969559478286),(1156,43432856993809),(1157,3221487645),(1158,66527433523256),(1159,265739867550523406),(1160,118761684885527),(1161,53332421509152),(1162,53332488618016),(1163,53332220182560),(1164,16616688715104353277841031299877453839),(1165,66528171720760),(1166,3481959),(1167,1040449725315760270),(1168,544999334170386520),(1169,74962256293719262832951494),(1170,113812742217867),(1171,8523422700980246069390),(1172,8412692695292820635790),(1173,1288061931168702486),(1174,11807037737636242653213),(1175,544997684231667760),(1176,1026937277300465809),(1177,10469744698),(1178,11142297321521979711530),(1179,30790016974870),(1180,100957481194278136622710854),(1181,1080949679992578107),(1182,8296332496021207130562548075782162),(1183,11806618818197965963296),(1184,101167351095319),(1185,8412683683694915035271),(1186,136347495702621),(1187,2147696662),(1188,486438792501616669),(1189,15033565217),(1190,4464621021529240895520),(1191,1504253408134668358),(1192,1396182408629731366),(1193,284383374390356128959444418741978210379772631227629602),(1194,75264524642039040540377120),(1195,175925820325936),(1196,132506722082992),(1197,118211527385238),(1198,2629947),(1199,1085497268139466959),(1200,1026944424662892697),(1201,1121523864993988761),(1202,1121523865665077401),(1203,4280081524298156048416),(1204,1085491219751624864),(1205,55314591967526261657600136),(1206,3481935),(1207,1085489020795486384),(1208,3449143),(1209,43433863675926),(1210,3121473),(1211,6530692400876118867997),(1212,29319845736440270149992480),(1213,3416379),(1214,2580767),(1215,63777781989405),(1216,1040449725382910154),(1217,3481903),(1218,4464634531777025081376),(1219,2629943),(1220,30239791300633),(1221,3449175),(1222,1292581477406097430),(1223,3383639),(1224,2547999),(1225,463901001410535438),(1226,1040432131183337622),(1227,3416445),(1228,1117015865104793657),(1229,1121496924475826326),(1230,14315123807345938333762),(1231,972895731307700371),(1232,7969930299079226622057),(1233,3416411),(1234,968388282987126926),(1235,75264524628593670587252920),(1236,7674777888649368436870),(1237,127558852821031),(1238,14020228124089300516922),(1239,846849518089030855946956030024),(1240,1040432130981970062),(1241,3959832618),(1242,10469916733),(1243,8892357587952868188320),(1244,53332219920413),(1245,13208413754460270542886),(1246,63779392733266),(1247,118211795427475),(1248,16443138194),(1249,126454307012635),(1250,16711983288),(1251,7785513052),(1252,3481969),(1253,15033663581),(1254,247613398103517356857493880866),(1255,1040445877024596103),(1256,1441182670238515217),(1257,1288115259294613518),(1258,522468138336845856),(1259,65289669010057027776749704),(1260,544997684231733304),(1261,62126366777376),(1262,68917073721255861844885649),(1263,2028404384168011861222355525255174),(1264,114859759865078811290206240),(1265,936862532081139847),(1266,1666398390298755122),(1267,136351656902713),(1268,1085492868750647503),(1269,173180866756668),(1270,11585073225236054728730),(1271,3579082731498989117472),(1272,1582191371073917348503010435743750),(1273,436899196801646618),(1274,1666456668710273139),(1275,1085491220020134095),(1276,131953073455153),(1277,131951059410991),(1278,101167351906355),(1279,68917073721256414755258518),(1280,8486470663288824971398),(1281,1013428127551529110),(1282,936862535235461255),(1283,114363102093451),(1284,1026942225639637192),(1285,32989308600346),(1286,1085485721589465289),(1287,1080963428250878096),(1288,1013428127954157718),(1289,1026944424662982860),(1290,30789479874577),(1291,1121521666642092236),(1292,1026942225236975816),(1293,1085481323207401670),(1294,136903694680169),(1295,50031738871840),(1296,14942313113000029519938),(1297,1085492869623087313),(1298,136904768684244),(1299,123709555318944),(1300,30226244894692669982834698),(1301,544997681010171936),(1302,1080957378722119729),(1303,1288077324331466777),(1304,828762948898070675),(1305,517946946456313882),(1306,85765866651662),(1307,103371643597287042329468950),(1308,157240632016918),(1309,53332421525578),(1310,2028466290842674116885172300431366),(1311,1292566082363932698),(1312,1121520016703504534),(1313,11806461172968749006865),(1314,8855450584058294812829),(1315,927827288299667478),(1316,1121528813870252208),(1317,132505110650929),(1318,931027632500442595834974175257),(1319,29319698144468880561750041),(1320,1288142746280001558),(1321,8892357587952867737753),(1322,1040449725517127830),(1323,1558298803491651610),(1324,23576857725373137717116934),(1325,53332219789341),(1326,3209985700644520198170),(1327,13577312604388730871887),(1328,12987052816778052313120),(1329,50031738748950),(1330,508960090113040416),(1331,96768432914478),(1332,1932092624492609558),(1333,100616656593031),(1334,7674777880953391005831),(1335,96768164479022),(1336,118761685926023),(1337,1292580927314640918),(1338,8486466158589753508040),(1339,1035927981128999055),(1340,8597218666330316988586),(1341,932356183674699911),(1342,1950088878576943126),(1343,8486475169637500305608),(1344,616567892894588977933727752392),(1345,1121520017039089872),(1346,8486331036855224877224),(1347,12803125869021149757472),(1348,1288115261442097174),(1349,127558851551271),(1350,108203325476538538166788169),(1351,72846193360507696974266524),(1352,65288746528717261354746001),(1353,1288072926284922897),(1354,8560329705974331482318),(1355,931039717331005828323848421448),(1356,1044962121035997319),(1357,1121530463808970968),(1358,8486466158589753491531),(1359,136903627759817),(1360,75264524664629064877375695),(1361,69521647356566367232450760),(1362,1080992019110232231),(1363,8523368657784717566090),(1364,15089945614031377539106),(1365,1040432681274704047),(1366,1558296054712582203),(1367,123709354016928),(1368,1666466566462398514),(1369,100953275899579284265820174),(1370,1396163716999209010),(1371,299615645683329272013247643682),(1372,207261968826400),(1373,1040450275608510671),(1374,1121528814205984976),(1375,1288072926284955665),(1376,8264825958691867410464),(1377,53332421574688),(1378,123615875086320927223398406),(1379,1842027227269890082),(1380,13652184952592550117458),(1381,1121528813870317779),(1382,16617114724944771795730637837180223498),(1383,175933739204640),(1384,66496823744058005491163275),(1385,11806956639300933353504),(1386,123708816728209),(1387,2312442300053332916468614301057042),(1388,1121515066753458342),(1389,1711418439962599469),(1390,936862535235281035),(1391,8892344074954157195424),(1392,118761685901513),(1393,2068998919981883390543564107759622),(1394,1121528812259319953),(1395,968375087236817043),(1396,15200626076826045120544),(1397,34711779049106740402409148945044988408885317853218),(1398,1504246261309030447),(1399,15089733922307694616582),(1400,1670886045396910106),(1401,14020043460559512240179),(1402,12986944727088460570656),(1403,8855486620552029077654),(1404,79172488536113),(1405,125908511481958),(1406,2028466291749552967052931537059858),(1407,1288061931168702478),(1408,9187564043223428407462),(1409,3506273),(1410,33853944717761840547381292),(1411,7707602885330361681725441530462274),(1412,1288077323928805393),(1413,14020647011079904788537),(1414,1121528813869990061),(1415,113808983597131),(1416,1072086299601816100144589045774),(1417,118761685942470),(1418,132506990485703),(1419,33853944681719847509622818),(1420,972895730301067417),(1421,544756790596415182150296567953),(1422,287),(1423,1745010702),(1424,62871706699349633019265160),(1425,208914994790459),(1426,936862533691826311),(1427,10268590113),(1428,8855450582408893153424),(1429,62871780292669494613074056),(1430,12415533088),(1431,828762947153215635),(1432,4026990640),(1433,1026942225639629000),(1434,13651113095329265180691),(1435,75264524642109965081100456),(1436,100616455241874),(1437,9187559539074112315559),(1438,1540294300318351379),(1439,1085492868750647441),(1440,1121521666105204940),(1441,1121521666105114777),(1442,1121523865866707160),(1443,9187564043226448634072),(1444,136905372664009),(1445,381),(1446,175925820325920),(1447,175925820260384),(1448,465561775549399985527666119131376627761186),(1449,3959767066),(1450,36558171682014199202284711022618157201),(1451,114363102011531),(1452,108208048306936699987476518),(1453,9187564043225576104141),(1454,114363102503110),(1455,1085495067505270953),(1456,1117015867454570701),(1457,10551947485560669921312),(1458,175929511313440),(1459,14564352146),(1460,94012271190042),(1461,1040449725315375251),(1462,933921),(1463,1855549574715605080),(1464,1121523315305160857),(1465,12618090910408166268950),(1466,12987016787981905813536),(1467,175929981050912),(1468,4464630028177397710880),(1469,14315123789751940145186),(1470,14942272563556993163270),(1471,1026944424931295389),(1472,8412728726288929980573),(1473,1441184319908610073),(1474,62678673063968),(1475,819754099772031030),(1476,8892357563210836279438),(1477,932356186829086859),(1478,8486322025257252274310),(1479,23576857725373137717157894),(1480,896312544523829383),(1481,9187564043776204480729),(1482,1013430876330262673),(1483,8412728721337704718481),(1484,123616354679158742884614178),(1485,62568515887658852229988495),(1486,544755278406032920444406988938),(1487,1558357077607989274),(1488,517964540790104090),(1489,7933036814230610911367),(1490,968388282986668167),(1491,12765664862997775466522),(1492,1292583126337929242),(1493,9187577559523090268385),(1494,100949475365900790123339790),(1495,98416425255046),(1496,96768433111086),(1497,1040432681274695830),(1498,788210208669253766),(1499,7933036814229268979851),(1500,968391031765778567),(1501,8892339564757392293904),(1502,8265082711149895884847),(1503,1040455773166624934),(1504,8486326528305781686406),(1505,111829918476942290041921591),(1506,29922832695026112912244742),(1507,1044962121573064870),(1508,12766061192959392145434),(1509,1693419988063158328),(1510,1441184319505956881),(1511,1657439569421631536),(1512,1121528813870399654),(1513,8412728726288862544029),(1514,68917073730262514229903520),(1515,9150404794860177719312),(1516,1121522216330772632),(1517,1540279456911474743),(1518,113259361722383),(1519,12322888959833724805134),(1520,1657386792259280913),(1521,9187559539074112323751),(1522,1288079525166710798),(1523,113260167282715),(1524,131951865233435),(1525,1116991675178483829),(1526,98967590600762),(1527,8412526042313250930856),(1528,1288077327485755417),(1529,8523328107792261324935),(1530,96218878623886),(1531,1116976276981891161),(1532,9187564041576979701936),(1533,8486475167988299972808),(1534,1711453628428812348),(1535,14832705692),(1536,1026944424327389329),(1537,117570471080877648846643206),(1538,129757808771242),(1539,1711431636585504828),(1540,1035945575932354699),(1541,824254949143756935),(1542,12617964804669589118991),(1543,65289410570967669760229521),(1544,1121528814205984944),(1545,1121528812326690992),(1546,117269494108169190139822114),(1547,9596829718),(1548,1121523315976298665),(1549,1013423729169260689),(1550,1116976276444995642),(1551,1117024664621293736),(1552,16443400371),(1553,12684034080),(1554,8597218685024632193230),(1555,96768768655499),(1556,101167352152230),(1557,1085491219280551951),(1558,896308694488260742),(1559,8855364996965891448886),(1560,8412728725739174199456),(1561,65288783476248604570755208),(1562,927841582420713487),(1563,369),(1564,128106460790951),(1565,13208337187767973437478),(1566,111612242813070),(1567,62129386946608),(1568,16175112368),(1569,343),(1570,517946396499173398),(1571,1121523862846480534),(1572,172627285393437),(1573,96218878451854),(1574,157236001456153),(1575,55616380669045303061651592),(1576,15828315339213513621526),(1577,932341341542989959),(1578,7600851288121161212048),(1579,96768768712870),(1580,968375087236792473),(1581,13651113095330339184727),(1582,1932092074401251350),(1583,16644874357),(1584,124806650757288),(1585,1026919682631073959),(1586,113260167282721),(1587,945838393240854617),(1588,1116992770998689846),(1589,62126165450784),(1590,13872496542763753201720),(1591,1085463728873414798),(1593,8412710711340798935190),(1594,101167351849095),(1595,968375087236792467),(1596,1040432681274720431),(1597,511804786775567017320404041085301027045410),(1598,11437499272096421175318),(1601,828762948898177171),(1602,10469466139),(1604,117657945169943),(1607,117657945194519),(1608,117659959230487),(1610,810742502202146832),(1611,1035926881885814886),(1612,1085495067438088337),(1615,175925887426585),(1616,1008919572671488015),(1618,16711983320),(1619,126454038577185),(1620,6936696433977169379421),(1621,15052993577442286829634),(1622,123626685103568789487026210),(1623,828762947891437703),(1624,1040432681274515591),(1625,1558308699096408093),(1626,114363102445583),(1627,96768768483467),(1628,12987016787981838319633),(1629,932345739992227975),(1630,14351864159359312551942),(1631,1121530463808970936),(1632,1121530462734844057),(1635,6510051384),(1636,1013428677307007121),(1637,8412728726285708402833),(1638,1026944420635943057),(1639,14362001441),(1640,1085491219751624797),(1641,96768768655375),(1643,8412728726289198088337),(1644,14351864157160289263626),(1645,8412728726838752960665),(1646,3579078221850168524822),(1647,18777373921608059924081185396179214370),(1648,27381252195),(1649,9187564041576979857568),(1650,116010759012502),(1652,11843327642267988451354),(1655,1121528813870227601),(1656,2028404386283927211470834052063238),(1657,9187505493131415617696),(1658,75264044999739703767072925),(1659,9187505493131415257245),(1660,67133518578307852587661242631723483170),(1661,11142099159290017587238),(1662,1085495068646301872),(1664,2434136767347830231678982132613144),(1665,28110403335904291960471558),(1667,12618550336945597931607),(1670,1116992772810154000),(1671,828762946549137542),(1672,79171347521552),(1673,131951865233469),(1679,1121528813870317752),(1683,1269895),(1684,100061665476635),(1685,66498483964537087903039633),(1686,55617266144289887205113992),(1691,9150404814659709632569),(1692,75263491412736369298186390),(1693,66498779238544706291048588),(1694,1026919682966642856),(1696,111829881506892948957519927),(1699,113253590360079),(1700,98967590600794),(1701,16643981339),(1702,1116976276981882938),(1703,86445796863649464919375904),(1704,1022435325195247754),(1705,927820695726727249),(1709,1040450275608486038),(1712,1035937327380496551),(1713,8855401009271242760281),(1714,963853889651286074)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387161,get4 s2387161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60a1bdc37b0f19 0xfe424f4c71811a 0x33a1fcc50f0306 0x25b43c84c7f9766) (w 0x321e220860c9903 0x20e2645c27b1065 0x2dfc5294c8d85ea 0x45c4b548199032)) (q (w 0x1704307403d807a 0x25ae073816a8b83 0x9aa169c2cd05a5 0x155a529c26f14ee) (w 0x8043a24a778856 0x1d160d488188403 0x2f0a40ccb1d02fd 0x4345ed8c7d0c6a))) (q (q (w 0x1d7c4c587210d92 0x196a38dc45f0e36 0x12ec37747219696 0x1dac5264b4b896a) (w 0xce45054a4d8db2 0xa244194bc38292 0x29a653489049927 0xb044ef4c9b86ee)) (q (w 0x4a40ff80130472 0x60409583550192 0x32619d87208027 0x2cca094c621138d) (w 0x4ae206840f0752 0x7fe54184e311c1 0x2b401081350089 0xeec2d2840f0412)))) (q (q (q (w 0x170c1c1856b0c96 0x65c456402189e6 0x2b60c58814808b 0xd4209ac18b0fe1) (w 0x24414d40138026 0x23da104cc2704e6 0x47c39242c1831e 0x62c48543a9823a)) (q (w 0x2640958cc88777 0x4ae21f8569087e 0x1c8629b88890939 0x2f5240ac2fd10cd) (w 0x24fa485c43f09ea 0x332249fc8590bde 0x1fac0fd490b9216 0x1acc13081b30fc2))) (q (q (w 0x197441981410686 0x2c9c29e8cce83f7 0x268c38681fb0bde 0x1fd20fdc78d120a) (w 0x12cc0fd49df8316 0x1e4067851109ca 0x33245cb812b04ea 0x242c21f840d100a)) (q (w 0x213c5b685448257 0x22840a9886283f7 0x2cce1ed8b16964f 0xcc253eca7d0cb9) (w 0x25f46244b97854e 0x31f44c38b4c97ab 0x2a862f48aa0930f 0x32432b847d0c55))))) (q (q (q (q (w 0x18ae116877d0676 0x54c39b84d10a75 0x2c7658e8be489a3 0xbe419b8cf102fd) (w 0x20cc34c810905ee 0x327632e88f70282 0x1f4c4658b431a3d 0x22ec17a82fb05fa)) (q (w 0xcb419a86669947 0x3052661c17b19b2 0x330c4a38937197a 0xa7e32e8675053e) (w 0xa7a599c23b1665 0xcdc17c80870116 0x1b641a98355193a 0xf745904c15845a))) (q (q (w 0x327607e8a629643 0x213a607c1a7181d 0x29142284cc383de 0x2f3e1448bce998b) (w 0x335617d80fd120d 0x4dc09d83b71411 0xf3603183cc876f 0x28e59f89e90145)) (q (w 0xc46188830d1a91 0x1002504c0b91635 0x234c4b74b1b811a 0xd4c4ba8c0692df) (w 0x2b540d587c492eb 0xddc3a047c596fe 0x339e6b188ac8e83 0x191c675c48308dd)))) (q (q (q (w 0x65c4544b6796ce 0x61405d894a99db 0x247e1e5891e99ff 0x305a205c3e90815) (w 0x3fc3e44d0581ee 0x271418a8bd89a13 0x342e47a878e97b3 0x226429f897d1045)) (q (w 0x216c3e4888b0fd2 0x10fc43f836e9117 0x329466b4d158896 0x345e28b89ee99af) (w 0x16ea68cc42107fd 0xc544b243a38746 0x10441ee840e8b77 0x25965ea892a87bb))) (q (q (w 0x28125eac14302d5 0x301a0fac1f51ac2 0xcb4502c4ab0c26 0x1a444bd89a3132e) (w 0x346e28b8be502a6 0x25064a389410d9d 0x2a9268ec099081d 0x12fc4dc459b8b36)) (q (w 0x26e63d487970f32 0x183a552c4bd11f9 0x160c1224d218b92 0x2b7656e89a8848b) (w 0x1dea691c1e903e9 0x10dc010477b86d2 0x34562228d148043 0x14fa5fcc36717f1)))))) (q (q (q (q (q (w 0xc345184187830e 0x7ae14c81ea8a7f 0x4aa3b9c3630ee5 0x63c66a412b835a) (w 0x25be620896e9463 0x2d122e6c2670b99 0xd944664b45994a 0x1b7e1b186de919b)) (q (w 0x12b2355c1b50d55 0x15e41004cd581c6 0x2b760018adc8403 0x11da017c1a7005d) (w 0x69c5aa447786b6 0x1c86248872096ab 0x33120abc35b02ad 0x32940f04cc586ca))) (q (q (w 0x1506652854083c3 0x602575c34715d5 0x18c415648e391c6 0xd9e1b38772855b) (w 0x33521b5c36b0dbd 0xda466240db81b6 0x1dce04680ce8dbf 0x1f1a662c27519a5)) (q (w 0x50c6544cd381fe 0x166a654c50f0a12 0x32045d643ab8756 0x12fc28b87c68b37) (w 0x216a5d6c8fd0aae 0xbec41c41a38346 0x34960cb88aa99ab 0x1c66285871902fd)))) (q (q (q (w 0x210a285c4590a15 0x5ca697c7c701fa 0x16e0ae815900b6 0x219a126c24d02d9) (w 0x2152698c7bf0612 0x294a699c87902a6 0x51c0bf4a53844e 0x17c0ae4d3593a6)) (q (w 0x1400480a09a7f 0x6140b787768143 0x205640a883a9a87 0x351642682fd1191) (w 0x2d326a4c1531415 0x1b6464f4d5585fa 0x355e47d878a993f 0x1f7a6acc08d1105))) (q (q (w 0x5b26aec33b0686 0x145c43c405b80b6 0x12661bb849882db 0x28a25cdcb9b04e5) (w 0x8ac5cd43d187a2 0x31e40f78113175e 0x13842b14a299766 0x19bc2b144e18b9a)) (q (w 0x1dec5d58b930042 0x2652337c5bd087a 0x15bc2b9861d053a 0x121c46987888ae7) (w 0x2e6e20e88628f13 0x252a5d7c2931a41 0x8ac104428d851a 0x23f420c8caa8413))))) (q (q (q (q (w 0x2b6c1454d218aaa 0xa2e20c841d1956 0x196c15f823b0ccd 0x2b6e1a9835103fa) (w 0x14c6afc2310d55 0x14a26b0c32d0656 0x112c3e24d6387b6 0x242c60d4d6799ee)) (q (w 0x300422786de9217 0x2b546188a13087e 0x35a66218b7295ab 0x35ae2de8789168d) (w 0x33226b6c3430efd 0x6141d6865509ee 0x35c618a8cc09adf 0x24b2646cc8d0c8d))) (q (q (w 0x1fb2496c65d0dc6 0x2cb43254d738316 0x35de58988949aeb 0xb3e09f82cf0271) (w 0x26f20a3cc85028d 0x64c3cf4d7983ae 0x35f60c987a69af7 0x2c42694cd291085)) (q (w 0x21c44fd87af0326 0x287a6bfc817116a 0xc546584d81832e 0x32c15c8ad69963) (w 0x5841a88353046a 0x32e34686e302c6 0x199a0b0c3090f69 0xbdc17c8b7b19f6)))) (q (q (q (w 0xa9608382a4846b 0xae660883e71491 0x304a346c3691541 0x245a550c36f13d2) (w 0x27ac1974ad7897a 0x304e380840093d7 0x2bfa111c6ad0445 0x27ea67dc65d0d32)) (q (w 0xee26c1c43f087a 0x64c3d74217842e 0x32be18a8cae8773 0x64c3cb87ab0e89) (w 0x1c6c2554d85831e 0xf2c5c54d8788be 0x3626332838b1717 0x117c6c5c1530a1d))) (q (q (w 0x127c1b884109b1b 0x364603f8b109b1f 0x3642562c0851589 0xc244ec4d9184f6) (w 0x22e462d888c93b3 0x22362be85771136 0x223e3d3888f0f65 0x33dc67a87930acd)) (q (w 0x241448b8c5098b7 0x364e0c787d498a3 0x23726cac5170251 0x11413e8c3f032e) (w 0x2fd45ec8006808b 0x222a6cbc09d03da 0x36664e58d5d0d46 0x35746cc8c9319cd))))))) (q (q (q (q (q (q (w 0x1d24dcc0371372 0x26e407983e30816 0x6c414e83451a4e 0xa4c0f282eb0062) (w 0x2fd40028d97041e 0x7b413882750006 0x5a2018c5af013a 0xa6c59280b9016e)) (q (w 0xb1c0e6809d04e2 0xc3c17582c905e2 0xed428040b783da 0xb1c5fa80b70f0a) (w 0x349c17582c90596 0xc4187809d03da 0x1f944b28d64816f 0x2dc6ae8d991116))) (q (q (w 0x3dc2d7827104ea 0xc3c175829d05e2 0x32bc04e81ed0062 0x364432e403183da) (w 0x191c247836e816f 0x2f645a1813d0762 0xc5408b81f507ba 0x7a40f8802b0062)) (q (w 0x9665780250066 0xae42d89db1159 0x2e0c5bd8cbd1899 0x22d440b88630067) (w 0x1b8c13e87d110e2 0x241432e81410ce6 0x29b205cc0cf0022 0x68420987a1012e)))) (q (q (q (w 0x1efc42d8d65122e 0x2414396802510c6 0x2c9c62687d081e7 0x199c65e8a2e8343) (w 0x2e0c18285bf066e 0x229c40687c9115a 0x2c4214dc01110da 0x1f043778947158a)) (q (w 0x12fc57487cb0f6e 0x197425a84bb19ce 0x104c53642c7845a 0x2bbc5a542c9922e) (w 0x2ba43e587b70f82 0x8b467384bf058e 0xb1c63a82c8858f 0x33c01b8011068e))) (q (q (w 0xca163c0250062 0x1f4443888b5102e 0x197437185bf1066 0x2e414d82c70067) (w 0x9401b801101e6 0xc406789050ce6 0x2e2079c65d0dc6 0x9401b80f305ea)) (q (w 0x16f454c40b98062 0x23dc042801281e7 0x1ffc42d8d65191e 0x1b8c42e87bf10a6) (w 0x216c58186870cba 0x9401880cf169a 0x60403c82c88537 0x9442d8d65191e))))) (q (q (q (q (w 0x1f4214dc29b05ea 0x11a2163c8ad149e 0xb2641680031aa2 0xb1a14dcb4f0535) (w 0x2282163cce7164e 0x30fc43182cb943e 0xed62d480cf13f2 0x314c1138ad90015)) (q (w 0x16042e281f1013a 0x30fc1dc41f19532 0x10fc0f889f9076a 0x2a642c085a90f26) (w 0xda0f8c41301e6 0x9f461f42c7858e 0x942d780cf058e 0x16a420981f10062))) (q (q (w 0x7c607982c91532 0x197433986e30535 0xc4067827d120a 0xa6e16480250b5e) (w 0x68422f80ff1319 0x339c46388a10fa2 0xb2401b80250536 0x35c40d740f381e6)) (q (w 0x158c5c081a18916 0x273c1b78a17155e 0x16040f880f316ba 0x3ce1c78a990b86) (w 0x270418a811705d9 0x7c600283151982 0x2d3414dc8d911cd 0x3fc2598194858f)))) (q (q (q (w 0x329444e88bb031e 0x302a0cac85f0f9a 0x6ac6b342c9800a 0x251c33981470b4e) (w 0x177453d42ed920a 0x2740f68c530592 0x13b466880c8871f 0x2fe43068aa30bc2)) (q (w 0x2d3c01982751b06 0x241433980110676 0x654079865d0dc6 0xe3c06781f1006e) (w 0xcc64782ec8067 0x33c0f88037032a 0x316c32a4033871e 0xdc0ca8033030a))) (q (q (w 0x138c415403383e2 0xa44f140338066 0xc4c0fa8b38832b 0xcc018800501e6) (w 0x348c17841f1832a 0xc4079819503e2 0x287c44f40f38066 0xe345ae8b40832b)) (q (w 0x3ce13380f31056 0x16bc47e82f50a65 0x13ac45489c51882 0xcc41584b31682) (w 0x7c607984330826 0x12fc3cb833b1915 0xb720fac0371aca 0x7d4176c85b177a)))))) (q (q (q (q (q (w 0x245c17641f58882 0x9406785af03ea 0x3cc20981f10062 0x1b8c5e640318066) (w 0x7c608f846881e7 0xc601880330172 0xd541a8827504a1 0x94275882a8173)) (q (w 0x9601980310b5e 0x250c4988b211745 0x33b401c8097071a 0xc608b8bb9030a) (w 0x2822019c30d1a59 0x24c40788139090e 0x1f640388247017a 0x3c41c284fa83eb))) (q (q (w 0x7a401e8a91006a 0x33b401981f5000e 0x25c01c80310eee 0x45c01281851296) (w 0x35cc4ee40318b5e 0x13941d681850ad6 0x46c01ac7770caa 0x51c578403d8caa)) (q (w 0x15aa0f4c29d13ca 0x9463bb81f5830a 0x4cc0f4815901c9 0x277c2f780c508be) (w 0x13bc27b83ed08da 0x333c0c2825112c2 0x4ac089843f007a 0xeb432a8d730eee)))) (q (q (q (w 0x19544028b6d0a22 0x3961d687771ae6 0x1aa0acc18b0e5d 0x281c1e4806f044a) (w 0x4ac061406b8126 0x1be21f80970072 0x4ac060805d0819 0x39403781590126)) (q (w 0x19543bb8185087e 0x1f9a04bcd73075a 0x61466484b31ad2 0x1f740868b6d0fc6) (w 0x1f8c1d68777012e 0x24542fb80c881cb 0x357441c415985ba 0x896144814083d3))) (q (q (w 0x245a0e6c1cd141d 0x2eca128c27d129a 0x18d427e42ed8236 0x254a1c2c8390ce2) (w 0xe3e18183070c6e 0x4a21dac1170591 0x8b439385530be6 0x1fac2f98cac8793)) (q (w 0x2e621f1c2050fae 0xfb632b85ff057a 0x2adc205c2b519f1 0x28841f183ed0bca) (w 0x18e410285b51956 0x1f843eb87eb1242 0x1dac3a785210c42 0x1e3c3af822d0efa))))) (q (q (q (q (w 0xf8c266838e87c7 0x1fac116874f0efa 0x148431087e10fae 0xfb648d87f487c7) (w 0x1e3c3af81d701ad 0x1c14116876b18da 0x1334510899d0e72 0x148c1f183ed097a)) (q (w 0x1f843f585170a42 0x35e3f487f50c42 0x16dc55b82b719f1 0x1794310863b18da) (w 0x1d7c2f186ed071e 0x1dfc094874f0efa 0x1f5c3f5822d0f1e 0x8b43b586210fc2))) (q (q (w 0x1fa43fa84c7099a 0xf245b742b781ae 0x1fa406b82b7045a 0x1dfa06bc7f50c42) (w 0x1f7a15bc7f51aba 0x6b43cc828905ba 0x2f3c3cc43c9830a 0x194c3f688050ad2)) (q (w 0xf24116874f0a22 0x1f9c28d8ab687c7 0x12cc48d86390606 0x1f5c1f186570ace) (w 0x1df43b585110fc2 0x35c15b83c9045a 0x7a21e4c7f50c42 0x246c2598567030a)))) (q (q (q (w 0x35c3fa83c902c2 0x159a06bc2b70a22 0x2f420b0c56919b6 0xdba0f4cc6318c2) (w 0x138c2b542b787ba 0x17245af864a8793 0x8361068a7e87c7 0xade1c58afb056d)) (q (w 0x28f439c86271af1 0x18aa1f6c3c10cd2 0x32f2234caa90ece 0x11b60c0817d00fa) (w 0x892243c1ab15a9 0x6ac57c42258326 0x13be5c18cf089db 0x34a27dc0ff1935))) (q (q (w 0x106437740d3868e 0x132433889170a26 0x1406482872d15ea 0x14ce13c83050281) (w 0x21922a9cadf0ad1 0x2db441b88a3143e 0x3324095896e8b6f 0x143a2e2c1ad100a)) (q (w 0x1c7c0a6894701a2 0x145c45145c9920a 0x189e1de8a568be7 0xd0406681510405) (w 0x6040bf80a9057e 0x1a0c4cb89d106a6 0x1cc439486e30d32 0x1fc13d85170aae)))))))) (q (q (q (q (q (q (q (w 0x18ae5b682dc8407 0xbf431acaab109d 0xb7441c827505ea 0x18de432833b0b6e) (w 0xcf42db8b6904dd 0x194e43287f3028a 0x219432981850cf9 0x194c03c8cfa8ca7)) (q (w 0x194e43287f3030a 0xfe2341c1491145 0x21921fcc461020a 0x2652230c21b16a6) (w 0x2db45b242c5858a 0x305a394c2fd0e0b 0x245224acb6d092a 0x21922f9cb6d0be6))) (q (q (w 0x1cbe11686d9169e 0x34743d8476796da 0x16dc20e842b110a 0xb0c33847858826) (w 0x10a421281c31442 0x26415987b10502 0x7e41358271048a 0x22e4439881b03b2)) (q (w 0x18c4116877d16da 0x16dc30685e1175e 0x17cc209876704ea 0xd5c24a8b848587) (w 0x7c3d88473084a 0xf8460b80991542 0xdc41cd8409081e 0x22e41f882c30b26)))) (q (q (q (w 0x1e3c39f8b6d1176 0x16a452488c30c1a 0x17cc20985b70c1e 0x2e12161c76704ea) (w 0x23dc07b84af0966 0xddc1fb889516da 0x9d452488c306e2 0xb0c44284130ece)) (q (w 0x1ad414543578be6 0x2f1432f866b0472 0x5fc47b8055003a 0x25415986fb018e) (w 0x309c1388401048a 0x7640fc825904d6 0x107c1ab85930b1e 0x16a416188851aa6))) (q (q (w 0x2924306860f1186 0x22e4439881b175e 0x1e3c39f8b6d04a6 0x1e444b6822d0efa) (w 0x17cc20989050ce6 0x9162db876704ea 0x1ca442786370559 0x1b645b685b7012a)) (q (w 0x25612288cb045a 0x288437684c70ce1 0xa0421484250386 0x8b436c8b770926) (w 0x7b40f782ac8517 0x213c17e8b648587 0x9d404a82710586 0x1ec411686d90b6e))))) (q (q (q (q (w 0x1d9c12288cb0516 0x21cc45c8b6d0be6 0x1b6439440959036 0x18dc2344245845a) (w 0x1c1442782f710ca 0x7642c988c303de 0x1ec41b8809904e2 0x17dc2fc8785110a)) (q (w 0x254463841d0856 0x22e440d876704ea 0x1e3c39f8b6d0b6e 0x2562f9822d0db2) (w 0x183c1388c39081d 0x16dc230826e8517 0x12bc07b8a928587 0xbb43e9435796da))) (q (q (w 0x16dc17e8309109e 0x138c68f42ed85ea 0x22bc17a82ed1196 0x20426742ed812a) (w 0x84410385a487c3 0x8462188b5c840f 0x109643282750c55 0x243417a82ff0c69)) (q (w 0x1f4c4ac88cb0b52 0x12cc2728a1309c6 0x25445784251176 0xf8217fc5b7112a) (w 0x2db443288a305da 0x113c3d889f7110a 0x22bc44a82ff0ac6 0x1b8c39442ed812a)))) (q (q (q (w 0x213c2f08bfd0f0e 0xf340f7859d0bbe 0x15ac23082c304d6 0x21943298149067a) (w 0x2dfc24087f30952 0x228c191836f1196 0xbb4362896f168e 0x16dc04a88af1176)) (q (w 0x28e2161c425112a 0x24144ee867301ee 0x36241918b7f08aa 0x234c1f2855f10ea) (w 0x22bc5b685b71176 0xb0c2128895012a 0x138c31b88ca85db 0x22bc5b6856b05ff))) (q (q (w 0xf361768895012a 0x157432983231701 0x25445788bb079a 0x159a176c2ed112a) (w 0xbb404a88af0ca6 0xb742768566879b 0x2544578b6d10ca 0xf3417682c3118e)) (q (w 0x22bc5b6889505fe 0x2db431b42c3812a 0x2db464e42ed9196 0xcec56942ff9146) (w 0x1b6417f884f079b 0x13dc3e98b6d045a 0x254457886505da 0x194c27682dc85ff)))))) (q (q (q (q (q (w 0x2db417f8a27084b 0xbfe4328095115e 0x1b640a9868f1611 0x6a45a787b10fa6) (w 0x2db432984ed0356 0x10a64328095115e 0x1a9c1b7848b1919 0xcec21485670ad6)) (q (w 0x22ec50b886516da 0xb0c4518095115e 0xbb617688c705fe 0x110c21e86b90bbd) (w 0xbfe304860d0b32 0xd4436c868f03f5 0x213c17f85e91946 0x9ac13781ef00f2))) (q (q (w 0x219419e82c316da 0x25445782ed0fe6 0x1a0c23041fb8b6e 0x19f43f9886503f6) (w 0x2d3a0fdc86516da 0x21945b688a30536 0x1d143e982c301fe 0x22bc17688bb03f6)) (q (w 0x330c135429b812a 0x1d143e984610cee 0xbb414d82750676 0x7ec43288bb0b6e) (w 0x228a0fdc095115e 0x7ee43281fb02a6 0x22bc45d8b7f1369 0x14444f0829b812a)))) (q (q (q (w 0x166c6bb42c396da 0xd940fd88c30102 0x112446383a7075e 0x112c3d88437110a) (w 0x2192176c095115e 0x2544578b6d084a 0x327c3e942ff918e 0x194c3a2822d0676)) (q (w 0x25445788bb10ca 0x91446543af85fe 0xd8c17683af19e6 0xbb645d8095115e) (w 0x9d4326821b14f1 0x1fcc419848b1786 0x2dfc14d836f1146 0x16dc45d8567144e))) (q (q (w 0x25445781fb16da 0x10960d48652875f 0x1f4c27b8865075e 0x25445782f505f6) (w 0x91446582ed05ae 0x91611686d90e0a 0x12cc4b08a4d0fa5 0x2544578b6d1176)) (q (w 0x232c4ec87d285db 0x22bc45d8a1712c2 0x12cc0fd88c3012a 0x2f0c065832c875f) (w 0x22e443289b50292 0x91432e867516da 0x19f430640cb8fe6 0x285c5b685e910ca))))) (q (q (q (q (w 0x22bc2b482ff1176 0x10943e94429812a 0xbfc2598b6d149a 0x232c04a88af0ad2) (w 0xa6a17fc22d0852 0x8b441982ed06c6 0x25bc13a8b6d1196 0xa6c41942ed85fe)) (q (w 0x25bc13a82ed09e6 0x25445782ff16da 0x14b406588a28537 0x144414d88c7075e) (w 0x32e04a88af05fe 0x11143d882890e5d 0x22bc5b688c7075e 0x1f4a14dc0cb012a))) (q (q (w 0x22144b0889509f6 0xa6c21e8443136e 0x12cc065856111a6 0x230c04a88af1176) (w 0xdc41ab40cb83f6 0x20c5ef83ff112a 0x7f414080d30436 0xcec16e8b4d159e)) (q (w 0x113c44287b110ca 0x2db445c8413087a 0x7ec4618095115e 0x1a6411686d90196) (w 0x2414380865d0cea 0x1d144684083848a 0x22ec4328653169a 0x15ac11686d916da)))) (q (q (q (w 0x25445780cb0106 0x1b641618b491196 0x20c2b1822d0efa 0x20e04a88af0196) (w 0x228a04ac5c71689 0x86c137807917ca 0xa1c4328b4d01a6 0x22e43b382750506)) (q (w 0x24143398b6d0b6e 0x197433a822d0db2 0x20e1228083118e 0xd12065c1530305) (w 0x188449040d3849e 0x1efa0fdc0830faa 0xb743df424597ca 0x1f3c25981fa8537))) (q (q (w 0x17a427041fb89c6 0x7ec3e88a2306d6 0x136c3e68a1309c6 0x1884685863883f7) (w 0x12cc3bd85a90106 0x138c3ea87cd1426 0x117434f8ac88587 0x188411e8ab70cce)) (q (w 0x4a428d89cc85db 0x1f043db82bd05da 0x8143c7875f0f96 0x1bb420542ed8b6a) (w 0x195c28d85e5156e 0x1f043db82ed0cb2 0x8b43be86210f96 0x16d4102878f0ebe))))))) (q (q (q (q (q (q (w 0x8b43b586390f8e 0x12cc04186211236 0x161c3e68a13079e 0x1f4427187d503f6) (w 0x2a1c28641fb8586 0xcec28f89490292 0xbb619e877e8587 0x2da17fc27b0f2d)) (q (w 0x1f2c3e087b7030a 0x1f543bf8082867b 0xd5e28887bf0676 0x1df41818b170cad) (w 0x20e414082850a3a 0x1884116877f1066 0x113c04187970f8e 0xd5c2b38563030a))) (q (q (w 0x1edc3ea87bf0676 0x1efa1abc5f103f6 0xbd432e86e3169a 0x110c1068185134e) (w 0x7ec3e68a830ace 0x2d24470420d86ae 0x8361ab81fb041a 0xdcc20680b1035d)) (q (w 0x24b2058c36f151e 0x25a40c289f70916 0x2dfc3da80b103f6 0x27dc4b4843d1692) (w 0x7ec3e68357041a 0x83621e84028163 0x158c25484811625 0xdae0c2897686af)))) (q (q (q (w 0xdac30685e10251 0x1f1c0418b470faa 0xd5c1c38b7f0f6a 0x1f342b1856b0a22) (w 0x31e21abc1fb0162 0x279c487836b853a 0x1efc0a983e105ea 0x614040833d019e)) (q (w 0x7ec058820d0f86 0xcf61ab844f0f2e 0x14442958d6d0f69 0x288c3ea833d136e) (w 0xcf604183570f9a 0x8343e183e10f7d 0xd5c22787970162 0xbd40fd8567030a))) (q (q (w 0x1f3419e8d1f168e 0x2c63e381fb0162 0x250424381450f69 0x1f341a982890f2e) (w 0xb720fdc0b10fa2 0x1ef219ec2890326 0x51417a8a3303f6 0x121c3da8655015a)) (q (w 0x8b436c833d0f2e 0x2c43e887cd0676 0xd3430040ad8106 0x2b43df40b18c76) (w 0xcec5858b4c815b 0x2a4a1abc51103f7 0xdea1b9c0811566 0xa9c3bf8a330a06))))) (q (q (q (q (w 0xa5464c43878c42 0xfec2a7850c875f 0x144c28a899c87c3 0xb7c12a832a8807) (w 0x20441f440b854e 0x3f405644258f3e 0x111661084ac8853 0x32a225c43d0819)) (q (w 0x10a464440cb811a 0x277c6668d928853 0x4d44194461917e 0x2bca234c8631276) (w 0x8b436788df0efa 0x18041a6890c8927 0x8b43a785b50836 0xc1c38386328837))) (q (q (w 0x2aa41a7c34f0606 0x23440c44958dde 0x21e450f885489c3 0x64c3d644ed89c2) (w 0x13ee11d8b1689e7 0x14560c9818f0f2d 0x2284295c33d10b1 0x12dc51e454f8f4e)) (q (w 0x117c31089bc8abb 0x54c19d832c8abf 0x14742f189c68ac3 0x5441e0850e8b1f) (w 0xfe60a683f88783 0x35822cccafd07f9 0x166e0fe82a705ee 0x29f22cec28f18ad)))) (q (q (q (w 0x96e5cb82a704b6 0xca42dbc23106a5 0xbdc16c8667066e 0xca633a86e305f2) (w 0x1d3408d84eb0889 0x11ba222c3150d2e 0x11ac51245f39652 0x1cc2315c4ad0bef)) (q (w 0x1a8c2aa82750ff2 0x226425e88a48c67 0x18de3108b228c6b 0x1936116877d0bc2) (w 0x194e15382fd126d 0xe8e2ff83a30bf9 0x337a2ffcce50959 0x279c48d4677884e))) (q (q (w 0x279c27288448cfb 0x1f74259891b14b6 0x67452d468390a2 0x1a8e3ee84b3033b) (w 0x139405681990d05 0x1f74351884509c6 0xbb629282ec8333 0x24143868b731085)) (q (w 0x66442084b30a4b 0x12cc0ce88448d07 0x13dc648419d8fba 0x6660cc8683033a) (w 0x178442684430c21 0xeec32b82750bea 0x6764b085a90686 0x21443ee82ed1075)))))) (q (q (q (q (q (w 0x19f442842ed8332 0x21140ce84b30332 0x2144634863905da 0x8b43b5877d0332) (w 0x66625988490fba 0x2a5a0cec69f03ad 0x6743a186670bca 0x75a0cec33b0cae)) (q (w 0x67415586bb0de2 0xe7c4f289bd0b12 0x1df43fd8847092e 0x18e4102878f0ebe) (w 0xc0c310822d0ed6 0x67608284b31236 0x1dfa155c7211081 0x116c3778529158e))) (q (q (w 0xe7c0ce8b730936 0x258442083cf0556 0x20f43fd884709ca 0x15240cc815f1092) (w 0x18e410289050e1a 0x246c310822d0ed6 0x358c32b41998966 0x279a0cec6210daa)) (q (w 0x12cc318891b0332 0x210464885248333 0x66442884e309ee 0x1445d341998966) (w 0xaae09980bc840b 0x236a176c18b0fb9 0xbb61768849199a 0x3c40b38c010ac9)))) (q (q (q (w 0x91e12383448687 0x2dfc03980b30ad9 0xbb46bd40b38086 0x25841a1813885db) (w 0x63c3de434380e6 0x6ac665434585da 0xe7c0cc8082873f 0x324460b43bb9092)) (q (w 0x110e19d8838879f 0x125e4f3883b068a 0x1496426833d1075 0x149629283bb0f3d) (w 0x14a617a8a1d0c01 0x15262b1841306e5 0x241464886730e02 0x27dc41f842511ee))) (q (q (w 0x20ea2b6c79f068a 0x16261a28081163a 0x20fc50683cf0895 0x20ea1e7c3450b12) (w 0xf3c42183bd155a 0x210c3cf89050e3e 0x6a42b6851116fe 0x14941dd81991092)) (q (w 0x21442ae8508879f 0xfe422f819b0216 0x1c3438f88411692 0x210c4828c310ce6) (w 0x14b447b83990892 0x20fc212851116fe 0xeec1e789690ace 0x1fec423884b0a4a))))) (q (q (q (q (w 0xe660cc83451092 0x1d1464888e90a91 0x21241dd879f1526 0x20fc1cc8199068a) (w 0xf3e48287010ce6 0x185c30e82bb0001 0x141c5be873903ae 0xff40668151003e)) (q (w 0x2a4c55f8d19163a 0x20f43fd879f084a 0x1c04339883f068a 0x10843c7875f120a) (w 0x21341dd883f0f3e 0xe642c38843079e 0x125c2948140819b 0x1d3c2b381a90512))) (q (q (w 0x1e7c4268b7f045a 0x104c21f843d086e 0x3340cc83451092 0x6a401084968777) (w 0x664424856b1702 0x33606683bb0732 0x193c48a43998106 0xf3e58a8b128777)) (q (w 0x72c608828f166d 0x112603f8992884b 0x112e17e8ab90c75 0x2d3212dc25b163d) (w 0x2e4c33c449785ea 0x2b0c42145258f12 0x66442284b3068a 0x116c23e89bc8333)))) (q (q (q (w 0x11f622f89ae88b7 0x2fb2294c2950571 0x12ec51e452d862e 0x2a6c16881e88a93) (w 0xa4e149828f1a3e 0xd422aecc6b1159 0x3174482456d85fa 0x75c37485e68b13)) (q (w 0x2e84328837a8bcf 0x1946153845f1466 0x9ec308844f1929 0x74c0e781d504ea) (w 0x9f445b85830b02 0x1a3c473885e8c23 0xd4419d885e8cf3 0x63c07f86790db2))) (q (q (w 0x1a743e682f5100e 0x22742c28d71138a 0x16160ea81d3039e 0x19e62c1858112bd) (w 0x233c64a844f04cd 0x7540e7867910fe 0x2a3424a426783a6 0x1474490845d0c2a)) (q (w 0xef45f5850f0a1a 0x20442c18575180a 0x73c0e98c9710de 0x99c45b88bf03aa) (w 0x265c4d1878f0e7e 0x1b643c889c90f1a 0xa8c4828673045a 0x282c10d80830d9e))))))))) (q (q (q (q (q (q (q (q (w 0x227442f81530676 0x9d462042678b0a 0x1f34227889688bb 0x6146b9818f1b0a) (w 0x1eac0c980b6892b 0x15d643788110aea 0x2341308a8b15d9 0xdb420985751a2a)) (q (w 0x160439180cf0c22 0x26ac130436d8afe 0x15d62c0857f011a 0x20c22f8c0d174d) (w 0x98403c840d077a 0x167c40381d906e2 0x15d443f88250b42 0x268c4c1896d06da))) (q (q (w 0x1e3c3c687911316 0x99c39180cf0c22 0x7540e785810afe 0x1d52133c89d03a6) (w 0x217c041833b02a6 0x271469b436d913a 0x74c0e781d505ea 0x1dc27b8ca48aeb)) (q (w 0x117424a88d680ef 0x117603b88bf1092 0x99c424857506d9 0x162c62f863a86db) (w 0x127c1b885a3192e 0x73c2bf81d508be 0x76445f858103a6 0x2274041898b11ea)))) (q (q (q (w 0x7540e98807021a 0x1dc2ba878f039e 0x12561b682671092 0x2fac63685a11165) (w 0x73c2ba85810afe 0xdb40ec81d303aa 0x1dc45f878f11ea 0x99c24a845d116e)) (q (w 0x73e17a894080ef 0xb720e9c6e106a9 0x310413a807719da 0xbd461441d590be) (w 0xbf425e855884cf 0x47e08f82c886db 0x145c44e445d817e 0x217c03b88a902b2))) (q (q (w 0x1dc67681d5116e 0x75618a896280ef 0x203a13fc27f0891 0xb043dc4449832e) (w 0x3dc20880790126 0x46c251882b01ba 0x56c2d78c168583 0x102403b811b01ee)) (q (w 0x15d607b88f6892b 0x34140c2816b0759 0x1214160805f00b2 0x241a02cc4950902) (w 0x343c13582f504ea 0x6f404f851500bf 0x3dc03c8059104e 0x46c251882b01ba))))) (q (q (q (q (w 0x1fc47b40598582 0x16602c841084d7 0x3a160c1531751 0x16428a826b0796) (w 0x374251882b0236 0xb04473426b81ee 0x12563d387a10583 0x5c40d8848502b5)) (q (w 0x14240a385111952 0x16cc03b84590a1e 0xc1403e84ee8aff 0x1a641aa818102fa) (w 0x216419b865d0dc6 0x21ac404889b0f8e 0x15fe28a83330afe 0x1742bf85151065))) (q (q (w 0x9bc13a8495081e 0x20ac5da806900ce 0x9ac06780dd0946 0x1641de811b0a2a) (w 0x27a135c0f708b2 0x18c41381bd00be 0x3dc28a826b00f2 0x46c251882b01ba)) (q (w 0x31ac1d4405f80b2 0x103c5da8441019e 0x374251882b05ea 0x3dc3dc818f182e) (w 0x46c251882b01ba 0x31ac431406380be 0x1d44024855c813f 0x247c06785af0906)))) (q (q (q (w 0x10fc49884410876 0x128c415840f04e6 0x24c17382f50236 0x1a403b806300be) (w 0x162024c05900c6 0x32d447b40598796 0x12402c8d0e80bf 0x12606e84a31056)) (q (w 0x12402cc0dd08e1 0x174033816a8093 0x2264160885a80bb 0x23dc03c841080c7) (w 0xdc422c858880cf 0x12425380f7006e 0x1a60d38ad08093 0x10fc6c1807f17ad))) (q (q (w 0x1ea4688855684d7 0x18c0a3853a84df 0x5740d88b9d1396 0xc0c8845901ee) (w 0x104c06e83bd0242 0x48401486b70822 0x12141b480dd0092 0x128c2538b130902)) (q (w 0x290c4a241b180b2 0xbd44d389990aae 0x80c42242e780ee 0xb9c42387fb107a) (w 0x1b64393827b120e 0x26a40c084130d1e 0x1c9c137825300fe 0x169c4d4868f0826)))))) (q (q (q (q (q (w 0x145c268420384a6 0x33c5c5880f1002 0x80e58983690406 0x80c40583cb00cd) (w 0x19c22b805e80cf 0x6c408c894b1626 0x129c06e804901ee 0x200202fc0590946)) (q (w 0x203c40585170a9a 0x37422c80f70232 0xb046a6406780b2 0x1d44031891717ee) (w 0x128c6758ae101ee 0x17c5d284410826 0x129c0148411077a 0x37402480670242))) (q (q (w 0x18a0d8c45900b2 0x18e20980f71226 0x26f43a783bb0bf5 0x18c4508899045a) (w 0x2efc2d2856f0b52 0x209c04184590362 0x17c5d284410826 0x4840148411077a)) (q (w 0x129c06e804900ce 0x464224406380b2 0x16bc06e805900c6 0x129c02f892500c6) (w 0x9fc007405f80b2 0x18e3fe87250dae 0x1dda033c3bd0821 0x200202ec18500ba)))) (q (q (q (w 0xef461881850246 0x11645ae84091016 0xa403c8059094e 0x48e03b80dd00be) (w 0x10f421884050ae1 0x2a9c0de81c70246 0x16425180dd0052 0x614475412380be)) (q (w 0x159c32e80cf1a6e 0x19943fe80630ea2 0x6f40e281c70392 0x128c02480dd01ee) (w 0x10dc50c843d087e 0x103c0ad84830822 0x164253812300be 0x308c0b8406380ee))) (q (q (w 0x159c0c281af13ce 0x2a04139822700ea 0x10dc50c843d087e 0x1dc0ad8483090a) (w 0xc6c3238c1e80eb 0x176c13681cd040e 0x57403a85a5177e 0x10f421f83dd0822)) (q (w 0x1dc207815b0906 0x30fc50a87ae80eb 0x104c17a8d8302bb 0x5720d8c43d087e) (w 0x10fc2098d8313ce 0x16a40d88647087a 0x1454418415d8b4a 0x8b436c843f1b06))))) (q (q (q (q (w 0x1d4067815d1502 0x10f424180630232 0x48c207843702b6 0x12406e80f7104e) (w 0x17c02c84a70946 0x9ac47b406380ee 0x12042b38185019e 0x3dc56e807702b6)) (q (w 0x17c0248063094e 0x2b7203ac0590946 0x48e02c8063094e 0x12045b3812f0acd) (w 0x128c03a812302b6 0xc090805f00b2 0x1dc06e804900c6 0x16425380631716))) (q (q (w 0x12617a82ea8007 0x24a202cc2a713c9 0x17e03b84a509be 0xdba031c36908dd) (w 0x1dc47d407580ee 0x48603b89fe81bb 0x284a091c0771285 0x1dc491412f80ee)) (q (w 0x57603b8a2282b7 0x2a020d8c0771251 0x1dc50b41bd80ee 0x3603b800c838b) (w 0x2d1a003c077000d 0x1dc5a041c780ee 0x80e03b88d28393 0x2e4a103c0771685)))) (q (q (q (w 0x1dc5c0426b80ee 0x9be03b892684db 0x27a213fc0771801 0x1dc5f742e780ee) (w 0xdbe03b8c728637 0x20121d4c07719e9 0x1dc67b43bb80ee 0x101603b8ccc87bb)) (q (w 0x1762218c07709e1 0x1dc5bf443780ee 0x115e03b8b888877 0x2cfa238c0771755) (w 0x1dc005449580ee 0x128e03b87448017 0x4aa252c0771861 0x1dc69e412b80ee))) (q (q (w 0xede03b83b6894f 0x1a02268c0771261 0x1dc3e244f180ee 0x28e03b80a28abb) (w 0x19ba2b8c0770f11 0x1dc6b3457f80ee 0x160e03b890a8b03 0x121a2c2c0770d19)) (q (w 0x1dc6b5448780ee 0x7a603b81e88b17 0x5822d0c0770b89 0x1dc037416180ee) (w 0x168e03b8ce280df 0x20a22d2c07719e5 0x1dc05945a780ee 0xd0e03b83428167))))))) (q (q (q (q (q (q (w 0x2f4a1cfc077073d 0x1dc6ab45c580ee 0x149603b85248bb3 0xffa03bc0770525) (w 0xb6c0a042938b32 0x2aec0018d5a8b33 0x2d6c308c1c90bf7 0x2d342cd8b4e8c2b)) (q (w 0xd646c546658676 0x1aa21acc5b306b6 0x138c2fd42338466 0x4be108812e86b7) (w 0x846435835910a5 0xd662fd82031301 0x354431f82f51765 0x2f1c2598b8b0b52))) (q (q (w 0x7bc5df838b0bf6 0xd5466281808b67 0x6c2337c6e30d32 0x6c61c585fb09b6) (w 0x5fa21bc4371301 0xd4226dc08702a2 0x21da33cc17d11b2 0x5fa33ec7c3189a)) (q (w 0x1894100468191e6 0x1d2312c63f0c7a 0x121c28a463f8c5a 0x1a362d786838caa) (w 0x226234ec4411749 0x1a7e338885b14c6 0xdbe297848106dd 0x5f20e5c1cb14a5)))) (q (q (q (w 0x11dc24d452f947e 0x14be0a9852e8d47 0x74e0d281d314ed 0x6cc2cc88471621) (w 0x19744b9808d04c2 0x166610887911306 0x19b2354c0f704dd 0x140610885010a66)) (q (w 0x1340a6801b15c5 0x23dc4a385890976 0x14ce108845f1ad2 0x1ad6449810d1ad1) (w 0x143c026894f0dcd 0x12dc51e86ff0a12 0x1ae6108845f0982 0x10042878c030e21))) (q (q (w 0x10061088a3d09b2 0x6cc0dc85951025 0x73e0e788388373 0x136652484531449) (w 0x30a22cac2111599 0x26440be46bb9906 0x101445646c585c2 0x2bb236bc3b9032e)) (q (w 0x84c09d46e19902 0x39c27281a90f16 0x8fc334874a8427 0x34400b83d500a2) (w 0x1e6c28681630cb6 0x1c5c345899702fa 0x147c36c86db0d1e 0x344c41c41638422))))) (q (q (q (q (w 0x19cc12b8afe847f 0x218c48284691416 0xf5609a8d130fe2 0x8c40fe891915fd) (w 0x8fc23486730546 0x24144a386cf1416 0x1fc443188b5102e 0x8fe10881351a26)) (q (w 0xfde53483f7122d 0x8fe0638be9047d 0x23da234c18f0fa1 0x1b5c234468b8772) (w 0xd0e059834288d3 0x7ca27ac4f50875 0xa4a0f9c3710ade 0xa4e20989050e02))) (q (q (w 0x2284431818f1939 0x1a2e040868a8dcf 0x4ac06180b30181 0x13d40b040b3887e) (w 0x14d629a87ae89eb 0x220c27ac4f50b89 0x1b9e373884c8b8b 0x1ba64318b27039d)) (q (w 0x1ba227ac1a909e9 0xee2374c8630676 0x1ba40c787d1080a 0x12cc27286b48dd3) (w 0x20c374884d1142 0x1a2c0d485c48d6b 0x213408684050f5e 0xecc25245c58dd2)))) (q (q (q (w 0x1e2c109804706c6 0x17144498115008f 0x140d484050d6a 0x2c9c15386c48427) (w 0x1b9c3e844a590c6 0x4a109c6e90426 0x1ec37186990d12 0x8445b9872b0e1e)) (q (w 0x20c109823e8b8b 0x136c03d842e8427 0x100c3758cd90e06 0x1d5a11fc2110a26) (w 0x844334442f8422 0x19ae108866a8cd3 0x1bba344c2111339 0x8441b0468b8422))) (q (q (w 0x197e108865e86c3 0x24f2331c2110cc5 0x8443b246b58422 0x1ba61088b508dcf) (w 0x2df2375c211156d 0x8441af46ed8422 0x1bbe1088aee86bf 0x2c122d8c2110b61)) (q (w 0x84463d46f18422 0x1c0e1088caa8df7 0x33621bac21106e9 0x84465e47058422) (w 0x1c3e1088aea8e0f 0x552388c211160d 0x84458841558422 0x132610884c88e43)))))) (q (q (q (q (q (w 0x4a14fc211053d 0x84460a40138422 0x10b6108842c8e53 0x2d2a397c2111a01) (w 0x8444f847438422 0x19de10886768e8b 0x2da3a5c2111a41 0x8441c740b78422)) (q (w 0x1d361088d90871f 0xfb2277c21109dd 0x84400043ed8422 0x11b6108846c8003) (w 0xd3a201c2110805 0x8440ce434f8422 0x846347817e833b 0x168a3a8c09b0e49))) (q (q (w 0x6342e245a78b4e 0xd4c192825e831b 0x1b8c359817f064b 0x1716482865d0ce6) (w 0x1d564a58d850759 0x19523abc1451415 0x6143bb83ad0b06 0xd441448d0c8b07)) (q (w 0x1d9632e86e31066 0x1d9e0868a730e69 0x19723bdc1ef1601 0xf5c23b47858e42) (w 0x184c17044778736 0x23da170c2fd0c7a 0x1dc26c43f787ee 0xa742b044d98b7a)))) (q (q (q (w 0x21545f887be8c27 0x1e4e07f87968f13 0x2162014c0290591 0xc141a081c30dda) (w 0x21743ff87bf02fa 0x20cc0a082bd05ba 0x9d4008865d0d32 0xb2408b80f704e2)) (q (w 0x67a15ec1ed0052 0x1efc4ab89b305ea 0xaf411686d9031e 0x9c413a82730436) (w 0x7b401482c9022e 0x67e5f483d48053 0xaf619580530659 0xd4a09ac4690269))) (q (q (w 0x9bc01b42c999d2 0x129452e83d581ee 0x11a65938863054e 0xd12252c04f0d55) (w 0xc5409d47979466 0xbc31681e88f33 0x1444094402f9536 0x1c2e28b870a8f53)) (q (w 0x1d023d5c5111741 0x12d451e47ad81ee 0x117c1fc87790976 0x1c3433983770336) (w 0x24123bcc9050e3e 0x1fda3d7c3771826 0xb145d947b18b7a 0x27b44ae856c858b))))) (q (q (q (q (w 0x1f06100863a8f73 0x237c028846514b1 0x1c7c401816d14ae 0xf4c48a4465920a) (w 0x2414380841507fa 0x298c04580008f87 0x241433984db11ee 0xa6614c85c08003)) (q (w 0x105e0bf808b082d 0x8fe4a3817f047e 0x6c1ce865f0805 0x53428283fb07fa) (w 0x198c08843fb89b6 0x106420e823e8223 0x241438f8673082a 0xcdc0fc869a847f))) (q (q (w 0x15b446b8951066a 0x170627080ce83f3 0xb3e08c8039059d 0x35a3e2c77f0e91) (w 0x1f36318877f0a3e 0x12b206bc0d70fe1 0x17ea07ac0f50f2a 0xfa02fc26f00be)) (q (w 0x2ea01fc4e90232 0x275a05dc0c307d2 0x1c403a80070712 0xd7405e400780e6) (w 0x30e0c2875280e3 0x252c2b283670875 0x1c2061c1850186 0x14542b2843b0076)))) (q (q (q (w 0xee0c280c30b5e 0x1c60c2856b0b5d 0x159421d8167007d 0x4e40788006807f) (w 0x252c01c82cf027e 0xec0388119007e 0xe407a4007830a 0x1c32a83ad0232)) (q (w 0x216a003c005030a 0x14e405e403b832e 0x37403981850072 0x1c272894b0eee) (w 0x10ec2b340078d1a 0x14544a583ad09ca 0xfe00383b3030a 0xe42d78a1104fd))) (q (q (w 0x1c0138023007e 0x9cc10784a68047 0x11bc030402784e2 0x1407885670876) (w 0x1a0c27281190272 0x139407a8023030a 0x140c286830232 0x18c03a403f8046)) (q (w 0x3c4002836714e2 0x8c0c281190272 0x18601f87770b5e 0x2ec6928275125d) (w 0x104c0c2802d0722 0x37427587490046 0x18426f8495026a 0x1c01f894b0b5e)))))))) (q (q (q (q (q (q (q (w 0xfc23385ae800f 0x1426f846e8047 0x16bc03080070046 0xdc44d04005807e) (w 0x1e413a83ff0c02 0x91a003c0bd018a 0x1b4034816f01de 0xb625985fa8047)) (q (w 0x2bb201fc33b0efd 0x121c32a40618d2a 0x28ca038c40500c7 0x62c3ef40bb990a) (w 0xf41a280bb0187 0xf603880831aba 0x614038ca2708a9 0x311207ac95b09ca))) (q (q (w 0x20c08cca330692 0x1e840a980f501ee 0xeb42518d7d0326 0x1c207ac03d0a2a) (w 0x3d41a2811b12b6 0x14541d684e50946 0x11ba01ec185007a 0xda41f283e912d6)) (q (w 0x3c4034844881eb 0x3d403a836f133e 0x252c3bb8005030a 0x33a09cc5af0236) (w 0x34fc03289b10dc2 0x104c09c80e10892 0x141ca83710ab6 0x196250803d074e)))) (q (q (q (w 0xd3428d880d069d 0x13f4371874f0efa 0x1974116891b0efe 0xcec31081350836) (w 0x13ac24a87490106 0x19425684b309be 0xec4a585af0236 0x19601e855b0b5a)) (q (w 0x13ac3a483870105 0xcec1c341398b5e 0xd142d6803b0106 0x11442f5802e827f) (w 0x30420b3c3e700ea 0x1b7c168805b048e 0x258c5a2864301e2 0x1ddc2d78185144a))) (q (q (w 0xd34622416f807a 0x16a42de86d7187e 0x3dc08a808302de 0x4fc3a481670826) (w 0x1941a2833b0272 0x141ca803b0b5a 0x16bc3bb894b074e 0x3842374167807a)) (q (w 0x11441b480f581ea 0x1d240b384ad1596 0x1ddc2d78185027e 0x4e41d38005072a) (w 0x16b403283450676 0x12c2032c03d0076 0x137c3bb818501ea 0x33fa07ac5af01ba))))) (q (q (q (q (w 0xccc69f8b3104ea 0xd1402d816b05fa 0x4c408d8115025a 0x1943bb818501ea) (w 0xfa410184eb0e92 0x3d601e85af01ba 0x3dc2408bd50231 0x20c0c284af0952)) (q (w 0x3d4589412d81e2 0x1124036812d00ca 0xec4a58777000a 0x19407a8b19068a) (w 0x12ba096c03d0b5e 0x19407a812d022a 0x1e6201ec03d0b5e 0x20c51982ed0236))) (q (q (w 0x1ddc07881850676 0x26ea032c5af02a6 0x1c540ec84d5073a 0xaec10d8aa904d2) (w 0xd343678a0b121a 0x2c404c82750696 0x11446e80cf0c02 0x1dac39f80650e92)) (q (w 0x54c116878f0e9e 0x65c40688a7115a 0x37423985fb1a4a 0x49421a844109a2) (w 0x16bc4a5803b0b5a 0x11601e84130922 0x10fc28a84f50759 0x12a201ec03d008a)))) (q (q (q (w 0x11650183810006 0xeb427285650876 0x1960c285151296 0x10ec041818b01ad) (w 0x6142b28969008a 0x31644cc4045807a 0x26406740f585ea 0x17342eb8c6e824b)) (q (w 0x1774139412d8132 0xf40328099081a 0x4b409a89bb03b2 0x264206840f06e2) (w 0xf4032878f0e7e 0x4b60228d250e92 0x20a098c0db0ee1 0xd1417a81dd05be))) (q (q (w 0x45407381310276 0x4c60678005030a 0x4c409ccb570891 0x1432e86c9025a) (w 0xec3bb803d00ca 0x1122096c0451a4a 0xd8c0218b2b0bb2 0x6140228777025a)) (q (w 0x11601e8065000a 0xec00286130ee1 0x1ac22481150b5a 0x137c03a803d00ca) (w 0x1e344bd800509d2 0x1b5a035c04509ca 0x164c13a85a912b2 0x1e41b889931376)))))) (q (q (q (q (q (w 0x1e3c39f88ed16ba 0x33c035834503ba 0x13a426f80751a4a 0x1d243bb803d00ca) (w 0x1d4477804509ca 0xf403284e909be 0x18c2d74045808a 0x11601e8065008a)) (q (w 0x1a3401e8185112d 0x17341b283ce80c7 0x3d42a8800680cb 0x30cc22482b100da) (w 0x6141b180430bb2 0x252c3bb803d000a 0x1641a2400785ea 0xe5453f8b1908b2))) (q (q (w 0x4d44908c6d000e 0x1a3401e800500ca 0x2414380876b0e9e 0x1784310878d0eba) (w 0x3494116877d0c6e 0xec3a480450ab6 0x173436b400780c6 0x1c25984e91242)) (q (w 0xf431086370bc2 0x1d2401d87770d1a 0x18c692822d0efa 0xc5c00640078106) (w 0x39c4df813b0bda 0x2b9409c84eb022a 0x1ddc0028a9f0a82 0xf242d784eb1296)))) (q (q (q (w 0x31141a24045830a 0x192c07b811b05ea 0x2c4c2ec860301b2 0x238446683630086) (w 0x1ddc0028083008a 0xf242d784eb1296 0x30944b14045830a 0xd1462282f516ce)) (q (w 0x1406c80f70236 0x303c5fd405989d6 0x45407389bf1402 0x252c3bb800500b2) (w 0x34aa02cc5af09d6 0x26fc256807501c2 0x4e4031c11501ce 0x1ddc0028059153e))) (q (q (w 0x1142d784eb1296 0x1c0c283c90076 0x34fc0604007807a 0x1b402d8069048e) (w 0x1e0038082808b 0xc742ef85970c55 0x90c06080a7132a 0x5a4166800d048e)) (q (w 0x4ec02080e101c6 0x6143c584ad095e 0x24003803d000a 0x1d22004c0e7022a) (w 0x20c00484eb007e 0x1cc1f583df06b2 0x26fc21d80750076 0x303a004c511000e))))) (q (q (q (q (w 0xf84650404189d2 0x241437f87010e3e 0x33c4ca879680b3 0x19341f783bd00b2) (w 0x12c42ad83710106 0xccc01d85ad0e92 0x50c07080df16d6 0x5ac0b984e509d6)) (q (w 0x1d4004807300c6 0x45401e81850082 0x260738007137e 0x244a584e5008d) (w 0xd408a8005030a 0xf40fa4009822a 0x192c1d58b38806b 0xd1408d8b19062a))) (q (q (w 0xec3e2858b1466 0x20c19185110012 0x16b40a98035000e 0x1e01a803b0676) (w 0x5cc25680f108dd 0x28cc08c833301ee 0xec1a28153030a 0x14004844900da)) (q (w 0x16b4003894b0eee 0xb340224041806a 0x11bc078813b00b6 0xf40c2811b095a) (w 0xd4224894b0eee 0x10400380050012 0xd614a80ce800f 0xaaa003c0070105)))) (q (q (q (w 0x6146a181731a7e 0x20a020c94b0eee 0xf40208511007e 0x1b427587490076) (w 0x1ddc00280090892 0xfe00384e51296 0x2d52020c5110da9 0x1e344cb80410046)) (q (w 0x8e4a58777030a 0x1d401e8d3f0106 0x13ac3a484df09d2 0x139400280090892) (w 0x10601f8333000e 0x1ddc036805d07dd 0x59401140459296 0x4cc041864d008a))) (q (q (w 0xfc1998041017a 0x112403a874900da 0x13ac3bb894b0076 0x1c27284df09d2) (w 0xf400281850012 0x116451d40058d1a 0x26288877e800f 0xb8a011c1931a19)) (q (w 0x11ec373403d85f6 0x124c1c282bf0832 0x145c4898ac3180e 0x1e344cb89f30676) (w 0x1e1201fc22d0db2 0x244446f404184fa 0xe6c47e4045928e 0x148c3818743093a))))))) (q (q (w 0x1a24350837c808f 0x17604586ee80b3 0x12a417a837116b1 0xe07b800305c6) (w 0x19668f82d11535 0x2d32034c28f019d 0x1a2c5c1866d060a 0x153434783d30db2)) (q (w 0x1ae07f82c111ce 0xcdc36c85b70a5d 0x16bc473806b0d1e 0x130c07f88a7101a) (w 0x6b8972 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1845894884780926354546068421787666),(1,59489240974911546821687636308655530022),(2,1761313),(3,116004987035722),(4,121504155983932),(5,810744151738220686),(6,98967590600851),(7,657604719695413264),(9,435608955238972847604334823373357025771530),(16,1121523315909451977),(17,1116992772810154017),(18,136903090692231),(19,833264898855452814),(20,12282355847),(21,1080987062314065952),(22,127008023109721),(23,5050916748231637524401333480923281),(24,1008920128266493985),(25,55315034689386229911437448),(26,132503030603822),(27,1753174),(29,15032860705),(30,1396146123604959254),(31,3579078221300412710938),(32,4169414546461900931086),(34,7969961764346053001242),(35,8276094731444385803449840840212502),(36,100617260679225),(37,50029926785038),(44,252569994259112268749202841606),(45,8117414157133615890578),(46,15089792469102850433039),(47,1040449725315358862),(48,1292577078822617135),(49,4462664967887481000125215976611985),(50,1121528813870317749),(51,113812742193227),(52,132503030833198),(53,4543636114007494309608470048366617),(55,8301967166263362986119),(56,594279228904270660270424326288),(58,14228750536),(59,9187564043225642967215),(65,114),(74,1121528813199229129),(75,113811735674913),(79,1080895800164605984),(80,113259563843727),(81,1085484072456011919),(82,12618009843415447429145),(86,123709487775768),(87,114910240563337),(88,931042135182645058132087799841),(89,68009715026031669142495374),(91,450385803542265873),(92,96722773211589328304013344),(93,702624767815409719),(95,9150666050926625734753),(97,10469457953),(100,7248511035),(101,10551947481162623344662),(102,1013409982253522998),(103,1425454),(105,1121528813870096564),(107,1117024659453141020),(108,8486470661086043586694),(109,118761685672083),(110,119311441690777),(114,702609375860367388),(121,1950091077398822929),(136,212942008510136900825406062598),(140,4243016879569996300310),(143,118209782341767),(144,8302003222551797006486),(145,968386083359498375),(146,113809185431598),(148,66528171884636),(149,1013423727491358865),(151,1013429227600076998),(154,16107044897),(160,3758489632),(163,1277979),(170,14942272559708702466054),(171,2332724718724998253256490438705158),(172,508960090381312032),(173,9150666051479267770566),(174,132506252378321),(176,1013430876330262681),(177,6510930808846262289930285400408079),(182,113256207982670),(190,157232310468630),(191,157232310468622),(192,157232310435854),(193,157231907782670),(195,1288077326143430681),(196,123155772473377),(198,19109680905700217567991042188113002513),(200,123155504037921),(202,1035883993348038688),(204,119309226369078),(205,4243215057748501389391),(206,63140784256101981538360194239906152476),(207,131951865233455),(208,616562149795892947707212562576),(209,123155503333409),(216,1040455223410811022),(219,203417369329699),(220,1612415116274950179),(221,91819019944070),(222,75264635363109005894017224),(223,98416089710726),(224,124804368777350),(225,14905419600110310195234),(226,136904298930380),(227,1121528813870358744),(228,136903762043084),(229,1035927981665935533),(230,131953543487632),(231,824191721117319194),(233,4169401060403506970641),(234,1121523864993980569),(235,23757373539),(240,9187559539076260069576),(241,10847144912192706764806),(242,824254950418817166),(243,1121523314097250473),(244,9187564043223227007144),(245,8892371075658583056529),(248,118211393020039),(249,8523215512852499292231),(251,1035927981128999046),(252,3568541202006726980068712615176941253043683344),(253,114859759901112006355673120),(255,75264118786712700137881800),(256,277330306866150144393750085666),(258,104576326557677773400432651),(259,136903761952921),(260,8855225379884650250379),(261,126455515504777),(262,8892371098751481864399),(264,227051298832398),(265,131956496031856),(266,127008761110697),(267,128102769434758),(268,1288055334098911249),(272,1342097980676988938),(273,1819486138248028170),(274,7583760401),(276,3763581666092763922438),(278,413),(281,247606446115881701447854997514),(282,7870322672225898957079418149060642),(283,1414190210337841178),(287,19109680920556404512522981911174578202),(290,10552222207335150583822),(293,1121528813870252205),(294,8117378128336596975764),(295,1121528813870096557),(296,4464621025927287398432),(300,3288653839),(301,4243016879570935824406),(302,1360149213027319846),(306,71335109796399563205386415),(307,100617394896953),(309,1121528813937500377),(310,1013428677374443677),(311,1040449725315334286),(325,72845455409661261185933454),(326,1008903635055517729),(329,4239271222677328702707396220436494),(332,1085494517749325969),(333,83566105198616),(335,16616546745664767841152858178443100166),(338,11437373171306787553299),(342,1035928528602734689),(347,69823399137573463825432678),(348,1121528813870227632),(350,1414163272303001611),(351,1711543786435682336),(353,72845454887184322930147357),(354,1040432131384664214),(355,409860005442093078),(356,34758831188952051725107226),(357,1080925487179882528),(361,136904768463029),(366,3959816224),(368,931024605758256128664122351638),(371,132505379938511),(372,828762946816860199),(375,828762948696719399),(377,571983612963129055019895357466),(383,684626311486234648),(389,614054529363309102598229131288),(392,833266547921461338),(396,12765664863547799822362),(397,810744701695393960),(399,113259898847265),(401,127008090284233),(402,792372901218956279758641651726),(404,71952335094390630085134960507564015639),(408,32438948806682),(414,7583784977),(417,68007981018575742337949837),(418,12214255649),(427,114859759901114763456241696),(429,1121523315909517519),(431,19109721485375914416294164928947044384),(432,1769969634775760968),(437,1040432681274695731),(438,4464621025927757226016),(441,827030392408698227366784401425),(442,67797402364884203993368181265721294858),(445,63779392602162),(447,827042477460455760500823244872),(450,4464548965585208705056),(455,517290344662091368881293461737021832110114),(457,8523413693231168536710),(459,569517102945257196904988704902),(460,123707273224246),(463,123709554925713),(465,61146921975065661993044060364001869858),(468,9187491980133442781341),(470,10470162465),(471,1085495067438080145),(472,136903225057464),(474,100617059246215),(475,66800678634040638034854036),(476,131951059927073),(477,123709823328401),(480,1558295504352829451),(481,1486230763086635018),(482,1486237360156401674),(484,1121520016703488160),(486,11806956639300933345312),(488,30226244908204568376573962),(490,1040445322906222615),(494,1121520016233332893),(497,1121528812863619241),(502,156546838469044241108743050036489664741382),(505,75264524642039040540368928),(507,3579064714900919287830),(508,104584702257691367991533587),(509,3724613747799689189566023328769629919654445083),(510,1504246261309063182),(512,17377065107396725235215872413134773559489896203139951542550534),(513,14315123814493904920648),(514,123705595469969),(515,927820692035207190),(517,6369444173129812637842476311650351),(523,470998318052152864412217456978727369179162),(530,75264524664630714949877933),(532,123705259122711),(534,247617025176164644919093821456),(535,14942407690241203429452),(536,9187564043225039036569),(539,8523409191281412931791),(540,1121528814205788361),(541,123709890822301),(545,3959881760),(546,136903627563161),(548,1008886590141939745),(549,4464634540573118095392),(550,1085497268072161425),(553,1008923428546789520),(555,1085466477988216974),(557,517967839459205205),(558,74962256289208513494114401),(560,1117016412377776161),(562,4178461133881088529195087310217222),(564,4868350295741701305783870565048352),(566,117578587760863920963895313),(568,1121530463808970977),(571,2028471242300673572443619741220870),(574,6937391256114866212516770131591240),(575,4543804506497413293108400376414352),(579,123709487816849),(582,522476934429868064),(585,4243165518150721036314),(586,132505379938449),(587,175934276067360),(588,12618036865563303231567),(589,1540279456911474710),(590,1540279456911376406),(591,1540278906820018198),(593,132506251927705),(594,30225064158939170161885199),(595,98967926169768),(597,1558296054712647739),(610,1540297598853333017),(612,15052993577442018426905),(615,409860005442093070),(616,116562259992721),(620,616566985868155845438965407888),(621,1288079526508888075),(624,43433863675930),(630,113252852039706),(631,53171148218447224378777976373453725702),(632,1121520016166199441),(633,126453501706273),(634,123708950945945),(636,1121523314298642585),(637,33853944681719847845167138),(638,63778184716348),(639,74961702814824861019668632),(640,16617317566371967976878387134537662489),(644,1558296054712647754),(645,1558361475721682970),(646,1558296054712582170),(647,1558295504352788506),(650,10201727009),(652,132505043869835),(658,1121528813937467609),(660,9187564043224904753297),(661,7584038929),(662,9187311809207695777850),(665,2332729673507765141262236760932374),(666,72540862343624170179878944),(667,12618090910408166268998),(669,3579082725447983906838),(670,856757874586225719177231654945),(671,100617461899411),(672,9187559539076595646664),(673,10551929466763308433433),(674,1288077325875019790),(675,68008017912041894759055415),(676,136129065503743931046839593349617379590150),(678,3394610782212584636438),(679,16107307098),(681,1085491219214500000),(682,1585320401323098144),(683,1585320401323032608),(684,4464621025927824343072),(685,123159127375905),(686,1121520015696437393),(687,544998783407841367),(688,172629432950834),(694,1441218405239021600),(696,1085495068377948360),(697,111834013960417611940257874),(698,10133700622),(703,1121528813870391503),(704,1121520013012082833),(705,113811198804001),(706,1121528812729393357),(708,47834259308566),(709,1121528813870358728),(711,63779258458189),(712,196819561537571),(714,2028456387322359838346022978994186),(716,819698566112337952),(717,6368961371981019515980956003868718),(718,132502896615590),(720,1085491219147202705),(721,1121528813467697312),(722,1121520016233693344),(723,1121528813467205789),(726,15033122849),(727,15033630753),(728,299613227610234533879222730786),(729,113647550407924927855714425),(732,13282160193960348811304),(733,1121523865665069209),(735,62126433886240),(736,95662813478938),(738,265738769448304654),(740,50032745381907),(741,1080992019110232232),(743,74962256293718160435437736),(755,4132561620952060362796),(759,10469720097),(761,8855450581309045489808),(763,9187523502582592594067),(765,127008090284239),(767,972895729294295190),(769,1049465170840576134),(770,576949579437753854169768378502),(773,8892393620597305114769),(776,1121523315238363340),(778,1121528813870309583),(781,1035945575932108939),(786,511804786755282129721090455014657052999714),(787,1558357078010716186),(791,16443408564),(793,3549773284930045095102916887576602),(794,1117015858930720855),(795,1711434386572673083),(799,1121531011081502901),(800,75264229494205337832972438),(804,1121523865061097589),(808,4243161012352003268634),(809,544998780790300694),(810,10470228001),(814,432),(815,1751918947952836614),(816,8486466158039661658246),(817,1769933346462318598),(818,792376530062684653680872243232),(819,14315123789751604543522),(820,1823976541990764550),(821,1841990940500246534),(822,15089887040847405711394),(823,15975668589030485000214),(824,53332488683552),(825,3514655),(826,3547451),(827,279804675603033005058632851490),(828,270246766115504150),(830,10552501493742019657754),(832,252227969559511054),(834,65288783476248604570755222),(835,3514649),(836,1747451636638908488),(837,1837523629186318408),(839,3383583),(843,1121530462063755417),(844,3547423),(845,2271877479334687806636249575604240),(846,1085485721588998279),(847,1008856899971710998),(848,3187015),(849,3813563557349565451057300626683036591835922438),(851,16711819465),(852,1040449725315268631),(853,30225064158939170161885194),(855,544988887400284192),(856,463901001343385614),(857,3547439),(858,1012735900393213761052850970642),(859,972895730972352647),(860,31608697296444705490859237808514012121835503763462),(861,101167352037523),(862,11843219566322291957792),(863,3383607),(864,3039543),(865,1441218408795824169),(866,2066283061724913549334),(868,3547447),(869,1121530462130856089),(870,3383611),(871,32989308665882),(872,287236849089221411937397956634),(878,3088705),(880,43985767284783),(881,3547457),(882,3219787),(884,56831271429370115420857680558029373474),(885,36574175498453280274939938),(886,1824007879146037254),(888,4132561611054912176172),(889,14462706763836066160646),(891,3187019),(892,3318091),(893,62476170260689333168994633920605913122),(894,1288112512663248928),(896,3514703),(898,1751930493898776586),(899,1751932692922064902),(900,4219253764885110406635521900691482),(901,34760196392146838866886678),(902,3514711),(903,517245814935963457858698758852144938737698),(904,940869492838178916226250186824),(907,3383643),(908,3394610782210772647950),(909,104878779481598909382877239),(910,534855082268526168386226962446),(911,3514715),(912,130869909538296972991266830),(913,1044962122311065775),(914,1080944184179867760),(916,30226060341671993282936864),(917,34759975017706602023297038),(918,3514721),(919,297135835857889432578000748568),(921,1116972981198831736),(922,1288077325875019802),(923,3394610777814538125334),(926,9187564044322738634842),(927,3449191),(928,103367400792108542871592982),(929,15052993577442018517068),(930,193132550029904561722414415878),(932,136354475212833),(933,123323420558933362301591584),(934,15975330753636013965329),(936,72543186917134474973069424),(938,16174415905),(939,32989308600349),(940,1080977166776877137),(941,3383667),(942,3416435),(943,3449203),(944,113259361976353),(946,9150404794864540024864),(947,3210102802481504583706),(948,114363102478407),(950,4464634542775094181944),(951,226503422312480),(952,8486326530506415587462),(953,11677589519),(954,36574249204355436173115448),(955,15033663521),(956,2332732150294759455681992286552070),(957,9187564043223428407471),(959,66528171753532),(960,544999334170427496),(964,10552465435253824503855),(966,416),(967,420),(968,424),(969,684626314036174864),(973,190221619183645),(974,27808651550416138681237526),(978,101167352111273),(980,121504155983980),(981,995358745675096090),(982,103368729011731642826022991),(983,463918595677175822),(984,1121528813870055600),(988,36574249064727902658232346),(989,16443449524),(992,511804786775564539324151757568452537450530),(993,436892599731879950),(998,5755929149781794578492),(1005,136904768422068),(1024,80273610948666),(1029,80273610948698),(1031,1008886590141939808),(1034,136351656132665),(1038,927827290380279867),(1040,1441214007192518703),(1041,1414180314800414770),(1047,8486479672687237652682),(1049,4026925088),(1050,1121515068766748853),(1052,4026990624),(1056,14362787926),(1067,1117015867252219962),(1076,83571004620857),(1092,117659958722583),(1094,24832032869),(1095,111834788547995332696752144),(1096,11806956639305094094880),(1130,79170139275279),(1131,66524144861216),(1137,270242368068960270),(1138,1080990368299081867),(1139,1288079525166710806),(1142,113813211979918),(1143,113813212225681),(1144,124523824041332732282142752),(1146,3449209),(1147,2147663886),(1148,123151745507355),(1151,13872496542763753201752),(1152,15435874331),(1153,34155733482323577669820430),(1154,428),(1155,252227969559478286),(1156,43432856993809),(1161,53332421509152),(1162,53332488618016),(1163,53332220182560),(1165,66528171720760),(1166,3481959),(1168,544999334170386520),(1173,1288061931168702486),(1177,10469744698),(1178,11142297321521979711530),(1179,30790016974870),(1180,100957481194278136622710854),(1181,1080949679992578107),(1183,175932330164280),(1184,6789226010846232313882),(1186,136347495702621),(1187,2147696662),(1189,15033565217),(1191,1504253408134668358),(1194,75264524642039040540377120),(1195,175925820325936),(1202,265739867953274902),(1203,4280081524298156048416),(1204,1085491219751624864),(1206,3481935),(1208,3449143),(1209,43433863675926),(1210,4280081524296276901920),(1212,29319845736440270149992480),(1213,3416379),(1214,2580767),(1215,63777781989405),(1217,3481903),(1218,4464634531777025081376),(1219,4243016880121228558358),(1220,30239791300633),(1221,3449175),(1223,3383639),(1225,463901001410535438),(1226,1040432131183337622),(1227,3416445),(1228,1117015865104793657),(1229,1121496924475826326),(1231,972895731307700371),(1233,3416411),(1234,968388282987126926),(1238,14020228124089300516922),(1240,1040432130981970062),(1241,3959832618),(1245,13208413754460270542886),(1246,63779392733266),(1247,118211795427475),(1249,126454307012635),(1252,3481969),(1253,15033663581),(1255,1040445877024596103),(1257,1288115259294613518),(1258,522468138336845856),(1261,62126366777376),(1263,136349911810081),(1266,1666398390298755122),(1269,4280058989255642660890),(1270,11585073225236054728730),(1271,3579082731498989117472),(1273,436899196801646618),(1274,1666456668710273139),(1275,1085491220020134095),(1277,131951059410991),(1278,101167351906355),(1282,7708172338655016640902271632629811),(1285,32989308600346),(1290,30789479874577),(1293,1085481323207401670),(1295,50031738871840),(1298,136904768684244),(1300,69823103863554299089068166),(1301,544997681010171936),(1302,1080957378722119729),(1303,1288077324331466777),(1304,30239791194126),(1305,517946946456313882),(1306,85765866651662),(1307,103371643597287042329468950),(1308,157240632016918),(1309,53332421525578),(1310,2028466290842674116885172300431366),(1312,1121520016703504534),(1314,8855450584058294812829),(1315,927827288299667478),(1316,1121528813870252208),(1317,132505110650929),(1320,1288142746280001558),(1322,1040449725517127830),(1324,23576857725373137717116934),(1327,13577312604388730871887),(1328,12987052816778052313120),(1329,50031738748950),(1330,508960090113040416),(1331,96768432914478),(1332,48384350666774),(1333,100616656593031),(1335,96768164479022),(1338,8486466158589753508040),(1339,12987016787981905428497),(1343,8486475169637500305608),(1345,1121520017039089872),(1346,8486331036855224877224),(1348,1288115261442097174),(1353,1288072926284922897),(1354,8560329705974331482318),(1357,1121530463808970968),(1358,8486466158589753491531),(1359,136903627759817),(1362,12987052816778589241376),(1365,1040432681274704047),(1368,1666466566462398514),(1370,1396163716999209010),(1374,1121528814205984976),(1375,1288072926284955665),(1376,8264825958691867410464),(1377,53332421574688),(1379,1842027227269890082),(1381,1121528813870317779),(1385,11806956639300933353504),(1387,544988887064903712),(1389,960756330244685100811729256480),(1394,1121528812259319953),(1395,968375087236817043),(1396,15200626076826045120544),(1402,12986944727088460570656),(1403,8855486620552029077654),(1407,1288061931168702478),(1414,1121528813869990061),(1415,113808983597131),(1417,118761685942470),(1419,33853944681719847509622818),(1420,972895730301067417),(1421,1504245711217672239),(1422,50031738748942),(1427,16107044891),(1430,12415533088),(1431,828762947153215635),(1432,4026990640),(1433,33853944758281041510465570),(1434,13651113095329265180691),(1436,100616455241874),(1437,9187559539074112315559),(1438,1540294300318351379),(1442,136904768725208),(1444,136905372664009),(1446,175925820325920),(1447,175925820260384),(1451,114363102011531),(1454,114363102503110),(1456,1117015867454570701),(1457,10551947485560669921312),(1464,1121523315305160857),(1465,12618090910408166268950),(1466,12987016787981905813536),(1467,175929981050912),(1468,4464630028177397710880),(1469,14315123789751940145186),(1473,1441184319908610073),(1475,819754099772031030),(1478,8486322025257252274310),(1479,23576857725373137717157894),(1480,896312544523829383),(1482,1013430876330262673),(1485,1080917242319331386),(1487,1558357077607989274),(1488,517964540790104090),(1491,12765664862997775466522),(1494,12987192428367037726752),(1495,1121528812326477993),(1496,96768433111086),(1497,1040432681274695830),(1498,788210208669253766),(1499,7933036814229268979851),(1501,8892339564757392293904),(1503,1040455773166624934),(1504,8486326528305781686406),(1507,1044962121573064870),(1508,12766061192959392145434),(1509,1693419988063158328),(1514,8117288054694178029595),(1517,1540279456911474743),(1518,113259361722383),(1519,12322888959833724805134),(1520,1657386792259280913),(1521,9187559539074112323751),(1522,1288079525166710798),(1523,113260167282715),(1526,98967590600762),(1529,8523328107792261324935),(1531,1116976276981891161),(1533,8486475167988299972808),(1535,14832705692),(1539,1711431636585504828),(1540,1035945575932354699),(1544,1121528814205984944),(1548,1121523315976298665),(1549,1013423729169260689),(1550,1116976276444995642),(1554,8597218685024632193230),(1556,101167352152230),(1557,1085491219280551951),(1558,896308694488260742),(1559,8855364996965891448886),(1562,927841582420713487),(1563,369),(1565,13208337187767973437478),(1566,111612242813070),(1569,343),(1570,517946396499173398),(1571,1121523862846480534),(1572,172627285393437),(1573,96218878451854),(1575,55616380669045303061651592),(1576,8265105163726017003542),(1578,7600851288121161212048),(1580,968375087236792473),(1584,124806650757288),(1586,113260167282721),(1587,945838393240854617),(1589,62126165450784),(1590,13872496542763753201720),(1592,1288072927291588630),(1595,968375087236792467),(1596,1040432681274720431),(1598,11437499272096421175318),(1599,1040432681274490926),(1602,10469466139),(1603,1085497266461343889),(1607,117657945194519),(1612,1085495067438088337),(1613,463919145969901590),(1616,1008919572671488015),(1619,126454038577185),(1624,1121523313090437255),(1625,1558308699096408093),(1627,96768768483467),(1628,12987016787981838319633),(1629,932345739992227975),(1631,1121530463808970936),(1632,1121530462734844057),(1635,6510051384),(1639,14362001441),(1641,83568924221463),(1642,32989040082969),(1643,9187491977384999256209),(1646,3579078221850168524822),(1648,27381252195),(1650,116010759012502),(1655,1121528813870227601),(1660,67133518578307852587661242631723483170),(1662,1085495068646301872),(1665,28110403335904291960471558),(1667,12618550336945597931607),(1668,1008889885857865751),(1671,828762946549137542),(1675,436899197472956448),(1677,34760196392131443825049614),(1679,1121528813870317752),(1682,126458870415393),(1684,12214255643),(1687,100065759412247),(1688,136349642866745),(1689,13825064987),(1690,157240632016910),(1692,75263491412736369298186390),(1693,66498779238544706291048588),(1696,111829881506892948957519927),(1698,1117024661197946937),(1699,113253590360079),(1700,50031806079018),(1701,16643981339),(1702,1116976276981882938),(1703,86445796863649464919375904),(1706,1441218405171912736),(1708,1080977167783157775),(1710,1278013),(1711,30225064172451068555624458),(1712,6368924221690545833409223779008552),(1714,963853889651286074),(1716,517963990832963606),(1719,1121520016166191137),(1720,1121530462734835865),(1722,1121523865059983392),(1726,9664413729),(1727,15975961310915394396174),(1728,53332421337135),(1731,36574249208860685067837495),(1732,8523368657784717828230),(1734,12765664862997775466555),(1735,103370795438902506085302294),(1737,136349643374625),(1738,544998784078979163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a036c33b039d 0x2dcc45240a783ce 0x262c170849a817b 0x1a8a060c8f512e2) (w 0xe6c00d804d07ae 0x251c47b86710e1a 0x314444c890514d2 0x3866b488091136)) (q (w 0x245c43e880308ed 0x13400d83f70ce2 0x1c3424d894711ee 0x19ac02340e3920a) (w 0x140c404889b1132 0x354026872d0d3e 0x127400d89470936 0x35647b89050e1a))) (q (q (w 0x1c3443d80e30939 0x22aa071c9051936 0x38e071888107ee 0x153207ac70b10b1) (w 0x100a096c45f0a2e 0x14dc1cd847d0d42 0x241433889170e1a 0x4ce07a885a8263)) (q (w 0x1eba09ccbaf019d 0x55c043817f00aa 0x25b44a784190932 0x245c08586991316) (w 0x19743c787910ce2 0x226202ac3771936 0xd1c2cd413f91f2 0x59618b868482af)))) (q (q (q (w 0x2f64c580c10179 0xeba060c2150b9d 0x253c37441678b7a 0x5a65ba841d06ee) (w 0x5be42c88571585 0x197c3a2840314ed 0x414085866a83cf 0x4c429989f30e86)) (q (w 0x1fec02a883e8263 0x7d60868847021a 0x80e4408a651181 0x1e3c39f81b900a9) (w 0x38c0fa820280ab 0x228429a886281c7 0x80e29587a683eb 0x25ec11686d90cc9))) (q (q (w 0x198c379420f8f1a 0x210c65987dc842b 0x276c10742438732 0x5d43d58564848f) (w 0x61429b85890966 0x9a622f89050e1a 0x9c60da81b304c5 0x1ea213fc43b0ac9)) (q (w 0x18ec2b282a10dd6 0x188425b84b3156a 0x1e3c45280bd05fa 0x1974364822d0ed6) (w 0x1b4205ec809021a 0x81458e42a18c42 0x211441d8d290262 0x1d740db89050e3e))))) (q (q (q (q (w 0x4fa102c45f0f1a 0x81408687350a66 0x19cc3ae888d036e 0x210422f89050f1a) (w 0x9e0138bb2840b 0x2aaa147c28f0c19 0xb7442d42ab862a 0x37e06f824c8563)) (q (w 0x9e0f782c5004d 0xaee48a83f50a19 0x5fc07b8079004d 0xb064828673128e) (w 0x2b04259811b0bfd 0x219c0b785171586 0xb0409f81ef02a6 0x5bc448885882df))) (q (q (w 0x1f020b7c65d0dc6 0x2ddc0a08a610682 0x2054433856d0c42 0x4fc0a98d290ffe) (w 0x197437189050e5a 0xaea162c22d0ed6 0x2414339817f0a2e 0x22c46aa88448577)) (q (w 0x161c16282bb10b6 0x1b8c3c689a30be2 0xdca162c16f0cba 0x222420f82cd8966) (w 0x8e462281f90c4a 0xbf453082a70ada 0x216445288430e52 0xb14404889b1132)))) (q (q (q (w 0x19cc2f8858702de 0x1b8c482872d0e02 0x8b43b5865d0d92 0x8dc2f3416f84a6) (w 0x143c1df86370abe 0xec3a4845f02a6 0x5bc0028ccf0b5a 0x268c4bd85f10b0e)) (q (w 0x1a2a0b7c78d132e 0x2b0c1c28ac7098e 0x298439082790a2e 0x4fc42e886715ea) (w 0x1cb433984e117ca 0x33c0468271120a 0x7e632e86b302de 0x19ac39d81d70abd))) (q (q (w 0xf0411cc10b046f 0x1d2422f83f90196 0x7e40028ccf0076 0x19cc3c689a30b0e) (w 0x23413889050e1a 0x1974359816f019e 0xcd422581e283f3 0x2dec35285b90c46)) (q (w 0x197c33187470d16 0x7613c801d0cd6 0x19a41e2801f1635 0x98c1938cf90df2) (w 0x52c13c8277003a 0x13845288325029e 0x21644528a610f86 0x7e444d88990b5a)))))) (q (q (q (q (q (w 0x5bc067808d04e2 0x1c0439686e30d66 0x241432e875d0ce6 0xfc42f885870f1a) (w 0x134c100401d8106 0x50448d863b0682 0x1ffc3df8d311072 0x219c310822d0ed6)) (q (w 0x128c6ae89ac803f 0x1b8c4cb8b77003e 0x161c433865d0f1a 0x27b20b7c01d0be2) (w 0x357a0f1c8510676 0x20e415181fd108e 0x208c41980bb1a92 0x7e63c6897b1aba))) (q (q (w 0x7e41cc84a30851 0x21c0a984e114c6 0x1e40678027163a 0x298c58e84e101ee) (w 0x5be00e816f02a6 0x1c3428884b30a79 0x24142b4856b1346 0x333c3aa844f0f1a)) (q (w 0x740b78185000a 0x7e607b82f282df 0x34ba0b7c16f0105 0xbf449b893f0946) (w 0x1b8c42c8843054e 0x21a45a642018cba 0x216416081470946 0x154a131c65d0dc6)))) (q (q (q (w 0x1e9c13a844f0356 0x23405b8721146a 0x226c4048263019e 0x1f1a131c65d10b2) (w 0xb162f7818f0946 0x80616282630401 0x98e0a381f91471 0x5bc45282010105)) (q (w 0x28459c401d803a 0x5be6728c668143 0xb1c2b082f506d5 0x806473869112f6) (w 0x802163c33b0f71 0x7e60a9833b03f2 0x1f1c5fb830916f1 0x1e41394201914a))) (q (q (w 0x9d407b822b11c6 0x2aac5d986bb037e 0x7bc18883b518f2 0x6740af8262859f) (w 0x134c265868f132e 0x2d344c286d90db6 0xb3c3e382010612 0x7bc2ce86210676)) (q (w 0x57e45288591136 0x1aa2131c2c50b59 0x6dc68142cf80f2 0x117c5d08105174e) (w 0x214044826f006e 0x1c7c3ae80f700f2 0x24143c68a63163a 0x2eec20642df82a6))))) (q (q (q (q (w 0x2e9c0db83bd0262 0x9bc01b888d08be 0x3dc03c808500fe 0x298c58e89a30eba) (w 0x1fe0a985870f1a 0x34cc16084ed019d 0x16cc42b42e1803a 0x54c09f88671586)) (q (w 0xb8e116876b0582 0xf64263823d0de1 0x2b0c6ca8c070742 0x219c42d86211226) (w 0x265c17180cf00fe 0xb8400e85f10f1a 0x10f421b820c80ff 0x219c5bb801e841b))) (q (q (w 0xb040a3815309ea 0x197437185f10b0e 0x1e842d087be803f 0x1c3443380b7098a) (w 0x7c06782df120a 0x1e343ae888d036e 0x1fc106803708be 0xda00fc2e1003a)) (q (w 0x355441f402d805a 0x246a03fc855110e 0x2c7211ec867102a 0x8f4167ca63059e) (w 0x307216fc5fb0966 0x2f6c5b187df09ea 0x81422f82430f36 0x1b8c03f82df006e)))) (q (q (q (w 0x19744d186730e1a 0x161c00f878d120a 0x1c24207401f803a 0x287c0fc80ce80ff) (w 0x2d8c03c83d48487 0x1b4c3398be511ce 0x78e0a9885103c6 0x20a16fc1bb177d)) (q (w 0x357433c401f803e 0x28c5ae42e1828e 0x80402f80dd09be 0x17ec1c5820d1132) (w 0x2d3c36e86388147 0x183430382750b52 0x23d431c40dd8c42 0x195c2cf87830b52))) (q (q (w 0x80631085e10ba6 0x23d45a78a4b0c71 0x195c3c387830dc6 0x188419d80dd0bc2) (w 0x28c01b863501bb 0x83642c833b114a 0x2a943d380f30e61 0x226410684130882)) (q (w 0x28c01b80cf114a 0x27da051c8590676 0x10f406e84b30012 0x216419d88a50146) (w 0x7443c808302be 0xbf42214009803e 0x216445280091086 0x128c6324009803e))))))) (q (q (q (q (q (q (w 0x1efa00fc31f0ab6 0xc62051c03b0946 0x1dac37887170a3a 0x182c2d48bcb0eda) (w 0x3411785eb052e 0x12dc09d82f5061a 0x18842f884b30982 0x2cbc0b540dd8226)) (q (w 0x4ec0558b61076e 0x2ae0738113026e 0x1dac2048717173d 0xbd43ba863d06e2) (w 0x39c06e807f0156 0x273c0c285190892 0x14667845f0882 0x1d2431085af03d6))) (q (q (w 0x80450d40ab8676 0x12cc19d8383089a 0x128c4b48d9309fe 0x63c05181530156) (w 0x11041318005030a 0x7400f80970eaa 0xa82055c0830012 0xec3a4813f0676)) (q (w 0x3760cb8005199e 0x364c3df85111b0d 0x63c06e85a10ad2 0x98c0028ccf030a) (w 0x7400f87550882 0x20c00480ab068a 0x33c1fd82c08013 0x94448a86730e02)))) (q (q (q (w 0x218c20e8a65120a 0x1ffc42a886710b6 0x170200ec85910ba 0x33a055c15303f2) (w 0xf0c2e440dd8582 0x4c433381110dee 0xc241818307066e 0x298c4f980850112)) (q (w 0x33c0208c6b0b7e 0x21f4401888703f2 0xb5c2c380ab1106 0x138406e40ab82a6) (w 0x54c055887b01e7 0x46c0f7816e8157 0x2b5c5fb80cf006e 0x226420e8a6504a2))) (q (q (w 0x2ac43c88a51142 0x244a00ec009003a 0x215442d8863083a 0x4de38286668157) (w 0xcdc19a804f050e 0xcc43948b1d14c6 0x214446482a70d9e 0x4ee0a988bd103e)) (q (w 0x18c237848500b5 0x16e0d384ad0646 0x54c482871f0575 0x221c163883e80c7) (w 0x2ac0a9806302bf 0xa7a031c009003a 0x2c7446b8087050e 0x1ee436283370212))))) (q (q (q (q (w 0x229c45888ad054e 0x21ec4228999101a 0x24055815300c6 0xccc02d4063803a) (w 0xdc3d3851101ee 0x2fdc49b8839127e 0x1b8c14489150966 0x299415382fd06da)) (q (w 0x210c32e88d7083a 0x216445288a11132 0x2400e806310f2 0xe9428383ec803b) (w 0x2a4c5f083fd002a 0x20414484210152 0x560a6822d0e9e 0x33c30c856f0181))) (q (q (w 0x53416b89730002 0x27d44ca400181e6 0x5ec02080cf0182 0x18845bb800101ee) (w 0x1e34371875d01e6 0x215443388630cba 0x90c004885d0ffe 0x4a428289468003)) (q (w 0x17d4217870506fe 0x199c37a85b50bf2 0x2b1c2c7863b0386 0x136c11e8621067e) (w 0x1c0414182870ed6 0x235c11688390ce6 0x20ec40a8863120a 0x21743ff885510ce)))) (q (q (q (w 0x54c163884c80b7 0x161c004800100b6 0x28cc06687cc80c7 0x54c09d80630676) (w 0x2400e800100b6 0x16c0a9815f0b0e 0x600485870002 0x1b8c45083cd10b1)) (q (w 0x3554421401d8cba 0x229432e86e3003a 0x6004800110b2 0x76144842b11e1) (w 0x1efc6988d4d0025 0x14cc03c803700be 0x21741f8858711ee 0x241433986870ffe))) (q (q (w 0x9a009c65d0dc6 0x5ec02080cf0132 0x21740a8801301ee 0x8b400e87a10ffe) (w 0x4c401b401390ce 0x3dc03c808504de 0xb044a3817f019e 0x161c48286730026)) (q (w 0x216c3ff885d07e2 0x734614401390c6 0x33c17a81ef1556 0x21743d080b7044a) (w 0x26c200ec8630ffe 0x306c06080990bb6 0x6b40598d5c80b7 0x10463580791a62)))))) (q (q (q (q (q (w 0x2b4c00e805b019e 0x1ffc42e865d0dc6 0x2442c801310c6 0x1bf401340138002) (w 0x1a0436c80790d1e 0xf3200ec15306aa 0x2e5202dc65d0dc6 0x90c009405f8356)) (q (w 0x18c02d88a080c7 0x2c72009c0090026 0x218c6a2846900f2 0x4c0008009109a) (w 0x20542ac885a80b7 0x17ec25982cf10ce 0x41f88587040a 0x1562031c05b0026))) (q (q (w 0x210c1b682fd005a 0x18c45288a11132 0xb600980010012 0x4ba031c1e310cd) (w 0x17a054c5fb0716 0x1d9c3ce81470a22 0xdc401b845f021a 0x306c20781b1077a)) (q (w 0x8943d0843f0132 0x20ec40a8a2b019e 0x4c016805b00c6 0x3343ee405f8002) (w 0xce40d8803716c6 0x2c743b2869900f2 0x2f2401b40638cba 0x1c7c03c81b1081a)))) (q (q (q (w 0x10fc0a98905163a 0x402d805f00c6 0x228202dc02d0026 0x22244c3405f844a) (w 0x17c3d380990362 0x210c17e8a2b019e 0x16c42c88a51142 0x240008013005a)) (q (w 0x400481348003 0x98407b82ee8027 0x31e40678ca118e2 0xd241a686cf053a) (w 0x1a64359819705ea 0x16542c4402d8cba 0x15bc2b9845b01ee 0x16e0028ccf0182))) (q (q (w 0xc843358ce10c39 0x31c4410825f0216 0x16c0678ca104fa 0x20346678587005a) (w 0x1acc3718197114e 0xb6002865d0d32 0xb41a2810d0231 0xfe428783c1077e)) (q (w 0x1a64386871f0eba 0x1974482878d1742 0xec2d6813f08be 0x65c66780090ab6) (w 0xb60098001000a 0x10bc33483790a6d 0xfe41e081d70e72 0x1c7c310855f0b1e))))) (q (q (q (q (w 0x197448286990e1a 0x21743ff885510ce 0x8e4065405f88be 0xfe41e0805b019e) (w 0x1a642c387610f66 0x1d740db870d0cba 0x1c7c28783d30f1a 0x333c5d0845f120a)) (q (w 0x157a02dc153000a 0x162031c0c10ade 0x60c1ce801b096e 0x1a6463885891ad2) (w 0x1c7c28783d30cba 0x1665d0845f120a 0x41412f8057046d 0x9f402c81790216))) (q (q (w 0x16c2308063019e 0x1d74287888d036e 0x24143c686b30e3e 0x54c22f80090cba) (w 0x64c009802d00be 0x161c0008005199e 0x35f420287c680b7 0x40c7805b0bde)) (q (w 0x54c08c402d805a 0x14667810d00be 0x216432988a480b7 0xb41a2810d00b6) (w 0x1466785870026 0x15c52c40138002 0x5e4085810504be 0xf4c067827d00b2)))) (q (q (q (w 0x1acc38f850f00c6 0x161c32e89051742 0xb60028ccf08be 0x229c406874907e2) (w 0x363a02bc197115a 0x33c1de870d0132 0x31f412d850f0d8e 0xd144cc810d0e36)) (q (w 0x252c09f845f00ae 0x2401d87490b5a 0x40028197199e 0x24c39240578026) (w 0x84c3e880b317e6 0x56a02cc1850772 0xd0c1b880c50086 0x157c08982690ade))) (q (q (w 0x2fcc09580931002 0x1e843df843f0166 0x14667818510ce 0x1da4134405b812e) (w 0xef401687b3087e 0x1d74287888d036e 0xfc4482878d0e3e 0x54c0028ccf08be)) (q (w 0x15c04b805900b6 0x40c9818f0026 0x7cc2c4402d8012 0x1bc04c8621137a) (w 0x219c3d087bf0166 0x31f4360888e80b3 0xa9c0028ccf0046 0xe0c13f4023868a)))))))) (q (q (q (q (q (q (q (w 0x26403f840f0966 0x96c0678023087e 0x434072805902a6 0x61422f802d068a) (w 0x63c0c58193199e 0x4c1f88001000a 0x76435d402380ae 0x1acc1a282f504c2)) (q (w 0x9f432e80bd1662 0x24c19d80cf1016 0x1bc05980790132 0x17bc6be87c7087e) (w 0x15c01188591142 0x14667818f0026 0x20c0048001030a 0x15e42bd85fc8003))) (q (q (w 0x4e04e87508013 0x8e26084b70859 0x1e843df80990165 0x7bc0508026805b) (w 0x10542918556804f 0x19b4264874a80af 0x1ab202cc0570602 0xb3202dc2210cd2)) (q (w 0x241448b86990e02 0x188c59a405f8cba 0x197c345894701a2 0x1d74333866d0e0e) (w 0x109c0448085066e 0x1e3418183070846 0x31ac12880410b7e 0x1be20e825080c7)))) (q (q (q (w 0xa1c043808b053d 0x1fe39488f70506 0x3112049c08d0081 0x25e1a28999021a) (w 0x17a04ec2a30df5 0x18c441405f883e 0x297a031c87d1006 0x333a050c5790af6)) (q (w 0x25e002803b012e 0x2ae0f786bb1a1d 0x205a059c1090301 0x251a05ec1b304ba) (w 0x232202ec8f700ba 0x22f440f88870126 0x218c6a380408183 0x2f72062c85d0ffe))) (q (q (w 0x19cc0c08a47090e 0x1c1c5bd40cb920a 0x3360bf832504e2 0x61427a8b950a29) (w 0x39619c875681a3 0x2c9a078c0f102e1 0x18a037cd3300de 0xf0a031c06f09c2)) (q (w 0x23c2e4867b0dca 0x226c333406f8e8a 0x2e3a047c1530e0e 0x2e846c6810507a6) (w 0x21c0bf4119802e 0xcd433387050e0e 0xa0c14381091072 0x2144394807f02ae))))) (q (q (q (q (w 0x5a4067803708ba 0x207c45e88870182 0x1c9c4648867118a 0x1c343808673045a) (w 0x30632e8675120a 0x2cca095c28903a5 0x2ddc32c8657060e 0x188419d8b4d05ba)) (q (w 0x4be42d880d1162 0x22944a281530925 0x1c42098c8670676 0x244c56184c7099a) (w 0x2164116877d0a2e 0x2c5a09dc85d0c42 0xc1c291823b1012 0x2ddc357865709fa))) (q (q (w 0x188419d82dd169a 0x4ec116877d0db2 0x1b643be812f0262 0x1582097c5f1045a) (w 0x1b3438b8997140a 0x4c619d86d90db6 0x8c45bb83070d55 0x4c44ea8847009e)) (q (w 0x346c4ba82c713d6 0xcec31081530a2e 0xe3c31d413b943e 0x1dac3be84c7099a) (w 0x188411689210e9e 0x219c43188610b56 0x2fa0abc85d0ffe 0x214413a80c11976)))) (q (q (q (w 0x91c16e8517019e 0x22f4464815913b6 0x227c49088a0817f 0x18c06740c192ce) (w 0x4156845d03e2 0x2284123884280c7 0x18c09d815b9136 0xcec06084bd006e)) (q (w 0x55c00080bf0c42 0xda031c12f0002 0x1f2414e80bf98b2 0xc0c1848d610df6) (w 0x19d4143847905ea 0x1dfc41c88450ed6 0x112c116865d05ba 0x24842d5833b0f02))) (q (q (w 0x22ac456802b0c42 0x216c40688a71162 0x18e000812f00c6 0x19b401b80ff008d) (w 0x1fbc25187ce8183 0x19a403d817e825f 0x11b407d80f909de 0x3e60e186670d36)) (q (w 0x19cc07284a515fd 0xaa402d40fb920a 0x95c118804f002e 0x24ac57f8c49036a) (w 0x19d4482867301ca 0x8c407c405b8cba 0x19cc0a98a1f065e 0xcec32e8675120a)))))) (q (q (q (q (q (w 0x2e0c5a682dd03fa 0x229409dc22d0db2 0x16c3fa84a30faa 0x22f440f886705ba) (w 0xf4c1fe41578be2 0x21542f080810252 0x33f430487a10826 0x16a42d8839f0c1e)) (q (w 0xd0413a84b30996 0x50448d863b1aba 0x18c69887bf1072 0x188448287010ed6) (w 0x1ffc11686d916ee 0x13ea094c00110c2 0x1dfc32b83070a4e 0x35743ef88391066))) (q (q (w 0x17c43ff81290946 0x55c5bb86210efa 0x4a611686d900c6 0x182458b85a90b21) (w 0x178411d83db025e 0x9d40fe805b0612 0xb745a6877f0cae 0x18845bb81290676)) (q (w 0x1b643be873f02ae 0x17c4000822d0f1e 0x1784246412980c6 0x7f418080f8825f) (w 0x28bc0a988a481f3 0x358414e8c77006e 0x19d443388bd0602 0x20e417a81fd0cba)))) (q (q (q (w 0xa413a8cb70e66 0x14445ea4157819e 0xa8c15f83430d9e 0x1f54185811301ce) (w 0xa465b873302ae 0x83c06b88510356 0x276c06788bd00b6 0x1df436c833d0f66)) (q (w 0x20e40fe8275045a 0x219c16e82830676 0x55e48286731192 0x11644dd82e913c9) (w 0x46c58c84ad06e2 0x17940e1842f006e 0x205469883070bc6 0x18ec3c08b7705ea))) (q (q (w 0x1b643b5873f0ebe 0x8b43c785ab0966 0x1ffc43088631242 0xda08dc62110ba) (w 0x2b447f81c3085e 0x57e3e887b70f9e 0x18e414e842f017d 0x276c2fa81c31ac2)) (q (w 0x15ec19d88c11026 0x205c58b416b8476 0xa7437d80be82df 0x23fc6b0859108f2) (w 0x5ac0b789db0b56 0x1dac02d80d70732 0x197433a878f0e7e 0xc0c17e82f503fa))))) (q (q (q (q (w 0x1dfc1ed857b1072 0x8b43be86570476 0xb740ab86210676 0x15ec1ed823b02be) (w 0x7f418183090cae 0x20e43bf876b0efa 0xcec310822d05ba 0x4a403181570236)) (q (w 0x9cc067405b8002 0x13444d2807480c7 0xa1c141829e817f 0x20a06bc729010e) (w 0x12cc022405b80b6 0x195a022c5171586 0x84208dc57d0af6 0x1f7c1a886d902c6))) (q (q (w 0x11a094c7ff1aba 0x2c3c39b40478cda 0x1ae20abc51719ba 0xddc1fc87410216) (w 0x1c3438086730336 0x37a0afc9050e3e 0x39c08987710a7e 0x186c33084490132)) (q (w 0x1ddc2d78005030a 0x57c2ad80311296 0x1c7c2888ba7077a 0x349404b89051742) (w 0x229c40687490002 0x16c0028ccf032e 0x16c0cb85ad027e 0x23143a088a4812f)))) (q (q (q (w 0x216419d819c81bf 0x130425b89010e82 0x5d46998a3701be 0x1df40cb818b199e) (w 0x2234482870d045a 0x37e002878f0ebe 0x9a423c81790525 0x2e843a083f90336)) (q (w 0x2314452888706ee 0x1c343398ccf103e 0x1d7c44689050e3e 0x329a0b1c0050f1e) (w 0x62c27987ef080a 0x402d809702d7 0x130425b838e82df 0x2284310892118da))) (q (q (w 0x6e40b7815f058a 0x1df43b5874f199e 0x1d7c446873f045a 0x37c0b180050f1e) (w 0x57e000805b012e 0x16ac3c086c30139 0x220c31089e50a36 0x200c00f845f1742)) (q (w 0x57c42a88791102 0x25c66780df02c6 0x1d7c116876b0db2 0x402d80050f1e) (w 0x9842c6855e813b 0x33c21f827d04d2 0xb43d0885910c6 0x1466781850146))))))) (q (q (q (q (q (q (w 0x51c0bb818f0326 0x2c42f18022805b 0xcec31086571242 0x8e16288a10b56) (w 0x24046a5802d02a6 0x25c0cb8193199e 0x8b43be876b0e9e 0x1d7c446865d0d66)) (q (w 0x16c00280010f1e 0x364a016c09d07e2 0x1952051c9df09ea 0x14440c2816101a2) (w 0x2c60028ccf1742 0x5ac058802310b1 0x2741f8802d0146 0x1dac3be875f111a))) (q (q (w 0x333c116878f0e9e 0x65c0c98001000a 0x8e041809700b6 0x12cc13a89170561) (w 0x114c03a8a250572 0xb62de84130d4e 0x81c3dd82d508fd 0x35743258cbf0a4a)) (q (w 0x50441982f50666 0x292455e82750bd2 0x8c2de802d0496 0x7a40e48064805b) (w 0x92c55e82990bd2 0x3fc103829a80b7 0x33c17a8a510c96 0xa542f480370282)))) (q (q (q (w 0x292455e805b04ea 0x16e48286730b7a 0x50c12680b502e1 0x123c4a38a3901a6) (w 0x347c54d80f705a2 0x19cc26e8acb095a 0x1a9c2c58495120a 0xcec42c40658046)) (q (w 0x20e430b845f012f 0x347c54d82f50c3e 0x342204ec78f0ebe 0x12cc10380d5122e) (w 0xdc54a856f013a 0x16c209844700ca 0x20c01185bd005a 0x205c45a823e805b))) (q (q (w 0x16e3ac8b271106 0x1fc58e801701ad 0x21ec44c88ad108a 0x19642d880d114e) (w 0x346a04ecc370141 0x218c19d81f90ee6 0x4c456940a1883a 0x220c42a816d0676)) (q (w 0x2863ac80a10147 0x7e456986bd019d 0x21ec44c88ad0676 0xa1c1aa40b190b6) (w 0x28e0518878816b 0x2c9c5698913012d 0x28c11680f30db2 0x158204bc0b10142))))) (q (q (q (q (w 0x107433a8855054e 0x30bc3ac805b0cba 0x213419d8a3280b7 0x2162050cb2710c6) (w 0x1c5c28540a39226 0x3dc0cc8727095a 0x337451980370aae 0x2c60a98d170a2e)) (q (w 0xa0c08482f7011d 0x1ca403f8839050e 0x2c440488431466 0x1fe051809d0676) (w 0x1fc43c833b0161 0x19402d80a10146 0x2152016c02d012e 0xe7449c405b9736))) (q (q (w 0x2d2032c6e506c2 0x22c059407f85f2 0x23e01680828117 0xdc1fa800714fd) (w 0x1c34489874111ee 0x1e56184b3120a 0xe5423980111479 0x29fc257871d17f6)) (q (w 0xdc0858778812f 0x1c07b817b012e 0x12cc20b8b49029a 0x2b0c339871f0832) (w 0x215428b89051226 0x1e42e87ff10c2 0x54c19d85170925 0x23c0418023000e)))) (q (q (q (w 0x3e422287c6812f 0x202442c85f104a6 0x2b9c18d409d9136 0x47c65b822f1016) (w 0xbd413a87a5013a 0x4430184ae813b 0x1f1c08881d509d6 0x53c0a580f700b2)) (q (w 0x33c270897304ee 0x124402f87a7013a 0x21e444d880905ae 0x7f448286730e4e) (w 0x1b6442c8b4d05ba 0x152c0fd4011845a 0xdc02a86e90966 0x226c40488590022))) (q (q (w 0x1c34380877d0db2 0x8b43938057120a 0x23c0118879113e 0x244a008c083012e) (w 0x54c022405580b6 0x25e008805500bf 0x165433587430a6d 0x14400b81050232)) (q (w 0x298c58e89f30a26 0x1540a989ef1b1a 0x6dc482871f0e1a 0x223422f878f0ebe) (w 0x25c01b878f0ebe 0x1ad402e40518022 0x16426b8375073a 0xa0c389814f0296)))))) (q (q (q (q (q (w 0x15c03281cf050e 0x18c419d82dd169a 0x245423c889b1012 0x5a44828701122e) (w 0x1c0411687270db2 0x228440489050e1a 0x216444f875910f2 0x44011808f00a2)) (q (w 0x79400540118106 0x1b442d400b9896 0x460088051827e 0x332003c00710b1) (w 0x22c5a6808d05ee 0x226c43c8843041e 0x2414339822d0db2 0x119202ac65d0d66))) (q (q (w 0x54c00b89f3007e 0x1c02a8a63163a 0xfe02d80a2800f 0x4140db8549107d) (w 0x4345d380e3096a 0x5c01b888d08be 0x298c58e815300be 0x1d7c003803f02b6)) (q (w 0x8c482878f0e3e 0x1e0418011011e 0x21c38283291699 0x19745318b1d0db2) (w 0x226409f8845045a 0x216c40688a710f6 0x71a003c011000e 0x1ec2008c58b09ce)))) (q (q (q (w 0x2d3c5a6827505ea 0x2d2200bc22d0db2 0xc4c3d2405589ce 0x187c0978c1080af) (w 0x2a6c03b833b05ea 0xb7a02cc1991a3e 0x914697405b8382 0x17ec13784eb00f2)) (q (w 0x3dc08680fd006e 0x17ec26e82b680bb 0x19cc02e405f8b0e 0x210a032c90511ee) (w 0x2e32043c845025a 0xa2a045c4111722 0x1032047c4410132 0x1e422088430c4e))) (q (q (w 0x8640bf883f0f3e 0x19cc38f8d2909c2 0x19a41114097920a 0x1ac44c980530462) (w 0x14e081810902f6 0x215204cc51f0925 0x27643088590e82 0x8a46a040b19886)) (q (w 0x117c51d40b3821e 0x1e8465c8862816b 0x2a7c02f40cd90b2 0x34e0eb861c80bf) (w 0x35621e85850b49 0x33a06bc22b019d 0x7b406740df844e 0x3ce0f780ce81c7))))) (q (q (q (q (w 0x33a04dc09b019d 0xa4406740918122 0x40e47780ce81f3 0x1dc2084c2531781) (w 0x2edc067411184a6 0x4b65da80ce8233 0x33a097c9b1019d 0x1c8c067414b8c0a)) (q (w 0x56e1298a84829f 0x33a0afc265019d 0x30f4067416191ca 0x5a660480ce82c7) (w 0x82a0b5ccb7019d 0x3064067416d84a6 0x5c622b80ce82df 0x33a0bacc79019d))) (q (q (w 0x82406741779452 0x5ee1da80ce82f3 0x33a0bfcd89019d 0x18cc06741838b3a) (w 0x1de03b80ce8317 0x33a0cec529019d 0x72c06741b18cde 0x6de2c180ce8367)) (q (w 0x33a0dcc4d9019d 0x59c06741c18ef6 0x72e14780ce82cf 0x33a0e9c28d019d) (w 0xaac06740298052 0x23e04780ce83ab 0x33a013c027019d 0x2c06740138026)))) (q (q (q (w 0x15e02b80ce8017 0x33a0ebcc55019d 0x22c06740ab8156 0x47e08f80ce8117) (w 0x33a02cc059019d 0x14667401d803a 0x5560aa81c2819f 0x192c3238ab11849)) (q (w 0x162400d81e683c7 0x216425d814d08be 0x1514086804d01c2 0x217442d88630e6a) (w 0x1a6411687270ffe 0xb5c42083f10cba 0x24d402782328037 0x13e3ff88611326))) (q (q (w 0x3862be85770c31 0x796152810f0cbd 0x16fc03f82f7009d 0x2174431809f04fa) (w 0x1974359822d0db2 0x1fe27181e2809f 0x28c05f84730ced 0xcfc3d08103024a)) (q (w 0x1ffc6638141044a 0x108c037409f90ba 0x13405188590856 0xb6c0ef88f7128e) (w 0x1361f888610ffe 0x164c1bd85a90c91 0x12bc256837108b2 0x197436482e501ee))))))))) (q (q (q (q (q (q (q (q (w 0x1cba037c78f0e7e 0x40c05f8ac308e6 0x33442c84270846 0xb6447b80790146) (w 0x1efc275804d00de 0x124404f82f505f6 0x217431880070036 0x8c482872d10b6)) (q (w 0x83a00dc86310c2 0x1e3c3af804d81c2 0x6e00d806f854e 0x27e16b89db0141) (w 0x6e00d804f809e 0x33c2d681530ca1 0x6c05fc03b0143 0x1cec23180d28037))) (q (q (w 0x34e33686670cbe 0x2b20efc1ab0b01 0x2a2411281a905f6 0x48421f80f70f42) (w 0xda424185671506 0x2a7c0de81e10a82 0x218c482867309c6 0xbec112412190b2)) (q (w 0x13c427a87a10f7e 0x484420810d1512 0x19cc00d82d710b2 0x4860118863120a) (w 0xf242b386a70a81 0x6b43d041a989c6 0x335441987bf0512 0x2c20d6c5471aba)))) (q (q (q (w 0x6b40d48841021a 0xb5c431812110aa 0x2c603780230036 0x30c0c985810f41) (w 0xea406840c3830a 0xcec05d80d1830a 0x54c10141218186 0xcec51980bb0b02)) (q (w 0x6c09a80c30327 0x2c400dc1850046 0xb2a00dc01b009e 0x2c5c064404f93b6) (w 0x6e00d80828163 0x6c2064c11502c9 0x30b207ec2fb01fa 0x324589813d034e))) (q (q (w 0x1efc4df8317022a 0x20045f680eb01fa 0x1adc0fb81190306 0x12cc32e8045028e) (w 0x104c09c88591586 0x8c42d82d70146 0x5441e840c98036 0x117c39a84b51476)) (q (w 0xe8406480eb9082 0x216c42c80a31586 0x1a641f882d710ba 0x23b403a40c98cba) (w 0x200447b846b00f2 0xc34e8053095a 0x19743648a9f008a 0x7743ff878f0e7e))))) (q (q (q (q (w 0x2b0c259851910c2 0x3ac011801b10b2 0x21640518ac30742 0x216c064874d0f42) (w 0xfc416b87ff10ba 0xb92001c65d0d32 0xbdc15e81b5026e 0x26cc0ee827704f2)) (q (w 0x65416e8b4d0676 0xc15380e100de 0x19d4364822d0db2 0x20c3c7875f0cba) (w 0x1161c681228007 0xf2c04d80d70115 0xf1c0af860c80a7 0x19a045c5e90866))) (q (q (w 0x127c284807906e2 0x1a644c787170302 0x346a033c7310e4e 0x202c407833b00f2) (w 0x1164df8045025a 0x28e5b1897d0ac1 0x191c325862d0e79 0x6ca064c7c7040e)) (q (w 0x40409940eb80d2 0xb5c42087bf1aca 0xd404740fd90b6 0x216c05a8858811f) (w 0x20c05f8002816b 0x4343398a388007 0x45664289ed0da6 0x4660a3812910b1)))) (q (q (q (w 0x1b1442080f71481 0xbd408c82a7022a 0x51c24584810c8e 0x2d2413680751aba) (w 0x7144fb85f105ae 0x10f404585a5030a 0x20c011801b0006 0x10a401e87be822b)) (q (w 0x19743d086c90b42 0x217443081dd016e 0x1c14172403d8ffe 0x87c12a811b046a) (w 0x19d419d840b036a 0x26cc3be86b30d92 0xa9c116865d05ba 0x45400d8003007a))) (q (q (w 0x61400280d4807b 0x6c001803d022b 0x261a001c0830046 0xb9201ec2fb0202) (w 0x1a080c23503ca 0x46604180bf0006 0x104c22783730f41 0x2154271805503fe)) (q (w 0x2104086809c8237 0xc00d82d70236 0x1c0432e86990232 0x48e01189050e1a) (w 0x1d7c09182a70099 0x4344b2404d8f1e 0x1b6424b807e8253 0x1fe3c7875f045a)))))) (q (q (q (q (q (w 0xaf40da82550201 0xcec16e89b3169a 0xa9c070807f1082 0x1b2433a875f0246) (w 0x19743c786d90d66 0x8c16b804d045a 0xe04181190006 0x464026c0c30045)) (q (w 0x357405d407f8006 0xc0c285a700fe 0x20c00d80230232 0x255a000c0010007) (w 0x1b8c36486750816 0xaf4059401b8676 0x1b6408387630d9a 0xa9c5a689870036))) (q (q (w 0x1c3c2ab407f8676 0x43c0ed82e48167 0x34e10e80d28177 0xd4a080c01b0cb9) (w 0x1b64393877d0166 0xcb410e81548167 0x1afc36680bb0656 0x19403c805e820f)) (q (w 0x400182d7005a 0x29c6838b70805b 0x1964ed888280bf 0x1a053c5c30c7d) (w 0x284037410f8076 0x192c05386468233 0x81c02f8bed062e 0x210422f80a50f7e)))) (q (q (q (w 0xb5c42d88590c22 0x46438680030002 0xfc42d405f920a 0x17c052c06f007f) (w 0x286050810e814f 0x1bb202fc05f014e 0x17429d818100fa 0x1a641a983410386)) (q (w 0x1cc417b82f90dc6 0x334215812b0512 0x216c42c87a10a2e 0xb5c3ff885d10c6) (w 0x1bc02ec0010006 0x40c4a5805f0206 0x284052405f80be 0xb4102405f80be))) (q (q (w 0xc2c382d710b2 0x2282016c3f1013e 0x1e3c3af80e1048e 0x41c059407d854e) (w 0x1fc25d82f705f2 0xcec153835f096a 0x6d4069407f8a2e 0xbdc17c832b057a)) (q (w 0x2ec07081010692 0x1e3c36486750ebe 0x29e15380cf0cba 0x2c2016c0bf0059) (w 0x205c10e827905ee 0x26cc16e801b0a2e 0x19403e89db15ea 0x1974015803f054e))))) (q (q (q (q (w 0x6e016822d0e4e 0x14b2015c05f017e 0x3f41038d1f16e2 0x401586150b0a) (w 0x252c037803f8006 0x4015800302ce 0x196037810f00bf 0x16f40dc802f1449)) (q (w 0x1f628b83f2805f 0x1ddc0ce8207005d 0x17c032894b0b5e 0xbe00080030056) (w 0x347c5b8831703d1 0x1edc03f405f840e 0xf43e387c90f96 0x161401f884100be))) (q (q (w 0x161c16b83f10c2a 0xbc00180010056 0x19650f8898807f 0xf8c68f852d0f7d) (w 0xd0420984b30a02 0x255448a8671067e 0x216c42c88550a2e 0xfc00b87ff10ba)) (q (w 0xbc01580010006 0x17c67787a0807f 0x1fe42d81a3034a 0xfc03f8587014d) (w 0x4001802b005e 0x40c30882048057 0x161c16b885900ba 0x1bc1f880010006)))) (q (q (q (w 0x1b8c05c402f805a 0x155c68f873105ea 0x216407e8517040e 0x18542c285eb10b6) (w 0x904124824b0826 0xc000802f161a 0x3c44e5403f8056 0x1761f9807d0f8e)) (q (w 0x1d6c02e8d411131 0x2d3c16486d90286 0x15bc01f833b007a 0x9d412488410b16) (w 0x185435382e7084a 0x92c2f58b0d049e 0xc00082d7005e 0x6c052402f8056))) (q (q (w 0x2cb465f401b805e 0x9d414b84530c5e 0xbc00d824b161a 0xac0e880030002) (w 0x74c0928a668037 0x6c01580df1296 0x64469d8188805f 0xb9c22082490b16)) (q (w 0x92c586824f0d4e 0xc000802f005a 0xae00d81850056 0x6e01580a10035) (w 0x13d430f897f0fbd 0xbd417d87bf1982 0x53410a402b8002 0x1a3c4c7817d093e))))))) (q (q (q (q (q (q (w 0xd5400c807b0db2 0x6344c484c31462 0x13d43d087bf0512 0x43401582e10aba) (w 0x1ffc01083f10b0e 0x210442c845f10ba 0xc000801b06b6 0x1f9a00cc86305ae)) (q (w 0x28c09487c709ea 0x6c1ad8841007a 0xa9c16b80030002 0x3440db40198032) (w 0x6c09080188043 0x4001857f0002 0x5448440198036 0x28e43828ada802b))) (q (q (w 0x1e842c08d5d1266 0x1a6438084db002a 0x6b436c867f0efa 0x2154116865d120a) (w 0x1ffc42e886310b2 0x6c00080030b0e 0xae03780158032 0x56015809f0029)) (q (w 0x30440f485d102dd 0x1662015c077161a 0x21543d0802b04f6 0x113c00c82d7002e) (w 0x347c1688b450ac6 0x6c23885bd04d6 0x5600180150002 0x30c09a81850325)))) (q (q (q (w 0x5e00a80010036 0x16f41358b450b45 0x6c00a8185002e 0x604180030002) (w 0x8a001c5611131 0x13401d40158042 0x660da80bc802f 0x154a00dc3b100e1)) (q (w 0x562010c44f006a 0x213442288430a2e 0x3592015c0011076 0x14fc18782af18ee) (w 0x200456181250016 0x1c9c0128859019a 0x28b40a0402d845a 0x2c00682f501be))) (q (q (w 0x4b408e8c470fb6 0x2c742a7402f804a 0xba01ec079024a 0xbe0b08a9f0b96) (w 0xacc29f86771759 0xb740ac800b0a42 0x363445088090406 0xdc4468661077a)) (q (w 0xb401e812d005e 0x8b44d1875d0e4e 0x58402b80250f1a 0xac028802b0046) (w 0x240c007402b8106 0x1e4009880b101e 0x210a007c09b024a 0x40cc85fb040a))))) (q (q (q (q (w 0x4e015858707e2 0x35c253830f0155 0x3cc02b812f14de 0x323c6728a54805b) (w 0x1e84144890701ee 0x474320403f90c6 0x5fc5df805b178e 0x334a026c0f3004a)) (q (w 0x2ec413a8907003a 0x3cc007800d01be 0xfc026803700f2 0x2ac17a8315061e) (w 0xb403c81250136 0x4c0798057004a 0x3604180230056 0x1124092853f0015))) (q (q (w 0x5a4018894b0b5e 0x341a28005001f 0xc340bb40138002 0x252c2d781250016) (w 0x4c00083450062 0xad407d400b801a 0x1b3c41c8231050e 0x51419c80e51066)) (q (w 0x210c0a48098801b 0xe643ee83390106 0x2c00080139076 0x9d40a58d74803b) (w 0xf1c0b185dd038a 0x15c014802f0cc2 0x782015c01d0016 0xbe2718a9f133e)))) (q (q (q (w 0x1f7a015c02b0045 0x12c0178c8f09ea 0xf442c880111ee 0xa40b0802b00f2) (w 0x54005801d0046 0x124267402b8016 0x6045f28cd2805f 0x2d3436c868f0063)) (q (w 0x2ac17a8315007e 0xb403c81250136 0x2a401b80290046 0xac00e80f30016) (w 0x7400a800a803b 0x1ef40938b4c8017 0x145c02281310316 0x210c694807502ae))) (q (q (w 0x2c011833b00aa 0x5600088451076 0x197c38b877d15b5 0x42c03d84ab0262) (w 0x346c22f8517020a 0x5401b8843010e 0x23c3cf88470ff6 0x20ec005808b0676)) (q (w 0x560298001108a 0x5403c8d1b1085 0x4422883b0676 0x1a5c54e40158106) (w 0x14c418b862d0586 0x3ac5c3884317fe 0x1f742b181391076 0x71421e856b035e)))))) (q (q (q (q (q (w 0x2c011808f0116 0x5600080150732 0x20ec00580590105 0x5601180150002) (w 0x1540e4883500e9 0x14fc6b28978803b 0x198422f8801077a 0xc3c00e803702d2)) (q (w 0x15c045802502e2 0x5400588590a2e 0x7244cf80748053 0x81c09e402b80aa) (w 0x19c07b8c8f062a 0xb9c057855701da 0x2fb2016c0370826 0x25e40e58d650a7e))) (q (q (w 0x216428b83bd0baa 0x20bc5a48a74807b 0x1c640a3802d007a 0x2004015803708be) (w 0x145c01480790136 0x22c012885b10b2 0x54005802300ae 0x192c24480748053)) (q (w 0x17540a584390c8a 0xc3c00e86610bba 0x76045802502e2 0x6fc0dd802f1015) (w 0x26c03c80250056 0x4f2016c0150016 0x1f6c317821701d2 0x81c365853f0226)))) (q (q (q (w 0xa04023402f862a 0x238c5c18555050a 0x12fc4c586d90e4e 0x1f1c349868f01fe) (w 0x1e9c19d802f0062 0xf6404889b1016 0x54c22f85170e31 0xb401b8025007a)) (q (w 0x26c09280790116 0x540118057003a 0x1caa01ec0290016 0xdc3e4845f00d6) (w 0x203c44c802d005e 0x22c0128029007a 0x7404d812500f2 0x2c00a802300ae))) (q (q (w 0x9b40d080748053 0x7142d28b4913ee 0x740928029087a 0x2c011808b00ae) (w 0x323c47b401d802a 0xb657f87b48053 0x2c3200ec01d0105 0x15c017c1e900d2)) (q (w 0x7400580230382 0x4540074015802a 0xd14011800b000a 0xba007c001002a) (w 0x8c02b800f0382 0x400a83450016 0xd144ed884c8017 0x3e00580011076))))) (q (q (q (q (w 0x41a280970015 0x540098844802b 0x1a22007c00f0002 0x31c51d865f08ea) (w 0x2d5c2068801077a 0x2b0c48983a10826 0x224042885d0ffe 0x10457487a100f2)) (q (w 0x216413e822d016e 0x1ffc42e886310b6 0x2c011800f004a 0x56027800a8027) (w 0x13c46ae40138026 0x19743a688330f42 0x1ffc42e886304fa 0x4c00a800b0046))) (q (q (w 0x13445ae80748027 0x39c69c8043072e 0x186c2248113189e 0x1ddc0028185004a) (w 0x562d783151296 0xef42ef856f1379 0xe8c6c685e10c9e 0x1d3c151821b043a)) (q (w 0x282c5d08b311346 0x9f43c6822d0d9e 0x65c09f880d115a 0x117c2c386310016) (w 0xec06785ad0676 0x4c0078023002a 0x3446b7401d8106 0x8c009801d005f)))) (q (q (q (w 0x47406d81108027 0xef405a401d804a 0x200400e803714ea 0x12cc3d08b490a32) (w 0x244c56180b70826 0x1ffc42e885b10b2 0x4c005800f004a 0x18a4060403d8046)) (q (w 0x196c32b802b0192 0x17842f485eb00ea 0x3264643880b0b8e 0x226c17a87a70a32) (w 0x9ec13b82791012 0x265c386872d04ea 0xb740328a1f1072 0x3c012878d120a))) (q (q (w 0xcec01180130016 0x3d201ec03d0057 0xdc42d8c8f1aca 0x185400784310056) (w 0x20c0118013007a 0x76271801c8057 0x35464781ab1471 0x168428c8801003a)) (q (w 0x197405b86990f42 0xac01287ff10ba 0x2c011800f0026 0x138c1ab8a828017) (w 0x27da00ec22d0db2 0x742c281c506ae 0x1e3411689970db2 0x8c009802b087a)))))))) (q (q (q (q (w 0xac011857f0016 0xb4c0b9400b8026 0x17c0f482d500e6 0x13e468f8cbf0ae2) (w 0x2b9400a85bd0496 0x1ddc4a583150882 0x8c009800f0b5e 0x2c017800b030a)) (q (w 0x1e003800b8046 0x361cc800d0fb9 0x3e000883b108e 0x290457b85f701b1) (w 0x3c08f84e300ae 0x4e003800b0046 0x29142f98c251449 0x1c2718a39090e))) (q (q (w 0x4c07b811d0016 0x8c007865d0d32 0x2cec1784013800e 0x3dc64783151336) (w 0x24143868037013a 0x35740e740158016 0x1c0ef801d990a 0x960118007001e)) (q (w 0x94101815300d9 0x4c003800f002a 0x77c49d400f8046 0x220c59381f5039e) (w 0x4007884d10c6 0x3e011800b000e 0x20ec423800d1099 0x20a006c0070002)))) (q (q (q (w 0x2c062400f801e 0x27ec5ee85c50027 0x8c007800703be 0x24c40e40158016) (w 0x4c13e85bf0012 0x260c00a819f0032 0x3c00587911392 0x1c0ef8d5c8013)) (q (w 0x7341338140801f 0x2c01381d704ea 0x3c004800d01e6 0x3411686d915a6) (w 0x372007c0090046 0x3c0068009164e 0x9f416e80128013 0x77c6bf400d8012))) (q (q (w 0x2c32e8d59033e 0x1c0048023001a 0x150c046802c8013 0x16b43d6899a801b) (w 0x24406b80631676 0x33c69285af062a 0x1aec29f8be2801f 0xc542ad800f0892)) (w 0x5ec00589050e1a 0x16bc00083450046 0xf8012 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,55),(1,1414253434739580978),(2,1761313),(3,1835040),(4,1966112),(5,207),(6,708148856186404542790066626592),(7,8855473106449914028078),(8,1121528813870358743),(11,475169),(13,5050914270538170206223134920802448),(14,100615783407648),(15,132504976212001),(16,1085491215993020462),(17,248),(20,963853887033573390),(24,10552222205137939333134),(25,55315034689386229911437448),(26,132503030603822),(27,1753174),(29,15032860705),(43,136901479964718),(44,5050916748230382704389428429045792),(48,1292577078822617135),(65,114),(74,1121528813199229129),(86,123709487775768),(91,450385803542265873),(101,8302003220342034923542),(103,704545),(108,8486470661086043586694),(113,100616522227758),(114,3959767069),(121,127005875298350),(124,97318121644078),(132,8486326515111373619247),(141,55501070209733867902742054021989089312),(143,118209782013998),(154,16107044897),(157,33853612707884362767794201),(163,1277979),(167,1044962122311065646),(173,8486331036855224827951),(174,132506252378321),(181,96766755168302),(182,126455045496879),(186,1040432681274720302),(188,8855211866886610444334),(189,100615582703662),(192,157232310435854),(193,132502762340398),(195,1288077326143430681),(204,119309226369078),(205,4243215057748501389391),(223,98416089710726),(224,9187564043223428407342),(227,1121528813870358744),(231,824191721117319194),(233,1008903634920259617),(234,9187518980838405644334),(239,136904298438801),(255,75264118786712700137881800),(259,136903761952921),(300,3288653839),(309,1121528813937500377),(312,166029410197518),(354,132506251378721),(361,136904768463029),(383,684626311486234648),(418,12214255649),(441,827030392408698227366784401425),(457,8523413693231168536710),(460,123707273224246),(470,10470162465),(477,123709823328401),(494,1121520016233332893),(512,17377065107396725235215872413134773559489896203139951542550534),(515,927820692035207190),(546,136903627563161),(548,1008886590141939745),(593,132506251927705),(630,113252852039706),(636,1121523314298642585),(650,10201727009),(673,10551929466763308433433),(685,123159127375905),(698,10133700622),(704,1121520013012082833),(709,1121528813870358728),(721,1121528813467697312),(726,15033122849),(727,15033630753),(733,1121523865665069209),(738,265738769448304654),(810,10470228001),(814,432),(825,3514655),(826,3547451),(830,10552501493742019657754),(839,3383583),(844,3547423),(845,2271877479334687806636249575604240),(857,3547439),(861,101167352037523),(871,32989308665882),(880,43985767284783),(896,3514703),(902,3514711),(911,3514715),(928,103367400792108542871592982),(938,16174415905),(942,3416435),(943,3449203),(951,226503422312480),(955,15033663521),(964,10552465435253824503855),(966,416),(967,420),(968,424),(969,684626314036174864),(1005,136904768422068),(1049,4026925088),(1052,4026990624),(1094,24832032869),(1130,79170139275279),(1154,428),(1166,3481959),(1184,6789226010846232313882),(1189,15033565217),(1206,3481935),(1217,3481903),(1231,972895731307700371),(1249,126454307012635),(1257,1288115259294613518),(1278,101167351906355),(1290,30789479874577),(1308,157240632016918),(1312,1121520016703504534),(1333,100616656593031),(1345,1121520017039089872),(1375,1288072926284955665),(1381,1121528813870317779),(1407,1288061931168702478),(1438,1540294300318351379),(1488,517964540790104090),(1519,12322888959833724805134),(1523,113260167282715),(1557,1085491219280551951),(1562,927841582420713487),(1565,13208337187767973437478),(1575,55616380669045303061651592),(1584,124806650757288),(1599,1040432681274490926),(1607,117657945194519),(1624,1121523313090437255),(1643,9187491977384999256209),(1679,1121528813870317752),(1682,126458870415393),(1689,13825064987),(1690,157240632016910),(1699,113253590360079),(1703,86445796863649464919375904),(1710,1278013),(1720,1121530462734835865),(1728,53332421337135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387161 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x4e08b80e305e1 0x16b2007c00f0105 0xd1408480f70e82 0x1c34005855b0002) (w 0x560678d25120a 0xe4535803302b5 0x41a28185022e 0x44c0b68c4e8033)) (q (w 0x1ddc00c80150d76 0x41a285af062a 0x20c00780230012 0xeec2458cd6801f) (w 0x160432a84f71ae2 0x8c0c2800f002b 0x3e0008009068a 0xf7427b83150035))) (q (q (w 0x2c4a583ad0a2a 0x241a28023030a 0x5e40df40198002 0x4c0e980f90226) (w 0x3cc0ea8c7f02ea 0x16bc18a8019001e 0x8c0008009068a 0x187422f85ac8027)) (q (w 0xe4c175856f053a 0x33c18a80050016 0x41a285af1962 0x9f404682608037) (w 0x1e3c3af801b03b2 0x1e444c18019001e 0x2c01181350ab6 0x5404180090026)))) (q (q (q (w 0xd1401181850032 0x1452004c0010012 0x61400485af0042 0xad455f869a801f) (w 0x1b3c34c823103fa 0x197407288391066 0x20fc3ee81450672 0x441d87fb108e)) (q (w 0x4e00485f10016 0x76412c857505e1 0x215461d8860802b 0x30ec4e140198016) (w 0x5400c894117ce 0x2c3c88833123a 0x11142d48d5d006e 0x128c00983150b76))) (q (q (w 0x5601180070012 0x128c0058d471a69 0x2f9c27640198012 0x6e00484a30016) (w 0x6400d808d13a5 0x1c251865d0d32 0x4a00ac009002a 0x4e00380010732)) (q (w 0x200c43e813b10f1 0x242f8800b10aa 0x2a0c04a81fe8033 0x6e27180090016) (w 0x1e8420380f701b1 0x5741b9899f023e 0x2c0ef801b0826 0x197434c84e30012))))) (q (q (q (q (w 0x46a012c79112da 0x1c01180090016 0x25b432e8699003a 0x2b400c80250f22) (w 0x8c0038013002a 0x1f740c387bc8027 0x76000883b0732 0x960058d330cf9)) (q (w 0x101a013c8d50051 0x77c51c40298f26 0x540118c8f004e 0xa40ef8146804f) (w 0xc419d8081039e 0x1a6400e8025004e 0x54011800b0cba 0x4e0098037000e))) (q (q (w 0x6437084130035 0x12bc1b88015015a 0x4c00580cb01ee 0x66011800709c6) (w 0x150c2e281df05fd 0x2414339808d001a 0x2dc0ef87a2801b 0x34401887d1a9e)) (q (w 0x2c48286730f12 0x64006c0370046 0x4e00a8013000e 0x3cc02b818318c1) (w 0x20ea00ac14f0382 0x54004800100b2 0x1dba00ac0090b7a 0x2bfc68f868f05ea)))) (q (q (q (w 0x30d43ee81990672 0x2c000883b0732 0x1e8a00cc0150012 0xdc450a818100c2) (w 0xbd452084a901ee 0x2b2c209844f1856 0x442718a831a3e 0x4c00380150016)) (q (w 0x16ec00680090046 0x8c2de80150032 0x20c00380090026 0xc08989fc800f) (w 0xd400b816b0892 0xd1418a80090eaa 0x197433a81970002 0x614007802102f6))) (q (q (w 0x1d540118001068a 0x1002001c009000e 0x2e8408584790742 0x54c22f87410336) (w 0x2cf42d6888d1b02 0x63c692837717be 0x1c0400286310076 0x1d74482871f0e1a)) (q (w 0x197435982710f1a 0x7c0468023019e 0x2c0018009000e 0x51c5d082c48007) (w 0xc2d181df0a22 0x61401180090eaa 0x5ca001c007019e 0x81c16980ef00e6)))))) (q (q (w 0x13e468f87db0b16 0x6142d78777062a 0x16f40008007068a 0x601180090006) (w 0x42d1826b038d 0x8c2de8007030a 0x22000c0090006 0x404140038eaa)) (w 0x70006 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H4 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h31 h32 h55 h59 h61 h62 h79 h95 h96 h97 h117 h123 h125 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u32 Z3268 32) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2387161 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3986 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z983 18),(R Z1984 u55 55),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u15 Z309 15),Z4108,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u32 Z1196 32),(R u98 Z2148 98),Z3395⟩,⟨Z522,(R u32 Z1406 32),Z2281,Z3686⟩,⟨(R (R u15 Z749 15) u31 31),Z1777,(R u98 (R u82 Z2583 82) 98),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4014,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1046 u53 53),Z2021,(R u62 Z2966 62)⟩,⟨⟨(R Z348 u79 79),(R Z4129 u109 109),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1239,Z2198,Z3495⟩,⟨(R Z559 u79 79),Z1452,(R u62 Z2341 62),Z3741⟩,⟨Z795,(R u34 Z1810 34),(R (R Z2642 u119 119) u123 123),(R Z3902 u93 93)⟩⟩,⟨⟨⟨Z184,Z4039,Z184,Z184⟩,(R u82 Z1103 82),Z2047,Z3117⟩,⟨⟨Z403,Z4154,Z403,Z403⟩,(R u18 Z1305 18),Z2231,Z3574⟩,⟨Z617,(R u62 (R u32 Z1515 32) 62),(R u63 (R u15 Z2398 15) 63),Z3789⟩,⟨(R u82 (R u65 Z866 65) 82),Z1867,Z2680,Z3926⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4059 u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),Z2077,Z3318⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),Z2254,Z3618⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),Z2479,Z3839⟩,⟨Z938,(R u98 Z1937 98),Z2753,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3997 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R (R Z2005 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u15 Z317 15),(R Z4114 u109 109),(R u15 Z317 15),(R u15 Z317 15)⟩,(R u32 Z1202 32),(R u98 Z2157 98),Z3439⟩,⟨(R u15 Z529 15),(R u32 Z1413 32),(R Z2297 u61 61),Z3718⟩,⟨(R u15 Z779 15),Z1781,Z2597,Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4023,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u117 Z1059 117),Z2029,(R u62 Z2972 62)⟩,⟨⟨Z378,Z4134,Z378,Z378⟩,Z1254,(R (R Z2217 u111 111) u123 123),Z3517⟩,⟨Z588,(R Z1468 u31 31),Z2351,Z3759⟩,⟨Z816,(R u98 Z1827 98),Z2647,Z3909⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4043,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),Z2054,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z411 1),Z4163,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1322 82),Z2236,Z3579⟩,⟨Z628,(R u32 Z1618 32),Z2435,Z3813⟩,⟨(R u82 Z903 82),Z1882,Z2691,Z3931⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1176 u95 95),Z2088,Z3325⟩,⟨Z489,(R Z1388 u95 95),Z2258,Z3633⟩,⟨Z718,(R u98 Z1739 98),(R (R Z2485 u111 111) u128 128),Z3854⟩,⟨Z951,(R u98 Z1944 98),(R u117 Z2782 117),Z3952⟩⟩⟩,⟨⟨⟨⟨Z88,Z4002,Z88,Z88⟩,(R u82 Z1009 82),(R (R Z2010 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨Z329,Z4118,Z329,Z329⟩,Z1214,Z2170,Z3462⟩,⟨Z536,Z1428,Z2329,Z3725⟩,⟨(R u15 Z784 15),Z1792,(R (R Z2616 u55 55) u59 59),Z3884⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4027,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),Z2039,Z3071⟩,⟨⟨Z387,Z4139,Z387,Z387⟩,(R (R Z1286 u93 93) u121 121),(R (R Z2222 u111 111) u123 123),Z3540⟩,⟨Z600,(R (R Z1473 u31 31) u61 61),(R (R Z2380 u109 109) u126 126),Z3764⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1837 98),Z2655,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4048,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1126,Z2058,(R u62 Z3196 62)⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2242,Z3593⟩,⟨(R u15 Z633 15),(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2453,Z3827⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R u125 (R u117 Z2731 117) 125),Z3936⟩⟩,⟨⟨⟨Z287,Z4095,Z287,Z287⟩,(R (R Z1180 u95 95) u119 119),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3335⟩,⟨Z498,(R (R Z1392 u95 95) u123 123),Z2265,Z3642⟩,⟨Z722,Z1746,(R Z2511 u53 53),Z3861⟩,⟨Z963,Z1958,Z2859,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4010,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1021,Z2016,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z336,(R Z4124 u109 109),Z336,Z336⟩,Z1227,(R Z2191 u59 59),Z3467⟩,⟨Z547,Z1440,Z2333,Z3735⟩,⟨(R u32 Z789 32),Z1799,Z2624,Z3896⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,(R u18 Z1087 18),Z2043,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z399,(R Z4147 u121 121),Z399,Z399⟩,(R u18 Z1296 18),Z2227,Z3553⟩,⟨Z613,(R u32 Z1503 32),(R u63 Z2390 63),Z3773⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1841 98),Z2670,Z3921⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4055 u93 93) u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1135,Z2064,(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R u65 Z443 65),Z1344,Z2249,Z3614⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u34 (R u1 Z1666 1) 34),(R Z2460 u64 64),Z3832⟩,⟨Z917,(R u34 Z1917 34),(R u125 (R u117 Z2743 117) 125),Z3942⟩⟩,⟨⟨⟨Z300,(R Z4104 u109 109),Z300,Z300⟩,(R u32 Z1187 32),(R u34 Z2128 34),Z3382⟩,⟨(R u15 Z513 15),(R u32 Z1399 32),Z2269,Z3663⟩,⟨(R u15 Z729 15),Z1764,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u18 Z971 18),Z1971,Z2878,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3993,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z984 18),Z1985,Z2901⟩,⟨⟨Z310,Z4110,Z310,Z310⟩,(R u32 Z1197 32),(R u98 Z2151 98),Z3399⟩,⟨(R u15 Z524 15),(R u32 Z1407 32),Z2283,Z3691⟩,⟨(R (R u15 Z750 15) u31 31),Z1778,(R u98 (R u82 Z2586 82) 98),Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1048 u53 53),Z2025,Z2968⟩,⟨⟨(R Z350 u79 79),(R (R Z4130 u109 109) u121 121),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1242,Z2200,Z3496⟩,⟨(R Z564 u79 79),Z1453,(R u62 Z2343 62),Z3745⟩,⟨(R u32 Z796 32),(R u34 Z1811 34),(R Z2644 u123 123),Z3906⟩⟩,⟨⟨⟨Z185,(R Z4040 u109 109),Z185,Z185⟩,(R u82 Z1107 82),Z2051,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z404,(R Z4155 u121 121),Z404,Z404⟩,(R u18 Z1306 18),Z2232,Z3575⟩,⟨Z618,(R u62 (R u32 Z1516 32) 62),(R u63 Z2399 63),Z3793⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1875 u53 53),Z2681,Z3928⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4061 u93 93),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),Z2080,Z3319⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),Z2255,Z3619⟩,⟨Z695,(R u98 Z1735 98),(R (R Z2482 u111 111) u128 128),Z3841⟩,⟨Z941,(R u98 Z1938 98),(R u62 Z2767 62),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3998 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z999 82),(R Z2006 u111 111),(R Z2908 u119 119)⟩,⟨⟨(R u15 Z318 15),Z4115,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1205,(R u98 Z2160 98),Z3452⟩,⟨(R u15 Z530 15),Z1418,(R Z2299 u61 61),Z3719⟩,⟨(R u32 (R u15 Z780 15) 32),Z1789,Z2604,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4024 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1065 117),Z2031,Z2989⟩,⟨⟨Z380,Z4135,Z380,Z380⟩,Z1256,(R Z2218 u111 111),Z3521⟩,⟨Z590,(R (R Z1469 u31 31) u61 61),Z2368,Z3760⟩,⟨Z818,(R u98 Z1828 98),Z2652,Z3911⟩⟩,⟨⟨⟨Z194,Z4044,Z194,Z194⟩,(R u82 Z1115 82),Z2055,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z4165 u121 121),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1323 82),Z2239,Z3582⟩,⟨(R u15 Z630 15),(R u32 Z1620 32),Z2446,Z3816⟩,⟨(R u82 Z906 82),(R u117 Z1894 117),Z2696,Z3932⟩⟩,⟨⟨⟨Z244,(R Z4083 u109 109),Z244,Z244⟩,(R (R Z1177 u95 95) u119 119),Z2094,Z3327⟩,⟨Z491,(R (R Z1389 u95 95) u123 123),Z2259,Z3635⟩,⟨Z719,(R u98 Z1740 98),(R (R Z2486 u111 111) u128 128),Z3858⟩,⟨Z952,(R u98 Z1948 98),(R u117 Z2783 117),Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4005,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1010 82),Z2011,Z2922⟩,⟨⟨Z330,Z4120,Z330,Z330⟩,Z1215,Z2174,Z3463⟩,⟨Z541,Z1429,Z2330,Z3726⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1794 u97 97),(R (R Z2619 u55 55) u59 59),Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2040,Z3086⟩,⟨⟨Z392,Z4142,Z392,Z392⟩,Z1288,Z2223,Z3543⟩,⟨Z606,Z1500,Z2384,Z3765⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1838 98),Z2656,Z3916⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4051 u93 93),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1129,Z2059,(R u62 Z3197 62)⟩,⟨(R u1 Z423 1),(R u82 Z1332 82),Z2243,Z3595⟩,⟨(R u15 Z634 15),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z2456 u64 64),Z3828⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),(R u117 Z2732 117),(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z288,(R Z4097 u121 121),Z288,Z288⟩,(R (R Z1181 u95 95) u119 119),Z2117,Z3337⟩,⟨(R Z509 u66 66),(R (R Z1393 u95 95) u123 123),Z2266,Z3644⟩,⟨Z723,Z1751,(R (R Z2538 u97 97) u121 121),Z3862⟩,⟨Z964,Z1959,Z2871,(R Z3958 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4011 u121 121),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,Z2017,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z342,(R Z4125 u109 109),Z342,Z342⟩,(R Z1234 u96 96),(R Z2193 u59 59),Z3488⟩,⟨Z548,(R Z1441 u96 96),(R u62 Z2335 62),Z3737⟩,⟨(R u32 Z791 32),(R u34 Z1800 34),Z2630,Z3899⟩⟩,⟨⟨⟨Z174,(R Z4034 u93 93),Z174,Z174⟩,(R u18 Z1089 18),Z2044,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z400,(R Z4148 u121 121),Z400,Z400⟩,(R u18 Z1297 18),Z2228,Z3559⟩,⟨Z614,(R u62 (R u32 Z1504 32) 62),(R u63 (R u15 Z2392 15) 63),Z3774⟩,⟨(R u82 (R u65 Z859 65) 82),Z1850,Z2671,Z3922⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4056 u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,Z2067,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R u65 Z446 65),Z1349,Z2250,Z3615⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u34 (R u1 Z1668 1) 34),Z2472,Z3833⟩,⟨Z934,(R u34 Z1922 34),(R u117 Z2745 117),Z3943⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4105,(R u15 Z302 15),(R u15 Z302 15)⟩,(R u32 Z1190 32),(R u34 Z2131 34),Z3384⟩,⟨(R u15 Z517 15),(R u32 Z1400 32),Z2270,Z3668⟩,⟨(R u15 Z735 15),Z1768,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u18 Z972 18),(R Z1979 u55 55),(R (R Z2880 u55 55) u64 64),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3995,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),Z1988,Z2904⟩,⟨⟨(R u15 Z314 15),(R Z4111 u121 121),(R u15 Z314 15),(R u15 Z314 15)⟩,(R u32 Z1199 32),(R u98 Z2152 98),Z3424⟩,⟨(R u15 Z525 15),(R u32 Z1411 32),Z2285,Z3697⟩,⟨Z777,Z1779,(R u98 (R u82 Z2587 82) 98),Z3877⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4020,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1052,Z2026,Z2969⟩,⟨⟨(R Z351 u79 79),(R Z4131 u109 109),(R Z351 u79 79),(R Z351 u79 79)⟩,Z1247,Z2205,Z3500⟩,⟨Z565,Z1455,(R u62 Z2345 62),Z3756⟩,⟨(R u32 Z797 32),(R u34 Z1815 34),(R (R Z2645 u119 119) u123 123),Z3907⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4041,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1109 82),Z2052,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z405,Z4156,Z405,Z405⟩,(R u82 Z1316 82),Z2233,Z3577⟩,⟨(R u15 Z621 15),(R (R (R Z1548 u93 93) u96 96) u126 126),(R u63 (R u15 Z2401 15) 63),Z3794⟩,⟨(R u82 Z901 82),(R Z1877 u53 53),Z2682,Z3929⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4062 u93 93) u121 121),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1158,Z2083,Z3321⟩,⟨Z455,(R (R Z1367 u31 31) u59 59),Z2256,Z3620⟩,⟨Z707,(R u98 Z1736 98),(R Z2483 u111 111),Z3848⟩,⟨Z948,(R u98 Z1942 98),(R u62 Z2768 62),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1000 82),(R (R Z2008 u111 111) u119 119),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u15 Z320 15),Z4116,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1211,(R u98 Z2161 98),Z3458⟩,⟨(R u15 Z531 15),Z1423,(R Z2300 u61 61),Z3722⟩,⟨(R u15 Z782 15),Z1790,Z2610,Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4025,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1070 u93 93),Z2033,Z3007⟩,⟨⟨Z384,Z4137,Z384,Z384⟩,Z1259,(R (R Z2219 u111 111) u123 123),Z3524⟩,⟨Z595,(R (R Z1470 u31 31) u61 61),Z2370,Z3762⟩,⟨Z821,(R u98 Z1829 98),Z2653,Z3912⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4046,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1119 82),Z2056,(R Z3123 u128 128)⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),Z2240,Z3589⟩,⟨(R u15 Z631 15),(R u32 Z1623 32),Z2448,Z3823⟩,⟨(R u82 Z907 82),(R (R Z1900 u97 97) u109 109),Z2697,Z3933⟩⟩,⟨⟨⟨Z275,Z4085,Z275,Z275⟩,(R Z1178 u119 119),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3328⟩,⟨Z492,(R (R Z1390 u95 95) u123 123),Z2261,Z3639⟩,⟨Z720,(R u98 Z1742 98),(R Z2487 u128 128),Z3859⟩,⟨Z960,(R u98 Z1949 98),Z2795,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4006,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1011 82),Z2013,Z2932⟩,⟨⟨Z332,(R Z4121 u121 121),Z332,Z332⟩,Z1218,Z2179,Z3464⟩,⟨Z542,Z1430,Z2331,Z3732⟩,⟨(R u15 Z786 15),(R Z1795 u97 97),(R (R Z2620 u55 55) u59 59),Z3886⟩⟩,⟨⟨⟨Z139,Z4030,Z139,Z139⟩,(R u18 Z1082 18),Z2041,Z3087⟩,⟨⟨Z394,Z4145,Z394,Z394⟩,(R u18 Z1290 18),Z2224,Z3545⟩,⟨Z608,(R u32 Z1501 32),(R u63 Z2385 63),Z3769⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1839 98),Z2664,Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4053 u93 93),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1130,Z2060,(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨(R u1 Z424 1),(R u82 Z1334 82),Z2245,Z3596⟩,⟨Z637,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R Z2458 u64 64),Z3829⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),(R u125 (R u117 Z2734 117) 125),Z3938⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4099,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,(R u34 Z2119 34),Z3339⟩,⟨(R Z510 u66 66),Z1394,Z2267,Z3651⟩,⟨(R u15 Z725 15),Z1752,Z2541,Z3863⟩,⟨Z966,Z1962,Z2872,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4012 u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1025,Z2019,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z345,(R Z4126 u109 109),Z345,Z345⟩,Z1235,(R Z2195 u59 59),Z3489⟩,⟨Z554,(R Z1442 u96 96),(R u62 Z2337 62),Z3738⟩,⟨(R u32 Z793 32),(R u34 Z1801 34),Z2636,Z3900⟩⟩,⟨⟨⟨Z175,Z4036,Z175,Z175⟩,(R u18 Z1094 18),Z2045,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z401,Z4149,Z401,Z401⟩,(R u18 Z1299 18),Z2229,Z3560⟩,⟨Z615,(R u62 Z1510 62),(R u63 Z2394 63),Z3784⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2678,Z3923⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4057 u93 93),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),Z2070,(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u65 Z447 65),Z1355,Z2252,Z3616⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u34 (R u1 Z1669 1) 34),Z2474,Z3835⟩,⟨Z935,(R u98 Z1932 98),(R u125 (R u117 Z2746 117) 125),Z3944⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4106,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u32 Z1191 32),(R u34 Z2134 34),Z3385⟩,⟨(R u15 Z518 15),(R u32 Z1401 32),Z2271,Z3670⟩,⟨(R (R u15 Z747 15) u31 31),Z1769,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u18 Z981 18),(R Z1982 u55 55),(R (R Z2881 u55 55) u64 64),Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3996,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z997 82),Z1991,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u15 Z315 15),Z4112,(R u15 Z315 15),(R u15 Z315 15)⟩,(R u32 Z1200 32),(R u98 Z2154 98),Z3437⟩,⟨Z528,(R u32 Z1412 32),Z2294,Z3716⟩,⟨(R u15 Z778 15),Z1780,Z2594,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4022,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u117 Z1053 117),Z2028,(R u62 Z2971 62)⟩,⟨⟨(R Z352 u79 79),Z4133,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1248,Z2211,Z3505⟩,⟨Z575,Z1464,(R u62 Z2349 62),Z3758⟩,⟨Z814,(R u98 Z1826 98),(R (R Z2646 u119 119) u123 123),(R Z3908 u109 109)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4042,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1113 82),Z2053,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z406,(R Z4162 u121 121),Z406,Z406⟩,(R u82 Z1319 82),Z2235,Z3578⟩,⟨(R u15 Z622 15),(R u32 Z1617 32),(R u63 (R u15 Z2402 15) 63),Z3800⟩,⟨(R u82 Z902 82),(R u117 Z1881 117),Z2690,(R Z3930 u109 109)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4063 u93 93),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1167,Z2086,Z3323⟩,⟨Z486,Z1375,Z2257,Z3632⟩,⟨Z715,(R u98 Z1737 98),(R (R Z2484 u111 111) u128 128),Z3849⟩,⟨Z950,(R u98 Z1943 98),(R Z2776 u53 53),(R Z3951 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4000,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1007 82),(R (R Z2009 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z323,Z4117,Z323,Z323⟩,Z1212,(R u98 Z2163 98),Z3460⟩,⟨Z532,Z1424,(R Z2302 u61 61),Z3724⟩,⟨(R u32 (R u15 Z783 15) 32),Z1791,(R (R Z2615 u55 55) u59 59),Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4026,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1076,Z2034,(R (R Z3016 u121 121) u126 126)⟩,⟨⟨Z386,(R Z4138 u121 121),Z386,Z386⟩,Z1264,(R (R Z2221 u111 111) u123 123),Z3539⟩,⟨Z597,(R (R Z1471 u31 31) u61 61),(R (R Z2376 u109 109) u126 126),Z3763⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1836 98),Z2654,Z3914⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4047 u121 121),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1120 82),Z2057,(R u62 Z3194 62)⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),Z2241,Z3591⟩,⟨(R u15 Z632 15),(R (R u32 (R Z1628 u31 31) 32) u64 64),Z2450,Z3826⟩,⟨(R u82 Z909 82),Z1905,Z2699,Z3934⟩⟩,⟨⟨⟨Z277,Z4088,Z277,Z277⟩,(R (R Z1179 u95 95) u119 119),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3333⟩,⟨Z497,(R Z1391 u123 123),Z2262,Z3641⟩,⟨Z721,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2488,Z3860⟩,⟨Z961,Z1955,(R Z2805 u126 126),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4009,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1012 82),Z2014,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z333,Z4122,Z333,Z333⟩,Z1224,Z2185,Z3465⟩,⟨Z546,Z1436,(R u62 Z2332 62),Z3733⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z1796 u97 97),Z2623,Z3895⟩⟩,⟨⟨⟨Z159,(R Z4031 u121 121),Z159,Z159⟩,(R u18 Z1083 18),Z2042,Z3091⟩,⟨⟨Z395,Z4146,Z395,Z395⟩,(R u18 Z1293 18),Z2226,Z3546⟩,⟨Z612,(R u32 Z1502 32),(R u63 Z2388 63),Z3771⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1840 98),Z2665,Z3920⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4054 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1132,Z2063,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R u1 Z426 1),Z1341,Z2247,Z3613⟩,⟨Z638,(R u34 (R u1 Z1663 1) 34),(R Z2459 u64 64),Z3830⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1916 34),(R u117 Z2736 117),Z3941⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4103,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1184 32),(R u34 Z2122 34),Z3341⟩,⟨Z512,(R u32 Z1395 32),Z2268,Z3661⟩,⟨(R u15 Z726 15),Z1763,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z967,Z1965,Z2875,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4013,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1037,Z2020,Z2965⟩,⟨⟨(R Z347 u79 79),(R Z4127 u109 109),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1236,(R Z2196 u59 59),Z3491⟩,⟨Z558,(R Z1446 u96 96),(R u62 Z2339 62),Z3739⟩,⟨(R u32 Z794 32),(R u34 Z1802 34),(R (R Z2641 u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨Z176,Z4038,Z176,Z176⟩,(R u18 Z1095 18),Z2046,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z402,Z4150,Z402,Z402⟩,(R u18 Z1303 18),Z2230,Z3572⟩,⟨Z616,(R u62 (R u32 Z1513 32) 62),(R u63 Z2396 63),Z3787⟩,⟨(R u82 (R u65 Z864 65) 82),Z1854,Z2679,(R Z3924 u93 93)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4058 u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z3317⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),Z2253,Z3617⟩,⟨Z671,(R u34 Z1719 34),Z2476,Z3837⟩,⟨Z937,(R u98 Z1936 98),(R (R u117 Z2749 117) u119 119),(R Z3945 u93 93)⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4107,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1192,(R u98 Z2145 98),Z3392⟩,⟨(R u15 Z519 15),Z1404,Z2273,Z3684⟩,⟨(R (R u15 Z748 15) u31 31),Z1770,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u18 Z982 18),(R Z1983 u55 55),(R (R Z2883 u55 55) u64 64),(R Z3985 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
