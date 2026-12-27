import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2574825 : Store4 := (node (node (node (node (node (lf 155655) (lf 864788446912544912) (lf 1859683) (lf 16241279030)) (node (lf 927837190347636870) (lf 106115557187757) (lf 16040943791) (lf 16643981402)) (node (lf 121508719763613) (lf 14564335817) (lf 3162371) (lf 121508719763613)) (node (lf 1450153) (lf 16443416787) (lf 126454307012636) (lf 1450153))) (node (node (lf 11208417415) (lf 1089973376418857106) (lf 7047274535) (lf 113262583201856)) (node (lf 10134659219) (lf 9298023808194401697964) (lf 134156727894194) (lf 133056611369066)) (node (lf 35736342749201) (lf 14832738507) (lf 3219847) (lf 35736342749201)) (node (lf 129205167055019) (lf 999917878962176150) (lf 15435874334) (lf 129205167055019))) (node (node (lf 10403029131) (lf 16711590041) (lf 136904835915945) (lf 15436636262)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 9298276040562678857908) (lf 47830836387863)) (node (lf 417827) (lf 131405666967751) (lf 133050571571216) (lf 417827)) (node (lf 15906218125) (lf 14564270233) (lf 1335386) (lf 15906218125))) (node (node (lf 918828892453707914) (lf 103366643826858) (lf 1062978719843958954) (lf 138552290541646)) (node (lf 1269787) (lf 127008023060679) (lf 16712016089) (lf 1269787)) (node (lf 1026919682631073954) (lf 14027432081) (lf 128653061865496) (lf 1026919682631073954)) (node (lf 35737416622121) (lf 1135028616360984732) (lf 11677859886) (lf 35737416622121)))) (node (node (node (lf 1335431) (lf 32439284441139) (lf 8929260084949279064226) (lf 13087752250)) (node (lf 97316511015053) (lf 139100906021045) (lf 1076488969238724782) (lf 15705350250)) (node (lf 6936696433977169445004) (lf 15638012041) (lf 3350935) (lf 6936696433977169445004)) (node (lf 1908905) (lf 14832803989) (lf 136349911810076) (lf 1908905))) (node (node (lf 1122313) (lf 12685058227) (lf 131407143526599) (lf 126456722931776)) (node (lf 12013723795) (lf 4362567712) (lf 68727597867123) (lf 16643981424)) (node (lf 35736342700049) (lf 15906513101) (lf 10939924496) (lf 35736342700049)) (node (lf 8633859947400709554314) (lf 14564384981) (lf 16643981342) (lf 8633859947400709554314))) (node (node (lf 11476787339) (lf 16711491737) (lf 1925227) (lf 16241279043)) (node (lf 83573018345606) (lf 1679561) (lf 991287) (lf 83573018345606)) (node (lf 1466531) (lf 8191291231262545068174) (lf 10200793112) (lf 1466531)) (node (lf 26391433527310) (lf 50583642456090) (lf 16241680498) (lf 26391433527310))) (node (node (lf 43433863553039) (lf 102816283967642) (lf 68727060930637) (lf 126458199326806)) (node (lf 32437673615379) (lf 118211393151111) (lf 68727262249020) (lf 32437673615379)) (node (lf 56628540203047) (lf 63228026216531) (lf 138548666662936) (lf 56628540203047)) (node (lf 62125695688721) (lf 14967087321) (lf 12482723894) (lf 62125695688721)))) (node (node (node (lf 1597579) (lf 102816485367955) (lf 893029) (lf 15369453626)) (node (lf 114910844559501) (lf 106115557138589) (lf 62129386946608) (lf 16644874360)) (node (lf 8117414155484147122316) (lf 129206509478091) (lf 3211559) (lf 8117414155484147122316)) (node (lf 58827831894059) (lf 5839151175) (lf 442398) (lf 58827831894059))) (node (node (lf 110511187435657) (lf 1482901) (lf 1071984270166769830) (lf 136352327729216)) (node (lf 14161436819) (lf 12953460897) (lf 136905641320661) (lf 138555109113976)) (node (lf 106113677893777) (lf 8707854109071898132620) (lf 105562780467216) (lf 106113677893777)) (node (lf 12684992683) (lf 16711885015) (lf 1335350) (lf 12684992683))) (node (node (lf 13624500363) (lf 1116998272785121432) (lf 59380809154602) (lf 117661569302606)) (node (lf 1253401) (lf 1876173) (lf 843863) (lf 1253401)) (node (lf 1417379) (lf 8781650092016033906830) (lf 102264782405656) (lf 1417379)) (node (lf 792729753094504590) (lf 68725718605853) (lf 105564793733166) (lf 792729753094504590))) (node (node (lf 43433863667727) (lf 68723839311931) (lf 130307900154029) (lf 136353804124246)) (node (lf 102814874558603) (lf 7896134315035445444742) (lf 139104664527037) (lf 102814874558603)) (node (lf 127005338427527) (lf 133604958691475) (lf 10469425180) (lf 127005338427527)) (node (lf 97318524526737) (lf 14967054497) (lf 13825065014) (lf 97318524526737)))) (node (node (node (lf 9597689991) (lf 837768498751226002) (lf 1941733) (lf 133053390143546)) (node (lf 7674638256168252850316) (lf 139101174472861) (lf 134706483716275) (lf 133056342933606)) (node (lf 18144022470673) (lf 1053954476615417994) (lf 3342675) (lf 18144022470673)) (node (lf 102815948431499) (lf 122609976631447) (lf 13825064990) (lf 102815948431499))) (node (node (lf 900812294115631238) (lf 3691405351) (lf 66528037642313) (lf 14362894422)) (node (lf 117108525703317) (lf 1630403) (lf 139104933028053) (lf 117108525703317)) (node (lf 12953329817) (lf 43985767284750) (lf 9664413712) (lf 12953329817)) (node (lf 11879686285) (lf 136903762043033) (lf 13825064995) (lf 11879686285))) (node (node (lf 95118293082253) (lf 32989308600346) (lf 131407411962027) (lf 128656685744206)) (node (lf 14563877013) (lf 56630687948871) (lf 8121131113) (lf 14563877013)) (node (lf 1876137) (lf 62127843385361) (lf 117657945423896) (lf 1876137)) (node (lf 1071952929991475342) (lf 14832738461) (lf 11677679662) (lf 1071952929991475342))) (node (node (lf 783705509597364358) (lf 68723839311917) (lf 1067481769849749676) (lf 15435874394)) (node (lf 102264984453258) (lf 14027399367) (lf 139104060407996) (lf 102264984453258)) (node (lf 11879653543) (lf 1089988771729391762) (lf 113260167282716) (lf 11879653543)) (node (lf 106114751766673) (lf 122060556402848) (lf 1876022) (lf 106114751766673))))) (node (node (node (node (lf 9518817198302440800262) (lf 864788446912512144) (lf 106994141352965631956762658) (lf 16643981366)) (node (lf 1187857) (lf 106115557187741) (lf 16040911055) (lf 16912449626)) (node (lf 121506572181645) (lf 15638077641) (lf 3187075) (lf 121506572181645)) (node (lf 11879653513) (lf 14832836821) (lf 128653330300956) (lf 11879653513))) (node (node (lf 13355901063) (lf 4094074931) (lf 128108608643271) (lf 117660629778496)) (node (lf 10403094675) (lf 9298023808193998979228) (lf 134156727763122) (lf 136355146301546)) (node (lf 18143888220177) (lf 15906480331) (lf 83572547584016) (lf 18143888220177)) (node (lf 129204361715851) (lf 972895731106496662) (lf 15704342558) (lf 129204361715851))) (node (node (lf 11476770955) (lf 12953395353) (lf 136904835670185) (lf 15704342595)) (node (lf 47832447049751) (lf 1646787) (lf 991347) (lf 47832447049751)) (node (lf 811043) (lf 113813078204559) (lf 136349106503696) (lf 811043)) (node (lf 8707709976289488486540) (lf 16711884953) (lf 15436374118) (lf 8707709976289488486540))) (node (node (lf 1171471) (lf 103366643826842) (lf 1071985919098699946) (lf 14362034262)) (node (lf 32437673631771) (lf 118210990497927) (lf 136905574121688) (lf 32437673631771)) (node (lf 1368103) (lf 14027399313) (lf 10201464856) (lf 1368103)) (node (lf 62125695688745) (lf 1827031) (lf 133052584837166) (lf 62125695688745)))) (node (node (node (lf 1597575) (lf 32439284424723) (lf 8929278099347788546210) (lf 113262180548666)) (node (lf 114908697059469) (lf 103916399599773) (lf 62129655578704) (lf 917605)) (node (lf 8117288054694580748428) (lf 8560262142083443769480) (lf 3178789) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 16443416725) (lf 138548935098396) (lf 15637749897))) (node (node (lf 84122371432583) (lf 12148170901) (lf 1071984270166999238) (lf 128655746220096)) (node (lf 14161207443) (lf 35738154827808) (lf 68727597867093) (lf 16912449648)) (node (lf 88521223381137) (lf 14027432077) (lf 95667175669776) (lf 88521223381137)) (node (lf 8633913990596238000266) (lf 136903762043093) (lf 16912449566) (lf 8633913990596238000266))) (node (node (lf 13624270987) (lf 105565197238424) (lf 59930564976683) (lf 16241942642)) (node (lf 117657945956498) (lf 1745097) (lf 942183) (lf 117657945956498)) (node (lf 1859747) (lf 8781587041621250719886) (lf 10939990040) (lf 1859747)) (node (lf 26391433494542) (lf 50583642390554) (lf 16644333688) (lf 26391433494542))) (node (node (lf 25840603750411) (lf 1548349) (lf 68727060930605) (lf 128657222615126)) (node (lf 32437673615371) (lf 127007486173319) (lf 68727262117948) (lf 32437673615371)) (node (lf 88859811120682653817520134) (lf 102158438002440724053245970) (lf 10469228572) (lf 88859811120682653817520134)) (node (lf 62126769446953) (lf 14967087313) (lf 12885426230) (lf 62126769446953)))) (node (node (node (lf 1335443) (lf 133603213615283) (lf 958565) (lf 126456320278586)) (node (lf 6493974569610265067656) (lf 139101174472885) (lf 1990771) (lf 16913309820)) (node (lf 8117414157133615890572) (lf 129206375243915) (lf 3162419) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 119311441748167) (lf 12482723870) (lf 102816082665643))) (node (node (lf 110512261177481) (lf 2007221) (lf 1071983720075411622) (lf 138551351017536)) (node (lf 86321931657363) (lf 106115489988768) (lf 136905641320629) (lf 86321931657363)) (node (lf 10805813393) (lf 1695823) (lf 13087408144) (lf 10805813393)) (node (lf 11611234445) (lf 14564384921) (lf 12483584058) (lf 11611234445))) (node (node (lf 7453250302387237781643) (lf 1531963) (lf 131407546245291) (lf 13825163342)) (node (lf 10268893333) (lf 1876181) (lf 843831) (lf 10268893333)) (node (lf 1482915) (lf 1712209) (lf 105563317338136) (lf 1482915)) (node (lf 1071953480082866342) (lf 16980353237) (lf 13087653934) (lf 1071953480082866342))) (node (node (lf 96216999387275) (lf 68723570860085) (lf 139104127393965) (lf 138552827412566)) (node (lf 85772310036618) (lf 8486430125394151096454) (lf 139104597410012) (lf 85772310036618)) (node (lf 783718705347707014) (lf 133605092909203) (lf 102265050841116) (lf 783718705347707014)) (node (lf 106114751783081) (lf 14966988961) (lf 14362001462) (lf 106114751783081)))) (node (node (node (lf 10134610055) (lf 1089973376486105250) (lf 2007269) (lf 136351925076026)) (node (lf 7674638256168252850312) (lf 139100905971869) (lf 134706483585203) (lf 136354877866086)) (node (lf 35736342749213) (lf 1053955576127045770) (lf 3342691) (lf 35736342749213)) (node (lf 129205167038635) (lf 118211661586583) (lf 14362001438) (lf 129205167038635))) (node (node (lf 900812294652502150) (lf 30239925518358) (lf 66528037642281) (lf 737347)) (node (lf 954862087250813074) (lf 1663171) (lf 139104933028021) (lf 954862087250813074)) (node (lf 12953329809) (lf 43435675926542) (lf 126453501706256) (lf 12953329809)) (node (lf 15906250925) (lf 16711885013) (lf 14362001443) (lf 15906250925))) (node (node (lf 112710479126669) (lf 32438948806682) (lf 1071986469458690250) (lf 13825343566)) (node (lf 10805780617) (lf 47834057990151) (lf 136905641238745) (lf 10805780617)) (node (lf 1482925) (lf 14027448525) (lf 10201284632) (lf 1482925)) (node (lf 1450033) (lf 16980353181) (lf 15369355310) (lf 1450033))) (node (node (lf 927820697673220230) (lf 68723839311901) (lf 1135037413527748780) (lf 15704342618)) (node (lf 121506840682651) (lf 14564270279) (lf 1139544861982818492) (lf 121506840682651)) (node (lf 1384615) (lf 1744981) (lf 117658213859356) (lf 1384615)) (node (lf 106114751733905) (lf 122060556337312) (lf 15435874358) (lf 106114751733905))))) (node (node (node (node (lf 1138823) (lf 864788446778294416) (lf 133606435250403) (lf 16912449590)) (node (lf 2951695242168969052168) (lf 139101174472891) (lf 16040911023) (lf 15436914790)) (node (lf 121508719730837) (lf 14027399305) (lf 3195139) (lf 121508719730837)) (node (lf 15637815465) (lf 16443449557) (lf 10469900316) (lf 15637815465))) (node (node (lf 13356032135) (lf 7852236853) (lf 128108608643239) (lf 12885639232)) (node (lf 12013707411) (lf 1581121) (lf 133605831098546) (lf 138554169589866)) (node (lf 35736342732825) (lf 13758980237) (lf 85771570872336) (lf 35736342732825)) (node (lf 129205167022219) (lf 999917878962077846) (lf 917534) (lf 129205167022219))) (node (node (lf 13624254603) (lf 16711688361) (lf 1049465172316979368) (lf 15705071722)) (node (lf 118207768879251) (lf 1679555) (lf 991335) (lf 118207768879251)) (node (lf 1368227) (lf 122609439662223) (lf 138548129792016) (lf 1368227)) (node (lf 1433647) (lf 9150562459341049888920) (lf 15704342563) (lf 1433647))) (node (node (lf 25840603766799) (lf 103366643761306) (lf 1941613) (lf 14362124374)) (node (lf 50029859676187) (lf 127007083520135) (lf 2072701) (lf 50029859676187)) (node (lf 30239724216359) (lf 941365585509941392) (lf 133051108442136) (lf 30239724216359)) (node (lf 35737416622097) (lf 1827023) (lf 136351119769646) (lf 35737416622097)))) (node (node (node (lf 1204363) (lf 63225878470707) (lf 827491) (lf 117660227125306)) (node (lf 88520417992841) (lf 139100906021037) (lf 62129655578672) (lf 1876080)) (node (lf 8117414157133615939732) (lf 1663051) (lf 3195173) (lf 8117414157133615939732)) (node (lf 1400875) (lf 9003002018649834406036) (lf 1335326) (lf 1400875))) (node (node (lf 110511187370119) (lf 16443154611) (lf 1071984270166999206) (lf 12885819456)) (node (lf 12013756563) (lf 4362469408) (lf 68727597867061) (lf 136355683172466)) (node (lf 106113677893785) (lf 15906611405) (lf 9664118800) (lf 106113677893785)) (node (lf 4094042157) (lf 119311441764505) (lf 11678277678) (lf 4094042157))) (node (node (lf 11476885643) (lf 136352328220840) (lf 59380809351242) (lf 16644595832)) (node (lf 117657945956486) (lf 1876169) (lf 942167) (lf 117657945956486)) (node (lf 10773348927599370633250) (lf 8781650092566125297806) (lf 95667712540696) (lf 10773348927599370633250)) (node (lf 25841342136334) (lf 50033282596890) (lf 11677384750) (lf 25841342136334))) (node (node (lf 25840603750407) (lf 35738222026805) (lf 139104127639757) (lf 14362214486)) (node (lf 50031738740763) (lf 127008023044231) (lf 68726725247036) (lf 50031738740763)) (node (lf 96218610196615) (lf 133605092925651) (lf 10940022812) (lf 96218610196615)) (node (lf 62126769446929) (lf 14967087265) (lf 548918) (lf 62126769446929)))) (node (node (node (lf 1597587) (lf 133602810945683) (lf 1876195) (lf 128655343566906)) (node (lf 7674566190327676371080) (lf 106115557073053) (lf 64329148424243) (lf 128658296356966)) (node (lf 1318945) (lf 129206509461643) (lf 3350935) (lf 1318945)) (node (lf 96218878664843) (lf 119311441748119) (lf 12885426206) (lf 96218878664843))) (node (node (lf 110512261243017) (lf 12685058197) (lf 1908841) (lf 13826023502)) (node (lf 99516339626131) (lf 680003) (lf 139104664576213) (lf 99516339626131)) (node (lf 12953329821) (lf 43985767317574) (lf 113259361976336) (lf 12953329821)) (node (lf 15906218155) (lf 136903762043081) (lf 12886237248) (lf 15906218155))) (node (node (lf 86321394720907) (lf 32989308665898) (lf 130307900334251) (lf 15369617486)) (node (lf 10805780631) (lf 1026937276964864194) (lf 712759) (lf 10805780631)) (node (lf 1417385) (lf 62127843434569) (lf 13087473688) (lf 1417385)) (node (lf 1071953480082866318) (lf 14832803997) (lf 113261375242286) (lf 1071953480082866318))) (node (node (lf 96216999387271) (lf 68723570860077) (lf 1135037413930598604) (lf 827482)) (node (lf 102265051635858) (lf 8486466157489704943750) (lf 139104597409980) (lf 102265051635858)) (node (lf 1035920284480454790) (lf 963886882651390098) (lf 105563585773596) (lf 1035920284480454790)) (node (lf 97318524493969) (lf 14832836769) (lf 737334) (lf 97318524493969)))) (node (node (node (lf 11208351879) (lf 1089970077883973778) (lf 1892455) (lf 138550948364346)) (node (lf 7674638256168252833928) (lf 139100905906333) (lf 133605898215603) (lf 138553901154406)) (node (lf 18144022437905) (lf 1679437) (lf 3342697) (lf 18144022437905)) (node (lf 129204227498123) (lf 999917878962176198) (lf 737310) (lf 129204227498123))) (node (node (lf 5033287691) (lf 12953493657) (lf 108807751456828358694338600) (lf 1597530)) (node (lf 954862087519248530) (lf 1728707) (lf 139104664330421) (lf 954862087519248530)) (node (lf 864779649611399312) (lf 114912858300615) (lf 128652524994576) (lf 864779649611399312)) (node (lf 12684992653) (lf 14564368537) (lf 14362632278) (lf 12684992653))) (node (node (lf 112711552966797) (lf 103916399648939) (lf 1071986469458690218) (lf 133054732320846)) (node (lf 14563877001) (lf 118211393167559) (lf 16712114409) (lf 14563877001)) (node (lf 1876141) (lf 14027448521) (lf 15369175064) (lf 1876141)) (node (lf 35737416622125) (lf 139103053717661) (lf 126455514972206) (lf 35737416622125))) (node (node (lf 927837190414786698) (lf 68723570745373) (lf 16040943847) (lf 917594)) (node (lf 121506572230805) (lf 15638012103) (lf 1958111) (lf 121506572230805)) (node (lf 11342766217) (lf 14564368595) (lf 10469720092) (lf 11342766217)) (node (lf 864788446912544936) (lf 122060287901856) (lf 15704342582) (lf 864788446912544936))))) (node (node (node (node (lf 1204359) (lf 1466419) (lf 8634112179769926238370) (lf 105565599039546)) (node (lf 79724190736521) (lf 103916399665309) (lf 16040714415) (lf 15704342629)) (node (lf 121508719730829) (lf 15638143177) (lf 3326211) (lf 121508719730829)) (node (lf 1384585) (lf 16443482325) (lf 133051376877596) (lf 1384585))) (node (node (lf 7305658333200028598407) (lf 1482931) (lf 128108608413863) (lf 15369502784)) (node (lf 10403111059) (lf 4362567728) (lf 2007157) (lf 16241279088)) (node (lf 35736342732817) (lf 14832771277) (lf 9663922192) (lf 35736342732817)) (node (lf 6862972516324592599178) (lf 999917328870719638) (lf 16241279006) (lf 6862972516324592599178))) (node (node (lf 10403045515) (lf 16711688345) (lf 1117020815994978472) (lf 1597552)) (node (lf 118207768879239) (lf 1745091) (lf 991319) (lf 118207768879239)) (node (lf 1400995) (lf 8781650092566125297862) (lf 85772107743256) (lf 1400995)) (node (lf 26391433527334) (lf 50583642456138) (lf 16241279011) (lf 26391433527334))) (node (node (lf 43432789811215) (lf 846779546229620890) (lf 68727060930667) (lf 15369683030)) (node (lf 50031738724379) (lf 127008023109831) (lf 68727262249052) (lf 50031738724379)) (node (lf 30239724199943) (lf 1728595) (lf 136349643374616) (lf 30239724199943)) (node (lf 62126769446959) (lf 14967038159) (lf 138550143057966) (lf 62126769446959)))) (node (node (node (lf 1335435) (lf 92487031301390908245950482) (lf 860261) (lf 12482986042)) (node (lf 114908697043081) (lf 139100906021021) (lf 62129655382064) (lf 16242221170)) (node (lf 8117414157133615939724) (lf 58829979639883) (lf 3326245) (lf 8117414157133615939724)) (node (lf 58827026571307) (lf 1761367) (lf 11677319198) (lf 58827026571307))) (node (node (lf 92919001391241) (lf 1548469) (lf 1044962122311188646) (lf 133053792796736)) (node (lf 14161240211) (lf 12953559201) (lf 139104933028083) (lf 138554706460786)) (node (lf 10805813401) (lf 15906480269) (lf 102264245534736) (lf 10805813401)) (node (lf 11879686315) (lf 14564384969) (lf 442403) (lf 11879686315))) (node (node (lf 13624369291) (lf 136351522816152) (lf 59380809351210) (lf 16913031292)) (node (lf 117657878806662) (lf 1745101) (lf 942135) (lf 117657878806662)) (node (lf 1384611) (lf 8781650092566125265038) (lf 10200989720) (lf 1384611)) (node (lf 97318524510351) (lf 1810525) (lf 102266258800686) (lf 97318524510351))) (node (node (lf 43432789794823) (lf 35738222026781) (lf 139104127639725) (lf 133055269191766)) (node (lf 102814874558611) (lf 8486466157489772093634) (lf 139104664527069) (lf 102814874558611)) (node (lf 127005338443943) (lf 118211795902611) (lf 95667980976156) (lf 127005338443943)) (node (lf 106114751783085) (lf 14967054545) (lf 1597494) (lf 106114751783085)))) (node (node (node (lf 873787397950750854) (lf 133603213598867) (lf 1908965) (lf 12483166266)) (node (lf 7674638247921714299016) (lf 139101174472877) (lf 134706483716307) (lf 15435956326)) (node (lf 18144022470681) (lf 927853687049044106) (lf 3342661) (lf 18144022470681)) (node (lf 129204361732267) (lf 122609976631495) (lf 1597470) (lf 129204361732267))) (node (node (lf 756688309946753158) (lf 16443220149) (lf 66528037642343) (lf 14362001475)) (node (lf 99516339658901) (lf 811075) (lf 139104664576181) (lf 99516339658901)) (node (lf 10805780625) (lf 43985767317518) (lf 117657408552976) (lf 10805780625)) (node (lf 12685025453) (lf 119311441666201) (lf 1597603) (lf 12685025453))) (node (node (lf 95117487743115) (lf 32989308665882) (lf 130307900137643) (lf 126457662455886)) (node (lf 119307280490633) (lf 1630279) (lf 2039929) (lf 119307280490633)) (node (lf 1482921) (lf 62127843434513) (lf 113259898847256) (lf 1482921)) (node (lf 1071953480082833550) (lf 16980353229) (lf 117659421818926) (lf 1071953480082833550))) (node (node (lf 113809185431687) (lf 68723570860061) (lf 1135037413930598572) (lf 1876058)) (node (lf 102265051635850) (lf 1646665) (lf 139104597278908) (lf 102265051635850)) (node (lf 3288670247) (lf 1089987672217763986) (lf 13087506460) (lf 3288670247)) (node (lf 106114751783057) (lf 122060556402896) (lf 827446) (lf 106114751783057)))) (node (node (node (lf 13355835527) (lf 8929061900174174208146) (lf 7047274567) (lf 13087801408)) (node (lf 1204243) (lf 7084401006900703232156) (lf 134156727894226) (lf 15704391786)) (node (lf 35736342749209) (lf 14027432139) (lf 3187075) (lf 35736342749209)) (node (lf 102816082649227) (lf 8191327264458147414166) (lf 1875998) (lf 102816082649227))) (node (node (lf 9597722763) (lf 16711688373) (lf 136904835915977) (lf 1876163)) (node (lf 30238650343447) (lf 1859779) (lf 9298262528114529304756) (lf 30238650343447)) (node (lf 319523) (lf 114912858300559) (lf 9664593936) (lf 319523)) (node (lf 15906349229) (lf 16711885001) (lf 737315) (lf 15906349229))) (node (node (lf 918828891648401546) (lf 103916399583387) (lf 1071986469458493610) (lf 136353267253326)) (node (lf 7969714099905612644488) (lf 127007486189767) (lf 16712114393) (lf 7969714099905612644488)) (node (lf 1876149) (lf 14027448465) (lf 126454038577176) (lf 1876149)) (node (lf 62125695688749) (lf 139103053652125) (lf 128654538260526) (lf 62125695688749))) (node (node (lf 927837190414786694) (lf 106115557187765) (lf 16040943823) (lf 16241279066)) (node (lf 121506572230797) (lf 13490512009) (lf 1949918) (lf 121506572230797)) (node (lf 15637749927) (lf 14832804051) (lf 15369207836) (lf 15637749927)) (node (lf 797232803100295312) (lf 120960776274080) (lf 917558) (lf 797232803100295312))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ace0f481ed0ba1 0x1acc29581e70a61 0x1ade18082d48d6b 0xaaa35cc1e50559) (w 0x7b415646bb84de 0x1afe07082628d7b 0xb52360c4050855 0xafc22d43b7876e)) (q (w 0x5fc22346c38576 0x1b1e00d834e8d8b 0xab2364c1a103b1 0x9bc2c246cb83ce) (w 0x1b3e06383a48d9b 0x1b4626284c70cd1 0x1b4434d84d10ce1 0x179426385d68da3))) (q (q (w 0x131c26a86028da7 0x19c426485f28dab 0x17ea36ac6d50ce3 0x1a6a36bc4c50992) (w 0x1b5e36b860309a6 0x164c36cc1910391 0x85c00b46db8b1e 0x147c28946dd8292)) (q (w 0x83e0a6820f0a16 0x1232289c2330981 0xe9221dc1e30876 0x117a36fc2f90602) (w 0x1afa370c1d50096 0x89c10c46bf84d6 0x6c40da84f48dc7 0x1b9e13882a88dcb)))) (q (q (q (w 0xff2374c4af0945 0x16f400b46eb8782 0x170400b46ed8c72 0x16d400b45c18c7a) (w 0x16cc00b45b58c3e 0x142428b45b38c12 0xb52160c50f0582 0xff41eb83d306ba)) (q (w 0xb9c1a3451787f2 0xf5c1e982d48ddf 0x1bce0dd82b28de3 0xeda37ac29709f2) (w 0xa7c27a43b7875a 0x5740af84190836 0x1be624384fe8def 0x3d607b800d01e9))) (q (q (w 0x13ca07bc35b05a9 0x17c237dc4190836 0x33a37ec65f0992 0x13542f546ff814e) (w 0x166a381c6230e03 0x5a382c59109aa 0xaca2d8c5ef0b62 0x1354302470783de)) (q (w 0x199c2de81608e13 0x106420d84f48b7b 0x1834263861a8e17 0x166c26385a88e1b) (w 0xecc1e186d48e1f 0x1c4e26485a88e23 0x142428747158b22 0x1341304509829a))))) (q (q (q (q (w 0xaf41d3450f84c6 0x68422f47178572 0x1c6e26486308e33 0x12bc250471d8bd6) (w 0x1c86202845c8e3f 0xf22391c3e509fd 0x12bc271472586d2 0xe2408280bc8e4f)) (q (w 0x9bc2c54235846a 0x9bc2c0472984e2 0x9bc30c472b8c26 0x9ec2f3472d8b0e) (w 0x3f405e472f8ade 0x2f2398c0a30712 0x106c24f422b8456 0xdbc1d04733882a))) (q (q (w 0x132c337436f875a 0x6fc22f43ad89a2 0xca423d47358362 0x9ec15447378832) (w 0x9dc0c882588e73 0x5540ad824e8e77 0x1cfe233844e8e7b 0x1d060aa815b0499)) (q (w 0x98a3a1c46709cd 0x6a23a2c227045e 0x1d1e13182690362 0xc285851f0a01) (w 0x9dc275451f829a 0x140c28080028e93 0x140e23384ec8a03 0xaa23a5c4a709d1)))) (q (q (q (w 0xaa23a6c26b022a 0x76c156474f84d6 0x1d4e1e784e68ea3 0x10260a584150811) (w 0x1d56026804f08c5 0x118a3abc46509d1 0x12423acc0490096 0x9bc154475b83d2)) (q (w 0x1d7e0f481c88ebb 0x7520b4c1690395 0xaaa3b0c1b1036e 0x51c3a3476384d6) (w 0xa1427b474784d2 0x17840f2853e8ecb 0x1da60e281e70ecf 0x11423b3c6b50ecd))) (q (q (w 0xb741d2476b831a 0x119c247476d875e 0x120c17383508edf 0x1bbe24186ee8ee3) (w 0x15d23b9c2dd05a9 0xe1416a477584ee 0xea41d782d48eef 0x1dee0db829e8ef3)) (q (w 0x18aa3bec3bf05a9 0xdfc16a477f88be 0x138c11984be8f03 0x80c0aa8200897f) (w 0x80e113824a8403 0x1e0e27181890889 0x3da3c2c4670915 0x6fc37940f786ba)))))) (q (q (q (q (q (w 0x152c00b46f38e6e 0xd041ce454b8aaa 0x8bc159434187fa 0x121424084068f0f) (w 0x824105851e8f13 0xa1414183e08413 0xe841bf83f88417 0x53e0a780168a3f)) (q (w 0x93e1598181049d 0x1e2e271841b097d 0xfe23c6c4010941 0x12423c7c3fd064e) (w 0xa041324791886e 0xb06160814c8f27 0x13aa3cac3570f21 0x1e662718797894e))) (q (q (w 0x1e6e1fd830107f1 0x13b23cec4af09e5 0x1054203479f87a2 0x1e8617d82f0880f) (w 0x127a1dbc3b70d9d 0xed427146cf870e 0x62427144438886 0x1c8623e87208f47)) (q (w 0x1e9609d836107f5 0x1e9e18182f90861 0xe823d4c405093d 0x6fc0b047ab8762) (w 0x1eb63d184f3045e 0xfdc1fc813306c9 0x11323d7c2cf0596 0x3b41e547b188ce)))) (q (q (q (w 0xf041de82d48f67 0x1df61dd877c8f6b 0x1ede18780e50795 0x5bc00b819502c1) (w 0x4642a3419582e2 0x6401d47b98a46 0xab23ddc09d0132 0x13142ee47bd8d6a)) (q (w 0x994278847a8f7f 0x8b40b9821902aa 0xdd4216849f094a 0x117417882cb05fa) (w 0x5ca3e0c40509fa 0x16b4215843302fe 0x1f023e1c40509fa 0xc4c02787c307c6))) (q (q (w 0x176c2d68463062a 0x3420284fd0ba6 0x1f061a983348627 0x1f0e2ee84d30b99) (w 0x1f1625883ab0f05 0x1f123e3c4c50bc9 0x1f1a3d4c4b10f52 0x1f1e24f85dd0962)) (q (w 0x176c3d484d50bad 0x1ea426485e48f53 0xa3c2b747a98b9a 0x1efe3df85e48f93) (w 0x13fa3e5c0250859 0x69436e47cd88fe 0x86400681a68f9f 0xcd616c83348fa3))))) (q (q (q (q (w 0x1f4e13b80e704ad 0x1f561ce80230741 0x1f5e1a6801f068d 0xaa23ecc5db0f05) (w 0xbcc1ce472f8e5e 0x129c27347db8faa 0x1f7e26885d68fbb 0xfda3f0c3b10f05)) (q (w 0xf8c3ef47e38762 0x943e787d08fcb 0x1304220842b085a 0x1294231822d02c2) (w 0x1f0c202847d093e 0xb54191846d08e2 0x174c2ed85ad0f52 0x1f9e07683c88fa3))) (q (q (w 0xfda3f4c3810f05 0x1fa23f5c32d0652 0xf1a3f4c2d50efa 0x11f427f47ed861a) (w 0x10b23f8c7c30fdf 0x5823f9c44102f6 0xe0425982d508e2 0xdfc3d684f68feb)) (q (w 0x11b425782d506fa 0x1fde26a85cc8f5b 0x128421584410fe9 0x101400380b105e2) (w 0x1418947f588fa 0x11ec0da8463062e 0xf8c3fa8375059e 0x1f0c23e840507ca)))) (q (q (q (w 0x176c2e987d10f5a 0xbc23d6c7f10b5a 0x1fd6215842d004a 0x1b1621586c50865) (w 0x1b4a3fcc0ed04b1 0x1b143e887f1072e 0x1f0c202847d0f5a 0x3841e443978bb6)) (q (w 0x1f46076825a8f5b 0xfec3fdc1330a55 0x42a3fec35306ae 0x1fec1ff47ff8176) (w 0x13023fdc35306ae 0x200624f84a5045a 0xcda401c3b10fb5 0x1f242e7480580ce))) (q (q (w 0xce23e4c0ed01ca 0xc343d9480780ce 0x202e07383ca9013 0xd9409d872f0ba1) (w 0x4541fb82cf0f5e 0xea43ed472f87f2 0x116c0288316901b 0xf4c279480f88ba)) (q (w 0xfec1c183fc9023 0x205637884f29027 0x205e12e81b1034d 0x5ca40cc2e70739) (w 0x10ac21680250fe6 0x127c27c880109ba 0x1c842528051102e 0x1ea416a83210b5a))))))) (q (q (q (q (q (q (w 0x101422d85db0ba6 0x16b63e1847d072e 0x163c2b780e50791 0x205e033852a8f53) (w 0x8aa204c2bf0811 0x52c203422b814a 0x87e0a4821e880f 0xdd20b9c14502e5)) (q (w 0x52c2054375857a 0xbd615c82f48817 0xbc2177c2b905dd 0x52410e42f18572) (w 0xdde15e8376843b 0x6aa0d3c147034d 0x51c0d441ab828e 0xc5e15d83168353))) (q (q (w 0x5d21bcc2bd06f1 0x5241104175828a 0xbce15c82f28443 0x86210dc1490435) (w 0x106c28942198292 0x130620d84c08a27 0x11e218cc2bb0631 0xaec18d44798832)) (q (w 0x111620b84448637 0x11ea223c417088d 0x106423a447b8832 0x11de20c847688eb) (w 0x1bba371c1490dc5 0xa943b346ef87ce 0x1d9e0a58788854b 0x1f8a3c4c2b90f41)))) (q (q (q (w 0x103c21e47a187c6 0xad615a836a887b 0x100a09fc13f02d5 0x3141b7416b8286) (w 0xdbe1f1876c86d7 0x83a201c3e50a2d 0xf543d7420f8282 0x6560a381948a2f)) (q (w 0xa283c5070005 0x142c0a640038a0a 0x536286814c8a0b 0x532001c5210005) (w 0x1454283414d8a42 0x5160a280168a0f 0x5a0a9c153002d 0x51c00b414b8296))) (q (q (w 0x5260a48016828f 0x5a0a8c151002d 0x170c00b450b8b1a 0x14562e480168a1b) (w 0x5a290c56d002d 0x14a400b456d8b96 0x260048160802f 0x582007c00f02c1)) (q (w 0x16dc0b040138026 0x103415b816a82c3 0xade15f840682d7 0x1d9a205c4150815) (w 0xafc0a54529882a 0x58631f81608297 0x142a2c6c32908f1 0x1904286450b8b2e))))) (q (q (q (q (w 0x145632585148a1b 0x15b2290c5770a41 0x14cc00b456d8c9a 0x16de19083f6802f) (w 0x2c40a482ed06e9 0x13e40d880128b87 0x5fc26e85130466 0x2c417884a10866)) (q (w 0xb3c1908375000e 0xf8c1f287f5062e 0x11f422d80510fe2 0x16b43e184050e42) (w 0x17262ed85d3072e 0x1f1a19ac30f0669 0x101e2e485d3080e 0x119423388150bcd))) (q (q (w 0x176c2e984370916 0x1fa42f285c90bbe 0x176c16a83810bc2 0xfdc1a985dd0ba6) (w 0xb54203837f06fa 0x15ba203c5d30bb6 0x1282245c3d1026a 0x240a445cb8162)) (q (w 0x172c1ba463f801e 0xc3c1e345cb893e 0x1db61d887de8ecf 0x1ebe2ee87bf0fb2) (w 0xf3c1ec87490add 0x1f661ad84888f8f 0xf3c27384670bc1 0x12bc2f384a70bbe)))) (q (q (q (w 0x1f8e2e487af0f7e 0x17543ed83350bad 0x1f8c1fb835306b6 0x174c2ef85d90bba) (w 0x17743b685c9080e 0x1340d447e38f7e 0x1fa635f83c8809b 0x179c1b385d909d6)) (q (w 0x1f1c2e747f1879e 0xaaa3e3c5e70fe2 0x1f6427f47f184e2 0x1efc25787c707ee) (w 0x126c25385c9080e 0x1efa203c7af0fc6 0x101e2ee84070eda 0x163a3b6c0ed04ad))) (q (q (w 0xf642b783cf0f6e 0x1efe18783cc8f5f 0x1292367c37f0d9d 0x15ba3e3c4a10702) (w 0x17541e783d90f6e 0x1f662ec858f07ca 0x101e2ee87e5080d 0x17843f1c30f0f61)) (q (w 0x177c27f84830baa 0x1b3c20085e70bb2 0x1ec42f0481587a6 0x113423288110bce) (w 0x1cba40dc30f0802 0x206c1c284b50666 0xb5440a85df0bb2 0x172420385d30bb6)))))) (q (q (q (q (q (w 0x207624184fe9037 0x101c40d881f8baa 0x139c24586b29037 0x1cba245c5d9091e) (w 0x127c25a8815070a 0x176c16a84071036 0x122a359c5c90ba6 0xd7c2f0852b08ce)) (q (w 0xfe42f383530d66 0x129c1c284b507ee 0x20542ef881b093e 0x101c2e985db05aa) (w 0x6fc23c448b8b92 0xf1a359c81109ee 0x1acc2b785e707a2 0x177c2ea830f0a2e))) (q (q (w 0xe042ec881d102a 0xb54245836706fa 0x172420385d30bb6 0x176e20087b08917) (w 0x1e7a397c5df0bc2 0xa54159479f84ee 0x20561e887b69023 0x175a40bc817066d)) (q (w 0x122c3fbc3e30fee 0x14ac402858e8917 0x1ebc1fb835306c2 0x17242ef848b061e) (w 0xffa3d7c407103e 0x19c29583610266 0x20542b787fb066e 0xc3c2c7848b0fb2)))) (q (q (q (w 0x177c3d783e50baa 0x20123d7c5e10b92 0x62422347d986ae 0xd8409983fa8ff7) (w 0x1ff440b881b87b2 0x178440a856f07b2 0xaaa3fec5df061e 0x1ff42c7481784f6)) (q (w 0x101c40f85c90916 0x138439787f48ffb 0x1b4c2ef830f0ba6 0x101c27e83e50baa) (w 0x1ff41f187af0b92 0x13862838518880f 0x1742283c3670945 0xfec28cc2af0e9a))) (q (q (w 0x12bc3ce84f70652 0x101c2f383d70da6 0x13242e6472f8916 0xca43d045e58bca) (w 0xf5c39785e50f3a 0x1cbe24584070bce 0x1b4e39783e30da5 0x95c22682070f19)) (q (w 0x173e13582850b9e 0x173c2e8811f0e9d 0xc3c1ff83c30a9a 0x17242ef83e50baa) (w 0x13dc3e4832908ca 0x1e74397858f095e 0x179c24583d70da6 0x12bc27b8519080e))))) (q (q (q (q (w 0x101c2f383d70da6 0xa1427c44078916 0x101e20385d88917 0x14660ed826b0565) (w 0xf222e4c7430bbd 0x39c1e44495892a 0x13ac24a87d28b9f 0x174224ac0e704ee)) (q (w 0x11ea2e8c1350f7a 0x1b4e23185d5836a 0x1d22397c01d0289 0x11a4160474987a2) (w 0xf943e6446988d6 0x12561e8849488d7 0x1d3607283d10791 0x4cc2e8c1150ba1))) (q (q (w 0x43c05180ba8f1b 0xd9c3b347af8226 0xf741ef82d48f7b 0x1f261b383c687bf) (w 0xe941ce80ab06ed 0x20861b383c88ffb 0x203a411c2e10855 0x11f436048258592)) (q (w 0x209e20288008d83 0x11f4414c40508b5 0x12d41b6849e9057 0x1476284851c905b) (w 0x11ea417c2e10739 0x118c1cb81b50592 0xe5e23e84051052 0x20c621982fd0859)))) (q (q (q (w 0x1302419c28504c9 0xc844074835846e 0xe9241bc4051052 0x3c4132483985da) (w 0xdd241ec1a51077 0x177241fc317001a 0x7ac15348418d82 0x13ac25684ab08d2)) (q (w 0x66c23d446989da 0xb6442085de9087 0x19c19b8339061e 0xd8c18182f90a56) (w 0x210c22d452b86a6 0x66c132484188c6 0x1ff2422c2811087 0x1ff2423c2cb05f2))) (q (q (w 0x1d32424c2cb05c2 0xc3c3ec484b86ce 0xffc2958406909b 0x213e18783368a57) (w 0xb2c25f485180ce 0x118c19685d490a7 0x940b945d588b6 0xb5242ac42d0856)) (q (w 0x208a42bc3b50756 0xe1c25f4823887e 0xe0c19386b690b3 0x1ade23682d48707) (w 0x10bc010817b02e5 0x2176170885b874a 0x217e237828d09f1 0x218625d828909ed)))))))) (q (q (q (q (q (q (q (w 0x98413280ad0439 0x114e22984f1043b 0x12fa278c47d0811 0x173225fc2cb0606) (w 0x1e82431c5e3099e 0x13e2432c31f0642 0x1f043d0447388e6 0x16b417e839c8f83)) (q (w 0x219e3f988548b5b 0x13da434c48909fd 0x10fc3e1486b837e 0x21b62f28863080e) (w 0x21be202847d1045 0x179443184070f86 0x115c18987ee90e3 0xe5c172880f062e))) (q (q (w 0x1774360840508fa 0x174c43885d709a2 0x218c20382c90666 0x138c25385e70b92) (w 0x218c20383bf10da 0x1742189c5e10bca 0xe5e1fb83f906c6 0x175c2c7878d0a55)) (q (w 0x17941df839707c6 0x101c1e8856f079e 0xc4c2f385d910c6 0xf6c3d443138bc2) (w 0x138c18183f70bb2 0x101c1df8313095e 0x16b41b385e510c6 0x101c1df84af09c6)))) (q (q (q (w 0x1f7c18985e510c6 0x12bc271843f0bba 0x17944318407077e 0x10fc19988690626) (w 0xefc18984af09c6 0xcce2f28863080e 0x138c21f87e50bb9 0x101c1df8313095e)) (q (w 0xcca1cbc5e510c6 0xc0c1cb83f7079e 0xefc18984af09c6 0xc4e2f28863080e) (w 0xcce24182e70855 0xe921cbc1b5034d 0x1e0a295c2e90d8e 0x13d225cc2cb0972))) (q (q (w 0xc4c40f456f88de 0xb2c16e87fc8627 0x172625484ea8b5b 0xb522e8c28504c1) (w 0x12c424f45d386e2 0xc4e18987c28bbb 0x9a22f0c311068d 0xc843c045e5842e)) (q (w 0xc4e3fb83128bcf 0xf9c1d280ab1031 0xf9c40e46c785ce 0x10ac18386c48f1b) (w 0x1f0e1f384fe8f53 0xe723efc3730431 0x98a3f2c2dd06e6 0xefc37847f78dba))))) (q (q (q (q (w 0x13da407c3fd07f6 0xd6c3be481f896e 0x21a624c846090c7 0x512436c4050d89) (w 0x722438c0210156 0x6841344873831a 0x21de202846290eb 0xb5243cc1e70555)) (q (w 0xfdc43dc3d907aa 0x9b613682a890fb 0x17e4009800f0b61 0x2206143826490ff) (w 0x127a43fc00910fd 0x75a1c2c38506fa 0x684132488380ea 0x221e0f287f0910b))) (q (q (w 0xdd2444c4050709 0x8a427b437d86fa 0x223614d84f69117 0x982447c31f0631) (w 0xc8c18b48918426 0x21fa449c46308ba 0x7e4408487f8bf2 0x225610b82629023)) (q (w 0x21fa44bc0ef0219 0x225a148c2950522 0x28c08940b5816a 0xc243dd4897821e) (w 0x13e244cc09d0316 0x5d244dc1b70376 0x1014369489d82fe 0x12cc25046d39052)))) (q (q (q (w 0x5bc0e9489f8426 0x99405682609143 0x4340de805e9147 0xc3c1e548a58216) (w 0x8f4121887e914f 0x22ae13b856a9153 0xd22456c191089d 0x72a03bc2e900ee)) (q (w 0x216427142e982c6 0x22be0f6849090b3 0x21c61ce88710749 0x8620a4c0a90291) (w 0x22c6252849f045a 0x1fc2447c88f069d 0x5fc0b948b383da 0x1aea45ac42b0866))) (q (q (w 0xe5c22d46bb824e 0xb9c219439788c6 0x22e617388b4916f 0x14ba45dc1e9038d) (w 0xccc34248bd83d2 0xe92199c415082e 0x92a45fc30705fa 0xabe3d1822f055e)) (q (w 0x10ca460c19104a9 0x952461c01d003e 0xf5407b48c5840e 0xaaa464c3fd118f) (w 0x97410c41e583ca 0x13d4190822908c2 0x172a465c46d09e6 0x2c446582bd10ae)))))) (q (q (q (q (q (w 0xe1425784a1093e 0x172c1d9824a9197 0x106410c84f5050a 0xe14465815f02b2) (w 0x12bc250849f0162 0x11bc14684f49197 0x1b8c11384170c7e 0x2c446587a309c6)) (q (w 0x12bc250849f057a 0x117419184629197 0x22be1ab88ae8647 0x149a466c357100d) (w 0x14d2467c06900e2 0x2346467859900ca 0x9a469c2d90671 0xd5c24842ef85de))) (q (q (w 0xe141d885ca91ab 0x17d426a866291af 0x1c26384867291b3 0x236e2ff84d50cd9) (w 0x994027846b062d 0xc8c22e81bf08c6 0x1e8c113863f0336 0xaf425080b10dc6)) (q (w 0x127c46b84e3082e 0x237e26985a091bb 0x13c18b48e18b22 0x1a74269860491c7) (w 0xff407d83e091cb 0x1b8c0df826507ee 0xa2c1f087a091cf 0xb2446588e70386)))) (q (q (q (w 0x11f43c183030596 0x89c31f86e30336 0x127c15e80b10f46 0x235c27184170942) (w 0x992473c8dd09fa 0x6ec0db846111c6 0x11418b48e38336 0x238c47381c108c2)) (q (w 0x11f43c182c908fe 0x18fc371819b11ba 0xaf405887a3044e 0x138c20b84a1093e) (w 0x1e0c16585cb11ae 0x138c20b88dd08fa 0x1c42ca48d791ae 0x2428a48e38c42))) (q (q (w 0x4a473c68f001e 0x242d948e98b3e 0x1d22475c611001e 0x5140e947498952) (w 0x5840078009028e 0x142c2cf800e91db 0x23bc2cf800891df 0x11c39748e991d2)) (q (w 0x23aa397c1d503a6 0xb4c2e548eb8026 0x1cba477c4150836 0x4c47648f19146) (w 0x23c6478826491db 0x167c47688f38326 0xd5c3b748f58b2e 0x3c00985b491ef))))) (q (q (q (q (w 0x37a47cc6270012 0x20c417848fb8072 0x23fe202843291fb 0x240631482d90c45) (w 0x982481c4050859 0x5ec0e94905845e 0xa3410e49078302 0x242e1bf83749213)) (q (w 0x13dc27a832d08f1 0x11e2487c6e5121b 0x21ac2794911836a 0x244e237845c90d7) (w 0x241248ac481032e 0x121427f4905844e 0x142428d816a922f 0xfec195811282d7))) (q (q (w 0x914004450987b2 0x1204449451b847e 0x246e23e84309233 0xf8248ec19904c9) (w 0x13d248fc3f90f1e 0x68448c4921895e 0x1b2624086c89233 0x141a491c1a108c5)) (q (w 0xb2c1f04507894e 0x2bc25149258592 0x119c2d14927912a 0x24ae1f183749253) (w 0x24b61d087d50191 0x742497c16d1105 0x5b60fa816d00ea 0x7461b0836305a9)))) (q (q (q (w 0x24c600d802103ad 0x12040aa815b11e9 0xff247ac1bf0376 0x6aa499c11506a6) (w 0x241c0d5c1d70092 0x24d60c0817b02aa 0x13d249bc4990811 0x200a49cc4bb0512)) (q (w 0x1c179480387c6 0xdf249dc3770ffa 0xbec360493d90ae 0x341cb42fb860e) (w 0x1f3c474816f0432 0x165c24f84a50966 0x23a2183c40508fa 0x11f425983978fe6))) (q (q (w 0xb3c2e5493f880a 0x232c3694941880a 0x2c428583151282 0x101423e893f0942) (w 0x174a49fc2eb05ce 0x674414850b0622 0x167c2cb893f036a 0x174e16f82eb08fa)) (q (w 0xc5416a83710a15 0x165c2e984630646 0xbac202847d0b3e 0x110421645d385be) (w 0x11c418388e91053 0xb5419183111056 0x174c24f84b10966 0x101423e859f0b2e))))))) (q (q (q (q (q (q (w 0x1b4a175c2df05d6 0x9ac088430788fa 0x111c42a45d38ad6 0xb9c175870e8da7) (w 0x5bc0c4842c85d7 0x101423e88e9034e 0xb3c400493f80a2 0x6c441b831709f2)) (q (w 0x165c0588215127e 0xbac202847d0b3e 0x1fd249fc05108ae 0xb9417687fb8ff6) (w 0xbac028893f0a16 0x24fe23e84050b2e 0x2002455c1111155 0xc5c16785c309f2))) (q (q (w 0x165c49f825d106e 0xbac202847d0b3e 0xdd212ec05108ae 0x142a49fc2f1000e) (w 0x24fa4a0c2ed06e6 0x12943e38941104a 0x165c22b805104ba 0x976175840508fa)) (q (w 0x11404b88cf0675 0x163c18b830d0eb2 0x11bc474817902de 0x127c2528801045a) (w 0xb8417f8831107e 0xb5c2cf82cb05f2 0xc8c22e82eb0b32 0x2096202847d04ba)))) (q (q (q (w 0x139c27483d10ba5 0x127c2d584a70716 0x13c178836d105a 0x167418b8005008a) (w 0x119441282d50d9e 0x165c12e845d0646 0xbac202847d0b3e 0xb3c416830684bb)) (q (w 0x55c369438b880a 0x130410c84a08ba7 0xe2c16a846d0ba6 0x340d181a505e2) (w 0xbac2cf8597000a 0x11f412e84631056 0x1adc40045d3880a 0x167c2cb89410716))) (q (q (w 0x1fec12e882b080a 0x101423e85970ba6 0xd5c2d2438b85d6 0x25c29388cf0672) (w 0x12dc0bd88e88ba7 0x11f4231882b036a 0x20c42e58513080a 0x9741c582cb05c2)) (q (w 0xe5a12ec40508fa 0x20fc4158463036a 0xbac202847d0592 0x24fc12e84b30962) (w 0x97425882eb1282 0x5bc3e781a68717 0x23a4220842d004a 0x974202847d0b2e))))) (q (q (q (q (w 0x65c26e88548a27 0xb54191851302aa 0x12c423e859f0b2e 0x1014252825d0966) (w 0x13a41e788aa8a27 0x11940e081bf09ce 0x55442a819708ba 0x164c1cb840508fa)) (q (w 0x142c36e80ad014a 0x1294289843f05ca 0x165c25384b30716 0x16ac12e840508fa) (w 0xb9612e840511ae 0x23a21c5c4051195 0x10fc3f9886711ea 0x1f3c22e832305aa))) (q (q (w 0x165c25884b30432 0x14202847d0b3e 0x9741c582e5001a 0x974202847d11ba) (w 0x5e40be85d2872f 0x10c47487370b1e 0x10e2cc81b50346 0xc8c16a82e1107d)) (q (w 0x11f42cf859708c6 0xe5c3e384a505d6 0xb5c021417d880a 0x144415875905d6) (w 0x6744748441085a 0x12cc1c582e502fa 0x101412e83970942 0x68c45a404388fa)))) (q (q (q (w 0x10c202847d000a 0x142c0b881a682fb 0x127c25080b10426 0x1014219815b0466) (w 0x69e23e817d0086 0x69c1c084dd0981 0x86212ec0430d82 0x97425042e58162)) (q (w 0x23a4272819b05ca 0x11f4219817f034e 0x97602186c1080a 0xbae10c80071169) (w 0x16ac25783730e1d 0xbac25284a104ba 0x69c474819b032e 0x101423e843302fe))) (q (q (w 0x149a1c0c0430d82 0x142c46180971176 0x111c1c083030612 0x9742d584af0b4a) (w 0x163c17584a1094a 0x6bc0d981970336 0x6340be81a711d2 0x11f4219817f02c6)) (q (w 0x5f602186c1080a 0x23a425b82270941 0x1b04219817f08de 0x10140be845d0086) (w 0x23d410c41a788fa 0x7a4246425d82b6 0x22d446180970a4e 0x1304250825d0b1e)))))) (q (q (q (q (q (w 0x111c16583030612 0x1b04219817f086a 0x56c2d284650086 0xc8c23d81c10376) (w 0x10140be845d034e 0x12c446e41a788fa 0x10c360843f05aa 0x101423e817d0646)) (q (w 0x69e0d385970b3e 0x11f416584b110d9 0xbae21f82d484bb 0x23a4237825d1002) (w 0x165c0588215093e 0x1b04219817f0b3e 0x5f4191845d0086 0x69e0d3840508fa))) (q (q (w 0x856474846f0981 0x8540ad84b708f5 0x12843e382d5087e 0x5f422e8323034e) (w 0x10c360843302fe 0x167c2cb847d080a 0xd2427e834a8087 0x126c058821e82fb)) (q (w 0x120427f41a7845a 0xb2c1678364842b 0x97618786a4843f 0xd261ce82fd0fb5) (w 0x1b821a5c3050071 0xcbc02f43818346 0x44c27c8041072f 0x8fc4744513821a)))) (q (q (q (w 0x10c2d3458f848a 0x7b424745d38b42 0xadc0b788ec8d6f 0x67c0a446e1882a) (w 0x21fa0a4c26304ca 0x3da3e7c1f903f6 0xff23fdc3fb0752 0x7440ff48258ef2)) (q (w 0x9dc071825683ff 0x22ae03885f0907f 0x14a2205c2bf0815 0x6ec2c64529857e) (w 0x1c6624087188b1b 0x179a3b8c3e70ee1 0xf9c40c45e7857a 0x178623f85e09033))) (q (q (w 0x1da05ac2870169 0x4c31f407787ce 0x228624288a08c7f 0xd0245bc483116d) (w 0xaf42e1434187ce 0x211e18088468b87 0x16b2295c3e70a55 0xaf449e45ad87ce)) (q (w 0xe0624083809177 0x20021dbc00b076d 0xb4c25c48018e66 0x22e624188b88973) (w 0x1f603e800500fd 0x1fe06580070199 0x116c22e8051062d 0x3360b0863e8197))))) (q (q (q (q (w 0x249a31fc3e70fc9 0x11f441b47e5842e 0x21b623e886c906f 0x1282467c61111d5) (w 0xbc246ec7c70982 0x1f2e36084050f96 0x109e01284271139 0xc5a2e4c2770b91)) (q (w 0x1064065489d863e 0x23ae20a82d185a2 0x23b62168831088d 0xaca47ac13b0a4d) (w 0x1b3c2e54927837a 0x1be61f386f8927b 0x10f24a0c3d10a05 0x121c391443d8a3a))) (q (q (w 0x1174191847a890f 0x3c009856c8a3b 0x10ca2b6c6910012 0xc3c3bf443391fa) (w 0xc3c228477f861a 0x250e05380f291fb 0x98a4a2c32f00c1 0x1341314947814e)) (q (w 0x25261ec8778809b 0x52a4a5c00701e5 0x1054004800f0026 0x15041ab865c929b) (w 0x161440a869e929f 0x1694355867d0cb6 0x16241e8868092a3 0x99402780f292a7)))) (q (q (q (w 0x1c642fe49559146 0x10224abc46508ce 0xb14420495982e2 0x140a420c2bf0576) (w 0x1d40ec495b84f6 0x117c278846092bb 0x257e46a852689e3 0x2586117828d11d1)) (q (w 0x118a4b1c8210945 0x12043ac49658902 0x7a446a47598d92 0x14740dd845c92cf) (w 0x25ae0f4852692d3 0x141e1e4850709d5 0x25b62d380430b45 0x25324b7c4830e45))) (q (q (w 0x25ce1228971847e 0x157400780130a95 0x23522a5c55d0012 0x23561ab8807083e) (w 0x51a4bac1931145 0x15f24bbc0130012 0x38c2c1497981c6 0x25ee12a82570322)) (q (w 0x25e2228c19108a1 0xc3c3d9497981da 0x13d614284f492fb 0x1e0600587810fa9) (w 0x15623eac4d30d31 0x17a05fc0c3017e 0x30e089810d0082 0x25fe07380ed0ad5))))))))) (q (q (q (q (q (q (q (q (w 0x2fc2a780c10be5 0x17c4403852c817f 0x17f442785f08183 0x239e00988e69303) (w 0x260e008801501f1 0xaa2489c19b1225 0x9040644985823e 0x72a4c3c00d000a)) (q (w 0x1354337498980e2 0x105c271498b899e 0xc3c34a498d8836 0xb6619c833705b2) (w 0x1ad63b486b50c59 0x1ed23b4c18103f9 0x199c2bd83d90c72 0x3410c498f8766))) (q (q (w 0x2540c181fc9323 0x7dc15941838132 0xb1c40049938276 0xe82163c2bf057a) (w 0x7e415949958152 0x266626785f2932f 0x266e0f881f50b79 0x5ae25484ad02d5)) (q (w 0x19a2254c0ef0dd9 0x2676269898b080a 0x1e120d1c1a303a9 0x1fe21aac43906aa) (w 0x140221cc66304e2 0x5bc414450181d6 0x20a624084050ff3 0x188a4cfc9850ab1)))) (q (q (q (w 0x18340c6859b0872 0x268639f866c8873 0x235c22e84a70ead 0x9c42f986d5133a) (w 0x1d5e33584810c46 0x9c43b6c76d0cc5 0x17cc311866f041a 0xf941af83fc9347)) (q (w 0x268e4d1859a934b 0xf540e847578eae 0x1ed44d3c3fd07f2 0x119c33649a99036) (w 0xadc25084a709d2 0x1126224862304e2 0x15ea4d5c1211165 0x11324d6c5371352))) (q (q (w 0x100433189af861e 0x119c3a584670942 0x9c44b786510cda 0x268c3ab86230892) (w 0x26b221cc60d0872 0x199c08a81210236 0x112608f85590c72 0x1d2e25287c706e9)) (q (w 0x1d5e276844b0795 0x16f24d1c4d30cd1 0x26b60f981ef047e 0xacc3c382950b79) (w 0x141c1e8857b026a 0x1b540c689ad1142 0x17cc07689a304b2 0x4d44d682b28f0f))))) (q (q (q (q (w 0x9ac13b857b0daa 0x1e1e2cd86630f0e 0x18320d5c1ab1141 0x17ca21cc4390f0e) (w 0x10e621c87879316 0x9624d1c2470da9 0x95a4d6c1d3031a 0x9dc4a049b184ee)) (q (w 0x10e4103876c9367 0x166c306862304e2 0x26de1ad87b4936b 0x16f24dcc2450da9) (w 0xacc0f981ef044e 0x26ec135876c9377 0x10e4103860d026a 0x15ea4dac59b136a))) (q (q (w 0x81c30689b5107e 0x16f221cc59b0872 0xfe24dac29b053a 0xaa431149bb8f6a) (w 0x1b524dfc26b137b 0x270e27b89c1895e 0x271e21c89c58ce6 0x258a4e4c9210da9)) (q (w 0x198c4e484ef01da 0x18344df89c7079e 0x258e2cd84390ce6 0x26d64da881f0b79) (w 0x1e1a4dfc0f707ed 0x4ac1cb49c992c6 0x8b4086811109f6 0x3405680a502b6)))) (q (q (q (w 0xe5a10dc2210436 0x434088812b0382 0x22c400680ad014a 0x13dc27c8499034e) (w 0x9ac137857b0436 0x19cc30689c9137a 0x19ba052c6230872 0x1834103820d12c6)) (q (w 0x267c2cd41118be6 0x69c13589c4834f 0x262c21c80a50c46 0x1db42cd40a58be6) (w 0x9bc1ed857a834f 0x4440528623034e 0x29621c86730c1a 0x4460f881f51369))) (q (q (w 0x19a44d6842509c5 0x134c38884af0e3e 0x83433782070daa 0x83433781110be6) (w 0x46c2bd83db0be6 0x112427e866301da 0x47c2ac81210a6e 0x29421c86730c1a)) (q (w 0x3b412b86230b36 0x446306859b0cc6 0x271a0d3c1d107fd 0x15ec1ed811104d6) (w 0x294311859b0236 0x17cc4c584390ce6 0xfec1de81d0814b 0x7b4155411187f2)))))) (q (q (q (q (q (w 0x88625784f68437 0xa5c12bc2450b79 0x19cc36a83978526 0x1e1a27dc0a50872) (w 0x19cc36a84fb0442 0x14a427f44fb8872 0xfb433784af093e 0x16f40f782b31332)) (q (w 0x9142e78367047e 0xf6c2bd8663072e 0x29421c86730c1a 0x29627d83cf0daa) (w 0x9521cbc1e70fe1 0x13ee0e384398472 0x1142337c3970cd9 0x11463358467061e))) (q (q (w 0x74416a83d907fd 0x235c43384b1087e 0xf0c31c8667133a 0x17cc26986691316) (w 0x198c328866d08a2 0x14dc2bd84fd07ca 0x48408d84490ab2 0x188c3378115023e)) (q (w 0x175c33986d50b36 0x19b2228c0a50c1a 0x1194456466f83ce 0x10e621c81cc8edb) (w 0x77c0f1820904a9 0x16ec33286370cda 0x10e4035806d09f6 0x17cc30680a50bae)))) (q (q (q (w 0x96c074850084ab 0x10e611c81650a0a 0x199431b81cd02ce 0x9d42f985d70b76) (w 0x82411d416784e6 0x19b412381e3017e 0x16ec3328637038e 0x18dc21c40bf8be6)) (q (w 0x2fc03685bb0cca 0x9cc0b3806b00da 0x175c2f9825504ea 0x11443068673014a) (w 0xb5421f886680d7 0x235c23e84b10646 0x19ac269899d0cd2 0x199c035818d0322))) (q (q (w 0x175c2f9860d0c72 0x17cc36a898b014a 0x1df41fe406b8b36 0x1b61ea83d901ee) (w 0xfec1fe83d90ef9 0x175c33782a6817f 0x19aa0b3c623014a 0x172c2008405115a)) (q (w 0x2484110846507ba 0x134c4c58669095e 0x1b54137857b04d6 0x17cc306862302ce) (w 0x59e03580a50bae 0x25ca0e3c4d30be5 0x1db44904209852e 0x1c7c104c4010412))))) (q (q (q (q (w 0x644462423b8cd6 0x1834035838b0cd6 0xe2c11d80a50bae 0x1ac0b381c70cd2) (w 0x1b5430680a50bae 0xb9211dc5f31316 0x11e438f849f02b6 0x9ce25a84f684ab)) (q (w 0x19ac196820904a9 0xe2c25789210442 0x9ac05285d70c1a 0x1b540b3806b0476) (w 0x17cc4c581c70cd2 0x296032875e80d7 0x117a0b3c4050865 0x2432104c1af0376))) (q (q (w 0x8ee0ad84bb0452 0xfe212ac51703a1 0x10840e542758efa 0x10ce1b186f08717) (w 0x166a088c1370221 0x67c41d44398236 0x9a40d882a288a3 0x101419141b184c6)) (q (w 0x11c6238845e8547 0x12ee26a84cd0c01 0x257227dc27b0af1 0x127446b45018342) (w 0x66c23845058936 0x16ee220843088e3 0x183626a84d10bf5 0x18de0c981f103a9)))) (q (q (q (w 0x25da332c8ab0b21 0x17fa0b0c161001e 0x12bc2e5466f8d96 0x4c00780f28ebf) (w 0x1e1e0bc88548edb 0x98241dc1e70ec5 0x1a3c473404d809a 0x210e146884290cf)) (q (w 0x23e2455c8790b49 0x134c32b48c58552 0x9ec35548e78be2 0x11c079495d8b0a) (w 0x3340b0826892c7 0x1ae4365853e92e7 0x5843b6826892ef 0x266639c86828edb))) (q (q (w 0x150a4cec4d50ae1 0x1d742be499f898e 0x15c42648588935b 0xafc15c842a936b) (w 0x12a607884a8937b 0x11724a5c0051295 0x3343b649c58336 0x9940d981088edb)) (q (w 0xa2c48e49c78516 0xa241468972923b 0x272611680cc92e7 0x272e002800701f1) (w 0x17c24e6c0ed0bd1 0x16c08549cf89aa 0x274e018809c93a3 0x4324eac0b90215))))))) (q (q (q (q (q (q (w 0x224a4ebc0b70536 0x133c2e9489389fa 0x119c32d45d389a6 0x71c33449d98cb2) (w 0x4c29041c78c1a 0x233a4edc00f0012 0x1a624eec29d0536 0xeb61d68669099a)) (q (w 0x277e2d484c50b41 0x19d42df863b0581 0x128405886e28583 0xb9425045bf893e) (w 0x134c314463b893e 0x244e27e89128ceb 0x98a33ac6750bd5 0x2786252874b015e))) (q (q (w 0x18a24f1c2c910d9 0x1f424f2c631098a 0x6bc0b047d18322 0x4c267851493cf) (w 0x2643f8009001e 0x27a62d384cf0b21 0x27ae26784cb0bf5 0x1f564f587d50c01)) (q (w 0x14b418787d90bfd 0x4c3a549ed8bfa 0xa4c4a649ef819a 0x13242b649f1852e) (w 0x15b611e82431152 0x27ce34084c90be9 0x27d60ad82931219 0x1d2a4b5c96b0b49)))) (q (q (q (w 0x8dc25049f7819a 0x64434f42298452 0x132435842378c2e 0x1c42c946b18c0a) (w 0x22f430b49f98c16 0x196c0f48534917b 0x174e2e9859093f7 0x27f62f484c90c35)) (q (w 0x13f444982d102c1 0x126413442d1929a 0x25fc39d42698a3a 0x16742d185930ad6) (w 0x56c25b890c93ff 0x265e14089969403 0x280e131850f01e5 0x1aa62ff84c90d51))) (q (q (w 0x28162a784d30abd 0x4e009894d13ed 0x20aa2e8c1610ba1 0x198a4fbc877036a) (w 0x15ea503c681098e 0x1982504c589098e 0x27642764a0b93b2 0xe2405d4a0d8cc2)) (q (w 0x1c7a507c109021e 0xc5c2304a11819a 0x284e0d9805d0382 0x15e2098c1311021) (w 0x131434c48118e76 0x132c35646998986 0x1ea442486c4942b 0x1ea620e82e70666))))) (q (q (q (q (w 0x1a6634c8a150d35 0x1a9c34dc4cb0d2d 0x285e17383a4942b 0xce22b7c2970add) (w 0x15fc4ed441f883e 0x2866281867c93b7 0x286e34b84d10cd9 0x28762c084d10af5)) (q (w 0x287e33c84c50d01 0xea510c4c50d45 0xee0498099060a 0x2512049c3670b9d) (w 0x71435a49458382 0x21de23e88768d6b 0x15b248ec0f11239 0x11f44fb456d848e))) (q (q (w 0x277614789dc93ef 0x251a3e5c47d0f95 0xf4c35949478152 0x12fe16684be8d67) (w 0x1b82207c40f0879 0x50c0b5443d8a52 0x5ae09589a88287 0x1ae20f2c12103c9)) (q (w 0xf9403645298242 0x1b861f387a880db 0x1aca280c4810a01 0xc0425f46b3896a) (w 0x50e20981428603 0x1742209c1b502c1 0xb5c18544bf819a 0x1ea64cf85368ba3)))) (q (q (q (w 0x127a4cfc1e911ed 0x13342d349a9857a 0x8dc0f4853c9447 0x204c1e24a258322) (w 0x11fc18b43c587fa 0x162a409c4f108ba 0x4742924a2781ce 0x1ee63dc85489453)) (q (w 0x28a2515c7b507f9 0x234a514c7b9022e 0x6fc28e4a2d86ae 0x68442088f08a3b) (w 0x120422e48418902 0x1c1e14a8706945f 0x752518c11d0a85 0x120c3704a33832e))) (q (q (w 0x7443bc851e8dc3 0x233228fc3610e2e 0x20bc16a48cd85ae 0x28d63678800905f) (w 0x83c2888001027d 0x22b2000c141029a 0x5dc000840d0822 0x9640e681ad0446)) (q (w 0x3b40c886d90fa2 0x53636d85a28283 0x1ee42b581230a4d 0x213432f41239452) (w 0x1a8c2d485430d02 0x506038814082ef 0x6b6468896b0391 0xfec159858d09f1)))))) (q (q (q (q (q (w 0x582107c3db0532 0x1cc0d1440d8326 0x10461b684a28347 0x222a179c2f905e5) (w 0xcfc18b458d845a 0x83e09a820e8db7 0x75c0ec81810819 0x1ee635a81ca881b)) (q (w 0xd3a208c4b50821 0x1f3415b44b58096 0x222e1d8898c8fa3 0xe72198c4770661) (w 0xd9223bc2bd0572 0x52c45b48ad8602 0x1b1e17386c710e2 0xb5245bc36d1031))) (q (q (w 0xec41d786910c9a 0x28de1d884769453 0x1b3c40085e70ba9 0x28e623387dc8bab) (w 0x182171c2e3073d 0x80c250439f8372 0x256c30e42038f46 0x28ee2b986150c2e)) (q (w 0x28f625782af0441 0x100a51fc6bd0a45 0x20643f044038ef2 0xec44c6837f070e) (w 0x290e17c839c9483 0x1a36346864705a9 0xafc15e80151161 0x291e13582a6948b)))) (q (q (q (w 0x2f2524c49b11ad 0x1a0a525c0df0462 0x29363528661114e 0x19ea513ca270d05) (w 0x21342a24a199432 0x187440a8572949f 0x2946307860b0c2a 0x294e00f801b0749)) (q (w 0x18ca513ca271499 0x15d4312862b1366 0x229c2c14a4d8c5a 0x15ac4d985a494ab) (w 0x15ca4d9c59d0b46 0x183c30586150f6e 0x29664bf88a694af 0x296e090811b0a49))) (q (q (w 0x195a52ec0670a89 0x1f9a32fc65f098a 0xab43124a5f86ce 0x18841388a0c94c3) (w 0x17f426486a294c7 0x146628c850294cb 0x299e526862710f5 0x29a62ce811b0af9)) (q (w 0x15d42a981170b29 0x29b608f854694d7 0x187a28cc5190edd 0x24c3ed4a6f823e) (w 0xcb436783e08127 0x141a538c837080a 0x168c103c97b040e 0x25ee138897f14b2))))) (q (q (q (q (w 0x299239dc9790e75 0x100451a4a5994b2 0x29d626985f494e7 0x297c417c733105d) (w 0x29e648b831294ef 0x140c532497b92f6 0x25f45324a7b8d52 0x1f244174a7d8e2a)) (q (w 0xf3c53e86fc94ff 0xd8c1fe4a8193e6 0x2a161f187ee9507 0x2a1e0af841511b9) (w 0x1b5a544c1e902d1 0x138a545ca81150a 0xf541ec898d05d6 0x1b9c08a80be85d7))) (q (q (w 0x204432c4a8d8606 0x299c4bd8a629023 0xf8c1e7892514e2 0x10ac242885a92f7) (w 0x20bc21f82e1092e 0xf541ec82eb10f6 0x2a2c1f1898d12f6 0x1a5426985fc92f7)) (q (w 0x2a605486e294c7 0xf8c1d0c3a1094a 0x263454684e28dc7 0x208440147978f2e) (w 0x20861e7892512fe 0x21ec1f183cf0f2d 0x297c1a44797931a 0x1e5c2ca879907c6)))) (q (q (q (w 0x2a2c4bd83cf1042 0x1e5c13886748f2f 0x26343c1427192f6 0xb8424b885a8f07) (w 0x81c1894797887e 0x25fc1f183cf122e 0x9dc52a42079366 0x29c44bf82071022)) (q (w 0xf8c48b8313079e 0xbac3cb882e840f 0x1e5e1ea83d910f6 0x26341f18917040e) (w 0x108c24f42079516 0x24a42d2479989c6 0x128411f87de9023 0x1f9c4704929893e))) (q (q (w 0xf3c15b86e306ce 0x2fa371c20704a6 0x2494181897b826a 0xf8c4c687e109c6) (w 0x2a2c10388209367 0x284c14a8a0e9043 0x32400289cb0a36 0x91c1ce8373092e)) (q (w 0x21ec1fe82f90dbe 0x26cc2598821026a 0x263412983e30dc6 0x81e1038a8b04e2) (w 0x17fa138c7e70b31 0x14b234bc69709a6 0x26343cb46df89a6 0xe72371c3e3122e)))))))) (q (q (q (q (q (q (q (w 0xf8c1bf83870f32 0x19ec39d89fe870f 0x245c2be8a710626 0x2a2c10382530dc6) (w 0x29d433c46e387c6 0x81e10386e30e77 0x81c1e78a71144d 0x1e5e3f385aa8dc7)) (q (w 0x1e6642d84851045 0x20bc3cbc3670f2d 0xf3c37183d507b2 0xf8c371c2070d06) (w 0x2494049858a9043 0x2084049c683079e 0x7b446a4823840e 0x272e09988d58a8a))) (q (q (w 0x272c1fe81d111a9 0x1a4c41183d50b56 0x1a7435586330cc2 0x20861f182071042) (w 0xff417c87970739 0xf3c049813510f6 0x208410386830d26 0x1a22049c3e30dc6)) (q (w 0x46c53642078ece 0x1bf452c89f28d13 0x24c1d883cf14e2 0x1ccc3ef8a868d27) (w 0x1a4c36b46e382be 0x94c1d886e31292 0x1a40b440938126 0x1b8e08f86e68d27)))) (q (q (q (w 0x27ca138c2710ca5 0x25fc1e4473394fa 0x1f7e51086948f2f 0x25e43ef88a7143d) (w 0x1ccc13847df93be 0x197a138c82f06ce 0x4dc1fe465f8fbe 0x9c432f473386c6)) (q (w 0xf6c1e983d7079e 0x105c42a42718126 0x37a20bc41502b2 0x9c2062c0b3018a) (w 0x29dc021427187c6 0x20dc202832d105a 0xaa2021c093079e 0x10c36b465f8e56))) (q (q (w 0x26b2021c3e304e2 0x24c021862507b6 0x9c617c86c08087 0x1bde12986f70de1) (w 0xbe41ce83670f2d 0x24c1e786f707fa 0x24c1ed8043022a 0x74409385388def)) (q (w 0xf4c1ed83fd0afa 0x45437b86770c4a 0x10e1f180930086 0x20dc20284ef0b7d) (w 0x203c06a82028def 0x10fc18188bf056e 0x12bc271898d0de2 0x1f7e04980430407))))) (q (q (q (q (w 0x1e5c410c9ad0c49 0x1bc4181880f022a 0x12bc271898d079e 0x1fbc1a483db06ce) (w 0x10c25784e30fbe 0x2a437440438126 0xf8c02140a98732 0xe8441782b68087)) (q (w 0xe8608c80168733 0x20c41d280211169 0x1ba623e840505c2 0x1b5a3cbc13b1505) (w 0x2a0404982530dee 0xe7405483a28def 0x10fc21182d506fe 0x15bc49082b7065a))) (q (q (w 0x24a411f894d13e2 0x12bc4c684e30f46 0x24c12980430dee 0x24e1d786f08087) (w 0x127a054c6cd0c59 0xadc53188e70f7a 0x10c1d886f68747 0x1b361f18a368087)) (q (w 0x229c32242c7858e 0x94c52280428def 0x1f7e3db85948087 0x208e310862b0aea) (w 0x16aa46aca3b0c0d 0x162c494c6a50f6e 0x4942b549ad8cc2 0x49653586890a92)))) (q (q (q (w 0x24a227dc4fb0cc1 0x29ec358468984f6 0x7ac0a187b09253 0x9e4156830f0e86) (w 0x1a242c585890b06 0x208c494895d09f6 0x50e36b841d079e 0x16ac2d1895b0b49)) (q (w 0x50c41189b50236 0x1d342c94143879e 0x9e61bf880c83d7 0x29c436b458b87c6) (w 0x7220a1c1430d13 0x16723d8c8d10d6a 0xf3c50c480d8236 0x1894341857d04f6))) (q (q (w 0x203443c48238286 0xcb41908719080e 0x29c42c5867d07c2 0x15f4312827b1046) (w 0x10c0a186830c1e 0x10a451a4143924a 0xf8c1bf83a9073a 0x1f242ed88008853)) (q (w 0x299435486fd061e 0x13fc21483cf0d62 0xb023e4c6d707c6 0x10ec50c827d06aa) (w 0x1d0c18e84ad0956 0x19f420383e108ce 0x24941e789170852 0x1a0c340867b0afa)))))) (q (q (q (q (q (w 0x9ac4c9427d87c6 0x1e141ab8a190a72 0x19e433e8489086e 0x1a0c340867b04fa) (w 0xf3c27f87c90ca6 0x50e344814307c6 0x15ca13ec7ad0361 0x7ae307861d03d6)) (q (w 0xb062bc874d0b31 0xc3c2c1874d0b45 0x13b2160c3c70582 0xc7631089d909f6) (w 0x160c2c288f70a49 0xf1e426853086ab 0x205c31585950c5a 0x26b435a831d06aa))) (q (q (w 0x166427d8984863b 0x1612214c6210aae 0x165221bc7390d96 0x10dc2ba862b102a) (w 0xc7409b89ad0852 0x24941e78917080e 0x19f218ec11507c6 0x15f4312867b12b6)) (q (w 0xf3c18e84298d06 0xd9c13e88d4863b 0x1e0c24d84b31006 0xc7421488030762) (w 0x50c4928043079e 0x26341c387c484fb 0x2134297431d8762 0x182c30a86170b26)))) (q (q (q (w 0x8941ac840e870f 0x1d5c273876f091a 0x7240e5818f02ca 0x17c44fd853501ca) (w 0x19644ec865b0b32 0x59646885b90af2 0x63e34f88150b49 0x6b4496818d0bc9)) (q (w 0x229c3db836701c2 0xd9c16041ad8582 0xd5c40382d7073a 0x63c0d6853d0b46) (w 0x14940f48354831f 0xe1c0b2818f0b0a 0x59620e84d7135a 0x19ec33e899f0a71))) (q (q (w 0x101c0b286530d06 0x4ec1d883e3122e 0x293c2d541658272 0xb0433086a50d56) (w 0x19ec3a1867c831f 0x129c1b3818f0d06 0x4ec0b287831006 0xf3c18e891f04fa)) (q (w 0xec41f189250086 0x1a4c2f541658286 0x22aa0c7c5310c52 0x6c20d6c74d04f6) (w 0x18720d8c1a501e6 0x183c2b98607035a 0x101c08a80430362 0x146c0a341ad924a))))) (q (q (q (q (w 0x6b40f581a50336 0x125c22d84610902 0xcb43c184b30936 0xdcc2f383e1123e) (w 0x29c4401858b06ce 0x50c1d8898d02ca 0x50e021892507c6 0x1fda0b2c9951259)) (q (w 0x5c444141ad88a2 0x3bc0a3872e8363 0x1b743a341eb81e2 0xf644a4882e844b) (w 0x1f8a13ec3e307aa 0x185c3b3836714e6 0xf3c30586150c3a 0xc763f48a0c8583))) (q (q (w 0x1a7c1e486bf08d1 0x171434386a30c56 0xc7435887670c86 0x105424e887b05ee) (w 0x245a17bc367079e 0x24cc3b7431d87c6 0x196432d81e70d96 0x9f21aac6610c42)) (q (w 0xd5213ec41505ee 0xbde1f186551292 0x99435a88d110e5 0xd5608080fb0266) (w 0xd541fe830310b5 0xb8413e831d0626 0x81c1f1894910f6 0xc741e7831305ee)))) (q (q (q (w 0xf5413e880106ce 0x9f63d88312840f 0x50c02182070581 0x10fc1708798840f) (w 0x20bc4c6849710f6 0xf541ec83b105d6 0x5bc2dd42c187c6 0x51c13042eb890a)) (q (w 0x6b417bc6dd01de 0x12143fc41ad88a2 0xbde07882f6863b 0x81a1aac91d001d) (w 0x27ca103c1430582 0x81e0a182070582 0x1d140cc856d049d 0xa0c17b822504ca))) (q (q (w 0xff439e81fe85ef 0xf541f18949076e 0x1a421acc18107b2 0xd642fc83878992) (w 0xa0c15982f705da 0xf8c09a891713fa 0xb0410381430086 0x134c2f442078286)) (q (w 0x1f741d142f78c26 0x298c472869708ce 0x81c39d83cf040e 0x81c1f18214840f) (w 0x76c13588f086b3 0x252437443a38552 0x11f420284170baa 0xd6410386d707c6))))))) (q (q (q (q (q (q (w 0x10c17b43b78286 0x24b21f0c1430582 0x225413184591492 0x40407d812f04ca) (w 0x4061f184ff0762 0x14a429d81690a59 0x23442e988e7031e 0x40405f81d10d6a)) (q (w 0xec44c683d507c6 0xf841ac83130582 0x4060a18207076e 0x6bc230893704c1) (w 0x26cc0ff83170376 0x91441e82b3017e 0xd640808283026a 0xf541f1820707c2))) (q (q (w 0x26340a182c107b2 0x1852080c3b70762 0x183c1e783990f7a 0x24c1e983d707c6) (w 0x1d4404b41438c22 0x24844c38a53128a 0xabc12580c9027a 0x203c1b9811501aa)) (q (w 0x22fc18483030692 0x12bc437844309c6 0x1bc41f1860713fa 0x50c1ed86110126) (w 0x25e02181010c16 0x186c30b88bd0f29 0xc4c021860b0a5e 0x15bc4b84169842a)))) (q (q (q (w 0x5a425788cb0886 0x8543cb86e90c26 0x1bc40498143012e 0x182c308810107c6) (w 0xbec37440438086 0x15d43db862a812f 0x1a043b386a28287 0x24c41783670992)) (q (w 0xf4c1eb83cf070e 0x5a608083e30dfa 0x17f4187809314fd 0xf3c0b485f50bf2) (w 0x4041e983d707c6 0xb52049c6d70dfa 0xf5c20c8917012e 0x101441b882d07c6))) (q (q (w 0x24c36b80978202 0x15fc08d859e8127 0x15ac093852682d3 0xe8c156412794b6) (w 0xa1439e890c831f 0x80e1d8820283ff 0x24a103c94d1421 0x80e1f181010406)) (q (w 0x32422a894b04cd 0x203c06a82af1242 0xc0c45f83730a0a 0xec437884e30692) (w 0x105404b84af0086 0x40404982031196 0x32445f409787c6 0x228c1f186f11296))))) (q (q (q (q (w 0x8fc12384131066 0xcb442b84e30f46 0x25c14284f50e16 0x40404984af0086) (w 0xab2021c10107b6 0x13242d840938236 0x19340058011002a 0xaf4163849f095e)) (q (w 0x24ea021c043057e 0x25e02187db04f2 0x40626484cf0d59 0x40430084c30c05) (w 0x21ec4a488488407 0x9e60ea831284cf 0x202a157c2bf1351 0x27ba160c30f07a2))) (q (q (w 0xc2a163c5cb0966 0x5d21a4c01f0032 0xb64335401d803a 0xf442e74175861e) (w 0xd66287815285b3 0xe1e0d0895512c9 0x58c225891b0d41 0xe660e4848f086a)) (q (w 0xe8e3ea878d1315 0xede1f38a530d8d 0x161a1f0c2470201 0x48408d854102d6) (w 0x1a9c27e864b0d96 0x18bc3ea84850bc6 0x101e2d3868f07c2 0xe8c2a0894f0eb5)))) (q (q (q (w 0x105639682a8881f 0x10540c9864b031d 0x241f0862f080e 0x4bc34781010492) (w 0x105e08081150482 0x10a62f186cb0d4d 0x4541f0862f082e 0x109c03981d8882f)) (q (w 0xc4c1ce8515033e 0x1b2c1bf836b082a 0x22b435382d510f6 0x1e3c42c83010f02) (w 0x13941f183f907fa 0xee41d1864b0d1e 0x18bc20381011316 0x1bc2203c41707c2))) (q (q (w 0xf8c1fc83fd108e 0x1abc20ac64b0d1e 0x4041dc8417080e 0x245c3ea44079316) (w 0x161c1f1816a882f 0x27a4090811b0a82 0x1a3c1f0862f080e 0x105a1f0c98b0c96)) (q (w 0x10a4203c98b07c6 0x27a41f08565023e 0x10a6119824a882f 0xad401e806f09c1) (w 0xb5c1e483cb0672 0x3241ce80e5013e 0xf3c3c0837f0cfe 0xdec28f83f90b0e)))))) (q (q (q (q (q (w 0xb541f1813b0a2e 0x171c324864b0d1e 0xe8c32e84d51316 0x27a420b862f07c2) (w 0x1504180836106a6 0x2264429403d8202 0x8fc004406f8f76 0x1a3c03789270013)) (q (w 0x1be080824507c2 0x1a3c03781f90011 0x18bc2a08101048a 0x105c317803d0276) (w 0x4ec31740098a82 0x262c0048415082e 0x262c08083b10a82 0x103c1cc89888013))) (q (q (w 0xb5c20385e303d2 0x19c1ab8339066e 0x1f5435380090106 0x264f483a30cba) (w 0xf61ae8a4101ed 0xce2037c0090c01 0x22fc222409f80e2 0x7e61f38a168203)) (q (w 0xad61fc873101bd 0xc0609b87b507fd 0x1b6a1bdc27b10f1 0x25542784399863e) (w 0x101e1ab83388747 0xf9448c8451070d 0x6dc0de809c870f 0x103e1908316837b)))) (q (q (q (w 0xfe220ac9050439 0x18e220bc3db0266 0xcd4320443788ee 0xfdc1a98336866b) (w 0xf3607683cc8877 0xc3c45383cf0875 0x116c18f80ca8877 0x1fd417c842a8887)) (q (w 0x37443d83fe8857 0x37602c809d0062 0x20dc1e984ef0b95 0x112e20283e307ca) (w 0x217c421804f081d 0x3a22ac4fd0412 0x1d643b0822902de 0x21dc44983870096))) (q (q (w 0x6841f284fd080a 0xf8c4e78650870f 0x13f4151445987ca 0x118614684728547) (w 0x219a234c3cf0791 0x84c4ac4473899a 0x12a448c899b0a02 0x2214130883d11e2)) (q (w 0x1ac0d084810c72 0x7ac2f28408892f 0x68c0b681451232 0x266c2de88a103a6) (w 0x68424b82870516 0x5b6240863900d6 0x13c443b84210cd1 0x1d4015809a8347))))) (q (q (q (q (w 0x156408b859a83d7 0x188a210c57b0486 0x22042de44398872 0x27404c802f0092) (w 0x8fc338404980aa 0xacc1418420892f 0x265c24b85bd03f6 0x10e40fdc11500d6)) (q (w 0x42404380de8507 0x1dac48340878292 0xa3c2de867308ce 0x45431c8087050e) (w 0xa0c2bd806b0cda 0xfa44e887b4810f 0x19ac18780868843 0x198c27e808102da))) (q (q (w 0x156437680b3138e 0xa0c2bd8115023e 0x1ac311859b0892 0x266c4e9408783f6) (w 0x42c143887b07d6 0x42633386390212 0x41c018814901bd 0x5ec0eb414990f6)) (q (w 0x52405a85bd1336 0x1ac4e384fd0212 0x18e43338421010e 0x2cc224845907ca) (w 0x166c08f85590dda 0xa0c2bd81fb0c46 0x291c08640b5822a 0x37a0b6c0b30293)))) (q (q (q (w 0x21ec0838031128e 0x2cc210806b02da 0x15ec08f85590dda 0x18e433381150506) (w 0x2d42eb866d03ce 0x7ec311859b0892 0x42c1f5818282db 0x108404380b502da)) (q (w 0x18e437680b3138e 0x15ec03581150cce 0x11241f284590506 0x188c2cd811f0ab2) (w 0x1da4024408783f6 0x454085810907d6 0x247402a811f0ab2 0x112403582830af6))) (q (w 0x2d60fd86230b36 0x16f402481f50ed1 0x2d405c80b703a2 0x199c31c8087123a) (w 0xa0c2bd806b022a 0x188c2cd811f0ab2 0x4983f6 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,14499438098204019736582),(4,16241279031),(7,1026919682631073931),(9,8966144558197707735208),(11,657604719695413264),(14,126455112851599),(29,435805674616520401644369838214),(30,75264044981722006857310402),(33,133605495595214),(36,7895900097613889454113),(38,8633923006042299809964),(53,14362820694),(54,75264044981717607803781277),(55,1982578),(59,7933036814230610911367),(62,113261375783055),(63,14362542231),(73,35737349382173),(75,569519521608697314683253227714),(79,360331405596942367),(82,508932599234945041),(84,864776897878794299),(95,75264044986221757186965661),(96,7600707120699839791135),(97,544755279439118145865691332752),(98,65289927079803932852248712),(101,8781713157805590560972),(102,1026919683100868776),(110,4624904431328319859288499066970257),(122,12483526811),(123,1026937277300465858),(128,8597218688323166732438),(136,8412715217688131215505),(145,85772108693537),(146,105563586494497),(147,85771571175457),(152,106114483200145),(159,10847144912192706764806),(160,2312459644815663563120083932143647),(161,579413972580698003049355411487),(162,873790146729820294),(163,873792345753075846),(164,66496823744058005490507824),(165,124804368777350),(166,8633913991687494156302),(167,873791246241448070),(168,873793445264703622),(169,873797843311214726),(176,1026919682631098536),(178,8191327264458147258520),(179,601710798849972047855851192454),(180,125904550895649),(181,8412715203391997026449),(185,95668787273862),(186,579425459515802144929881874446),(187,9150639016132104618097),(190,936862535504150670),(199,71938244446040384195797024),(202,571997214079711165617330774162),(209,584378730830718133354353049639),(211,68916889258320375925964945),(212,1053937981860438154),(213,4827792911429812183138106617438374),(214,73449401725068867697614982),(216,8781690607368437637255),(222,7674696810111240904840),(227,1884374),(232,1026937277300359313),(242,292766964282286097),(245,62870636662092568835793031),(252,1040450275608486038),(253,963876432860856353),(255,76473708774692820130160792),(256,105564995960976),(257,2031858),(259,76473745663674068514472104),(260,1071985917487882413),(261,8154415755863763951803),(263,1139539363484934301),(266,15772401839),(268,102266662445202),(269,508942496047562769),(270,1089974476467503274),(271,117112015798416),(272,1139547611231649980),(274,601709588411321238805166506118),(276,133605830926517),(277,116560246309013),(282,121508719665298),(283,1053944574902657067),(285,1139547610627350707),(295,9150454358654194024600),(298,564567761267056822700561637521),(299,9187442425142567075926),(302,9298212923638247186507),(307,599232802892922016125312057501),(308,5111773884190496033385944318296218),(310,35738087759904),(312,8966176093294126833865),(313,1139544311153205436),(314,75264044986228354928099488),(316,1071953479747092526),(318,927847088032710698),(321,963850040621932573),(328,869298643206905910),(337,8966176092743834116266),(338,95667175825457),(343,16376553667),(346,549710666078516559728883187848),(347,15705358563),(352,4612167953620597694493),(355,616567590220394194411441193128),(360,71032620078056829302931594),(364,562999986703786013),(369,67103352950441143818174599),(370,116010960453811),(372,91812442529806),(373,1121523314097250473),(375,4665484109443757495728421985124487),(376,963883583378350214),(377,1035942827086372998),(378,1035945575865442438),(379,15436562490),(381,1094503917571219657),(384,68916889222287180860432529),(387,9298253517067185127626),(393,1425454),(395,113263389532298),(396,128656552321162),(397,128656686538890),(398,1121523315976298665),(401,1071985919098724522),(408,623992510077783368224073941132),(409,125908511481958),(410,69520429339965118017568847),(416,8818516562964272242848),(420,8560262142083443318919),(421,941344690761965702),(426,8412557569709195894923),(428,58639839069353877831827590),(437,999917329071677587),(439,118211393167510),(442,117661972979858),(443,133055135768722),(444,133055269986450),(445,4612194960922563051549),(446,119311374639250),(448,1062978716488294539),(449,1026942225639678146),(450,133605831155925),(451,73450914551760239067619503),(453,472934588944343054),(459,4612194960923368480800),(460,114912589373578),(463,918831641232777354),(464,44131105699797611298676765),(465,73148720008337135053914268),(470,16242229462),(475,69823436044572409724002442),(482,74961592134360418762358936),(483,475412500584538248063121621023),(486,409872651033993247),(495,9335079443521531822237),(496,133051175551031),(513,76472970774310639885631648),(515,508950193299922958),(516,16242229475),(517,16242262243),(518,71939498824640145560748174),(519,121509860958346),(520,1139544310817661106),(521,1067478468093370536),(522,133053524959402),(523,1139532766012219537),(527,472934591092088846),(528,37887521394536332556034643677437657233),(531,15637995687),(532,134703060680856),(533,589329584920792352575486279874),(537,9335079443522135802001),(539,122060287795286),(541,67103352463986954932011022),(542,70730536080009972552138919),(545,8781713157805590585550),(546,128108541313192),(547,136355079848104),(548,8191318186330660544543),(549,76473524266718039134412994),(552,846779546028187787),(553,626471715514154437430172147892),(554,76473229064755917941514413),(556,1826894),(560,1139531665762640045),(564,121502142447642),(565,1925327),(568,8781708637711678005421),(569,1089970077414260823),(570,138554371817676),(571,122060287959235),(572,130307833036972),(573,138554371571884),(579,1695919),(581,1139540462862344379),(586,563013181447299101),(596,7896048723000072126550),(602,71939277558301698507194507),(604,1139547610359202005),(605,1982551),(607,76472970675220451356410024),(608,1135043461982617780),(641,563012083009683516),(642,1121529913650340019),(643,73448811145479500027363354),(644,8191277710015483584660),(645,80273610948638),(646,1035908187906162790),(647,103366643826827),(649,626464157735231702525732356240),(650,1089951383434608754),(651,999917878827925661),(652,58336574317521527745773648),(653,1121521664494239879),(654,76171108353383043224281258),(656,702641815480746012),(660,35737282273297),(661,8781623074816718921863),(677,810742502202212376),(695,1139544861915488429),(710,139102986346675),(711,136902151077918),(726,1089989871509561545),(728,80273610948662),(729,837749804301860922),(730,864771402066083904),(731,999917878492373195),(734,963869287847886934),(735,134156727894202),(736,80273610948698),(737,8523350641186648252554),(740,4612231017210392829981),(741,1099011914909532372),(743,414381199000559645),(744,8560262142083443261511),(749,1022385842474016842),(750,1121529913046376658),(752,8670969628123868012742),(755,1026942225236975816),(774,1884247),(795,8781492448434943303822),(797,1099011914909302964),(799,8966090515553747280019),(815,8486340029205837258784),(818,113253321924623),(823,35737752166432),(826,15436611648),(838,116561924391024),(843,1884272),(844,16644980966),(845,15435980912),(852,2031728),(856,16913465468),(857,1139544312092729548),(858,105562780344367),(859,508966136890007569),(860,35737282281489),(861,292766414593564689),(862,62126769307665),(864,1094503917638443206),(865,130857723322563),(866,74962182506742967994745030),(867,571995401502796126497476264070),(868,1058448728514674830),(869,62126769430560),(870,16711868611),(871,133605831188693),(872,16644882646),(873,74962182506741866738073768),(874,2031830),(875,2031846),(876,481917598943272974),(878,8965991420966902775942),(879,9664520208),(880,9150675058678522634447),(881,562985691508891673),(882,139104596893867),(883,68723839295520),(885,999913479975731353),(886,963850593868234838),(887,1040449725382910154),(888,1139536064882999490),(889,1135037412252590240),(890,1139531664957218976),(891,8633954479007049834522),(892,14430101679),(893,16980418780),(894,16644685902),(895,117658147283078),(896,12885614656),(897,14362869824),(898,1753118),(899,869290946961080477),(900,16913186940),(901,16980418748),(902,136353804664890),(903,16644751390),(904,1777817),(905,16643448862),(906,2031646),(907,122060220686486),(908,1062978718233223343),(909,136352327270455),(910,16644571200),(911,1139547611231699122),(912,1094504467595583658),(913,1949903),(914,517964540790104090),(915,1139547611231748312),(916,1134992872366907451),(917,8486340029205837258813),(920,121508115734677),(921,999917878022185105),(922,1071985917487980717),(923,138554371612844),(924,68723839074333),(925,1884250),(926,16644415640),(927,563012083009732650),(928,16644571309),(929,563013732679901276),(930,12550840474),(931,8633918497494601515146),(932,4612231017210325721117),(933,1094498968627724434),(935,12684107808),(937,121504424427628),(938,1071985919098314891),(939,37782879880570133077647386),(942,35738087587869),(943,9335174031210079502548),(944,1071960626908471438),(945,103908211294240),(946,1139544860908855483),(948,105564995961004),(950,8412557569709464420508),(951,563012083009585200),(952,1040449725315760270),(953,68916704772862492213305538),(954,7084252354570109820987),(955,9039931536143424225474),(956,1026940026482163906),(957,7084401006900703273116),(958,1121521666105114818),(959,589330792407513660247492878400),(961,1121530463070650568),(962,563012083009781840),(963,71939646596776407743185063),(964,977398780709625990),(965,9298280542513307254996),(966,15503909071),(967,122060287877280),(968,544997684231667760),(969,869297544030929050),(971,999917878022512785),(973,122060556279968),(974,1139547611231781084),(975,563009333156601885),(976,136903963369680),(977,136905573990569),(978,999920077314203793),(979,1071983718934585510),(980,136353804320784),(981,1121518367436062870),(983,544757697290793403921059741836),(984,927847086018650154),(985,414381198463688735),(986,1026940025743884441),(987,3948017612972643049501),(988,864770296446763022),(989,515043509127709532471063355532),(991,481935193411280922),(992,9187469458828180406342),(993,15973671119),(994,75264598424583762018476232),(995,133605831123122),(997,73450914556265487358607560),(998,15772401871),(999,869293696008462390),(1000,126459072725199),(1001,562999985160208413),(1003,8781650092566125297799),(1004,508950193568473105),(1005,569519521424225367597751271618),(1007,58032387359115173029216285),(1008,9187577553475574882504),(1009,4612194984015730270287),(1010,1099011912359174291),(1011,414381199000559647),(1013,130307027828941),(1014,111606604980306),(1015,15772475614),(1016,562985691509030944),(1017,1121527164602957993),(1021,564567761414666809035932057760),(1022,8929224049554385174726),(1023,4462655053787590042416666524139660),(1026,360331405865246737),(1027,360331405596811281),(1028,914281307998478367),(1031,76473745596116777448259744),(1032,128651249950750),(1033,73148720008358026915692682),(1034,4612167953620597465117),(1036,1040450275608510671),(1037,122059549286545),(1038,15503966415),(1039,1139544311153000629),(1040,864776896402382880),(1042,68916963040790872784912544),(1043,623996742166823858302160109778),(1044,9187573052624927580329),(1045,1094504467595583690),(1048,1071983720075436198),(1050,1135043461982617789),(1051,73450951463264434129584322),(1052,8523395679932774531207),(1053,851242456342454304),(1054,1058449279075721355),(1055,562982392370028573),(1056,9298217462428689891503),(1057,1139539910891774106),(1058,1058452027854921882),(1059,1089993170044461257),(1060,8929264585249633525961),(1061,950328246959071261),(1062,4169446095851568226321),(1063,481935193277063182),(1064,3948013103325701726225),(1066,8781695141208057561256),(1067,9187505488733838868674),(1069,574474002033427431583712329902),(1070,574474002033427431583712354478),(1071,1139539913106481325),(1072,1139547609687875765),(1073,9187505488733436240066),(1074,136903627743435),(1075,1089970077414260850),(1076,74055672631994578025996458),(1077,139104597278893),(1078,74962366992199753001402566),(1080,67103352950434546278785162),(1082,1058448728716075162),(1083,1094503917571096746),(1084,508942496047685664),(1085,1026942224498704541),(1086,68916963045294472143847581),(1087,98967590600758),(1091,4611978784841914384401),(1092,1094503917571219669),(1093,16711983319),(1094,1139544860908757149),(1095,589330189051575192122328989834),(1096,1094478076094881962),(1097,8670987650768647307402),(1099,8117414157133615882380),(1100,70427603630808318149271692),(1101,139102986313901),(1102,114912791191690),(1103,1121529913046163637),(1104,1040428282691272873),(1105,103366643761299),(1106,544755278406032920444406988938),(1107,481935743771074586),(1108,106114416058422),(1110,76171514204256367978053776),(1111,508963937799643153),(1112,1094498968359354514),(1113,4612194960923368357905),(1114,8781690634857772073094),(1115,8966158070098450620623),(1116,8523413693780991524998),(1117,9187505488733570433170),(1118,837748699420827695),(1120,481918149437308975),(1121,1071983720074961031),(1122,7084360466806669279264),(1123,8412710708042062643357),(1124,564567761451555789184804585629),(1126,896278453555552273),(1127,837768498281513018),(1128,113259361722383),(1129,463918595744325646),(1131,1121530463943221474),(1132,1753178),(1133,1753200),(1134,9298276039463032750258),(1135,15435489310),(1136,1884190),(1137,927847080649941007),(1138,16913318012),(1139,15436726350),(1140,98967590600734),(1141,130857656164558),(1142,9150657044280012767398),(1143,16309330134),(1144,71938244450550581296488618),(1145,71938244450550581296488621),(1146,106113676853264),(1147,4612194984014454849553),(1148,864790096045736000),(1149,4381495701185263034733794614706310),(1150,486447589735653418),(1151,8966189605742276296870),(1152,8486466149785069477952),(1153,8966189605742343676070),(1154,12550840490),(1155,130853629149353),(1156,9335142475223274987690),(1157,121510397894802),(1159,1139544861848338603),(1160,130307833036971),(1161,9335110971469245931693),(1162,1139539913509036205),(1163,15503966383),(1166,102815948316811),(1168,1139547611231781052),(1169,8781708649256550097071),(1170,138553297805468),(1173,122609775304850),(1174,8191327264458147037330),(1175,8781442908838773792903),(1176,1071953480082710663),(1178,1071985366658310313),(1180,1139547610761617589),(1182,1099011914909589718),(1183,7896161342680993431751),(1184,4612194984015260254237),(1185,85772310077578),(1186,130302598029450),(1187,103366643605651),(1188,8412710712440646025373),(1189,10470252679),(1192,1135035762783518832),(1193,1116978477884440669),(1194,914334090999971996),(1195,61057653761021002545733686),(1197,4612194984015327404061),(1199,5313171257166150369310),(1200,1139514622124294174),(1201,85772310036623),(1202,1058470170803429546),(1203,508963937799495697),(1204,9298230999068712509610),(1205,79168125919262),(1206,127001244287006),(1207,1892559),(1209,9335079425928473149594),(1210,846779546028318867),(1211,79169199661088),(1212,85765866643483),(1213,75264044986221757187235997),(1214,3948017612972643278879),(1215,85768014356507),(1216,8634004018052456693774),(1217,13087752347),(1220,355810761995763743),(1221,16242098231),(1222,16711983320),(1223,995414824928854044),(1224,102266662445195),(1227,869297544030847121),(1228,1134956588482953245),(1230,10469695516),(1231,4612194984014454841361),(1232,7895769472331558862890),(1233,14362878105),(1234,118761148645521),(1235,68916963045286772877795473),(1237,4612194960923368349713),(1239,486447590205513807),(1240,562982392370012186),(1242,16644276252),(1243,8412692693643553161369),(1244,14362878121),(1245,68916963063306671227142297),(1246,130857454854339),(1247,68916963063313269505253570),(1248,139104664576214),(1249,1139544311153213628),(1250,8781713157805590405293),(1251,6899861494274374975636),(1252,1103507265045233832),(1254,837719562094108699),(1258,66498779112442267255906444),(1259,76472675473257231524511897),(1261,810742502202245148),(1262,1139514620849135674),(1263,16644882462),(1264,8966135550998989988018),(1265,74962366992199753001443526),(1266,136354878455872),(1267,1026919682966642856),(1268,1982494),(1269,1884275),(1270,8633724794875492614175),(1271,73450656274817509529845928),(1273,2031706),(1274,1139544861848379573),(1275,1094503917571096749),(1276,927843781712404495),(1277,927820693310414895),(1280,1139544312092524725),(1281,846779546229506194),(1282,15436283928),(1283,16644751450),(1284,136353804419100),(1285,1135035762783133774),(1290,16242229360),(1293,15436791920),(1294,126458199769116),(1297,16241057822),(1298,70729023284802011896602667),(1300,977399330868134008),(1301,68916963009263475698696345),(1302,4169428079254035374094),(1303,1062978719843737770),(1304,9150233644879191466009),(1305,8781708621766947348622),(1308,1103450635766685788),(1310,76473745663669672883789976),(1311,5608458778880814350360),(1312,9187473962436801454280),(1313,8191327264458147504329),(1314,16309051578),(1317,534854175943384603354314457224),(1318,9298212961026004484155),(1320,76170960639791922365808671),(1322,70727916245988002899394586),(1323,70729761343769473827946527),(1326,9297807599670978142223),(1328,105559156457504),(1329,15705358442),(1330,16644915306),(1332,85767947296801),(1335,878307482668359705),(1340,15503966254),(1346,15772475607),(1348,4169428061659701846030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574825,get4 s2574825 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574825 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e0e880d907fd 0x166c08f85590172 0xa0c2bd81fb0c46 0x2d608a86670c72) (w 0x8d413281af0ed1 0x25404e8075016a 0xac003806b022a 0x156405c81d10092)) (q (w 0x7ec311859b023e 0x199c31c82830af6 0x16c0818300816b 0x18e405c81d1016a) (w 0x1564141857b0cce 0x7ec311859b023e 0x79c1f58148816b 0x10340c085d70136))) (q (q (w 0x1d14010801b0b7a 0x2d44e3842101be 0x13f42ac80490056 0x18e42cd8449023e) (w 0x1ac33681150cce 0xa0c2bd81fb0c46 0x68c21881748093 0xcdc21a8465031a)) (q (w 0x124424781c90396 0x44a05ac1e700e2 0x24c42068091050e 0x8c00d80b50626) (w 0xfbc44e80df0042 0x19b408a866706a6 0x116427e866301e2 0x1564015844907ca)))) (q (q (q (w 0x12a4311859b023e 0x1ac141857b0092 0xa2c3b4409183f6 0x25404e811300ea) (w 0x18e4048830100b6 0x156401581150cce 0x12a4311859b023e 0x1ac141857b0092)) (q (w 0x6c04a407583f6 0x263c1f580ff01be 0xac224811500ea 0x188c2cd811f0ab2) (w 0xa0c2bd80490952 0x21a03ac1fb00d6 0x156403a80b901fa 0x18e4024859b023e))) (q (q (w 0x7ec31181150cce 0x188a024c2830af6 0x14dc2cd81211346 0x4742cd40758092) (w 0x12429b80750ab2 0x1d64f382648093 0x1bb2043c3890179 0x17f2039c07312ea)) (q (w 0x2482048c66b09aa 0x11942338673051a 0x2f602482ac816b 0x3fe0ab815b03f9) (w 0x2d433989390b79 0x123405ac46508ce 0x42621a84410cda 0x64c14081ef11e1))))) (q (q (q (q (w 0x5b600f82f08293 0x18e4242814904ad 0x100416b842e8293 0x26240b1844d0676) (w 0x2f4122862282eb 0x1f8c38441838daa 0x1b541f482210cda 0x68e46c85f31316)) (q (w 0x10040d1896f0ca1 0x16f414084fd10aa 0x188c11f81490306 0x1ac0e386d5017a) (w 0x1c418781748347 0x19b424180b50ca2 0xc4c46c81a309fe 0x60c03581c70292))) (q (q (w 0x262c05e8623047e 0xfda0bac6d50be6 0x139c24783cf06a6 0x113a0d1c66d016a) (w 0x9840c6866d016a 0x13f442a84010932 0x138c38484a70346 0x16f414081750e4e)) (q (w 0x188c11f81490306 0x1b542f9898b017a 0x2d62cd806b038e 0x2d20bac23f0291) (w 0x262c36a81c70212 0xb5205ac06b0be6 0x16f421f819b0546 0x1fbc333863910aa)))) (q (q (q (w 0x188c44f814908fa 0x235c258806b017a 0x2d433581c7080a 0x91436a85f31316) (w 0x2d636a80bd0c46 0x19b40f389b90c45 0x1c2205ec0b50626 0x7c3c487271342)) (q (w 0x10040c681d7068a 0x228421e82eb0122 0x121448b8829063a 0x55c0aa8441017a) (w 0x17cc4c586d5038e 0x138a05ec0b503b6 0x1f941ac41098852 0x5262598213045e))) (q (q (w 0x1c24048894111b1 0x6fc146857b0e42 0x18dc039826b0516 0x6c40a485bd0326) (w 0x76c31c81ed0a6e 0x5d43118485016a 0x1b542f9898b017a 0x1ce336806b038e)) (q (w 0x188c29b813b132d 0x2d403581e703d2 0x16f433680730626 0x8fc31140bd817a) (w 0xc4c05e866d03ce 0x1ce36a80b500e6 0x278205ac0af06e9 0x210205ec2130452)))))) (q (q (q (q (q (w 0x5260df89130376 0x760ea801d03a5 0x44437883c10e65 0x6ec490841482af) (w 0x12040c74175835e 0xdfc05a41838342 0x73451288bc816b 0x6044f3418f8396)) (q (w 0x22cc2f541a38566 0x74e20288928397 0x7be23788690add 0x23400c80db006d) (w 0xc2c218834f02f6 0xefc21f82df07fa 0x1d7200cc48307ca 0x205435540378236))) (q (q (w 0x36e5348624811b 0x15ac2be87b30ae5 0x183c06d882083f7 0x8d63a087688453) (w 0x131c318811b0b11 0xa0e11e876c84af 0xa1e33e80ed0c2d 0x2a221a2c4cb00dd)) (q (w 0x2b44b1406580ca 0xe26025839886b3 0x248a10dc1210435 0x1cdc22143998902) (w 0x257c2d243c189fa 0x206c0998274881b 0x218c25c427590f6 0xf5c18c441581ee)))) (q (q (q (w 0x10a61eb84608843 0x19f21d1c1a50745 0x18a2217c69f114e 0x14ea21cc34510f2) (w 0x79631485a103ca 0xea224c6b50559 0x28ba02bc00500ae 0x1f0c021444d8342)) (q (w 0x26f419a444f89fa 0x135439c85ea866b 0x116407b80be88c3 0x242232c5ef0be2) (w 0x12ec186830f13ee 0x17f42ed838f038e 0x245c0e985f11186 0x11440b8848703b2))) (q (q (w 0xc4c2428193035a 0x17bc14585ff0d96 0x13541c78571038e 0x76625d870108c2) (w 0xc7644f831d13dd 0xe1c228c7e30bf9 0x12ec24389170be2 0x13542fc838f038e)) (q (w 0x12ec18e84010bfe 0xe3c0e384c70c06 0xc4a18ec4d50bf2 0xc7626a831d0cde) (w 0x12360bd874502c1 0x17a438081d90639 0x11fc4e241d989aa 0xae415d8350863b))))) (q (q (q (q (w 0xd4418f834e892f 0x12a63c2853c8937 0x11e4255c15b1211 0x106420944799222) (w 0x165408c85308827 0x22093c1270aea 0x133c1f04009899e 0x10661d48a2887c3)) (q (w 0x62256c4af093d 0x11f4481401986ba 0x113e227893c8973 0x6c2270c2cf0d65) (w 0x11dc43841b1890a 0x13961658a40890b 0x15a0a4c1490899 0x11dc3ed405782aa))) (q (q (w 0x139e16587c4889b 0x10aa276c3e70d8d 0xf8c412442b937a 0x5d60db817489e3) (w 0x25a23ac47908e9 0x17e4232409788ee 0xe8e41e83a288cb 0x139a06ec15d01b9)) (q (w 0x48435e42d385a6 0x25e1f1809688f3 0x1aaa06ec12b01b9 0x68a273c54503da) (w 0xfe227ac23d025a 0xda43f344fb826a 0x1c451983128a03 0xa4c40f451f80c6)))) (q (q (q (w 0xa1438584be8527 0xb44475800e897f 0x29742d5400f89fa 0x163406642d18276) (w 0x74c4c888dc819b 0x3c0cb8149122a 0x11ec0654149880a 0x224c3aa82648a6b)) (q (w 0x104089453789fa 0x1c1a07ac0f901ea 0x3b43df412d825a 0x74e0cb81d28a83) (w 0x13f400781970039 0x65e36f853a803b 0x85e1b982170949 0x1a92252c04701f1))) (q (q (w 0x16ac341861d0a82 0x12c18d45418cc2 0x1c006807a8637 0x1a0a2b2c0bb0ab3) (w 0x134c2d8425d84ba 0xc9418b456d8a1a 0x1060e0804108be 0x70614081a304c1)) (q (w 0x6fe11081bf0f39 0x153c192c4c90acd 0x4ae09580c48afb 0x17d42fe81410bd1) (w 0x196a2c5c5f10b22 0x6aa2c6c5a500e2 0x55427e82b7087a 0x267c29341ab83e6))))))) (q (q (q (q (q (q (w 0x15cc13d861c83e7 0x12dc446443d8e52 0x3d607a810c8b4f 0x118e22d841308c5) (w 0xffc22d83210195 0x118a22dc3fd09fa 0x235a2dcc4050fe6 0x118e23185bb8966)) (q (w 0x4922dec22f040d 0x1c12147c285051e 0xd8c13a45c587c6 0x1e6c3bb40bf817e) (w 0x95213ac3db082e 0x206c278877906be 0x105e10687d284ab 0xdfc07b84b50ddd))) (q (q (w 0x12d624182e71032 0x5f41b387ed0b39 0x171e1f183cf073a 0x129c26287830b51) (w 0xb7437885ab0e86 0x16942d085a30b8e 0x165c2cf848308fe 0xc843b945c7879e)) (q (w 0xf8c2e3834d069e 0xd362cb859f01ee 0xec42d084b5076d 0x171e2c8871509a6) (w 0xd361d884e50699 0xd741c185e71031 0x120c1738771069e 0x165c2cf834d13be)))) (q (q (q (w 0x165c2cf85c707c6 0x27a4382804307c6 0xe0e4bf8724869b 0x139618988d10671) (w 0x1482243c4870625 0x4400a85970742 0x133c2fa43a18016 0xf844f6459f8cfe)) (q (w 0x171c1f085f08b8f 0x10da1f0c59f13d2 0x12ea2cfc63907c6 0x171e0db81bb1242) (w 0x1ca2e9c8a70cd5 0x1f7c31045c78b8e 0x18aa2eac2ad0aea 0x1cac21c45d7855a))) (q (q (w 0xc4c1a28a150c52 0x117440984810746 0xe8e20483d707b6 0xf3c1d185d50bad) (w 0x4541588a6107b6 0xbe417082dd07fa 0xf8c2cf87fd0de2 0x76c49085c7071e)) (q (w 0x6bc0db81bb02ba 0x17420d7c89b07a6 0x21420384350052 0xa60f68357115e) (w 0xfa41f5867d00ce 0x18941f286530b3a 0x19dc37883db01b6 0x36c53040858c7a))))) (q (q (q (q (w 0x6f44ba822881b7 0xfc0f5806102a2 0x79c04d809d0bb2 0xf5c33e80db03b6) (w 0xf6c31283ed07d6 0x1bc404285390062 0x37a042c63d0cee 0x251c50140db8462)) (q (w 0x8a62518a2283d7 0x295c36588f30bbd 0x46c01b88a7085e 0xac63bf83ca806f) (w 0xde158803714a9 0x3944bf82650ae5 0x116422f803701c2 0x1844a281bd0366))) (q (q (w 0x13f401f8089081e 0xf5c1ed83cf07ca 0x1d201bc3ed07d6 0x25fc2b9874512e6) (w 0x1860c080e101ca 0x1d6132835904c1 0xd9c1b484a30b0d 0x160c22f83c909de)) (q (w 0x13f43d9830d061e 0x7c40404089879e 0x292c4ed8007001a 0xc340fd40e181b6) (w 0x279c4ed80750412 0x15cc0e7808880eb 0x89c37f8263046a 0x229c2c180750482)))) (q (q (q (w 0xa9c13580e10036 0x13f42bd85790aea 0x1840c081db079e 0x22612086d480eb) (w 0x6ec15840e187c6 0x279c049862111f2 0x604030807501c2 0x13f401b809d03b6)) (q (w 0xf6c1e783e307ca 0xfa41f683eb07a6 0xb3416185c5010a 0x340678a4a80c3) (w 0x25404d839f000a 0xf4c1ed83e300c2 0xfa41f683eb07ae 0x1d4049861e80c3))) (q (q (w 0xf6c1f183e50de2 0x2141f483ed07a6 0x1d60ed80610b8a 0x1d42bf80930c4d) (w 0x1d62e283db03b6 0x15dc36180e50ded 0xfc01b8459128a 0xf3c27e8075013a)) (q (w 0x2141f683eb07b6 0x133433340378b8a 0x4437888ef0d1e 0xdc04a809b073e) (w 0xf5c1ed83e300c2 0x81201bc3ed07d6 0x80201fc15902ba 0x229c30486450732)))))) (q (q (q (q (q (w 0x187c31a80170d76 0x2c00880150576 0x18607281db057e 0x240203ac1db0125) (w 0x201c31780938896 0x18b41ab8143099a 0x116403a86230a62 0xdc1ed806107c6)) (q (w 0x1861f283cf010a 0x1bc403380290b09 0x15dc2bc85750a4a 0x49c1f483e500c2) (w 0xfac01b803f07b6 0x15ac35d85928053 0x5d412640618b2a 0x7ac0c0822711d2))) (q (q (w 0x228a03ac18112c2 0x1d406d8a4b13ce 0x149c030818112c2 0xf6c0ed803f0052) (w 0xdc1f483ed07a6 0x8ac39882628053 0x164a01fc0df01b6 0x1d742f440618eba)) (q (w 0x1ac26a85710bd6 0xf6c01b812707c6 0x18bc049809e80eb 0x50c31684cd06ae) (w 0x187c31185310c42 0xc4c1ed83cf07c6 0x49c4bb409387ca 0x24e1ed80930626)))) (q (q (q (w 0x1c2c01f89430919 0x9ac11788c4807f 0x5ec0c9819f007e 0x1d404981d703aa) (w 0xf4c27e80290b8a 0x49c04283e907da 0x33a014c3db006e 0xa42ac8a4b0036)) (q (w 0xf6c1f183e5006e 0xa61f483ed07a6 0xde2b580610b29 0xfe0af898d0499) (w 0x186072897f0ae5 0x1bc418487270da9 0xfa40c3803f148a 0x1c9430c407587c6))) (q (q (w 0xda43ae862e8327 0x161a0cfc3cf0b9e 0x1d40c9819f0706 0xf3c093803700c2) (w 0xde1f1806b07b6 0x1824522811b033d 0xd3437885770c3e 0xf6c01f80370062)) (q (w 0xf8c035808507d2 0x1bc201bc029030e 0x1bc201fc61f0c4e 0x1d61ed857f0aee) (w 0x14520c9c4c70c61 0x46c03a419f899a 0x49c018834d007e 0x11cc333403f87b6))))) (q (q (q (q (w 0xf8c0af815d11de 0x1d7c05e824c80eb 0x4400a8639033e 0xac03a86f1057e) (w 0xdc1e983e3005e 0x28b434640bd8052 0x62c03389bd0c82 0x18e431a8039002e)) (q (w 0x13f40058011002a 0xf5c1e983e307ca 0x56403a4039869a 0xa405e80390de2) (w 0x54c0a8876c8073 0xa344ba809280eb 0x1d401880850eda 0xb0c1668035005a))) (q (q (w 0xf6c01480370072 0x24c0c1890e817b 0x2f414488a30466 0xdc04283db00ea) (w 0xd416682c3007e 0xa401c802d0062 0xa241138a0280eb 0x12ac393824c8127)) (q (w 0x34049876d0332 0xfa41ed80750127 0xc2401a82cd006e 0x24a03ac0290072) (w 0xb3401b83e907b6 0xa401c8309006a 0x25d435c83128127 0x8cc05a8228817b)))) (q (q (q (w 0x2f447482110e8a 0xd401f803712c2 0xc429383e30b36 0xb403a80930a16) (w 0x2402016c0290072 0x1334403862f0d82 0x16540a1862d06ae 0xb429886230c42)) (q (w 0xe4184803105fe 0xf8c1f280850052 0x268a014c3db079e 0x1b52014c02907c6) (w 0x184307402d87c6 0x4642c1403592f2 0x6bc12740378a7a 0xe60ad82970566))) (q (q (w 0x11a41b484d50c01 0x1b5201fc3e300e6 0x4a03ac3e3047e 0xe403a88ef1372) (w 0xf8c1f683e90052 0x82c030803e810b 0x1d446c8245049e 0xf5c1f680290e0a)) (q (w 0x2141f183db07a6 0x219c28088ce807f 0x2364042803f097e 0x1cc01c870500ea) (w 0xfa41f683cf07c6 0x12ec035403f8052 0x12ec039406187c6 0x70a042c3e300eb)))))))) (q (q (q (q (q (q (q (w 0x210c0cd84550082 0xa341f284fd08de 0x24e3af86d48083 0x24c04240b5857e) (w 0x1c9a049c3e307a6 0x24c15b8251087e 0x10405a86f107d2 0xf4c014803f0026)) (q (w 0x1061f1808511de 0x281c386897d0d45 0x1bc2049c06b098e 0xabc15b80b5887e) (w 0x24c39384af0ebe 0xfa41e983cf08b2 0x1041f1808511de 0xa9c4804093869a))) (q (q (w 0x147c189833b0d6a 0x12c22c838100ae 0x1cd43bd830d081e 0xa401f84fd04d6) (w 0x10141ed834d0082 0x23bc009846f08b6 0xfb41f483eb07c6 0xa6049808507ca)) (q (w 0x101401489210da1 0xf94049846f08b6 0x4c1f483ed07d6 0xa61f1808511de) (w 0xc2a01fc4af0f45 0xfc016404185ea 0xa61f480850052 0x15e014822f1402)))) (q (q (q (w 0xabc02b844b038d 0x21401483e3096e 0xa7c0df86d48053 0x8bc030802907c6) (w 0x18c038827880af 0x744180406389fa 0x1c343ae87028127 0xf8c1108a0907c6)) (q (w 0x95c030802900ae 0x15c11083e300d6 0xf8c38280610052 0x2f61f189c080af) (w 0x6ac18984d50b15 0x1ac1f2841d080a 0x50e31d849307c6 0xa437d877d007d))) (q (q (w 0x1ac0a1860c82a3 0xf8c05e886b0026 0xa402b82930df6 0x15e1f1806b0976) (w 0x4d41108299049d 0x2f601485a70532 0x171408f874f1385 0x18402b80bd0e06)) (q (w 0x2f62a783e30052 0xa43ce846d02a1 0x1ac26a80bc8287 0x16c04940bd87c6) (w 0xa437d81130a26 0x56602b80bd025e 0x6140bc816d0861 0x172c04a809d056e))))) (q (q (q (q (w 0xb241678329065e 0x17ac090852c82bb 0x5b64e685f482bf 0x13dc4c184bd02b1) (w 0x56c14d89d7016e 0x15c05e812f0052 0x1ac11084ba82b3 0x5e6014802d07c6)) (q (w 0x1840c1c03f040d 0xb41e18179053a 0x1bec02b80bd02b2 0x277413040578052) (w 0x1bec3b680cd02c2 0x60c042406184a6 0xa437d805710c2 0x13544f688d8817b))) (q (q (w 0x5440a1815d0e0a 0x1cc22c84bb055e 0x13f426f818709e6 0xfc401483e307ca) (w 0xa44308061017a 0x24c2b1406180ae 0x16444f685f48127 0x191c049853e817b)) (q (w 0x186030802c8127 0x33613084990a6d 0x10a41f189c308e9 0xa414684f910be) (w 0x2122014c05700c2 0x25410040578ef2 0x12c27640618372 0x12e29586ef069e)))) (q (q (q (w 0x98c13282130345 0xfc4c685bc812b 0x121441841438442 0x10141f182e105f6) (w 0xf74139415188fa 0x57623e88fe82b3 0x13fa0b0c6dd10e9 0x6fc0a1417987c6)) (q (w 0x62e13f88908287 0xb520afc15f0b21 0x16a20ccc88905f6 0x1f5a0cfc567023e) (w 0x1aa0d5c3270642 0x5a431341af8c1a 0x16d408d852082d3 0x55e0148156837b))) (q (q (w 0x11720dfc4c30b11 0x26dc1fc41cf8a3a 0x10c1fc41eb87f6 0x81e1a987a083f7) (w 0x14aa105c49b05a9 0x11320d5c1ab10ae 0xb642c042119486 0x16843718a048427)) (q (w 0x84c27d812f0c52 0x1e841fc821106ce 0x50c34e873b07c6 0x1bc26a80730086) (w 0xec426986d7099e 0x84e26a80730dae 0x1cc1f187d10b7d 0x12bc109825309aa)))))) (q (q (q (q (q (w 0x8a636b84cf00de 0xadc23f81ab0191 0xff41b7863f01aa 0x3dc3f085bf137e) (w 0x1cc1f183b105a6 0x94c267806f09aa 0x84c32086850dae 0x1d4c4df41ab89a6)) (q (w 0x1a1426a807307c6 0x8a434e82130c82 0x6ac25884a709a6 0x6ae267806f0dae) (w 0x6ac23387cd14c5 0x1a5c26a807307c6 0x134c114869d0426 0x135403986d70762))) (q (q (w 0x1b9c27382ac8357 0xb9c199820a8427 0xf8c40c836d0417 0x8ae09982548453) (w 0x1dbc42781db00c5 0x73c4b4884080c7 0x1df20d0c1a10902 0x68a0e7c3f90f4a)) (q (w 0x4e40f54235847e 0x4e451541eb87ca 0x13642718952849b 0x13a42538785086a) (w 0x94613d846712b6 0x20b3c47d02cd 0x1b640e6822303c6 0x88e0c8825904b6)))) (q (q (q (w 0x144407580e90005 0x78c0ef813f0446 0xe0c881c9039a 0x12a074c3b10af9) (w 0x7ec037404b85ce 0x50c05a872681d7 0x4fe1ed83f8816b 0x153a0efc115024a)) (q (w 0x148a0f1c06f099e 0x8a20fdc1d108f2 0x120c2b383b70032 0x134c50284c9096a) (w 0x15542ae80430a9e 0x1582111c0e907c6 0x158c1f185030fde 0xd142af4229879e))) (q (q (w 0x88c2b4822904ab 0x88c13382548453 0x15a4114827b0a8e 0x154c1f185550aba) (w 0xf5c02b82548447 0x15742aa86f107c6 0x11ac21040578446 0x32409e800500ee)) (q (w 0xd7431f836f0806 0xf6c37880570086 0x15542ae822307ae 0x10440fd405781d2) (w 0x158c2aa855d02ca 0xf8c1fb85490aa6 0x28fa03bc0e900ae 0x157403b836d03a2))))) (q (q (q (q (w 0xfdc0ef85530aaa 0x3a402b83e30ac6 0x1fbc108407783c6 0x15741af81d106da) (w 0x15c07483f70aaa 0x107c4b3413d87c6 0x8543f7854d0abe 0x22dc502416580ce)) (q (w 0x15542ae855701ee 0x59429141df81d2 0xd4c2b18549027a 0xf8c02b83f703be) (w 0x9442a3413d81d2 0x158c2aa855d0456 0xd4c03b85690aa6 0x3a41f1805707ee))) (q (q (w 0x148a0b2c13d0ac2 0x158423381650d6e 0x15a42a98563027a 0x1dc1f183f706a6) (w 0x15e0f180e900ae 0x156a03bc84b0ab5 0x241425f413d909a 0xa1411a82450072)) (q (w 0x1fac22984748073 0x122c3b28a3d10c2 0x1ff4466855682cb 0x9920efc5490b5a) (w 0x3244a5823f0826 0x248401f863f06de 0x148a0fdc2850086 0xf4c0fd813b03be)))) (q (q (q (w 0xe409a81650de2 0xf8c2aa855d09fe 0x15f402b856301d2 0x1534032855e8073) (w 0x13fc02186f90906 0x4ec291854903c6 0x158c02b854f07c6 0x8fc4cb854a80cb)) (q (w 0x91401e8043115a 0x157403283fd0f1e 0x15c07483e30aaa 0xb4a01cc0390afa) (w 0x1582032c0f712de 0x155c50287ef027a 0x148c2a481e300ca 0xe41fc83f70276))) (q (q (w 0xf8c2aa855d0afa 0xe602b856301d2 0x201c16b80770739 0x151c2b485230a92) (w 0xfe427d8a3d0276 0x15c07483e30086 0x1ff2032c3530aae 0x87c2a4880705ae)) (q (w 0xf8c1fc813b0a46 0x1941a9855701d2 0x211c1b2407780ae 0x15a209ec32707c6) (w 0x1bc42a3855b082e 0x1dc09e87970456 0x15542ae806500de 0x15c2a780e907c6))))))) (q (q (q (q (q (q (w 0x156a032c0390aa2 0xb5c1ce83670fce 0x148c2a48357100e 0xfdc1fe83cf0276) (w 0x3a41f1855700ca 0xe42a880570ac6 0x16fc2b782b680cb 0x8fc05a84af0306)) (q (w 0x2814241804a80ef 0x19407483e30aaa 0x1bc10689b08097 0x153c20a82d30ad2) (w 0x151c2a480e301ee 0x194025803d09f6 0xf8c074855d0aaa 0xe601c855100ae))) (q (q (w 0xe440c836d0011 0x1574032804b01ee 0xc942a780e90aaa 0x57403740098a9e) (w 0x14b403385f08073 0x1b94257873c8097 0x12b405a82b680cb 0x1c2c1fa89c103fe)) (q (w 0x3cc00884e106ea 0xa144518029041e 0x38e03a80650f26 0xa141598175049d) (w 0x88439e40e982b6 0x3a4071813d850a 0x25540f740e380ea 0x3a409e80fb01c6)))) (q (q (q (w 0xa14032879304c2 0xc1415a406580ea 0x33c12686f10f6a 0x228c079894b0022) (w 0x25437a81a307b6 0x56c142870b0272 0x194214802900ea 0x8fc12284be80cb)) (q (w 0x17a2032c6d500ca 0x1cc26a80910322 0x25620d89c880eb 0x132071c4d500e5) (w 0x1e1c216404d850a 0x203c21981ce81d3 0x25a2079c0290276 0xec422640fb880a))) (q (q (w 0xaf4161813d87c6 0x596202844482bb 0x1fba0bac83700dd 0x237403741838052) (w 0x73e3e3806e8347 0x1b520efc2c700dd 0x10c088412b8256 0x1c0c4d283e303c7)) (q (w 0x26940f141ef8e22 0x1c140f1c3e30766 0x1220fdc1150b2e 0x46c2bb81e3133a) (w 0x49c0b4811503f6 0x10dc0f141fb824a 0x187c0f741ff87c6 0x49c0b4811503f6))))) (q (q (q (q (w 0x28e42274169824a 0x18c1a983ff079e 0x1f8c47e8401031a 0xe3c0ff406388ce) (w 0x7ee1f1870283df 0x19842bc84610ca1 0x11841e885d283ff 0xa41f1870901ca)) (q (w 0xa40ff81fb1332 0x3960b483e307ca 0xf8c072899d0af5 0x166c23085aa81cb) (w 0xf8c0b480e50ad6 0xb2c36240e58052 0x23ac0a4822d0b96 0x109c0b7840509fa))) (q (q (w 0x14d20a4c3e302ce 0x101427e88eb13c6 0x1c24230857082cf 0x5a4014807309aa) (w 0xb042f4416f87c6 0x24446c87090ae2 0x5541e041fb89aa 0x12c40e882bf08c6)) (q (w 0xf9427e85b90f06 0x7fe1b1898d0052 0x1140e8804f13a9 0x13e1b082bb062e) (w 0x1c2403a873f0bfd 0xc4c03984d50122 0x18ec07a84010ec2 0x4c072891d0172)))) (q (q (q (w 0x12c412087a3048e 0xfbc1f583e309fa 0x396006802907e6 0x71a07ac3e5043d) (w 0xf8c1f284fd0856 0x57c37385e8841b 0x135438187090447 0xa4106849904c2)) (q (w 0x4c0db83e300e6 0x138c120824913ce 0xf8c014878b048e 0x8a607a83ef131a) (w 0x17fc3028957135d 0x86426a85f50bfa 0x11642e584a30802 0x24ac01483e300e6))) (q (q (w 0xf8c03984bb046b 0x29c05188fa84a3 0xfcc1f78251000e 0xd94194831f08be) (w 0x28e27e83e50606 0x28c087816f07c1 0x804102845f036e 0x90412384dd13ce)) (q (w 0x26341f983eb09fa 0xc7c194818507de 0x8a418183650656 0x14fa051c3e501ea) (w 0x1244206862d0a52 0x75a053c4590d6a 0x29c18982350ab2 0x172c18f8405084a)))))) (q (q (q (q (q (w 0x10d418184dd06ca 0xd4c1f183e509fa 0x17ac1118604814f 0xf9403d835509aa) (w 0x5bc1f180730052 0x61644b819480f7 0x10c403d81d50ec2 0xfac164832b05e2)) (q (w 0x26f4009816f07e6 0x65627e83e307ca 0x7543b081b30309 0x65416a87a700f6) (w 0x4c0b783f307d6 0x1ee27e83e3137a 0x5cc21887a705e1 0xf8c1f284fd00f6))) (q (q (w 0x7c0eb84e480f7 0xf9427e843105ae 0x23443dc401f88b2 0x7c0b181710626) (w 0xf9404280a700f6 0x3d41f7898d06a6 0x92412080a3048e 0x1ec1f181c680f7)) (q (w 0x193c031864480f7 0x74404985970c7a 0xfcc1f783eb0052 0x20e22c83610106) (w 0xa2c25280e501f1 0xe34085811306e2 0x7fc04184b10172 0x4c0b7804f00b2)))) (q (q (q (w 0x2141208249048e 0xf8c1f280d100f6 0xfbc4c683f307d6 0x4c44cb81fa809f) (w 0x13c1f980730496 0x1e8c009802908b2 0x12c41f7898d07c6 0x191426e833480f7)) (q (w 0x7442cf863d055e 0x26341a984fd00f6 0xea03dc45907de 0x12c43d1878301f6) (w 0x11416a800500a2 0x7fc15d889d0712 0x13f41b1836100f6 0x26341f9802907ca))) (q (q (w 0x3e201dc04f07de 0x225c0e1810f033a 0x1ee01d80f4808b 0xc0c03d81650b95) (w 0xfbc1f184e30f46 0x114159816e80f7 0xcac23882090e6a 0xfac27e8329063e)) (q (w 0xf8c0d7404587e6 0xa2c140816e8107 0xf940cd80cd0127 0xd9413880828147) (w 0x1161f280450146 0x30c02f800d0175 0x79202fc7af0656 0x116418988d111a6))))) (q (q (q (q (w 0xd4c1f285590d92 0xf8c039817b0972 0x97c39b845e8107 0xf9427e889d114a) (w 0x29e1f983eb0052 0x13f40d280f104d1 0x2ec05340c38052 0xa84061826b0106)) (q (w 0xa41f5804f00be 0x4c1f9824502de 0x137401d804507c6 0xfbc4c6807b0962) (w 0x1c640c6827c8107 0x2274041832908be 0x5bc02f82a10186 0x13740228013048a))) (q (q (w 0xf9427e807b0962 0xfcc1f5802907c6 0xec02783ef131a 0x75c2b2810a808b) (w 0xf9427e81a904be 0x17e1f583f300be 0xf8c1f2801f05dd 0x53c0778224803f)) (q (w 0x17c483807d003e 0x61c0bd835307ca 0x13f40c0818902de 0xb1416483e300fe) (w 0x3c43ff401f8656 0xfac195801f001a 0x71a00fc16f07e6 0x12c400f83650f4e)))) (q (q (q (w 0x4c122817b0f46 0x26341f183e509fa 0x11401d804f07de 0x554027824a8027) (w 0x1264271401f8026 0x254202fc3ef041a 0x1ebc02f84350922 0xacc10f81db0372)) (q (w 0x4c049801f0382 0xfcc1f583530052 0xec02783ef131a 0x2f2009c3e5008a) (w 0xf8c035845909aa 0x21400980450076 0x2bc013814a8027 0x108c02a808b011e))) (q (q (w 0x128c089810d084a 0xfcc1f5816f0942 0x89c11f87830976 0x1fc039822f0462) (w 0x138c181804f07c6 0x7e1f780130466 0xcac089816f0975 0xfcc1f583e506ca)) (q (w 0x1cc1178231047e 0x8cc271830307c6 0x4e00f83ef0026 0x7e293811f0a45) (w 0x7c09481210a91 0xee031806e803f 0x1ba009c0130059 0x10142dd40458e42))))))))) (q (q (q (q (q (q (q (q (w 0x17e259806e809f 0x1ba031c49f00dd 0x1014037407b8946 0x20e249840a80ff) (w 0x1ba042c49900dd 0x124c1bb408b893a 0x24e1b6806e811f 0xde2053c37100dd)) (q (w 0xdcc03740bb8926 0x30e258806e817b 0x1ba066c4930811 0x209c03740e58f3a) (w 0x3c624987fc81df 0x1ba07ac6c100dd 0x20ac03740f98d9e 0x436249884881f7))) (q (q (w 0x1ba087c493108d 0x21b403741298b96 0x58e1c2806e829f 0x1ba0b2c8d700dd) (w 0x1c7c037416f860e 0x5ce3e5806e82e3 0x1ba0bdc92100dd 0x88403741859162)) (q (w 0x6563a5806e8313 0x1ba0cdc50700dd 0x20a4037419d90ee 0x6a6249821c834b) (w 0x1a620d7c4930759 0x124c37041b38926 0x706169806e8373 0x1ba0e1c4930405)))) (q (q (q (w 0x6b403740438086 0x75e522806e835b 0x1ba0f2c50500dd 0x1c9c03741fb895a) (w 0x8061c3806e83ff 0x12ea101c2a300dd 0x113c03742058926 0x8362ee806e8413)) (q (w 0x1ba0e9c1d300dd 0xfc037421d8b4e 0x85e10b806e807f 0x1ba110c46300dd) (w 0x544037415982b2 0x62e0c5806e82a3 0x1ba0ccc19900dd 0x58403741438286))) (q (q (w 0x88e249826682c3 0x1ba05ac0b500dd 0x78c037407780ee 0x7be0f7806e83c7) (w 0x1ba0b4c16900dd 0x59c03741498292 0x28e051806e82cf 0xffa027c04f00dd)) (q (w 0x185a037c3f90026 0x1d5c12c40a98152 0x39e07383d104ee 0x1ca112c3b10385) (w 0x8961128227899a 0x1642114c1570a59 0xf6c117c571022e 0x46411442318a9e))))) (q (q (q (q (w 0x8c42c885ef0bf2 0x8a41ed85708453 0x17bc2fc81568453 0x8c4117854e8463) (w 0xa6413a84f6845f 0x47c2f580291036 0x8c42a7822f0b22 0x8a408a85ef0bf2)) (q (w 0x1ed406c8508845f 0xa642a7806f0052 0x17e42c8815f023a 0x14b411481150bde) (w 0x4642c84229845e 0x8bc29682290ae2 0xd8438883fe8453 0x45c08c854f0a5a))) (q (q (w 0x8be2b881150b22 0x14b418080130221 0x164408b81190a9e 0x15c42f785f9045e) (w 0x265c2e485e8845f 0x78c12388a90c06 0x181408a85ef0bf2 0x8bc4d183cf0452)) (q (w 0x45c2a781190a5a 0x1642117c5910ae2 0x15c411785eb0236 0x8be11e87ce8237) (w 0x69a03dc0ad00f5 0x272056c0b90206 0x17e40b542318302 0x69a119c11b0bde)))) (q (q (q (w 0xc443d80b901ae 0x44c02e89ba81af 0x17bc2fc88a9052a 0x8cc0af811b022a) (w 0x8d6119815e834f 0x17ec2fe84c301e9 0x17340f487910ede 0x91c4548603025a)) (q (w 0x17fc1b2830305f2 0x8d408d82290c0a 0xc9c1a982330a5a 0x17bc2fc88c7034e) (w 0x93211ec1a70236 0x69c11a823d07b2 0x69e08d85ef0bf2 0x1f42f4880900a5))) (q (q (w 0x13d42fa812d04ca 0x41408180fd10fe 0x4540378243079e 0x16440af81a7016e) (w 0x36411985f90236 0xba40134053834e 0x4b42e6807d03d2 0xbe418288a901a6)) (q (w 0x45403783fd10f6 0x16442ff815f0096 0x8cc29685f90bde 0x69c05980530b62) (w 0x9e0d380d90236 0x17bc07b811507f5 0x46c0d380b90bf2 0x1bac43d4053804e)))))) (q (q (q (q (q (w 0x17bc2fc80f700a6 0x46c0d380b9022a 0x14e1f28027804e 0x1f601781810135) (w 0x1ed42d882490255 0x60404e805b00aa 0x46c0138013005e 0x1562fc85ef022a)) (q (w 0x16c3da80ad01bd 0x1f402a801b0462 0x4542f785f9005e 0xbe01380130236) (w 0xbe017824302bd 0x9c1f189a302bd 0x17a4287808080ab 0x138c36c8349010a))) (q (q (w 0xc421f806110aa 0xffc022887b0bfa 0x1c4436a81c7099a 0x7f40db81bb13ce) (w 0x4542f785f901fe 0xf8c039801309fa 0x15411781db005e 0x14c2e686650236)) (q (w 0x2bc4954053804e 0x7c4044887e80c3 0xbc01383e300a6 0x384013405380aa) (w 0x16c4030807a80fb 0x8941de83c3106a 0x42c1ff8113008e 0xc401580d710f6)))) (q (q (q (w 0x21fc02c809d0132 0xbc02a805300fa 0x17bc2fc80270026 0x9e08d8229022a) (w 0x17ac098818710fd 0x153c08d8591023e 0x47c2c8402f804e 0x2fc36a40318bd6)) (q (w 0x4c1158115008f 0x14e08d85f90bde 0x1563bc877d0da9 0xbc029809d00b6) (w 0x46c08a85ef0bf2 0xbc3e78030805f 0x1642017c0270a9e 0xbc018c52d023a))) (q (q (w 0xc2017c0270a9e 0xfe41fe887b06c6 0x46c08a85ef0bf2 0x822018c0270a9e) (w 0x13042fd85fd00fe 0xf5426684d10076 0x16441ff85f500e6 0xc400983e308b2)) (q (w 0x46c1148605022a 0x91443f402f805e 0x4742f5852d0262 0x17fc0178591023e) (w 0xbe013854f0236 0x17bc2fc822b0da9 0x17ac08e852d047e 0x9c2a78591023e))))) (q (q (q (q (w 0x8fc016811b005e 0xbc2c8811f0bd6 0x21fa013c0270a9e 0xbe2f7824901ba) (w 0xc643f87070211 0x27449a81070359 0xbc0188033034a 0xffc43d84fd0362)) (q (w 0x17e42f780130266 0xbe01684e300be 0x74019892f0081 0x17c017803b0bfa) (w 0xa430283e309c6 0x17d41f285f10b22 0x4cc1ff887b0bfe 0x4c01685f90bde))) (q (q (w 0x10fc0e3401d89fa 0x21ec01683e3003a 0x17bc009813307fe 0xab42f5401d8bf2) (w 0x9c00e81db03ee 0x13c2008450803b 0x7c443f81df0bfe 0xbe2fa85f903ea)) (q (w 0x1eec0d8878905d5 0x16c26885fb005e 0xf0c1df877d0776 0x4cc2f785f9003a) (w 0x1cc1f285f10026 0xb4014860507c6 0x5cc18d8330803b 0x226404c81c702aa)))) (q (q (q (w 0x1df41f4805b0f76 0xa409983c3077e 0xbe1f1801307ca 0x1b2c13582b30bd5) (w 0x10fc27184a709d6 0xffc43d85ff079e 0x181400e85cd005e 0x4c09980270052)) (q (w 0x71c01685f90bde 0x5040ec402f87c6 0x17c03f87cf0bfa 0x21ec21f84e301d2) (w 0x9c2f785f907fe 0x17c42c8801309fa 0xf9401784d1038e 0x1814016801d0b9a))) (q (q (w 0x1cc09985f50052 0x62c3e7401387c6 0x17f403a814103b2 0x1df40e4818d0406) (w 0x76c0e384d10026 0x742e68665005e 0x9c2f785f9005a 0x1cc1f285f10b22)) (q (w 0xa430285f507c6 0x4e1f18073040a 0x11a00ec133134d 0x17bc009822b0266) (w 0x1b9c2f540138bf2 0x1fec27d402d804e 0xd74278402f826a 0x4d4017887b07b2))))))) (q (q (q (q (q (q (w 0xc635c85cc805f 0x17ac019c6bd0bfd 0xf9436a802f0077 0x14b401385ef0bf2) (w 0x53c4c040418026 0x17e436b822506a6 0xc2023c6d5075e 0x4d42f58027122e)) (q (w 0x14b4025804707f6 0xf8c36b80410026 0x17d42fc85ef1292 0xcea018c5910daa) (w 0x17c4187803105ae 0x19c2c840478082 0x17f402385f480a7 0x14b402085f100a6))) (q (q (w 0xa6401d40478026 0x11c077846d09f2 0x25241d480310726 0x17e436a86d70ef2) (w 0x4c29680270bde 0x70c0214031844a 0x232403740478daa 0xce013803280a7)) (q (w 0x88c29684fb0075 0x1334039801307c6 0x89401385ef0bf2 0x1d8c0c4403b93d6) (w 0x17ac0f686e70c0a 0x17bc2fc886312f6 0x4c296803b004e 0x181202cc3e50bfe)))) (q (q (q (w 0x16405a84fb0396 0x17bc2fc801910f6 0x14b401d85e9004e 0x661f285ff0026) (w 0x14b402cc9ab0b21 0x14a02dc5ff0026 0xf9409a897b10c6 0x10543d081c680bf)) (q (w 0x17ac02d860507b6 0x17bc2fc801900be 0x9ac10d40198bd2 0x16430283db0312) (w 0x4c296803b0b22 0x173400185fc80b3 0x17dc22082eb02e6 0xe2fd85ed0b5e))) (q (q (w 0x8fc43f805d0f5d 0xb5c16d80030522 0xeec0398a2d080e 0xf0c1df83b10efa) (w 0xec2f785f900de 0x1642f581350a5a 0x17c42c880130096 0xf241c888068007)) (q (w 0x17d402180ed00e6 0x17c41ab8003079e 0xec2c885ff0032 0xe009852d0bd2) (w 0xb42f440198082 0x10c01884fa805b 0x64001803b07c6 0x66001802d0daa))))) (q (q (q (q (w 0x93c27c846d0f69 0x4d414c84fb041e 0x14b2016c3db0052 0x17ac00980338066) (w 0xec1ed821d005a 0x17bc00180190c0a 0x11c03740038bf2 0x215200cc0410062)) (q (w 0x1fc122802d8342 0x7642fe847d087e 0x1cc51688510bf6 0x1194025804306ae) (w 0x21ec1ea806d0c0a 0x9c2f785f907b6 0x14b400182530b22 0x882001c03b0bfe))) (q (q (w 0x3d423e807f0882 0xcdc16b85fb061a 0x21442fe8407145a 0x1cc232806706ae) (w 0xc03783b10776 0x14b42c885ff0032 0xe01d85f50026 0xc09a80330bd5)) (q (w 0xec40e340038026 0xa448b40138dae 0xc626782288033 0xce21e87750c65) (w 0x1324333888b0d21 0x21e2020c5f909aa 0xa94155404784de 0xcc21e86068097)))) (q (q (q (w 0x16624181c68067 0x71a02dc3e506a1 0xb3c18c80210072 0x6c002805900b6) (w 0x2ec1ba80cf0046 0x6ac17b40238156 0x5f42db831880b3 0xc643b889ea80b7)) (q (w 0x16c07b835b0126 0x16e02083e7057a 0x16c00d83b70ad9 0xe6c1ca80ab057a) (w 0x5842d9405b8046 0xf3403c8943011e 0xfdc09b812f06fe 0xd1c2e0830d09e2))) (q (q (w 0xe541f383670bc2 0x142c06480230736 0x2ac02d847f0036 0x1e202ec041057a) (w 0x1741af833f12ca 0xaf400d81470296 0x1fba02ec05b0156 0x3dc04989eb07ce)) (q (w 0x16c23f805d069e 0x8c1cd83e7057a 0xdfc07b405b8082 0xaf409c81eb07fa) (w 0x1b2c2ca405d8082 0x3541fe40618b4a 0x2ac02d80050192 0x19e01183e7072a)))))) (q (q (q (q (q (w 0x3dc1bf80d500dd 0x8c1ca82bd00ce 0x2ac02d80050192 0x120c44740238082) (w 0x19e020887c80b7 0x8aa036c08f0085 0x10416a40758082 0x1ee02086f080f3)) (q (w 0x1de203ec04101ed 0x1043f040818082 0x226020877c810b 0x215a047c04101dd) (w 0x1040a740998082 0x27602083de8137 0x22ea055c04103a1 0x10428d40ad8082))) (q (q (w 0x2ce0208110815f 0x1db205bc04102d5 0x10443d40bb8082 0x34e0208200819f) (w 0x55a06ac0410505 0x10405f40d78082 0x3660208198817f 0x2d203bc04100ed)) (q (w 0x10407940b58082 0x38602081e281bb 0xf2074c04103dd 0x10400e403d8082) (w 0xbe020802e803b 0x17a029c04100a5 0x10402a405f8082 0x206401181f88083)))) (q (q (q (w 0x152077c09900ab 0x28c10c40f38762 0x26a04ac22d012a 0x65404a81290596) (w 0x1fc23e84ff07c6 0x1c01c80f502fe 0xfdc04a81948147 0x1e418f88650642)) (q (w 0x10fc11080c309b6 0x1fc23e80a302ca 0x2c00380f502fe 0x245c45a40958072) (w 0x28e04a847d00fe 0x7940a440f787c6 0x3f603f8185032a 0x74c007804f02cd))) (q (q (w 0xa406980fd001a 0x22d407b80a307ca 0x3d40bf807f08fa 0xfda007c0950072) (w 0xb2027c02909de 0x614027808f0fe6 0xc5c094800d06ea 0xb7c17c82fd05c2)) (q (w 0x3640ce804500f2 0xae403f847d0646 0x794106404f801e 0x25603f804f039e) (w 0x940a2831502e5 0x11ec0aa88ed088e 0x24c15c807f08fa 0xc8c0ce8045014e))))) (q (q (q (q (w 0x13c165800f08fa 0x612012c09500fe 0x11ec0aa8447005a 0xb2c23e8323008a) (w 0x9404a807f009e 0x7540aa86d2804b 0xc5c1a1847b12d2 0x6740228025001a)) (q (w 0xb2c007847d0646 0x60c04a807f009e 0x9603e8442801b 0x1e2016c393127d) (w 0x11615c82df0622 0x23c3d084db02e5 0x3c03f802d00c6 0x13740b9402d8306))) (q (q (w 0x13e03f87a10252 0x68c17680bd02a5 0x13c04785c3127e 0x11406581750592) (w 0xae403f847d004a 0x3ec0288183001e 0xcf41fb4025801a 0x58c07c80cb07ca)) (q (w 0x11f407d8025059e 0x5ba012c00f00fe 0x9422b8183059e 0xf8c1fb4045801a) (w 0xb4027808f127e 0xae403c832d0652 0x1140128183001e 0x60c164816e801f)))) (q (q (q (w 0x36006802508ae 0x11f40068723001d 0x3e05587a0801b 0x1652012c3e300e9) (w 0x7c2a98531023a 0x165c5378554803f 0x1163d28080805b 0x3d404d84db02c9)) (q (w 0x1441c82ed02a2 0xe2027c07f07c6 0x86027802105da 0x213a01cc05b0ee1) (w 0xc4c2c6804f840e 0x196c02186a9122e 0xf8c33e801b0072 0x8434f82ed000a))) (q (q (w 0x861d886a88037 0x6e1f1801b1072 0xecc09781870189 0xec402980ea8073) (w 0x5426a86a90cda 0x245c34b40518bfe 0x18b42d285290626 0x144099853f026a)) (q (w 0x1441f188da80a3 0x17fa028c5ff099e 0x23432d405b899e 0x3402a80b50d3e) (w 0x1aa434b866d0762 0x18e33e85ff09aa 0x18a03ac0a90551 0x16940288585002a)))))))) (q (q (q (q (q (q (w 0x1f04354405180b6 0x1a7c32d8043061e 0x19f434b8a8500aa 0xf8c01083a505ae) (w 0x18e097895080b7 0x32203cc78d0d2d 0x341fc806300a2 0x6c021814307c6)) (q (w 0x1e401086a90d2e 0xf8c3d5401b80b6 0x146129806a8043 0xba02dc0290f35) (w 0x1b4485402f87c6 0x146306805080c7 0x14fa036c4830415 0x18b430b85850d76))) (q (q (w 0x1fe267802680f3 0x402046c38b0921 0x32201fc1ff007e 0x1c5c23b808f8766) (w 0x4f4326409587c6 0xb0c26884c50dda 0x181a04dc50d057a 0x11da051c62501da)) (q (w 0x10642cf40a787c6 0x33a065c2c5071e 0x14ca069c043021e 0x25206cc597023a) (w 0x256012800b002a 0x25e1fc8797012d 0x25a075c1171369 0xd343d2409787c6)))) (q (q (q (w 0x2062cb83e30102 0xf8c040834d07f1 0x2408a80eb0103 0x1141fc40eb812a) (w 0x133c021404587c6 0x1141d889a501db 0x45c01380eb0aee 0x2404a81150102)) (q (w 0xbc07680268103 0x204091800901b2 0x132451885a8812b 0x20404a83f90762) (w 0x9c08a83e30012 0xfe401780ec8013 0xecc23b83e30766 0x146401b402f87c6))) (q (q (w 0xc7406a4037822a 0xf3c12186f3006e 0x24941b2834d06a6 0x1e3c1fe83f90062) (w 0x1d2429780cd022a 0x14fc2a185390a8a 0xf402a81bf0232 0x1e3c492834d06ca)) (q (w 0xfe401883a107fa 0x2401783e30766 0x1f0a017c115004e 0xfe4021805d0682) (w 0xbc01bc3e30766 0x3a2017c1150012 0x2401783b3099e 0xff2004c027022a))))) (q (q (q (q (w 0xbe1d9811507c6 0xf60928025003d 0xbe0058009005e 0x49c1d980cf07f1) (w 0x2408a83e3003e 0x17601783050016 0x17401580250249 0xf2015c00b0012)) (q (w 0xb8a02ec00b0012 0x1f41fc80cf00c6 0x2c00383e30172 0xecc06380df005e) (w 0xbe015811500ba 0x37c017808707f1 0x17406383b301b6 0xac003811507c6))) (q (q (w 0x14c06983f8800f 0xbe00880248057 0x45406280390695 0x16d201cc3b3000e) (w 0x5e28580170242 0xe72029c3e3074d 0xf8c1b782dd0046 0x18e0cf863080bb)) (q (w 0xff203ec02d0079 0x10dc08a836b0156 0x2061d983e3071e 0x204285801d0379) (w 0x241f1838f086e 0xff2040c3b3000e 0x20409380170072 0x2408a83e30766)))) (q (q (q (w 0x1e004807d000e 0x1c00880d10079 0xbc00340178012 0xbc03f8168805f) (w 0xac1fe402f8012 0xbc09383e30766 0x1c008801700ae 0x392003c009022a)) (q (w 0xf8c113400988da 0x17c440a8570802f 0x135438480910006 0x34039870511b2) (w 0x5c1f183e50052 0x12200bc3e3038e 0x5c10a402989aa 0xbe01982a88057))) (q (q (w 0xce1898017122d 0x5c3f740398d96 0x1c7401c86a8807b 0x193405b80628073) (w 0x1c02484c70f52 0x70c00b812102d2 0x1c02481930072 0xac18940398072)) (q (w 0x12600b84fe8057 0x4cc055805b0789 0x5c1ed80d7004a 0xe601c86d680af) (w 0x9ac054809d09f1 0x18e365869a80b7 0x185c4fc81e70119 0x2404c814280fb)))))) (q (q (q (q (w 0x5c1da885c8013 0x150c09d80448103 0x27cc187864d0fb2 0x299426486fd0d52) (w 0x1b540e1800d0086 0x17f40a08a78808b 0x21e2fa85f10bd2 0x10740e1800d008a)) (q (w 0xb5c0784045802e 0x81c3d080c1043e 0x125430280dd00f6 0x15c4266806b021a) (w 0x8942f785f50bd2 0x5c02284cf0076 0xe7405e80c88077 0xb4203dc017074a))) (q (q (w 0x149429c853d0582 0x160a048c339100e 0x8e441f825b0322 0xc4c038818f0a82) (w 0xb5c1ce8367122e 0x1b3403b800d0122 0x13ec01a87a106a6 0xec402183f90276)) (q (w 0x11401d84d500d6 0x39c2bc4035802e 0xd432986610cb2 0x13ec3668077001a) (w 0x135403583b10086 0x294400b80450076 0x10c366807709f6 0x11426a806b0762)))) (q (q (q (w 0x21c00b803b001a 0x5c20e803b001a 0x1541d5806c806b 0x5c2418497083a) (w 0x5c40e80348077 0xa60038028806b 0xd44f54045804e 0x21e00381c680db)) (q (w 0xbda048c03500b1 0x7940cd4095806a 0x15c4108827707a2 0x5b402183f711ca) (w 0x1cec0eb80770006 0x1b5c0d581c70026 0x25401a846b00da 0x164001406d802e))) (q (q (w 0xf443a14095806a 0x2142b888e5094e 0x4c39d805d00ee 0x16434b81c714c6) (w 0x1b401a89eb0dae 0x4c04b405d812a 0x1de02e8035038e 0x2162fa89ed0be1)) (w 0x1b403b80918122 0x7780ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312447264809442618846977190068263),(1,1286198),(3,1761313),(4,76473745627640875797987442),(6,15772475506),(7,9187469458837106868369),(9,1884377),(11,223),(12,16980435119),(13,14429339760),(14,999917877552455825),(15,105563317993505),(16,136903627784342),(17,14161666199),(18,118210520391825),(19,442401),(20,450593),(21,1925166),(22,107215269855265),(23,9298023806543120048160),(24,16979484705),(25,1892398),(26,127006546542623),(27,968380033495408754),(28,16644571167),(29,9187518998432672448654),(30,1925351),(31,626472923997175621550437744754),(32,14564294850),(33,121510464962674),(34,33),(35,4169256927072885145629),(36,238),(37,783705504362233888),(38,76473192036149335736828076),(39,75263749806735848192466958),(40,15436791867),(41,118211594469526),(42,127008090284239),(43,9335169510565873950865),(44,15436562487),(45,626468993881331115597394477117),(46,932351788447121439),(47,1121510119689429149),(48,105556270645278),(49,1035891140576272416),(50,139102583791803),(51,8191327260609185595549),(53,14362820694),(54,129205569798175),(55,14765719712),(57,1753174),(58,7084387479604582424608),(59,873804443065516063),(60,7084387479606730293296),(61,7969961822624263749746),(62,62266542362863568897392687),(63,942113),(64,75264192600716640523985070),(65,15705333875),(66,1053955572166475807),(67,1884193),(68,136903761952962),(69,124808731189362),(70,4169428075403664547854),(71,977399326774018182),(72,8634004074134663987231),(73,118211795902578),(77,8486430122641814798470),(78,1139532215182966941),(79,360331405596942367),(81,864793387331739675),(82,508932599234945041),(83,14497276099),(84,864793393506418749),(85,116562259886225),(86,1121515618388508818),(87,136902151078023),(89,999920076575678609),(90,9335174024612338483314),(93,842272097908883612),(95,9187478454487999553681),(97,136905641074802),(101,14430003320),(110,1139547607943094417),(112,7932973737994016137330),(113,1753143),(119,9187518998432672481474),(121,136904701567183),(134,8523395679932774948979),(146,105563586494497),(159,1139532766012244125),(161,1139547609688113266),(166,8633913991687494156302),(172,1139527816330846322),(174,1121522765482541251),(180,105563586183201),(184,1139547610090455154),(187,9150639016132104618097),(188,1949911),(189,1139547610761625714),(196,1139547609687883890),(203,15436218384),(212,846779546363838579),(213,15435522103),(215,15436791923),(217,16644882547),(220,9150625516333104226419),(224,1121522765482598514),(225,2031731),(227,1884374),(236,7084112724291507142688),(249,43525941701110664744263710),(253,1139547610090717298),(259,136903963369553),(265,1134986275297124384),(267,1017931725836279922),(269,508942496047554577),(274,1777779),(275,1753203),(283,1053944574902657067),(285,1139547610627350707),(295,9150454358654194024600),(302,1135035757279961163),(310,35738087759904),(323,102262097829915),(327,1139514622124163105),(347,15705358563),(370,116010960453811),(377,1035942827086372998),(379,15436562490),(393,1425454),(445,4612194960922563051549),(446,119311374639250),(453,472934588944343054),(459,4612194960923368480800),(483,475412500584538248063121621023),(541,67103352463986954932011022),(548,864770297654796320),(565,1925327),(579,1695790),(581,1139540462862344379),(596,70727473672761117879435280),(637,999920078052401309),(651,999917878827925661),(710,113257214238735),(711,136902151077918),(774,1884247),(815,8486340029205837258784),(826,15436611648),(838,116561924391024),(843,1884272),(845,15435980912),(852,2031728),(856,16913465468),(858,105562780344367),(860,35737282281489),(869,62126769430560),(874,2031830),(875,2031846),(876,481917598943272974),(883,68723839295520),(894,16644685902),(897,14362869824),(899,869290946961080477),(900,16913186940),(903,16644751390),(905,16643448862),(906,2031646),(909,136352327270455),(910,16644571200),(925,1884250),(931,8633918497494601515146),(951,563012083009585200),(975,563009333156601885),(976,136903963369680),(984,927847086018650154),(987,3948017612972643049501),(1004,508950193568473105),(1015,15772475614),(1016,562985691509030944),(1026,360331405865246737),(1032,128651249950750),(1034,4612167953620597465117),(1037,122059549286545),(1053,851242456342454304),(1058,1058452027854921882),(1061,950328246959071261),(1063,481935193277063182),(1069,574474002033427431583712329902),(1087,98967590600758),(1091,4611978784841914384401),(1116,8523413693780991524998),(1120,481918149437308975),(1121,1071983720074961031),(1128,113259361722383),(1132,1753178),(1135,15435489310),(1136,1884190),(1137,927847080649941007),(1138,16913318012),(1139,15436726350),(1140,98967590600734),(1146,106113676853264),(1147,4612194984014454849553),(1157,121510397894802),(1174,8191327264458147037330),(1189,10470252679),(1203,508963937799495697),(1205,79168125919262),(1206,127001244287006),(1207,1892559),(1227,869297544030847121),(1231,4612194984014454841361),(1233,14362878105),(1242,16644276252),(1263,16644882462),(1266,136354878455872),(1269,1884275),(1274,1139544861848379573),(1277,927820693310414895),(1285,1135035762783133774),(1293,15436791920),(1294,126458199769116),(1318,9298212961026004484155),(1329,15705358442),(1330,16644915306)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574825 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x1b403b813b0121 0x1642f7405d80ba 0x1c4c01ac03500ba 0x7a4034838a80bb) (w 0x1fbc02c406d92ce 0xb940fd4077802e 0x5c1ce409182e2 0x25e00b83f6812b)) (q (w 0x206a04cc0170a2d 0x5c42d40b7802e 0x2f600b810c8173 0x24b2033c01700cd) (w 0x5c05940c1802e 0x31600b843a8167 0x2fa063c01709f5 0x5c00e40bf802e))) (q (q (w 0xfe00b803e803b 0x53200bc017027d 0x326189896b11a2 0x1222066c4810625) (w 0x71405c40cf838a 0x3460e288b88173 0x1d1a069c7070625 0x71402640d5838a)) (q (w 0x12e0e2804a809b 0x20200cc0190625 0x7140644081838a 0x35e4b780588193) (w 0x32c06cc4d50c71 0xd5c034884e81b7 0xd403b80c880d3 0x37402c801901ae)))) (q (q (q (w 0x34c2c7401980ba 0x15ac05f8527133e 0x16942d1859d0f3e 0xca064c5ab1022) (w 0x16ac06488f5133e 0x164c2d185990b4a 0x16403b80d7006a 0x36a00cc05d0032)) (q (w 0x164400c805d09ae 0xe446f4019806a 0xc40b440358032 0x2200bc115002e) (w 0x2dc09240098086 0x5c1e18089003e 0x5c1e1802c8063 0x4cc05f40178062))) (q (q (w 0x5c411d8090805b 0x16626780770063 0x181c365803305ed 0x17601486170032) (w 0x22600c80390e25 0x15201ac0330069 0xcc15b40918772 0x166044807700b2)) (q (w 0x6ac38e83b10169 0x187c02e84cf0e06 0x6438d40898032 0x188400e83c6816f) (w 0x3cc1d88625149a 0x2dc38181ab0b2a 0x187c316862b0112 0x7602e80770032))))) (q (q (q (q (w 0x19842a2825d1009 0x7405986e70b56 0x25c1a9807700b2 0x6ac07980430762) (w 0x135403980cb00ba 0x22601a84cf09ae 0x7402e80590425 0x8405080c0803b)) (q (w 0x2ac0618093071a 0x10c04b8089003a 0x1cc06580f30762 0xd426b84d50356) (w 0x18200ec05d099e 0x8600e80190072 0x28c31088e30189 0x6431585950c4a))) (q (q (w 0xbc0998212806b 0x10c03780b50032 0x6ac07983b1006a 0x133c26b80cb00ba) (w 0x1cc03b801d0042 0xea00ec02909aa 0x277a010c0ef0592 0x25bc014c0190072)) (q (w 0xadc4f58030805f 0x25bc00e8605005e 0x17a42f5846b072e 0x742ff8019004e) (w 0x242c0a1402f890e 0x221c29d403186fa 0x11c2b840358d3a 0x10fc040403b8006)))) (q (q (q (w 0x1763f886aa80b3 0x197a018c0b10061 0x64314815d004a 0x1f6429d4061805e) (w 0xac34a830f00c2 0x132c2d086570cf2 0x1a6c0d781b3005e 0x704021800e8057)) (q (w 0x86c29681c7001f 0xc01c857104de 0x17a42f785910bfe 0xbc00e80190bd6) (w 0xd5c03e402b8056 0x185c30586130a5e 0x14c2030c02b005e 0x1344035800f00da))) (q (q (w 0x18b431086290996 0xa4015802f0032 0x18e031802a80db 0x184268800f00d5) (w 0x1b4014802f0c26 0x286c0238a1c80c3 0xac017800f005a 0xa4036806300c2)) (q (w 0x50c0468034808f 0x1841d88043040e 0x1ad4014806d00c6 0xac02388d10032) (w 0x50c02e4035805e 0xbc1d88043006a 0xa4036806300c2 0x6401580470d6a)))))) (q (q (q (q (q (w 0x1b4031806100a2 0x4400a809a8053 0x4601780290016 0x9bc15340298066) (w 0x1b62015c0250ad6 0x79c4b6802b11a2 0x16942c985950986 0x4401785a90e1e)) (q (w 0xae01480190072 0x642f5803b0bd1 0x230201ac029003a 0x78401680010152) (w 0x7343d8826d03ba 0x3411b869f0392 0x10741d8806b099a 0x1a2c00e802b0022))) (q (q (w 0x163430b80190c5a 0x601780350052 0x64316802d00e9 0x16a015c0350056) (w 0x19c355868d0652 0x1e402587f10132 0x1ac05e802b0d6a 0x31434f800d099a)) (q (w 0x1634000867d050e 0x185c32d85a50052 0xbc00c80350c5a 0x9c00e85ef0022) (w 0x461298001803a 0x66000817900c9 0x200ec2650001 0xa040004027850a)))) (q (q (q (w 0xae42280008053 0x2017c48b0001 0x3540004035932e 0xee05d80008073) (w 0x762023c1a90001 0xa3c00040118022 0x14610b80008097 0x202dc0650001)) (q (w 0x1f640cb4001809a 0x298c39d800f061e 0x238434b81c711ce 0x27ac0248487019a) (w 0xb400f400f8dae 0xcc007402d824a 0x1c2400888d8801f 0x8b44fa401180e6))) (q (q (w 0x6e2000c15b0002 0x230c06840218042 0x8600784830042 0x17fc019c6cb001d) (w 0x17d43db8570809b 0x6d401783cf013a 0x4122887f008e 0x16402685eb004e)) (q (w 0x17c426681c300e6 0xbe2fe8083001e 0x27ac0178021044d 0xf426785910106) (w 0x7cc2d2402193d6 0x20540018570805f 0x17f42f886050bea 0x16444f5803d008f))))) (q (q (q (q (w 0x89a010c021099e 0x8944f5802100aa 0x1b2c4f2402180fe 0x36010800c809b) (w 0x16604b82f300f5 0x7c025815900ad 0x1a5a00fc02102d2 0x3433a800f0d96)) (q (w 0x6a006c00d010e 0x12e01080338066 0x1c74021804f0c49 0x3c310862b11c6) (w 0x12e006804b0042 0xf5c0c4883b0bfd 0x8400780b50082 0x1c241bd85fe8083))) (q (q (w 0x135400185710082 0x1cc30687030daa 0x106022800f0096 0x1b2c33a404b92de) (w 0x84007801b0096 0x5c401881fa809f 0x84025800d056e 0x1343544031809e)) (q (w 0xc6007804b0062 0x5e0188017003d 0x5c00880f30081 0x71a00fc675002f) (w 0x5c010801f0066 0x5c02786d4802f 0x1c01686d4802f 0x2436b4007802e)))) (q (q (q (w 0x8400c847d00b6 0x10c0c44009800e 0x2142c840178042 0x93c09d81770992) (w 0x3c00b80010036 0x84003805b004e 0xac05740018012 0x10c06380591296)) (q (w 0x84003803d0762 0xf40e3803d0dae 0x10d405284a88013 0x7404580b9031a) (w 0x1ec002894b0072 0xa416b825d012a 0xec09d809f066e 0x1e84063806f06a6))) (q (q (w 0x6c11f82450086 0x1c401080070762 0x2400080e3001e 0x4ec4fd848e800b) (w 0x10c3d0806f06a6 0x8432d800f0762 0x40028a0b01c6 0x23a2002c0070012)) (q (w 0x4ec122823f006a 0x16642d185ab005e 0x1c0048001001e 0x5c0028046802f) (w 0x12406780090002 0x150a002c009001e 0x205403489b5004a 0x299435884c90d02))))))) (q (q (q (q (w 0x1b5400780210036 0x1400480010dfa 0x1c540048001008e 0x164b78001800a) (w 0xcb401180ad007d 0x9c0c4817b03f6 0x6423f82b700a2 0x1b5c010800700b6)) (q (w 0x19e2004c0050002 0x3042d085811096 0x239400984d300a2 0xadc004805f038e) (w 0x1c000802108d6 0x212c2fa4007800a 0x8402883b10182 0x71c00185710b22))) (q (q (w 0x11ac15b80070c0a 0x1b5c00480050002 0x11240074001800a 0x4dc07080108007) (w 0x1600080310042 0x1ad404888f70c41 0x18b400287030a62 0x34007862b0c66)) (q (w 0xa003c0010062 0x1c74001c007000a 0x29943b786b0800f 0xffc00d835303ce) (w 0xc4006800f026e 0x15402180070006 0x112401080010766 0xc36a8007001e)))) (q (q (w 0x65a003c6750007 0xc00280070d72 0x268a001c045001e 0x409c8021006e) (w 0xe00580018006 0x2002c2bd0001 0x5400040078572 0x14c04780a68013)) (w 0x1400080030012 0x17bc00080d9000e 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h55 h59 h79 h91 h92 h95 h109 h112 h120 h123 h125 h128 h143
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574825 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1232 u120 120),Z2488,(R Z4047 u91 91)⟩,⟨(R Z352 u79 79),Z1528,(R u127 Z2847 127),(R Z4131 u109 109)⟩,⟨Z713,(R u98 Z1836 98),Z3317,Z713⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2151 98),Z3955,(R u92 (R u82 Z1007 82) 92)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1287 u91 91),(R u59 Z2603 59),Z4067⟩,⟨(R u65 Z434 65),Z1548,(R (R Z2960 u123 123) u125 125),Z4159⟩,⟨Z785,(R u98 Z1936 98),Z3868,Z785⟩,⟨Z1064,(R Z2219 u123 123),(R Z3975 u79 79),Z1064⟩⟩,⟨⟨(R u65 Z225 65),(R u92 Z1436 92),Z2682,Z4092⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),Z3017,Z519⟩,⟨(R u18 (R u1 Z838 1) 18),Z1990,Z3915,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1121 82),(R u112 Z2267 112),(R Z3998 u109 109),(R u82 Z1121 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1495 u95 95) u125 125),(R Z2751 u125 125),Z4113⟩,⟨Z618,Z1780,(R u92 Z3117 92),Z618⟩,⟨(R u82 (R Z916 u66 66) 82),(R u112 Z2052 112),Z3935,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1187,(R Z2380 u109 109),(R Z4030 u120 120),Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1236,Z2538,Z4052⟩,⟨Z382,Z1533,(R Z2855 u120 120),Z4144⟩,⟨Z718,(R u98 Z1841 98),Z3328,Z718⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z2161 98),Z3959,(R u92 (R u82 Z1011 82) 92)⟩⟩,⟨⟨Z141,(R u82 Z1319 82),Z2632,Z4073⟩,⟨(R u65 Z446 65),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2966,(R Z4163 u120 120)⟩,⟨Z794,(R u98 Z1943 98),Z3899,Z794⟩,⟨Z1072,(R u112 Z2250 112),(R Z3979 u79 79),Z1072⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1440 92),Z2700,Z4097⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1735 98),(R u63 (R u59 Z3025 59) 63),(R (R Z559 u79 79) u91 91)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2006,(R Z3919 u79 79),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z2299 u47 47) u61 61) u173 173),Z4012,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z310,(R (R Z1499 u95 95) u125 125),Z2767,Z4118⟩,⟨Z630,Z1790,(R (R (R Z3199 u61 61) u64 64) u190 190),Z630⟩,⟨Z935,Z2076,Z3939,Z935⟩,⟨Z1192,(R u112 Z2462 112),(R Z4034 u91 91),Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1267,(R u34 (R u18 Z2560 18) 34),Z4058⟩,⟨Z395,Z1538,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4150⟩,⟨Z722,Z1881,Z3500,Z722⟩,⟨Z1038,(R u59 Z2184 59),(R (R Z3964 u79 79) u91 91),Z1038⟩⟩,⟨⟨Z185,(R u92 (R u82 Z1328 82) 92),(R Z2645 u123 123),Z4077⟩,⟨(R u65 Z452 65),(R u92 Z1649 92),Z2994,Z4167⟩,⟨Z817,Z1955,Z3903,Z817⟩,⟨(R u82 Z1107 82),(R u112 Z2255 112),(R Z3984 u91 91),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1446 92),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4103⟩,⟨Z565,(R u98 Z1740 98),(R u63 (R u59 Z3035 59) 63),Z565⟩,⟨(R u82 Z902 82),Z2010,Z3924,(R u82 Z902 82)⟩,⟨(R Z1176 u95 95),Z2339,Z4019,(R Z1176 u95 95)⟩⟩,⟨⟨Z320,Z1504,Z2789,Z4122⟩,⟨Z652,Z1794,Z3221,Z652⟩,⟨Z962,Z2100,(R Z3944 u91 91),Z962⟩,⟨Z1211,(R u112 Z2468 112),(R Z4038 u91 91),Z1211⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z1282 u91 91),(R u98 (R u82 Z2586 82) 98),Z4062⟩,⟨Z403,Z1542,Z2947,Z4155⟩,⟨Z779,(R Z1903 u109 109),Z3706,Z779⟩,⟨Z1057,Z2209,(R Z3969 u79 79),Z1057⟩⟩,⟨⟨(R Z190 u66 66),(R u59 Z1356 59),Z2664,Z4082⟩,⟨Z498,(R u98 (R u65 Z1689 65) 98),Z3003,Z498⟩,⟨(R u112 Z822 112),(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z3908 u109 109),(R u112 Z822 112)⟩,⟨(R u82 Z1114 82),Z2259,Z3993,(R u82 Z1114 82)⟩⟩,⟨⟨Z287,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2739,Z4109⟩,⟨(R u92 Z607 92),Z1763,(R u59 Z3073 59),(R u92 Z607 92)⟩,⟨(R u82 Z909 82),Z2030,Z3929,(R u82 Z909 82)⟩,⟨(R Z1181 u95 95),(R u112 Z2370 112),(R Z4024 u109 109),(R Z1181 u95 95)⟩⟩,⟨⟨(R Z347 u79 79),Z1515,(R Z2802 u120 120),(R Z4127 u109 109)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1826 98),(R (R Z3227 u125 125) u128 128),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z997 82),(R Z2116 u109 109),Z3949,(R u82 Z997 82)⟩,⟨Z1222,(R (R u112 Z2484 112) u128 128),(R Z4043 u91 91),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1233 u120 120),Z2512,(R Z4048 u91 91)⟩,⟨Z353,Z1529,(R u127 Z2849 127),(R Z4132 u109 109)⟩,⟨Z715,(R u98 Z1837 98),Z3318,Z715⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3956,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1293 18),Z2623,Z4068⟩,⟨(R u65 Z437 65),Z1552,(R (R Z2961 u123 123) u125 125),Z4160⟩,⟨Z788,(R u98 Z1937 98),Z3895,Z788⟩,⟨Z1065,(R Z2220 u123 123),(R Z3976 u79 79),Z1065⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1437 92),Z2693,Z4093⟩,⟨Z531,(R u98 Z1730 98),(R u63 (R u59 Z3019 59) 63),Z531⟩,⟨(R u18 (R u1 Z840 1) 18),Z1997,Z3916,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1126,(R u112 Z2268 112),Z4006,Z1126⟩⟩,⟨⟨Z300,(R (R Z1496 u95 95) u125 125),(R Z2752 u125 125),(R Z4114 u109 109)⟩,⟨Z621,Z1781,(R (R Z3118 u123 123) u128 128),Z621⟩,⟨Z917,(R u112 Z2055 112),(R Z3936 u120 120),Z917⟩,⟨Z1189,(R u127 (R u112 Z2414 112) 127),Z4031,Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1247,Z2539,Z4053⟩,⟨Z383,Z1534,(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4145 u120 120)⟩,⟨Z719,Z1850,Z3488,Z719⟩,⟨(R u82 Z1012 82),(R u98 Z2163 98),Z3960,(R u82 Z1012 82)⟩⟩,⟨⟨Z172,(R u82 Z1322 82),(R Z2641 u123 123),Z4074⟩,⟨(R u65 Z447 65),(R (R (R Z1630 u31 31) u64 64) u160 160),Z2977,(R Z4164 u120 120)⟩,⟨Z814,(R u98 Z1944 98),Z3900,Z814⟩,⟨Z1074,Z2252,(R Z3980 u79 79),Z1074⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R Z1441 u91 91) 92),Z2710,Z4098⟩,⟨(R (R Z561 u79 79) u91 91),(R u98 Z1736 98),(R u63 (R u59 Z3029 59) 63),(R (R Z561 u79 79) u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2007,Z3921,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z2300 u47 47) u61 61) u173 173),Z4014,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z314,Z1500,Z2768,Z4119⟩,⟨Z632,Z1791,(R (R (R Z3200 u61 61) u64 64) u190 190),Z632⟩,⟨Z941,Z2088,(R Z3940 u79 79),Z941⟩,⟨Z1200,(R u112 Z2463 112),(R Z4035 u91 91),Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1268,(R u34 (R u18 Z2561 18) 34),Z4059⟩,⟨Z400,Z1539,Z2912,Z4152⟩,⟨Z723,Z1888,Z3553,Z723⟩,⟨Z1051,Z2198,(R Z3965 u79 79),Z1051⟩⟩,⟨⟨Z186,(R u92 (R u82 Z1329 82) 92),(R Z2646 u123 123),Z4078⟩,⟨Z486,(R (R Z1656 u95 95) u128 128),Z2995,Z486⟩,⟨(R u112 Z818 112),Z1958,Z3905,(R u112 Z818 112)⟩,⟨(R u82 Z1108 82),(R u112 Z2256 112),Z3986,(R u82 Z1108 82)⟩⟩,⟨⟨Z244,Z1447,Z2730,(R Z4104 u109 109)⟩,⟨(R u92 Z594 92),(R u98 Z1742 98),(R u63 (R u59 Z3036 59) 63),(R u92 Z594 92)⟩,⟨(R u82 Z903 82),Z2011,Z3925,(R u82 Z903 82)⟩,⟨(R Z1177 u95 95),(R u112 Z2367 112),Z4021,(R Z1177 u95 95)⟩⟩,⟨⟨Z329,Z1507,Z2799,Z4123⟩,⟨(R (R Z666 u79 79) u109 109),Z1795,(R (R Z3224 u125 125) u128 128),(R (R Z666 u79 79) u109 109)⟩,⟨(R Z964 u91 91),Z2106,Z3945,(R Z964 u91 91)⟩,⟨Z1213,(R u112 Z2470 112),(R Z4039 u91 91),Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1283 u91 91),(R u98 (R u82 Z2587 82) 98),Z4063⟩,⟨Z404,Z1545,Z2948,Z4156⟩,⟨Z780,(R Z1904 u109 109),Z3774,Z780⟩,⟨Z1058,Z2211,(R Z3970 u79 79),Z1058⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R Z1362 u28 28) u31 31) u155 155),Z2665,(R Z4083 u109 109)⟩,⟨(R Z509 u66 66),(R u98 (R u65 Z1692 65) 98),Z3004,(R Z509 u66 66)⟩,⟨(R u112 Z823 112),(R (R (R Z1984 u47 47) u55 55) u167 167),Z3912,(R u112 Z823 112)⟩,⟨(R u82 Z1115 82),(R u112 Z2261 112),Z3995,(R u82 Z1115 82)⟩⟩,⟨⟨Z288,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2747 u125 125),(R Z4110 u120 120)⟩,⟨(R u92 Z608 92),Z1764,Z3111,(R u92 Z608 92)⟩,⟨(R u82 Z910 82),(R u112 Z2039 112),(R Z3930 u109 109),(R u82 Z910 82)⟩,⟨Z1182,(R u112 Z2371 112),Z4027,Z1182⟩⟩,⟨⟨(R Z348 u79 79),Z1516,(R Z2805 u120 120),(R Z4128 u109 109)⟩,⟨Z701,(R u98 Z1827 98),(R Z3229 u128 128),Z701⟩,⟨(R u92 (R u82 Z998 82) 92),Z2117,Z3950,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1225,(R (R u112 Z2485 112) u128 128),(R Z4044 u91 91),Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1234 u120 120),Z2525,(R Z4049 u91 91)⟩,⟨(R Z378 u136 136),Z1530,(R u127 Z2850 127),Z4142⟩,⟨Z716,(R u98 Z1838 98),Z3319,Z716⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),(R Z3957 u120 120),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1306 18),Z2624,(R Z4069 u109 109)⟩,⟨(R u65 Z440 65),Z1606,(R (R Z2964 u123 123) u125 125),Z4161⟩,⟨Z789,(R u98 Z1938 98),Z3896,Z789⟩,⟨Z1069,(R Z2221 u123 123),(R (R Z3977 u79 79) u120 120),Z1069⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1438 92),(R Z2696 u120 120),Z4094⟩,⟨Z542,(R u98 Z1731 98),(R u63 (R u59 Z3023 59) 63),Z542⟩,⟨(R u82 (R u65 Z859 65) 82),Z2002,Z3917,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1129,Z2273,Z4007,Z1129⟩⟩,⟨⟨Z308,(R (R Z1497 u95 95) u125 125),Z2753,Z4116⟩,⟨Z622,Z1782,Z3177,Z622⟩,⟨Z922,(R Z2060 u120 120),Z3937,Z922⟩,⟨Z1190,(R u127 (R u112 Z2416 112) 127),Z4032,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1248,(R u34 (R u18 Z2551 18) 34),Z4054⟩,⟨Z384,Z1535,(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4146 u120 120)⟩,⟨Z720,Z1852,Z3489,Z720⟩,⟨Z1023,Z2166,(R Z3962 u79 79),Z1023⟩⟩,⟨⟨Z176,(R u82 Z1323 82),(R Z2642 u123 123),(R Z4075 u120 120)⟩,⟨(R u65 Z449 65),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2978,Z4165⟩,⟨Z815,(R u98 Z1948 98),(R Z3901 u91 91),Z815⟩,⟨(R u18 Z1087 18),Z2253,Z3982,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R Z1442 u91 91) 92),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4100⟩,⟨(R (R Z563 u79 79) u91 91),(R u98 Z1737 98),(R u63 (R u59 Z3030 59) 63),(R (R Z563 u79 79) u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2008,Z3922,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z2302 u47 47) u61 61) u173 173),(R Z4017 u91 91),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z317,Z1501,Z2787,(R Z4120 u120 120)⟩,⟨Z634,Z1792,(R (R (R Z3201 u61 61) u64 64) u190 190),Z634⟩,⟨Z949,Z2093,Z3942,Z949⟩,⟨Z1202,(R u112 Z2465 112),(R Z4036 u91 91),Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1271,(R u98 (R u82 Z2577 82) 98),Z4060⟩,⟨Z401,Z1540,Z2922,Z4153⟩,⟨Z777,Z1894,Z3613,Z777⟩,⟨Z1052,Z2200,(R Z3966 u79 79),Z1052⟩⟩,⟨⟨Z187,(R u82 Z1331 82),Z2647,Z4080⟩,⟨Z491,(R u34 (R u1 Z1668 1) 34),Z2997,Z491⟩,⟨(R u112 Z819 112),(R (R (R Z1979 u47 47) u55 55) u167 167),Z3906,(R u112 Z819 112)⟩,⟨(R u82 Z1109 82),Z2257,Z3988,(R u82 Z1109 82)⟩⟩,⟨⟨Z275,(R (R (R Z1469 u31 31) u61 61) u157 157),Z2733,Z4107⟩,⟨(R u92 Z597 92),(R u98 (R Z1745 u66 66) 98),(R u63 (R u59 Z3037 59) 63),(R u92 Z597 92)⟩,⟨(R u82 Z906 82),Z2017,Z3927,(R u82 Z906 82)⟩,⟨(R Z1179 u95 95),(R u112 Z2368 112),Z4022,(R Z1179 u95 95)⟩⟩,⟨⟨Z332,Z1509,(R Z2800 u120 120),(R Z4125 u109 109)⟩,⟨(R (R Z667 u79 79) u109 109),Z1798,(R (R Z3225 u125 125) u128 128),(R (R Z667 u79 79) u109 109)⟩,⟨(R Z967 u91 91),(R Z2112 u109 109),Z3946,(R Z967 u91 91)⟩,⟨Z1214,(R u112 Z2474 112),(R (R Z4040 u91 91) u109 109),Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1285 u91 91),Z2594,Z4064⟩,⟨Z405,Z1546,Z2958,Z4157⟩,⟨Z782,Z1905,Z3800,Z782⟩,⟨Z1059,(R Z2217 u123 123),(R (R Z3971 u79 79) u109 109),Z1059⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1432 92),Z2671,(R Z4084 u109 109)⟩,⟨(R Z510 u66 66),(R u98 (R u65 Z1694 65) 98),Z3010,(R Z510 u66 66)⟩,⟨(R Z824 u79 79),Z1985,Z3913,(R Z824 u79 79)⟩,⟨(R u82 Z1119 82),(R u112 Z2262 112),Z3996,(R u82 Z1119 82)⟩⟩,⟨⟨Z293,Z1478,(R Z2748 u125 125),Z4111⟩,⟨(R u92 Z611 92),Z1777,(R u92 Z3112 92),(R u92 Z611 92)⟩,⟨(R u82 Z912 82),(R u112 Z2042 112),Z3933,(R u82 Z912 82)⟩,⟨Z1184,Z2374,Z4028,Z1184⟩⟩,⟨⟨(R Z350 u79 79),Z1520,(R u127 Z2843 127),(R (R Z4129 u109 109) u120 120)⟩,⟨Z704,(R u98 Z1828 98),(R u127 Z3260 127),Z704⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),(R Z3951 u109 109),(R u82 Z999 82)⟩,⟨(R Z1230 u120 120),(R (R u112 Z2486 112) u128 128),(R Z4045 u91 91),(R Z1230 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1235,Z2537,Z4050⟩,⟨Z380,Z1532,(R u127 Z2852 127),Z4143⟩,⟨Z717,(R u98 Z1839 98),Z3327,Z717⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z2160 98),Z3958,(R u92 (R u82 Z1010 82) 92)⟩⟩,⟨⟨Z139,(R u92 (R u82 Z1316 82) 92),Z2630,Z4072⟩,⟨(R u65 Z443 65),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2965,(R Z4162 u120 120)⟩,⟨Z791,(R u98 Z1942 98),(R Z3897 u79 79),Z791⟩,⟨Z1070,(R Z2222 u123 123),(R Z3978 u79 79),Z1070⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1439 92),(R Z2699 u120 120),(R Z4096 u120 120)⟩,⟨Z547,(R u98 Z1732 98),(R u63 (R u59 Z3024 59) 63),Z547⟩,⟨(R u82 (R u65 Z862 65) 82),Z2005,Z3918,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R (R (R Z2297 u47 47) u61 61) u173 173),Z4011,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z309,(R Z1498 u125 125),Z2755,Z4117⟩,⟨Z628,Z1789,(R (R (R Z3198 u61 61) u64 64) u190 190),Z628⟩,⟨Z934,Z2064,Z3938,Z934⟩,⟨Z1191,(R u127 Z2425 127),Z4033,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1259,(R u34 (R u18 Z2557 18) 34),(R Z4055 u109 109)⟩,⟨Z392,Z1536,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4148⟩,⟨Z721,Z1866,Z3496,Z721⟩,⟨Z1027,Z2170,(R Z3963 u79 79),Z1027⟩⟩,⟨⟨Z184,(R u92 (R u82 Z1325 82) 92),(R Z2644 u123 123),Z4076⟩,⟨(R u65 Z450 65),(R u92 Z1644 92),Z2992,Z4166⟩,⟨(R u112 Z816 112),(R u98 Z1950 98),Z3902,(R u112 Z816 112)⟩,⟨(R u82 Z1103 82),(R u112 Z2254 112),(R Z3983 u91 91),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R Z1444 u91 91) 92),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4102⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1739 98),(R u63 (R u59 Z3031 59) 63),(R (R Z564 u79 79) u91 91)⟩,⟨(R u82 Z901 82),Z2009,(R Z3923 u91 91),(R u82 Z901 82)⟩,⟨Z1158,Z2329,Z4018,Z1158⟩⟩,⟨⟨Z318,Z1503,Z2788,Z4121⟩,⟨Z650,Z1793,Z3220,Z650⟩,⟨Z950,Z2094,Z3943,Z950⟩,⟨Z1210,(R u112 Z2466 112),(R Z4037 u91 91),Z1210⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1280,(R u98 (R u82 Z2583 82) 98),(R Z4061 u120 120)⟩,⟨Z402,Z1541,Z2946,(R Z4154 u120 120)⟩,⟨Z778,(R Z1900 u109 109),Z3641,Z778⟩,⟨Z1053,Z2207,(R Z3968 u79 79),Z1053⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1332 82),Z2652,Z4081⟩,⟨Z497,(R u34 (R u1 Z1669 1) 34),Z2998,Z497⟩,⟨(R u112 Z821 112),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3907,(R u112 Z821 112)⟩,⟨(R u82 Z1113 82),Z2258,Z3992,(R u82 Z1113 82)⟩⟩,⟨⟨Z276,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2736,Z4108⟩,⟨Z606,Z1746,Z3071,Z606⟩,⟨(R u82 Z907 82),Z2021,Z3928,(R u82 Z907 82)⟩,⟨(R Z1180 u95 95),(R u112 Z2369 112),Z4023,(R Z1180 u95 95)⟩⟩,⟨⟨Z333,Z1510,(R Z2801 u120 120),(R Z4126 u109 109)⟩,⟨(R (R Z668 u79 79) u109 109),Z1799,(R (R Z3226 u125 125) u128 128),(R (R Z668 u79 79) u109 109)⟩,⟨(R u18 Z971 18),(R Z2115 u109 109),Z3948,(R u18 Z971 18)⟩,⟨Z1216,(R (R u112 Z2482 112) u128 128),(R Z4042 u91 91),Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1286,(R u59 Z2602 59),Z4066⟩,⟨Z406,Z1547,(R (R Z2959 u123 123) u125 125),(R Z4158 u120 120)⟩,⟨Z783,(R u98 Z1932 98),Z3866,Z783⟩,⟨Z1063,Z2218,(R Z3974 u79 79),Z1063⟩⟩,⟨⟨(R u65 Z221 65),(R u92 Z1433 92),Z2681,Z4090⟩,⟨Z518,(R u98 (R u65 Z1695 65) 98),Z3016,Z518⟩,⟨(R u18 (R u1 Z833 1) 18),Z1988,(R Z3914 u120 120),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),(R u112 Z2266 112),(R Z3997 u109 109),(R u82 Z1120 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1481,(R Z2750 u125 125),Z4112⟩,⟨Z613,Z1778,(R u92 Z3113 92),Z613⟩,⟨(R u82 Z914 82),(R u112 Z2046 112),Z3934,(R u82 Z914 82)⟩,⟨Z1186,Z2375,Z4029,Z1186⟩⟩,⟨⟨(R Z351 u79 79),Z1527,(R u127 Z2846 127),(R Z4130 u109 109)⟩,⟨Z706,(R u98 Z1829 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z706⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3954,(R u82 Z1000 82)⟩,⟨(R Z1231 u120 120),(R (R u112 Z2487 112) u128 128),(R (R Z4046 u91 91) u120 120),(R Z1231 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
