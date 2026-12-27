import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2573632 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 15435874371) (lf 548871) (lf 548871)) (lf 32439284424723) (lf 119311441649815) (lf 3195173)) (node (lf 172051) (lf 9150449853405433495704) (lf 14564335777) (lf 3309923)) (node (lf 10738704532) (lf 127008023044231) (lf 16175177963) (lf 128652524994576)) (node (lf 11342766217) (lf 114912858316945) (lf 16712114357) (lf 13825761358))) (node (node (node (lf 4764917767) (lf 128657222615126) (lf 4764917767) (lf 4764917767)) (lf 8929061901273753084066) (lf 136903762043093) (lf 3211569)) (node (lf 99516339658901) (lf 4362592315) (lf 860261) (lf 3244397)) (node (lf 35736342700049) (lf 15638077641) (lf 1695919) (lf 10201374744)) (node (lf 129205167055019) (lf 63227757764691) (lf 136905574121688) (lf 105564793733166))) (node (node (node (lf 110511187435657) (lf 131956831289446) (lf 110511187435657) (lf 110511187435657)) (lf 101717107957911) (lf 1794139) (lf 3473729)) (node (lf 47830836371463) (lf 12953518256) (lf 13282160193960349040712) (lf 3342709)) (node (lf 1368227) (lf 129207314768011) (lf 16175145169) (lf 14631010394)) (node (lf 97318524510375) (lf 1089990970954121427) (lf 8658034801) (lf 119858981978166))) (node (node (lf 43433863667727) (lf 106115288719529) (lf 1810645) (lf 3539279)) (node (lf 48932092846089) (lf 47834058006599) (lf 59930564976683) (lf 3539327)) (node (lf 10846928735012479320070) (lf 1695823) (lf 134706483585203) (lf 14630469662)) (node (lf 97318524493969) (lf 16443449557) (lf 3514795) (lf 133053390143546)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 11289668611578869858322) (lf 118761685926038) (lf 3326245)) (node (lf 417811) (lf 483379) (lf 14765654176) (lf 3457383)) (node (lf 14765236372) (lf 1035945575462789254) (lf 16175177901) (lf 10470227992)) (node (lf 15637815465) (lf 14027448465) (lf 70926621122665) (lf 14631067738))) (node (node (node (lf 11208302727) (lf 14630559834) (lf 11208302727) (lf 11208302727)) (lf 16443154611) (lf 14564384921) (lf 3309875)) (node (lf 954862087519248530) (lf 4228341815) (lf 57731273252903) (lf 3441009)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 62129722695761) (lf 133051108442136)) (node (lf 15906218155) (lf 63227757748243) (lf 136904768684216) (lf 119858445107246))) (node (node (node (lf 11476787339) (lf 133056611369066) (lf 11476787339) (lf 11476787339)) (lf 101167352135830) (lf 120960977617098) (lf 3178821)) (node (lf 100615582834823) (lf 106115221553312) (lf 136904835915977) (lf 3449251)) (node (lf 19596607522) (lf 5436448843) (lf 132507057660081) (lf 16107405424)) (node (lf 792729753094504590) (lf 1089990970954113170) (lf 3187075) (lf 131953610063926))) (node (node (lf 113811198697611) (lf 136901614297257) (lf 1810589) (lf 3408215)) (node (lf 119307817394327) (lf 47834057990151) (lf 1630361895557480490) (lf 9663963152)) (node (lf 96218610196615) (lf 12322848423038629232654) (lf 134156727763122) (lf 16107044894)) (node (lf 106114751766673) (lf 16443416725) (lf 3178773) (lf 117660629778496)))) (node (node (node (node (lf 89070240874630) (lf 126457662455886) (lf 89070240874630) (lf 89070240874630)) (lf 133602945179827) (lf 1777753) (lf 3162411)) (node (lf 12013707411) (lf 12550815914) (lf 63229100089443) (lf 3228009)) (node (lf 4228112407) (lf 7047028807) (lf 1974503) (lf 95667712540696)) (node (lf 1400875) (lf 132505178579089) (lf 13872528070710125199448) (lf 15704809578))) (node (node (node (lf 11208417415) (lf 133055537627226) (lf 11208417415) (lf 11208417415)) (lf 1499191) (lf 16711885013) (lf 3473719)) (node (lf 17044108140551) (lf 4228309023) (lf 1612345298024710182) (lf 3359091)) (node (lf 10805780625) (lf 12175328519691929477186) (lf 62129454063665) (lf 1335452)) (node (lf 26941189349415) (lf 133605092925651) (lf 1999068) (lf 131953073193006))) (node (node (node (lf 1171471) (lf 136355683172466) (lf 1171471) (lf 1171471)) (lf 1515577) (lf 1810525) (lf 3162439)) (node (lf 118209782145159) (lf 811075) (lf 136905372803241) (lf 3219847)) (node (lf 1417385) (lf 7315529805) (lf 64329148424243) (lf 1335326)) (node (lf 62125695688721) (lf 5704933397) (lf 3252619) (lf 12482797626))) (node (node (lf 1187857) (lf 136901614280857) (lf 6376087631) (lf 3539287)) (node (lf 7969822186296669536392) (lf 98531217785703672605851654) (lf 130307900334251) (lf 102264245534736)) (node (lf 127005875364007) (lf 13893198023) (lf 1675403390463279188) (lf 12214255651)) (node (lf 132504104607913) (lf 48934106488855) (lf 3490073) (lf 128655746220096)))) (node (node (node (node (lf 1543626759) (lf 136353267253326) (lf 1543626759) (lf 1543626759)) (lf 133603213631667) (lf 48934106505241) (lf 3440943)) (node (lf 14161436819) (lf 12550815914) (lf 128658297348258) (lf 3441003)) (node (lf 1318945) (lf 14564270279) (lf 1925327) (lf 10201096216)) (node (lf 102816082665643) (lf 16174948497) (lf 13872528070709319761976) (lf 16643981347))) (node (node (node (lf 40133852274697) (lf 16107044965) (lf 40133852274697) (lf 40133852274697)) (lf 11437260579666835947558) (lf 14564270233) (lf 3277117)) (node (lf 30238650327059) (lf 4362543137) (lf 1044962122311188646) (lf 3506547)) (node (lf 319523) (lf 120410282221707) (lf 13577380161131920359472) (lf 12886179904)) (node (lf 11142112670088899674150) (lf 133605361377491) (lf 1056863) (lf 105565330604086))) (node (node (lf 43433863553039) (lf 66524816023577) (lf 14832853149) (lf 3408207)) (node (lf 963870386017198214) (lf 1745097) (lf 1080992019110232232) (lf 3408255)) (node (lf 1368103) (lf 14832771277) (lf 1666395641519685682) (lf 12885426206)) (node (lf 106114751783085) (lf 14832804051) (lf 3326211) (lf 12483076154))) (node (node (lf 936845490254913678) (lf 136901614182553) (lf 6375989279) (lf 3539291)) (node (lf 6107160595) (lf 127007083520135) (lf 1941613) (lf 117657408552976)) (node (lf 8486285992611741450374) (lf 62127843434569) (lf 136905641320629) (lf 12885426211)) (node (lf 8855234388183685070992) (lf 12617996333166656798742) (lf 3473695) (lf 13825065027))))) (node (node (node (node (node (lf 1161964990027153414) (lf 15704342595) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 63225878470707) (lf 118211661586583) (lf 3227941)) (node (lf 188435) (lf 9150449853405299277976) (lf 14765719760) (lf 3359079)) (node (lf 120957017759892) (lf 1035945575865450695) (lf 15906726093) (lf 131951059927056)) (node (lf 15637749927) (lf 14027448521) (lf 16443416757) (lf 14362001443))) (node (node (node (lf 4765048839) (lf 131955757547606) (lf 4765048839) (lf 4765048839)) (lf 8929043885775664726162) (lf 119311441764505) (lf 3244337)) (node (lf 117108525703317) (lf 4362592311) (lf 893029) (lf 3342701)) (node (lf 88521223381137) (lf 14027399305) (lf 1080992568866095278) (lf 126454038577176)) (node (lf 129205167022219) (lf 63228026200147) (lf 136905574121656) (lf 11677491246))) (node (node (node (lf 110512261243017) (lf 133056342933606) (lf 110512261243017) (lf 110512261243017)) (lf 101717107859607) (lf 6107586635) (lf 3506497)) (node (lf 47832447049751) (lf 12953518240) (lf 13282196222757368004680) (lf 3252619)) (node (lf 1400995) (lf 981897982156300426) (lf 16175145137) (lf 1278053)) (node (lf 11879702699) (lf 981902380739747986) (lf 8658034753) (lf 12214640694))) (node (node (lf 113809185431691) (lf 106115288719513) (lf 14832803997) (lf 3244369)) (node (lf 84628054252200188107210772) (lf 56630151028807) (lf 1630362445917470794) (lf 83572547584016)) (node (lf 10847144907794593103878) (lf 12322848423588720623686) (lf 133605898215603) (lf 827422)) (node (lf 132503030849705) (lf 14564368533) (lf 3547567) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 117661569302606) (lf 1204363) (lf 1204363)) (lf 11289920815357025861650) (lf 972895731106496662) (lf 3162407)) (node (lf 679955) (lf 483371) (lf 14497218720) (lf 3506535)) (node (lf 120957017759892) (lf 1035945575865442438) (lf 15906480301) (lf 10200793112)) (node (lf 12416524425) (lf 132505178595473) (lf 66528306077785) (lf 15435874339))) (node (node (node (lf 10134610055) (lf 126458467762266) (lf 10134610055) (lf 10134610055)) (lf 12416622741) (lf 136903762043081) (lf 3359031)) (node (lf 1237015) (lf 4228341807) (lf 1612345848116297798) (lf 3457393)) (node (lf 10805813393) (lf 1663051) (lf 62129722695729) (lf 136349643374616)) (node (lf 15906250925) (lf 63228026183699) (lf 16443613405) (lf 11677769774))) (node (node (node (lf 13624270987) (lf 136355146301546) (lf 13624270987) (lf 13624270987)) (lf 828762948696850582) (lf 14765744338) (lf 3227973)) (node (lf 118207768879239) (lf 581699) (lf 136904835915945) (lf 3473785)) (node (lf 1384611) (lf 6241755211) (lf 1085497268139327664) (lf 16241623154)) (node (lf 1450033) (lf 1744981) (lf 3195139) (lf 133053121708086))) (node (node (lf 783705509597364358) (lf 136901614297241) (lf 14832803997) (lf 3424599)) (node (lf 119307280507017) (lf 56630151012359) (lf 15906726115) (lf 10939924496)) (node (lf 100616656707719) (lf 14027448523) (lf 133605831098546) (lf 16241279006)) (node (lf 132504104607917) (lf 1761367) (lf 3277077) (lf 119859653066816)))) (node (node (node (node (lf 1105927) (lf 128656685744206) (lf 1105927) (lf 1105927)) (lf 102816485367955) (lf 66526426882133) (lf 3309867)) (node (lf 14161191059) (lf 1532082) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 4228112399) (lf 7047094345) (lf 1974479) (lf 100065759117336)) (node (lf 58827831894059) (lf 16174948553) (lf 13872528070710125199416) (lf 16107044899))) (node (node (node (lf 13355901063) (lf 136354072559706) (lf 13355901063) (lf 13355901063)) (lf 31339772796967) (lf 14564368537) (lf 3506487)) (node (lf 30238650343447) (lf 4228243487) (lf 15638257891) (lf 3391859)) (node (lf 12953329817) (lf 120410416455883) (lf 13577380161132188991568) (lf 11678220334)) (node (lf 26941189349391) (lf 118211795902611) (lf 1933532) (lf 133052584837166))) (node (node (lf 17043571204103) (lf 35737953558553) (lf 14832853205) (lf 3293511)) (node (lf 819738705199775878) (lf 598083) (lf 136904835670185) (lf 3416479)) (node (lf 1482921) (lf 14027432139) (lf 63228563054643) (lf 11677319198)) (node (lf 62126769446929) (lf 7852466261) (lf 3260675) (lf 113262180548666))) (node (node (lf 82209907429036952849072136) (lf 106115288604825) (lf 6376087583) (lf 3391835)) (node (lf 7969822190145161576584) (lf 118211393167559) (lf 130307900137643) (lf 105562780467216)) (node (lf 127005875298439) (lf 936862535504150670) (lf 1675405039932047444) (lf 12215148598)) (node (lf 132503030800529) (lf 47834326425623) (lf 3522841) (lf 131954281152576)))) (node (node (node (node (lf 2617368583) (lf 119861129461846) (lf 2617368583) (lf 2617368583)) (lf 133602945163411) (lf 66526426882073) (lf 3457327)) (node (lf 151738241949714) (lf 21206925370) (lf 133056343859362) (lf 3457387)) (node (lf 18144022437905) (lf 15638012103) (lf 1925295) (lf 113259898847256)) (node (lf 102815948431499) (lf 8855378520966094717072) (lf 136905641238745) (lf 16644333688))) (node (node (node (lf 84122371432583) (lf 16241279077) (lf 84122371432583) (lf 84122371432583)) (lf 11437260579666835947542) (lf 16711884953) (lf 3350935)) (node (lf 47830836371475) (lf 35737953509409) (lf 1908841) (lf 3539315)) (node (lf 352291) (lf 129207314800843) (lf 16175177961) (lf 1278019)) (node (lf 11142112670088899674126) (lf 120410953375891) (lf 1056831) (lf 12214362166))) (node (node (lf 25840603750407) (lf 106115288719541) (lf 14832853205) (lf 3440975)) (node (lf 963870385950048390) (lf 1745101) (lf 1117020816129196200) (lf 3441023)) (node (lf 30239724199943) (lf 15906513101) (lf 1666395090623021106) (lf 548894)) (node (lf 97318524526737) (lf 16443416787) (lf 3350935) (lf 126456320278586))) (node (node (lf 7674638256168252850312) (lf 7084382990303170461848) (lf 14832836817) (lf 3318163)) (node (lf 6107389983) (lf 127008023109831) (lf 62129722712141) (lf 119856431841296)) (node (lf 8486322024707295297670) (lf 62127843434513) (lf 16443662549) (lf 12886237248)) (node (lf 8855301943827497320592) (lf 12617996332616565440534) (lf 3490079) (lf 14362001475))))) (node (node (node (node (node (lf 1138823) (lf 16107044931) (lf 1138823) (lf 1138823)) (lf 63225610002451) (lf 118761685926086) (lf 3260709)) (node (lf 3422740499) (lf 1531963) (lf 120960776274080) (lf 3408231)) (node (lf 120957017759892) (lf 963883583378350214) (lf 15906726061) (lf 133050571571216)) (node (lf 12416589993) (lf 114912858284177) (lf 1117027414004367540) (lf 14362632278))) (node (node (node (lf 9597689991) (lf 133055269191766) (lf 9597689991) (lf 9597689991)) (lf 8929061900174174208146) (lf 14564384969) (lf 3162419)) (node (lf 954848893111279762) (lf 4362592303) (lf 958565) (lf 3285391)) (node (lf 106113677893785) (lf 15638143177) (lf 1974385) (lf 128653061865496)) (node (lf 8633859947400709554314) (lf 63228026216531) (lf 136905573990584) (lf 113261375242286))) (node (node (node (lf 756688309946753158) (lf 136354877866086) (lf 756688309946753158) (lf 756688309946753158)) (lf 100617327796375) (lf 12765570287955625001034) (lf 3522881)) (node (lf 47832446984199) (lf 12953452704) (lf 13282196226605860028488) (lf 3375481)) (node (lf 1466531) (lf 1053955576194228362) (lf 16174948529) (lf 15436316774)) (node (lf 11745452199) (lf 1089988771796639890) (lf 8657969217) (lf 126456051843126))) (node (node (lf 96216999387271) (lf 136902151184567) (lf 1810637) (lf 3342675)) (node (lf 84628054252200188107210760) (lf 56630687899719) (lf 1630362445917470762) (lf 10470162448)) (node (lf 10847144912192639614982) (lf 12322848423588720623630) (lf 134156727894226) (lf 15435874334)) (node (lf 106114751783057) (lf 16443482325) (lf 3383707) (lf 12885450816)))) (node (node (node (node (lf 1335435) (lf 119860592590926) (lf 1335435) (lf 1335435)) (lf 102816619602099) (lf 118761685827734) (lf 3211559)) (node (lf 5570453523) (lf 3959840811) (lf 120960776274080) (lf 3178857)) (node (lf 2214846479) (lf 1646665) (lf 1080994218401956012) (lf 10200834072)) (node (lf 15637881001) (lf 16174948557) (lf 66528306077753) (lf 15436374118))) (node (node (node (lf 11208351879) (lf 128657491050586) (lf 11208351879) (lf 11208351879)) (lf 16443187381) (lf 119311441666201) (lf 3408183)) (node (lf 17044108140563) (lf 4228341791) (lf 1612345848116297766) (lf 3482023)) (node (lf 12953329821) (lf 50033081294923) (lf 70926084186193) (lf 1277982)) (node (lf 129754184655018) (lf 102158438020455122562727954) (lf 16376496348) (lf 126455514972206))) (node (node (node (lf 13624500363) (lf 133057014022256) (lf 13624500363) (lf 13624500363)) (lf 101167352037526) (lf 14765744330) (lf 3293509)) (node (lf 118209782161559) (lf 614467) (lf 128108608430249) (lf 3539321)) (node (lf 1417379) (lf 7315497035) (lf 1990771) (lf 16644276344)) (node (lf 35737416622097) (lf 5973385299) (lf 3219847) (lf 136351656640566))) (node (node (lf 927837190414786698) (lf 106115288703129) (lf 14832738461) (lf 3473751)) (node (lf 119309428007063) (lf 56630687883271) (lf 15906726091) (lf 95667175669776)) (node (lf 127005875314855) (lf 114912858300559) (lf 2007157) (lf 16643981342)) (node (lf 132503030833297) (lf 48934106587207) (lf 3293461) (lf 12885729344)))) (node (node (node (node (lf 1006706695) (lf 131955220676686) (lf 1006706695) (lf 1006706695)) (lf 133603213615283) (lf 48934106603545) (lf 3359023)) (node (lf 12013723795) (lf 1532074) (lf 106994141370980030466244642) (lf 3342697)) (node (lf 6375596047) (lf 7047159881) (lf 1974447) (lf 102264782405656)) (node (lf 1342104577880973346) (lf 14027399313) (lf 13872528070710125068344) (lf 16107462768))) (node (node (node (lf 13356032135) (lf 15435874405) (lf 13356032135) (lf 13356032135)) (lf 31339772698647) (lf 136903762026649) (lf 3522871)) (node (lf 47830836387863) (lf 1581121) (lf 15638257831) (lf 3424627)) (node (lf 12953329809) (lf 113813212455051) (lf 13577380161132188991536) (lf 12215091254)) (node (lf 26941189316623) (lf 133605361361107) (lf 16376496348) (lf 136351119769646))) (node (node (lf 25840603766799) (lf 66524816023607) (lf 14832853197) (lf 3244363)) (node (lf 963853893275631750) (lf 11953940565911115726914) (lf 1117024664621465800) (lf 3359103)) (node (lf 1482925) (lf 14832738507) (lf 1666395641519816786) (lf 12214255646)) (node (lf 1369155862660497424) (lf 7852499029) (lf 3285391) (lf 117660227125306))) (node (node (lf 936836693155233928) (lf 136902151184553) (lf 6376054863) (lf 3473755)) (node (lf 7969822190145161560200) (lf 127008023060679) (lf 15772442795) (lf 9664225296)) (node (lf 6715398561535624495238) (lf 1712209) (lf 16712114419) (lf 12482723875)) (node (lf 132504104607889) (lf 12617996333166656897094) (lf 3277083) (lf 133053792796736)))) (node (node (node (node (lf 4764852231) (lf 14362124374) (lf 4764852231) (lf 4764852231)) (lf 133603213598867) (lf 66526426865689) (lf 3506479)) (node (lf 86321931657363) (lf 2588730) (lf 133056612294818) (lf 3506539)) (node (lf 35736342749209) (lf 13490512009) (lf 1892559) (lf 117657945423896)) (node (lf 129205167038635) (lf 1728595) (lf 136905641238713) (lf 100067235512366))) (node (node (node (lf 92918464454791) (lf 16643981413) (lf 92918464454791) (lf 92918464454791)) (lf 11437260579666835849238) (lf 136903761928345) (lf 3375425)) (node (lf 47832446984211) (lf 96718788228421268019740704) (lf 66528037642343) (lf 3277173)) (node (lf 417827) (lf 120410416439435) (lf 16175177937) (lf 13825704014)) (node (lf 11142112670088899641358) (lf 133605092909203) (lf 778303) (lf 113261912113206))) (node (node (lf 43432789794823) (lf 101717107974297) (lf 14832853197) (lf 3457359)) (node (lf 1253401) (lf 14228750536) (lf 1925227) (lf 3473791)) (node (lf 56628540203047) (lf 15906611405) (lf 134706483716307) (lf 13825064990)) (node (lf 132503030849709) (lf 14295916693) (lf 3449251) (lf 128655343566906))) (node (node (lf 936845490254913672) (lf 9150449853405433594008) (lf 14832836769) (lf 3514795)) (node (lf 6107389971) (lf 118211393151111) (lf 1639370194860933196) (lf 9664503824)) (node (lf 11879653543) (lf 12396576851988690042896) (lf 16443662517) (lf 548899)) (node (lf 8855301943827497287824) (lf 119311441748167) (lf 3522847) (lf 14630469699))))) (node (node (node (node (node (lf 1204359) (lf 16241279043) (lf 1204359) (lf 1204359)) (lf 63225878437907) (lf 972895731106496662) (lf 3309861)) (node (lf 5570224147) (lf 3959840811) (lf 14765719712) (lf 3424615)) (node (lf 14765260957) (lf 1035941177416278150) (lf 16175177933) (lf 136349106503696)) (node (lf 11879653513) (lf 16174948559) (lf 2039929) (lf 14630469667))) (node (node (node (lf 10134560903) (lf 136353804124246) (lf 10134560903) (lf 10134560903)) (lf 12416622771) (lf 16711885015) (lf 3277107)) (node (lf 954862087250813074) (lf 4362592287) (lf 1892455) (lf 3375473)) (node (lf 10805813401) (lf 14564270217) (lf 70926084186217) (lf 131951596797976)) (node (lf 11879686315) (lf 50033618214931) (lf 1121530463204868280) (lf 117659421818926))) (node (node (node (lf 900803498022609030) (lf 131957099724906) (lf 900803498022609030) (lf 900803498022609030)) (lf 101167352135846) (lf 121510733439179) (lf 3547567)) (node (lf 100615582834835) (lf 106115221553312) (lf 136905372803303) (lf 3424633)) (node (lf 1859747) (lf 1053962173263995018) (lf 132507057856721) (lf 15704752234)) (node (lf 11745452175) (lf 1089990970819895442) (lf 3162371) (lf 128655075131446))) (node (node (lf 113809185431687) (lf 101717107875993) (lf 14832738461) (lf 3359063)) (node (lf 101715631349911) (lf 56630687948871) (lf 1630362445917274154) (lf 9663922192)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 134156727894194) (lf 15704342558)) (node (lf 132504104607919) (lf 14832803989) (lf 3522833) (lf 113262583201856)))) (node (node (node (node (lf 1335443) (lf 13825253454) (lf 1335443) (lf 1335443)) (lf 100617462112403) (lf 118211594469526) (lf 3309863)) (node (lf 10134659219) (lf 12550815914) (lf 1859683) (lf 3211625)) (node (lf 2080563215) (lf 5436416071) (lf 1974507) (lf 10939990040)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 66528305946681) (lf 15704342563))) (node (node (node (lf 13355835527) (lf 131956025983066) (lf 13355835527) (lf 13355835527)) (lf 1098979476296319124) (lf 136903762043033) (lf 3424567)) (node (lf 30238247673875) (lf 4228309039) (lf 1612345848116068390) (lf 3539313)) (node (lf 106113677861009) (lf 58829979639883) (lf 70926084153393) (lf 1277987)) (node (lf 1433647) (lf 120410953392339) (lf 1999084) (lf 128654538260526))) (node (node (node (lf 111062084075659) (lf 136355548954736) (lf 111062084075659) (lf 111062084075659)) (lf 100617260679318) (lf 14698561738) (lf 3342661)) (node (lf 118209782145171) (lf 680003) (lf 136905372803273) (lf 3187075)) (node (lf 1482915) (lf 6241787981) (lf 64329148555347) (lf 286750)) (node (lf 62126769446959) (lf 7852433491) (lf 3227907) (lf 105565599039546))) (node (node (lf 927837190414786694) (lf 136902151184565) (lf 6376087639) (lf 3490135)) (node (lf 7969714099905612644488) (lf 98530627489893313900199942) (lf 15906726059) (lf 100065222246416)) (node (lf 100617059360903) (lf 14027448519) (lf 66528306159701) (lf 11678277678)) (node (lf 106114751733905) (lf 48934106587159) (lf 3424537) (lf 126456722931776)))) (node (node (node (node (lf 4764803079) (lf 133054732320846) (lf 4764803079) (lf 4764803079)) (lf 102816619585683) (lf 66526426882121) (lf 3408175)) (node (lf 14161207443) (lf 12550815914) (lf 133606435250403) (lf 3391851)) (node (lf 86441664369572614550765582) (lf 14027399367) (lf 1925351) (lf 105563317338136)) (node (lf 1342130966965346338) (lf 132505178546321) (lf 13872496542763149099064) (lf 16241279011))) (node (node (node (lf 7305658333200028598407) (lf 15704342629) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239992635415) (lf 16711885001) (lf 3244349)) (node (lf 47832447000599) (lf 4362543153) (lf 128108608413863) (lf 3473779)) (node (lf 864779649611399312) (lf 129207314784459) (lf 13577380161132188794928) (lf 12483526714)) (node (lf 25841409253391) (lf 120410819158163) (lf 16376496348) (lf 102266795671606))) (node (node (lf 43432789811215) (lf 66524279136281) (lf 1810651) (lf 3359055)) (node (lf 963870386017198226) (lf 1679561) (lf 1117024664621465768) (lf 3383707)) (node (lf 98967590600866) (lf 15906480331) (lf 1666395641519816754) (lf 12482723870)) (node (lf 1369155863667154960) (lf 14564368595) (lf 3293443) (lf 119859250413626))) (node (node (lf 936845489248256136) (lf 136902151184537) (lf 6376054815) (lf 3490139)) (node (lf 3959676947) (lf 118210990497927) (lf 1062978719843958954) (lf 113259361976336)) (node (lf 8486322024707362447522) (lf 62127843434573) (lf 136905641320661) (lf 12483584058)) (node (lf 8855301943827497320616) (lf 12617996333166656897046) (lf 3440927) (lf 136352327729216)))) (node (node (node (node (lf 2617434119) (lf 126458199326806) (lf 2617434119) (lf 2617434119)) (lf 6863008549520194945170) (lf 14564384981) (lf 3522863)) (node (lf 117108525670547) (lf 2588736) (lf 827491) (lf 3178861)) (node (lf 35736342749201) (lf 14564335817) (lf 1892527) (lf 119856968712216)) (node (lf 102816082649227) (lf 50033618231379) (lf 136905641107641) (lf 102266258800686))) (node (node (node (lf 92919001391241) (lf 128658296356966) (lf 92919001391241) (lf 92919001391241)) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 3440961)) (node (lf 30238650327047) (lf 106115288670369) (lf 62129454243913) (lf 3309941)) (node (lf 811043) (lf 129206509461643) (lf 16175177905) (lf 14362574934)) (node (lf 11142112669538808283150) (lf 133605361344659) (lf 210015311609918) (lf 117659958689846))) (node (node (lf 43433863536647) (lf 136901614297269) (lf 14832853149) (lf 3490127)) (node (lf 48932092846103) (lf 1630279) (lf 59930565173291) (lf 3506559)) (node (lf 56628003266567) (lf 1062970472298815690) (lf 134706483716275) (lf 14362001438)) (node (lf 106114751783081) (lf 14832836821) (lf 3482023) (lf 131953878499386))) (node (node (lf 1204243) (lf 9150418326558640242840) (lf 14832771233) (lf 3162467)) (node (lf 155037179789330) (lf 127007486173319) (lf 1639371844329701452) (lf 126453501706256)) (node (lf 12416524455) (lf 14027448525) (lf 16712114389) (lf 13825064995)) (node (lf 1466419) (lf 119311441748119) (lf 3178789) (lf 827459))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e82429c3b90809 0x1bca42ac1d103a6 0x215642a86ed039e 0x215e16582d10955) (w 0x14e242cc31f05b9 0x1540dd485b90aa 0x217e36b868290bb 0x1d94430c0fb0fb5)) (q (w 0x1b2430c48639056 0x19162f1864490cb 0x219e34386c90bed 0x17ec15e85e10c85) (w 0x21a636486c68c87 0x1b24354486b8c7e 0x10b416e486d8d8e 0x21be36b8614885b))) (q (q (w 0x21c615282a30f39 0x20aa439c4bd0b21 0x1b542df486190c2 0x1b5c36248758bca) (w 0x21e636b86d490ef 0x12c443dc5df0d11 0x21e643c86c490fb 0x2206439887f8b7e)) (q (w 0x1f5243bc8770c55 0xd4c42c488381f6 0xb7419a8010910b 0x1a9a443c2f305fa) (w 0x222e36a88898dae 0xb72446c5bf0a72 0x522447c381070a 0xcf422646078c0e)))) (q (q (q (w 0x224e2f185fc9123 0x13f430186c30d41 0x18dc14e44fd8292 0xa760a486030ba2) (w 0xa522e8c15d0371 0x157c14848958322 0x226610c8290912f 0xa4a44dc1cf0579)) (q (w 0x1b7c2df489d843a 0x16fc2f186e0913f 0x1ab42fc45fd8bfa 0xac43ac48a18c36) (w 0x32c20648a38f72 0x216e25e885a8197 0x1d5c452c1930375 0x87400848a78ea6))) (q (q (w 0x1b3c31248a9828a 0x22ae12a82388c4b 0x22b618b831f0819 0x22be2cc886d0a69) (w 0x16ba458c227043d 0x115c3f548b38352 0x22de1eb8884916b 0x113422584870912)) (q (w 0x192e361864a9173 0x15a245dc42f0b51 0x9b40ab48bd8aea 0x23063c28010917f) (w 0xb1a461c6ad0cb9 0xe4c24548c583e2 0x197e33e865e918f 0x177431748c98c3a))))) (q (q (q (q (w 0x233623787609197 0x42467c2a90ead 0x1dec00847898f12 0x234e3bb801091a3) (w 0x118446ac38305b9 0x235e243848b08ca 0x16fa46ac45511a9 0xdfc24446db8db6)) (q (w 0x10e421982dd08ca 0x118416e48d991ae 0xb1246ec46511b7 0x22fa46fc5b30356) (w 0xccc22648bf84e6 0x108c21648e188ba 0x238e22b88b8885b 0x6f4472c5df0c35))) (q (q (w 0x94411e48e78c82 0x1f9c29087a091d3 0x23b61bf82dc91d7 0x11dc40548ef8fce) (w 0x11dc3f448f18eba 0x11d43af48f38eb2 0x18aa478c8f108f2 0x23de31e88f58dae)) (q (w 0x8f447cc5e10c65 0x1b2433548fb8bf6 0xfe447ec5f70cd7 0x199e36b866691ff) (w 0x16b2480c8cb0bed 0x240e16e858506b6 0x241629c85e30d5d 0xa8615082ad0eb1)))) (q (q (q (w 0x1b723b9c7730021 0x186e2df861b0d5a 0x178c30f4907837a 0x2426335865a8bc7) (w 0xb12485c36707f2 0x954413490d83b2 0x93a487c7e90f7e 0x117416e491182e2)) (q (w 0x17862f085fa9227 0x1e7a2fdc8d90f79 0x1edc45f82af03b2 0x175431347778eee) (w 0x55a2eac6050416 0x51414846278f0a 0x18223c2c8bf0286 0xa522edc1490bb6))) (q (q (w 0xa8c3aa46098332 0x24562ba85a4917f 0x1e8248bc3bb0811 0x79c1604919855e) (w 0x24762ba85669237 0x237248fc4570895 0x1b4c33949218726 0x1da2491c6690ce7)) (q (w 0x170c3b649259242 0xe3424149278eb2 0x15fc26788dd05ba 0x209a494c5a50b52) (w 0x15d42d0492b8b86 0x17042e287f6925b 0x24c646185f8925f 0xb12432c8650c5d)))))) (q (q (q (q (q (w 0x4cc161493383d6 0x1e9a49bc263126b 0x45a49cc75308ee 0xab43cf48ff91fe) (w 0xaac3ab493b8ea6 0x1d4a49ec93b0566 0x1d7a49fc7a508f2 0x11cc40d48cd919a)) (q (w 0x20aa466c8cd08ee 0x1d4a4a0c843074a 0x1e824a1c759054a 0x250e4a182a70566) (w 0x25163b684731065 0x209a4a3c4bd095d 0x45a4a4c76d08ee 0xa52321c2a70c86))) (q (q (w 0x1dbc008494b833e 0x1e063c080108edf 0x1dac4a6c4910ecd 0x6f44508116929f) (w 0x5040bc49518566 0x1b7e33e86de82f3 0x1aaa2fec5fd022d 0x61416249538bbe)) (q (w 0x21b42cc495584fe 0xa040a9827c92af 0x5440aa827e84fb 0x25660e682bc8503) (w 0x1ac235ac6c90d69 0x85c14946b18dae 0x257617e803692b7 0x257e3e0815d1055)))) (q (q (q (w 0x258635986d30c59 0x258e0c881ff0521 0xa4a4b2c6c50b31 0x219411c4967844e) (w 0x21940df4969837e 0x25b60ff829292d7 0x17fc4b7c6cf0b8d 0xa4b8c1490006)) (q (w 0x1aca2e5c5cd0b96 0x1ac436245cd8da6 0x258411d46b38aae 0x25ce0c981be92c3) (w 0x171e2e485c70005 0x172611e88770b31 0xa4a43bc6d30c2d 0x9543954975812a))) (q (q (w 0x64c3da497784a6 0x9543d049798fc6 0x5740df497b8f3a 0x25fe04c829292fb) (w 0x126a4c0c15d0961 0x95415e449b828e 0x261622f873c9307 0x16ba4c3c4bd0b31)) (q (w 0x222432b49898ada 0x22262ef86408caf 0x1aaa4c5c56d0b59 0x222615e86ab9112) (w 0x15b42d8498d8a6e 0x264612a8758931f 0x11244c9c45b1225 0x25f62de897c932b))))) (q (q (q (q (w 0x112a4cbc3e10b09 0x1ab434d499988be 0x26760c984e69337 0x18b4369c6d30d2d) (w 0x262627c8988933f 0xb024d0c3db0b61 0x152428649a384c2 0x269627c85b28a93)) (q (w 0x16ca34bc8770d2d 0x114c46a487787ca 0x120a46ac4870916 0x15fc2d849a7870e) (w 0x1ec40e687029353 0x26b60d781cf1357 0x261a4d5c8551355 0x95c3fb49878b72))) (q (q (w 0x148428e817a935f 0xbcc20f82dc9363 0xeec4d9c40f0812 0x1fac19e83330022) (w 0x26d63bd875908e6 0x2344239833d0fd5 0x23cc4da80cf0eb2 0x26de23c8758936b)) (q (w 0x26d64da89b98fce 0x26ee21282f30819 0x1fac4dec4730eb1 0x109416e8333137f) (w 0xd4206840f07ae 0x1f9c4da803111e6 0x22b447749b5936e 0xb44da836106e6)))) (q (q (q (w 0xd4206840f07ae 0x27064dc803111e6 0x23ba343c6c90d0d 0x120a477c7e70706) (w 0xbcc1fe82dd08aa 0x109419443fd875e 0x11540c1818105ba 0x1a428e844d02f2)) (q (w 0x23bc1d783fd06e6 0x1f9c1dd83af11a2 0x11cc3f5844f00d3 0x26d44e089b70eb2) (w 0xd420743fd91e6 0xf7c16e49b58062 0x11cc22787ea9383 0xd41b949c38eb2))) (q (q (w 0xebc4df49c5805a 0x26fa4e3c9c311e6 0x1f9c47789c500d2 0x1a64e389c311e6) (w 0x1a24e1c4550899 0x14840bd4069936e 0xff4479877b05f6 0x120a0bdc9b9006a)) (q (w 0xd5422549c7916a 0x11e44d887e69393 0x26c63bd83fd0eb2 0x23cc4da88b70819) (w 0x26c4018817b00d2 0x12b426f853480d3 0x1a0c35488b78372 0x1b1c2f285dd0c2a))))))) (q (q (q (q (q (q (w 0x12f442a89870d8a 0x1c5c3fb807704ae 0x10440be8429084e 0x1fbc0bb87f30fe2) (w 0x14842898519081a 0xd84034851d11d6 0x5643bd85bd0b72 0x5ec1fe87b911e6)) (q (w 0x26c40148031005a 0xc9c16e40699372 0x109416e417787c2 0xbf4207417b883e) (w 0xd4c18b82dc87fb 0x257230ac483081a 0xb74468840d064e 0x1dec1d783bb110e))) (q (q (w 0x1a44d98333067a 0x1a64db87e70666 0xb72341c8650371 0x1a447946c7886e) (w 0x115c4df4069937e 0x120c0bd88f28ef7 0xdb43bd89bf0666 0x544141406980d2)) (q (w 0x1a603489b886db 0xb723bdc1930f9d 0x22d4226486587b2 0x1a64de80690fd6) (w 0x1652443c2930f9d 0x5440fd495d8836 0x12443f841fb83fa 0xee422541fd8fde)))) (q (q (q (w 0x26d60c2827a9363 0x1d6423c88ef0905 0x115c48f83ff075e 0x23d4353406980d2) (w 0x186434488b6936f 0x17942ee85df0d4e 0x8f4315862f0c62 0x16f42dc8257097a)) (q (w 0x89c13d45dd82ba 0x16940c684d88bbf 0x6242d445e58b42 0x1a262b685928c57) (w 0x139a034c069137d 0x1a447948b79336 0x23ce0fc82c480d3 0x187a4dcc38311d9))) (q (q (w 0x5fc0bc461f920a 0x26f612789058492 0xb1a387c70f0021 0xdbc20249bf8396) (w 0x55447949cb8916 0x1a9c29b48f382a6 0xc4b78648939b 0x146c24c464985aa)) (q (w 0x52c008496f8a3e 0xb0c0c2827e8297 0xe4c16e49cf858a 0x274e247856693a3) (w 0x27562458359090d 0x121a4ebc2650585 0x16b24ecc489063e 0xe3429e82dd07c2))))) (q (q (q (q (w 0x27760c481f893b7 0x277e3d3846f0f51 0xc124f0c4d30b41 0x86414943058632) (w 0x27961dc840893c7 0x279e22e83370899 0x1592065c42d0195 0x68c14a49e987ca)) (q (w 0x27b622b85b093d7 0x27be2d0818d0b49 0x27c620783190811 0x23de11d88f70579) (w 0x27ce3ce80550ddd 0x113a2eac5d50291 0x8642b549c99392 0x4d41c7848893eb))) (q (q (w 0x16fc43c859493ef 0x111433986d890f3 0xcb432449f98b7e 0x27f6213840893f7) (w 0x27fe11d8901022d 0x280611485610b09 0x120c243812b0735 0x156a501c2db05b2)) (q (w 0xb0a502c4e9051a 0x192c3314a07824a 0x198e1be864b85aa 0x28261d3839f0c91) (w 0x282e21c843305b9 0x2742363c4310d8d 0x1ab433a49d1871a 0xcbc27484450d36)))) (q (q (q (w 0x155433e86b88d37 0x8642b34a0d8cee 0x284607d879e941f 0x8ec31786c90db5) (w 0x23e647c866e8c5f 0x1e7a509c6dd0b7d 0x23f408b479f8526 0x28443a948fd87ee)) (q (w 0x28560be81789423 0x1b7e2df86df0cdd 0x16fa50bc4f10531 0x99c12646d98db2) (w 0x193c16a4a1982d6 0x286e158879c8c9f 0x284250ec13311b1 0x19f43374a1f8432))) (q (q (w 0x15ec27585648cdf 0x288e46e85b09443 0x18d2512c37506c5 0x95c31746358c8e) (w 0xcc2044a27816e 0x4642444a29880a 0x1012516c3751457 0x1792517ca29060e)) (q (w 0x109c2414a31884e 0x92401881789467 0x8643ce4a35848e 0xb7251bc93d0562) (w 0x28865108a398a06 0x28ee1ae835b0905 0x16c2445c88b0b7d 0x28fe1ed8a3d87b2)))))) (q (q (q (q (q (w 0x2886510850305ba 0x91a520c4bd0955 0x25c1244a4384c2 0x95c0998710948b) (w 0x16ba4bdc79d12f6 0x15d42d64a478aea 0x1122525c8dd1493 0x136219bc33708aa)) (q (w 0x2d43884a4d8306 0xb5632682d4949f 0x16ca326c8970b5d 0x1314255489791ba) (w 0x294e2138a2e94a3 0x8ea33bc67d0ced 0x22043d84a558186 0x1a9c42d4a578f5a))) (q (q (w 0x1b5438886d70266 0x1eb452b85bf0836 0x4cc4a14a598f62 0x28de51b875294b7) (w 0x14e250dca1b0ea5 0xf7c2454a5d86ea 0x23742d64a5f8912 0x298e173836294c3)) (q (w 0x225a532c2fb0809 0x4b43994a219442 0x1b5c353885b14cf 0xdd41c785bf0daa) (w 0x11c42418487146e 0x197416f83668dab 0x1b7405586ad081a 0xaf232ec5bf0bfa)))) (q (q (q (w 0x15c32e46ad84a6 0x1b5e0e582c48cbb 0x1b761248031048d 0x292e52585c10f69) (w 0x1262534c2650b49 0x5141124499828e 0x5d60a08174844b 0x88a24ec1470939)) (q (w 0x50c0d24223828a 0x8860a28220834b 0x22c210fc145043d 0xad44d548b1828a) (w 0x25be0a3896e9357 0x21ca535c2b51285 0x128426048738b82 0x15c625285708983))) (q (q (w 0x65a198c2cd0661 0x128426141978276 0x131625084c48987 0x82a2b9c4a50ae5) (w 0x4f4104420b827a 0x58609c81608413 0xeb227fc4a309fd 0x4ec0ca43ad859e)) (q (w 0x59609c8164832b 0xbc20b1c13902c5 0xb2c17742f18596 0x124e09f849285df) (w 0x286224ac13f0929 0xa8c4554a198192 0x1dde13187769157 0x229a501c4631405))))) (q (q (q (q (w 0x4ec4b848a7927a 0x27fe15889fe94db 0x276a4fdc2cd13f5 0xb3c50449db88f6) (w 0x175e2eb80029413 0xa2ecc5d90005 0x174c00145cf8b9e 0x174e2ff81488007)) (q (w 0x5222ffc6010291 0x18140a446018c06 0x16fe37085be8293 0x17c22f7c6c90bdd) (w 0x191c2f345f18cfa 0x17ce32385f28bcf 0x1942301c6cf0cfd 0x1b3c30546058d9e))) (q (q (w 0x184636786108c17 0x1a422ffc6d10bfd 0x1b0c2e746478d86 0x180636186008b9f) (w 0x522001c6a50005 0x19ec2f641498d4a 0x194633d86528bdb 0xb522ebc67b0bad)) (q (w 0x18ec2ec42d58cf6 0x5060a080108bb3 0x420a7c14f0021 0x50c0084147828e) (w 0x5160a280108287 0x420a6c14d0021 0x1e34008463b8ea2 0x19ee3ca80108ca7)))) (q (q (q (w 0x4233ec7310021 0x1e44008467f8f36 0x4637580108d23 0x55a004c00902ad) (w 0x3c0ab400d801a 0x55e1688492801f 0x55a249c2d10929 0x127c2494157893e)) (q (w 0x12561ed8a008927 0x216a2a4c35b0a91 0xe4c4ed46a58b82 0x105c20982d48d87) (w 0x1b3e1aa84828d93 0x1a92125c24b0f39 0x1cca368c375071e 0x1bae21f86e1824e))) (q (q (w 0x2982398c32f14c5 0x12f4299875189f2 0x1e4633986588f1b 0x28843cac4990ac9) (w 0x216e16e857b0f37 0x216a4edc2b70b25 0x159a42dc2dd147e 0x28dc2b34a018132)) (q (w 0x512531ca210932 0xf0a537c00d0012 0x29c62b28a019402 0xdd41c6878d0f61) (w 0x29841ad84888f1b 0x11942414a7388ca 0x284c4a9878d14eb 0x29e6239875294ef)))))))) (q (q (q (q (q (q (q (w 0x2cc3a94a7794ee 0x287c3ce897b0c5e 0x10a43888a7903fe 0x2641e18a7314ee) (w 0xb6c51084990ace 0x1eb453187a910b6 0x29d24bdc7b50f36 0x216c50fc5e5071a)) (q (w 0x2dc4de879c94e7 0x26444f866f07ee 0xf0c3888007012e 0x109c21d87a713be) (w 0x1e6c1ce8a730822 0x298c42d82db12f6 0x1ec42838a608f37 0x287c3da497b8b82))) (q (q (w 0x277e42d879b12f6 0x1ed44ef84271401 0x12643cd856512f6 0x1e6e510885b05b6) (w 0xdfc3d886d50f49 0x15ac2328483071a 0x216c3d684990f6a 0xdfc29146d59442)) (q (w 0x96415e497b871a 0x1ea453c8a5693bf 0x141c2d94a018822 0x119451b8a01143f) (w 0x288442d84990ad6 0x1e6c36a87b50ada 0x1b563cd85750f52 0x280600380971379)))) (q (q (q (w 0x18f2531c2931279 0x15841494a7390ea 0x28443cd86d514eb 0x119450f46d58f52) (w 0x1ed42e087b11423 0x29ee2ba8a7790b6 0x1b52314c5d70c51 0x113236ac79b14f6)) (q (w 0xc43b783398672 0x10fc2cf82470492 0x12242418a1b14b6 0x126451b856712f6) (w 0x216c22a82db1442 0x1e6e36a83bf0772 0x120a4bdc3530899 0xb6c3c684890dd6))) (q (q (w 0x21d435387b508aa 0x216c4e483b90f36 0x29623c6c7ad0daa 0x120c1ba838f071a) (w 0x144c3d24a5993aa 0x10441fa8a5705ce 0x19bc3c6856d14b2 0x1e9c1ce8455113e)) (q (w 0x27243cd87ad0772 0x24e43da885b0daa 0x1b5442d89c90772 0xfdc05a87528f1b) (w 0x1e342ba89ec8f37 0xee44e4478d8daa 0x296e53b878c94b3 0xd6c1c68a4b0f61))))) (q (q (q (q (w 0x1bb402b87a49497 0x1ccc226812b0666 0x46422a80b5022e 0x12242dd85b90ea6) (w 0x19c444984551496 0x1c444e4839d0f36 0x28cc208843b0f4e 0x16e452d8a4b0906)) (q (w 0x216c36a84550f1a 0x1e362bd85b08dab 0x27a242dc2dd11ba 0xf6c2b549e987b2) (w 0x28dc5314a4b8ace 0x296e5018732946f 0x298e17482e10c91 0x215412c837b1319))) (q (q (w 0x49c09587110dda 0xf0a4c6c1190f42 0x4ac2444a77812e 0x29f6233838f14f7) (w 0x166253fca730579 0x2a0e15e8a8190d6 0x1dba332c5d90cc9 0x1dbe006800f0012)) (q (w 0x120c542c35b0b65 0xd9402b8752950f 0x1e9444f832f0cbe 0xdd41c7837f0dda) (w 0x11943d784831513 0x2a2654487ae9517 0x10fc54486e10911 0x119451082db1516)))) (q (q (q (w 0x16c2510ca3710b6 0x11945108a898aea 0x11945424a2190b6 0x299c2444a8b90b6) (w 0x16ca547c465151b 0x1cca548c85b08ca 0x13e428e87a5131a 0x28dc54784891522)) (q (w 0x119454587b50daa 0x119450f87b110b6 0xd6c51946d590b6 0x119451086d51492) (w 0x7fc4e946d590b6 0x1ea422a897a931b 0x16ca4e9c85b0daa 0xb6c3754a2186ae))) (q (q (w 0x274c22a84830912 0x296442d86d50f52 0x1bae42d86d50f52 0x112a4e9c17d048d) (w 0xd4c2244a37873a 0x2a2e22a8a330772 0x1ea422a8a890dd5 0x1ea236ac85b0daa)) (q (w 0xc0420746eb94f2 0x1bac52c89388603 0x112a36ac85b0daa 0x287c3d84a59876a) (w 0x237436a885b0b82 0x1ed446e8a888dab 0x94416146d58daa 0x111433b868a90b7)))))) (q (q (q (q (q (w 0x29e619782e70956 0x2a3e13782750edd 0x412548c8c306d1 0x2a4e2d8873307d2) (w 0x121a52dca5b05b9 0x299c3d04a9591b6 0x1032535ca6b152f 0x14743d64a998156)) (q (w 0x296c1c48a670d4a 0x1ec446d848306ea 0x2a5453588750d4e 0x236c2d84a5b8f6a) (w 0x296e52d82dd07c2 0x29ae17482e113f5 0x1a4a54ac56d0aa9 0x46c47e4a9b85aa))) (q (q (w 0xb7254ec41b016a 0x1552549c8db1526 0x1b843884a9f8b9a 0x263c2ca4aa18836) (w 0x1e6c551c6670d8a 0x2a84370871104b2 0x1b861d28a670f42 0x269c550c511145d)) (q (w 0x236c37087a711b6 0x45a370c6d50f66 0x1a3c2604aa580ae 0x2684370468f8bfe) (w 0x19b2370c8db05ba 0x12441fa84e31336 0x2a9e1d2832f05ce 0x1b84554c3e10b61)))) (q (q (q (w 0x236c16e8a5b1526 0xcec22646e18f6a 0x112c1ed89ec94b7 0x2aae46d82dd1527) (w 0x1ea2556c3d70895 0x1132370c6e11556 0x2abe1b18aab8656 0x2a72558c3af0895)) (q (w 0x1c443a98ab380ae 0x2ac43d34ab58266 0x2ae622586ea956f 0x1bac55c83af1271) (w 0x1b8646d82dd0dc2 0x236e16e88db1351 0x15fc2d646e18dc2 0xe7419584489573))) (q (q (w 0xaf435585389577 0x280604c8a008d57 0x1e8442a89df0e21 0x277e08c812d024e) (w 0x49c3768ab30e21 0x1d4c1d287330256 0x277e09589de9567 0x281a506ca0d0889)) (q (w 0xbc2074abd84c6 0x2b0622885b2957f 0x27e2561c3550b65 0x14042d949f9865e) (w 0xcbc24884e2958b 0x11ac23682dc958f 0x2b262ed86a288db 0x10342028097078d))))) (q (q (q (q (w 0x2b3611482929597 0x1592567c1f50589 0x1642568c57b0762 0x3342064ad38ae2) (w 0x2b5e2be856695ab 0xd2e1a7834b06c5 0xc021a7c3570689 0x1954198430181a2)) (q (w 0x194632886068663 0x1a8232ac2df0819 0x176c34a46478c8e 0x2b6617a84048d43) (w 0x113a56dc9930895 0x17d407f4add8656 0xcac1b240ff8006 0x2b7e10682928beb))) (q (q (w 0x8ea570c2f705b9 0x8542b34ae383fe 0x18f415e4ae58afa 0x2ba64e8848895cf) (w 0x1bb4552c0b51549 0x2bb617383f495d7 0xf12577c0b50bf9 0x67414a4af192fe)) (q (w 0x2ba420f848695e7 0xe4c1c686e095eb 0xc5c5654af78906 0xbd45654af985b2) (w 0xe742ac4afb85b2 0x122454286e095fb 0x11a43994aff93b2 0x113257fcaff1603)))) (q (q (q (w 0x1cca581c5b306ae 0x1ec42df864513be 0x1ed43708a1f0e67 0x2a9438849df95fe) (w 0x14dc42a81330ea6 0x284c44f89530bc2 0xdd41ca86ed0232 0x2bfc57b84830f62)) (q (w 0x2a964ef85b309f2 0x2c582c3450899 0x27b2583c44b078a 0x2c2612c88790ada) (w 0x1e8409a8aeb0ea5 0x1ed444f85e11612 0x277c21c87110232 0x1e9c57f8aa50822))) (q (q (w 0x2a9455987a8954b 0x2bfc3da87b30f4e 0x197632e8752954b 0x1bb41ba8aff0232) (w 0x2a942128483072a 0xfda4efcb0113be 0x293e2088439149e 0x2a2552c219048d)) (q (w 0x3d607980f5011e 0x964559c98f10f1 0x2bfc3da8a670f42 0x2bdc21c87110822) (w 0x2bfc39989df0daa 0x269429947338f6a 0x1b02575c95313bf 0x2c043994af78bb6))))))) (q (q (q (q (q (q (w 0x2bfe17b840c8e67 0x16b2584c2650581 0x89c1124b0b8a0e 0x1122586c24f049a) (w 0x2ec1fd4b0f873a 0x108416e4b118752 0x10d416e44218856 0xd6442c4435887a)) (q (w 0x263c2aa485987be 0x2c5628285b29627 0x16a251cca390b65 0x142c2d94b1784ee) (w 0x5fc12181749633 0x90e20684b90062 0x2c6e2c0825f0b45 0x16a2349c69314a1))) (q (q (w 0x16c258ec2f50486 0x18340b14b1f8b02 0x2c8e27782949643 0x2aba592c5170935) (w 0x652557c7a705ce 0x1ea2593c5d30c22 0x145c3d649e793ce 0xdd444f865f155e)) (q (w 0x19743d484570906 0x279c37083950dda 0x120c1ba84870232 0x2a1a32ec7a908ae) (w 0x15524f3c7a908ae 0x1244557c6db0d6a 0x16a42b682430f5a 0xc5c1ce8b070b42)))) (q (q (q (w 0x1b8422582d90642 0x19743d7849d13ce 0x1ecc1b084570906 0x192232ec7a90e66) (w 0x2c0a1d0c3a10752 0x19744f3c6c708aa 0x27ea32ec7330f52 0x85c1274b2981f2)) (q (w 0x2cb628185b29657 0x132c597c2690b51 0xb6416d86e09663 0xd4c1aa8a329667) (w 0x1b8446e8b2c966b 0x1c4405b879c966f 0x1694138825f1673 0x134c3b74b3b8b02))) (q (q (w 0x2cf628185050dc2 0x15640ff82370495 0x564055856d0b3a 0x22cc19584f68497) (w 0x27bc228876f088a 0x2cec59e824b0b5a 0x92e25d84af074a 0x2ce613482791671)) (q (w 0x2ce43b78b011629 0xfec1258b3b0b52 0x19bc33b86870d6a 0x126c173889f0db6) (w 0x19741d285170f5a 0x28ca125c7330f66 0x110459b8af91602 0x1ccc12587a70cba))))) (q (q (q (q (w 0x138c27c8ac08497 0x2cde14385569583 0xb7c1738acb0f4d 0x142c58f876e9673) (w 0x23743708733112e 0x1b8639984cb0992 0x15640ff82890f3d 0x1ad42d0856d074a)) (q (w 0x197437087b30db6 0x2894519479f8e66 0x2bec12188dd05be 0x227c32f879f0f4e) (w 0x1ebc197849d0882 0x1b842d4865d0496 0x191c27f46e18e66 0xc4c1a8852914a2))) (q (q (w 0x1b4c1b184ab09c6 0x1b6c36c865f0d0e 0x1eb42488b39113e 0x1ebc1978b330dc2) (w 0x1ccc2c387ab0496 0x92e3d9865d0882 0x2bb2323c119020d 0x1b7e36f86e1874a)) (q (w 0xe9444f866f0f35 0x109c21d87a70e22 0x1974125879b8822 0x15aa125c7330f66) (w 0x140c2d7465d877e 0x1eae28285ae8f3f 0x1122512c1ed0a95 0x2922528c35d06ae)))) (q (q (q (w 0x29442104aed88ba 0xd6416e4b3b8772 0x108459d8aec967b 0x2cee28485ae95db) (w 0x174a59fc0830bad 0x120a249c4930c06 0x16841908b419602 0x92c36a84370aea)) (q (w 0x89c148424b8e66 0x2d0e0c484d88e67 0x2a125a2c3570b59 0x17fc3104b4790b2) (w 0x15fc2f241d583aa 0x15fc16e462185b2 0x2d2e2c085ae9693 0x16825a6c9a905b9))) (q (q (w 0x16ac2d04b4f8642 0xb641798aca96a3 0x16d624a85b496a7 0x45a177c65105dd) (w 0x117c2d846518186 0x2d5e09482c296ab 0x1e125acc3551381 0x2d6e16182c503d2)) (q (w 0xa625aec1f10edd 0xd544324b5f843a 0x2d8616a86be90cb 0x40a5b1c3d7078d) (w 0x19bc35c4b6587c6 0x2da62b6855896cf 0x15b42ba8a570f69 0x2db616d850c96d7)))))) (q (q (q (q (q (w 0x14345b7c1a90529 0x2dce1d283f696e3 0x42a5bac3a507e9 0x12f429c409f813e) (w 0x2de608c810a96ef 0x2dee17983bd0809 0x23f25bec8a90525 0xfea47ec0b5074a)) (q (w 0x45a491c4451246 0x2dfe08c8753016a 0x28e25c0c9c30d8d 0x7fc1234a3991ba) (w 0xe9412b855b0f3a 0x109421c87a70e22 0x16640ac82511446 0x124425e856d095a))) (q (q (w 0x295c34386b510d2 0x147436d87af0f5a 0x1ec43cd87b50a32 0x1ea43d9824b0f4a) (w 0x166c2db479b8822 0x2e0e46e8a1e94af 0x92c3d285130f35 0x1e9459989b91682)) (q (w 0x2dac538479b8496 0x109428c851d0932 0x2ccc12587a50822 0x26e45a0879b0daa) (w 0x144c12587a51666 0x27b23cdc24b0f4a 0x16cc28681550b0a 0x120c47084570d8e)))) (q (q (q (w 0x26e43cd845714b6 0x144c12587a51666 0x1d4a5b5c24b0f4a 0x199c225839d149e) (w 0x16c42b688730d8a 0x147428987ad0f62 0x10dc21287b50f4e 0x120c2088b6b0daa)) (q (w 0x2ccc4dc879b08ae 0x1692125c24b0f4a 0x166c2d8479b8b02 0x16c42838b48949f) (w 0x2d2626785b31667 0xd642d783e505b9 0x151e19085471692 0x92c54bc5c5152d))) (q (q (w 0x2dae21b88dc9693 0x2d245c2c48b0912 0x2e1e12585c10f6a 0x1b1a5c4c05711f9) (w 0x2d242434b47968e 0x2e2e05989fe9693 0x2d1c5338b01090d 0x17143da87a1170e)) (q (w 0x2c0612587b10b82 0x1e825a3c57d0b61 0x16ba546c5c3151a 0x11845544b878afa) (w 0x2e3632f869c9553 0x27442bf85470b41 0x1bb45c487528a8f 0x19a25c4c119026a))))) (q (q (q (q (w 0x1b84248856d153e 0x141c3d687af0b5a 0x17143d885110a1e 0x1ecc1d28b890f42) (w 0x11f436a87a70e22 0x10dc36384270876 0x2a7e208824b170a 0x2a361258a8d0f69)) (q (w 0xe9453c85891419 0x2d722c4c32f0922 0x15f42d5854b03d6 0x1e9c2c487b314e2) (w 0x118446e8425064a 0x1ebc24c8a8d08a2 0x1ec4288850f0f5a 0x1ed42e185c10f42))) (q (q (w 0x1ea43d2824b153e 0x2a1436345899682 0x1b0c3d885c10f6a 0x2d3a506c24b10b2) (w 0x1ec236ac6d50aea 0x162450685471692 0x13dc195892294f3 0x145c3d6849b1672)) (q (w 0x1eb63d487b3074a 0x19e4491c6350479 0xcbc25c844502b2 0x1eb43d7849d0a46) (w 0xb143ce81a7016e 0x9945478711074a 0x2c5c3d385ab04a2 0xc8457c85a10b52)))) (q (q (q (w 0x118446e847f062e 0x1b543d98a7908a2 0x151c3d885c50f42 0x1e941258589141a) (w 0x11842d945478f52 0x17043d889d10a7a 0x92c2c485470f6a 0x162628987b08a8f)) (q (w 0x122453387a10b8a 0x10dc36388dd06fe 0x162233cc5470496 0x19e42c4c7b50b82) (w 0x2d0433cc5470496 0xe1c54b87b08dab 0x19e446b824b0daa 0x2ab416e45478a8e))) (q (q (w 0xf1233cc5b30a0e 0x279c2a346d58132 0x19e622b86788f53 0x112c3d3839d1569) (w 0x4d43768679084a 0x170c2e087a10f62 0x115c24487a90f6a 0x1eb62a3824b0f4a)) (q (w 0x1ec23d7c97b0d8d 0x1ebc3da86790b82 0x92c22b87ad063e 0xdfc36346798a8e) (w 0xb741f089ec8f5b 0x19e43d485888f5f 0x115c24145898496 0x1ea62c485470cf3))))))))) (q (q (q (q (q (q (q (q (w 0x27b24bdc2750b51 0x2c044e889e78afe 0x17d2506c7a90a8e 0xe742fc84491186) (w 0x1c441ba8ab516fe 0x121c3a980570266 0x1e842c4854708ae 0xe6437687a50b86)) (q (w 0x1ed43d485c10f62 0x274455b824b141a 0x1ed42e087b108ae 0x151c12587a9141a) (w 0xe0c2298b4c8beb 0x1bb633c837f1372 0x17043d88457134d 0x16242fa86ed0f6a))) (q (q (w 0x16ba125c24b0a8e 0x8b42d745478356 0x17d60be81f88b13 0x1bb601880970281) (w 0x65a3d4c2fd0819 0x10323dac5d30c22 0x9643e64a0d8852 0x29e619787c094cf)) (q (w 0x120a546c0f90bad 0xd4427f4a9788da 0x2ad610a8298953f 0x1dca55bc1a10529) (w 0x1dce004800f001a 0x2c061f083d70ac9 0x1f0258bc3d70785 0x2d063db8b3981f6)))) (q (q (q (w 0xb12489c3df1225 0x2d447f4b4983ce 0x29de1eb8a7691ff 0x2b4a333c66712c9) (w 0xe242444b4f96c2 0x2d8613682c296bb 0x2a0a5bfc1e90589 0x16ca541c1cf097a)) (q (w 0x9cc3b94b898356 0x1afc2b84b8f84da 0x2e460ac81bc8ae3 0x2ac25c9c45f0e59) (w 0x13e42724b959326 0x2e662b685a6972f 0x88a5c8c5e31721 0x13e429b4b9b8452))) (q (q (w 0x2e7e4d28536973b 0x6ea5cec6a71739 0x187c0de4ba18bc6 0x23de12988f68c3f) (w 0x2cf25d1c0950289 0x2e96227844d07b2 0x103c2048319060d 0x15aa5d4c3bb174f)) (q (w 0x8a42b54bab8772 0x15aa5d6c3b90aca 0x2eb61dc8bad043e 0x23de2de85b911ed) (w 0xbf41fe83d70819 0x2ec634b84e6975f 0xbd416e4bb38376 0x2ede0af8970976b))))) (q (q (q (q (w 0x15625dcc1d10de1 0x18442e94bbb8406 0x2ef62e685588c23 0x8e25dfc5e30371) (w 0x8a42d74bc18406 0x1ab60e786ac9787 0x2f16168849f12e1 0x10325e3c1eb0581)) (q (w 0x19525e4c3250636 0x117450f46558822 0x2f2e024829488bb 0xa4c27784950b5d) (w 0x117c2264bcd852a 0xf644f183c4979f 0x11325e8c44f089a 0x113c1e28bd387b2))) (q (q (w 0x2f5e20d887297ab 0xb042d781ab0a19 0x2f6e12c871c97b3 0xb6422d89a115b5) (w 0x2f760be82c088b7 0x121c24584631371 0x2f864dc848a97bf 0x325f1c7ad1709)) (q (w 0xc6418441ad835a 0xaf443589868613 0x16f42dc82590836 0x2f96248855690d7) (w 0x168c4588b230b5d 0x2643cf82dd064a 0x2c042ba85670aca 0x89c3d58a6e97cf)))) (q (q (q (w 0x2645f385a513de 0x2f9e2ba85670aca 0x2fa602c80610dcd 0x2fa43ae80550ded) (w 0x2fb649f824a97d7 0xd9a5f7c42711e1 0xdec29c4bf185ce 0x21c448c87b897e7)) (q (w 0xacc157875490e3 0x2fd603085fc9233 0x27fa5fbc0c307ed 0xb9c1b44bf98186) (w 0x1d625fdc8151082 0x184a5fec7e700c2 0x29ba0cac1950bae 0x234a5ffc1df03b2))) (q (q (w 0xb12600c00d0012 0x233c3aa4c038266 0x1e463c88364919f 0x30160a181450531) (w 0x301e39682b10e69 0x302613182c5024a 0x302e15882ad0f6d 0x1e72600c00f1801)) (q (w 0xaa41558b8f03b2 0x7643c242a984c6 0xaae60482a90eee 0xa5248cc9191435) (w 0x303e3b78c0d834e 0x303c1578c0d171d 0x302415487770556 0xaa6139826d04c6)))))) (q (q (q (q (q (w 0x233a155c19b0529 0xa9c45f47779816 0x3431d48a39146 0x161245fc00f0012) (w 0x16cc467c5af07ca 0x1d5c30488be971f 0x1ace35985929813 0x9744a182a11811)) (q (w 0x302615488a304ce 0x24605c00f11a1 0x303e14a8199033e 0x250c451825d04ce) (w 0xa8460482a70f9e 0x34605425d8552 0xeec20342678012 0x101e19787ea8553))) (q (q (w 0xda443c227110d 0xb9c3f442ff85fe 0x233c58a4c098fde 0x278c2c248cf8a0a) (w 0x302e2d985af07ca 0x1612608c3d90785 0x1454286487790ee 0x16c42d781a506ba)) (q (w 0x5fc0e44c139166 0x2f2426d4c15830a 0x10242cf856489b7 0x306628585ae982f) (w 0xd8a60dc51f174d 0xcbc1b24c1d865e 0x30861158100983f 0x308e22789c90689)))) (q (q (q (w 0x111416f8a910ce9 0x2a460b7824e8ceb 0x309613782750011 0x2a3a613c3b305b9) (w 0x9bc1328773055e 0x88c1494a8f84ea 0x2a3c60682c49853 0x30a64b38c28951f)) (q (w 0x1262615c53f0b5d 0x242a616c50f0a22 0x16f4173837b00b2 0x30be17387bc9217) (w 0x21c2618c4910f89 0x21c44b38955151e 0xb0c438495584ba 0xcb4504495592aa))) (q (q (w 0x28261ae850c865b 0x2a3e2d885af0342 0x1dce45f82b10ee5 0x30ce39a82a30e71) (w 0x1da261ac2c51145 0xb1a61bc7c90562 0x28242d84c3984ea 0x30ee1168a098b5e)) (q (w 0x1dcc14a82c30342 0x30d40ec81e703be 0x121a4aac8a312aa 0x28a40694c358822) (w 0xe5416e4c3d8812 0xf9459e4c3f871e 0x16941928a4c967b 0x19c31d4c418b46))))) (q (q (q (q (w 0x12f429a4c4380c6 0x22fa623c1cf188b 0x126a624c1ed03e6 0x24241b1449b8abe) (w 0x133c2a54c4b87ea 0x16bc59e85b2989b 0x313e236872c967b 0x16a42d581850a95)) (q (w 0x2374492843713c2 0xb02492c4d10a4a 0x26a44e849e184ea 0x314e4e8848298a3) (w 0x1d745838aa70ec1 0x104428885130eca 0x31563af87670ed6 0x2494629857f13dd))) (q (q (w 0x31662c085a098af 0x31642678c4f0b61 0x315e62b88bf0b02 0x315c2678c4f149d) (w 0x313e28386c6949f 0x22fa62cc5810b5e 0x249662b8c59124a 0x13e4283842118a9)) (q (w 0x144c5f7850f0a96 0x316629f85b298ab 0x16c42ba857f18aa 0x24945278c570d86) (w 0x293e10a8292924b 0x834113891b1231 0x315619787609237 0xb7262bc94f0ec9)))) (q (q (q (w 0x1c1834c5b872e 0x2c5a62ec3c71596 0x64c2724c5f8842 0x318e46481bc98c3) (w 0x2b5a632c1cb00ed 0xc7403b4c678422 0x31ae23685b698d3 0x1362636c265048d)) (q (w 0x284a637c5130a3a 0x1c5243ec49110fa 0x1c4a638c7e30836 0x1db2639c7cd0836) (w 0xa143bb4c758836 0x1c3c20d867e98ef 0x96c48688be98f3 0x31ee63b82ad0586))) (q (q (w 0x16a263ec25b0585 0x9841634c7f84ca 0x31ec641c1df1903 0x89263bc2a118ee) (w 0x8a42b08c7b8132 0xb6416d839a990b 0x32261ce856a990f 0x922645c229048d)) (q (w 0x4b43964c8d990a 0x101418d8a2e991f 0x324e0ec82c09923 0x93412380950449) (w 0x325e1ba8482992b 0xab463b8c8f0541 0x231a150c285127a 0x22fa156c2d71416))))))) (q (q (q (q (q (q (w 0x2faa63bc1f103d6 0x22fa64cc3870732 0x156a64dc27504de 0x2d9e1d28b7316ce) (w 0x1a4264ec2771269 0x9bc612800d001e 0xc6c2d44c9f84ea 0x84c1494ca1880a)) (q (w 0xa540cf8ba29947 0x116445c4ba38526 0x122420f89b8994b 0x32a60bd848a994f) (w 0x32ae4e88c3f03f1 0x1cd2656c0610f79 0x160c16e4caf88be 0x32ce21289129963))) (q (q (w 0x29da2a4c1ab0a91 0x4945b04a7787fe 0x29be0078a6e996b 0x2dca5fbc47717ed) (w 0x3445484b7388de 0x1cc623887309523 0x1b8257cc31f15f1 0x11dc58846e188e2)) (q (w 0x194623b86509623 0x233a5e2c13f1789 0x170462348cf82aa 0x32862158ca0988f) (w 0x65236fc4710dbd 0xa8c35641958276 0x22062e088808d5b 0x2a7234dc4710d35)))) (q (q (q (w 0x11cc47e4a9d88ee 0x2ede09c8bb691fb 0x312a47fc47711fd 0xa945414c4b88ea) (w 0x2a8e2e18aa29507 0x1b6036800500dd 0x1be06b800701b1 0x2d4a06bc46f16e9)) (q (w 0xac432840d98856 0x2dd62908c1a8ca3 0x27e2356c5c50d59 0x11d455349f988e2) (w 0x2a0e2e28a82954f 0x82260dc1a90a19 0xa041604cb78c52 0x2afe0158abe8503))) (q (q (w 0xb1265cc16f1619 0x12442564cbb83ca 0x32fe12d82c0997b 0x1dba660c2e7095d) (w 0x5e2661c26104b6 0x1032662c225000e 0x5c46204cc7860e 0xfe2665c24d1993)) (q (w 0x16ec17384bd0cce 0x4d437346678b7a 0x120a667c37b199b 0xb6416d83d90736) (w 0x334e306816099a3 0x29a261c6a10985 0x12f44284cd587d2 0x3c33f4cd79086))))) (q (q (q (q (w 0x13a266cc009001a 0x17fc3064cdb865e 0x102266fc16119bb 0x4b439a4ce187b6) (w 0x33960f58b0899c7 0x246c53781f11611 0x145449e891919ca 0x31dc159876e99cb)) (q (w 0x24f467282928edf 0x246c1494c778a2a 0x16ca48dc515127a 0x7c44d14ce588ae) (w 0x33a6066824899cf 0x14540f581f10edd 0x22fa3b7c2c11236 0x145448c8cc30566))) (q (q (w 0xe942aa4cc39236 0x142443b8b3a99d7 0x24f448d89e310ef 0x145448c82611986) (w 0xa423b7c76f18ee 0x119c0bd491b8352 0x330e25e8bf298ef 0x51a676c1350585)) (q (w 0x33be004800d001e 0x502678c20d14dd 0x33d60068cf3801e 0x33de382837b102d) (w 0x120a67cc1df0581 0x33e267dc3330d8e 0x2d45b94cf984ea 0xdec15886ee99fb)))) (q (q (q (w 0x30dc3bb8955199e 0x1dca67fc8a30ede 0x340648c87770c12 0x340e3b282b10f89) (w 0x33fa682c4bd0b25 0x228c3bb8955026a 0x341e1dc856499ff 0x13da684ccf10525)) (q (w 0x7bc67844f7964a 0xc41244b2583d2 0x922685c219154a 0x3436018816b19e2) (w 0x1d5a687c217051d 0x30ea688c2a10526 0x16ec3594c3b82aa 0xa8414a87568d67))) (q (q (w 0x96c0d48c0a9a27 0x302e150875704ca 0x102420783191381 0x22fc60582948633) (w 0x2706150875704b6 0x33c2605c41b16e5 0x1d5c4e089430c12 0xa843ab82930542)) (q (w 0x304c2b686b29383 0x7fc10c876b129e 0xa843ab819f1a22 0x1d9425e851b04a2) (w 0x1da4134876d0a3e 0x270413089430a2a 0x1acc1ae898e9a2b 0x1dac4a781ff0a1a)))))) (q (q (q (q (q (w 0x345444c8291171e 0x54c12882a10eae 0x1d9425e851b02a2 0x1da4134876d0a3e) (w 0x270413089430a2a 0x2e3c5b685848d67 0x4b445149c19412 0xa843ab86b312aa)) (q (w 0xb02359c6b3180e 0x246445186b30386 0x2db61508757052a 0xb6016802b0499) (w 0x3456190831f0b51 0x345e213843b01a9 0x2e3a68cc5cd0aad 0x1b9a68dc9c10356))) (q (q (w 0x2c942fa4d1d83a2 0x250c3b782c1034e 0x106c48545f5838a 0x2864068870b0ebe) (w 0x146431d87650eba 0x93405581a30a2e 0x69c0fc87690bea 0x8345ff87530ede)) (q (w 0xb0459286e7042e 0x1d5c6888d130d66 0x1db44e08b6d0542 0x1dbc5b6820d0432) (w 0x344435982c1034e 0x286668982a10eae 0x3a4002842701a9 0x1d94485875c9a3f)))) (q (q (q (w 0x34428b85190ebe 0x104468f863b034a 0x1b9c0c48a190b52 0x2ffc59281f90ea6) (w 0xb041618769034e 0x2ac10b820d0ede 0x344c68885f5049a 0x1acc5b682a10eae)) (q (w 0xcac22787608ea7 0xfec274839d074a 0x1a2c342866f0da6 0x63c17384bb0956) (w 0x344013894f0ebe 0x33c43b387650eba 0x70c28f85211746 0x1d4c4a181990342))) (q (q (w 0x1dac2fa824d0156 0x1d5c2de8d110432 0x6445b686b30542 0x33c12445f59a26) (w 0x9340b68cf08d0b 0x12f425646b38492 0xb9c3ae4753929e 0x286628b87669217)) (q (w 0x2db61398133058d 0x95c20d80b70b91 0x3446101823a8b93 0x344e38f84730e15) (w 0x3c3874d1f88ae 0x1a42690c009001a 0x1a46007800d0012 0x348e00780090285))))) (q (q (q (q (w 0x3c00680090f01 0x20440ae87bc9a4b 0x34a60ae87449a4f 0x1d0249dc93b0495) (w 0x2ec44524d2b81f6 0x16a25d8c2a10326 0x16cc1618d2d88fa 0x150e16085430a7e)) (q (w 0x16b2697c5750b45 0x2742698c5a108f6 0x34c62a58d310afe 0x122a699c59d0b5d) (w 0x152a2a2c2bf0a8a 0x16cc2a282c508fe 0x150c69985af0b3e 0x15fc2d58c528a8b))) (q (q (w 0x151428386c70b42 0x16742678a228a8b 0x8e22a1c5430a8a 0x12440ae8c61133e) (w 0x2a6a2a2c203055e 0xc44262834d079e 0x12c4274855b0aae 0x12440c98545095a)) (q (w 0x1734318899b10f6 0x57410182390c5a 0x2cc38e499f855e 0x64c3e34a9b8186) (w 0x2433e4d338f6e 0x2f0233ec00d001e 0x3ec3964bc18542 0x11c4239875c9a6b)))) (q (q (q (w 0x34e669a87369a6f 0x1c543ab80b50fa9 0x1c4c05a87be9a77 0x2cc3914d3d9536) (w 0x307c3de4d3f82ba 0x340084c1f8f8e 0x3c00486529a83 0x1543724d43801a)) (q (w 0x1540ae89509a8b 0x1bc43ed87570166 0x23241b24d478e2a 0xcac27348c98376) (w 0x352e09687369a93 0x64c38080550ecd 0x2efe5df85be9a9b 0x353e3e6815d1089))) (q (q (w 0x1daa6a8c0fb0ecd 0xc642254d5381f6 0x214a6aac3b91392 0xda218fc317063e) (w 0x8f26abc2e700c2 0x22246234d598186 0x15b44c64889839e 0x1a1c2c988ab095a)) (q (w 0x8fa4c6c8691196 0x129430342018402 0x25ee265897a9ab7 0x13026aec06112a1) (w 0xc562ca8593062a 0x13060e680550c85 0x17d25ddc3a51775 0xacc2fa4d5f854e)))))))) (q (q (q (q (q (q (q (w 0x206c5aa873e9ac3 0x12602481ac96ab 0xd94173832f107d 0x21543f94d6386ce) (w 0x6140fb4d65935a 0x17142e1884e9acf 0x1cfc2338a0a9ad3 0x61c0fb4d6b8852)) (q (w 0x1d920fbc07900ea 0x29fa6b6c723023a 0x4d465d4a7f84aa 0x9c413c8d249adf) (w 0x35ce04a84089ae3 0xdb26bac3e1087d 0x41c39f436d82aa 0x35e602a875e9aef))) (q (q (w 0x6e243fc87f0b25 0x153464a4d7b832e 0x6ec00d81649afb 0x7c0b14d7f8372) (w 0x360e030875e9b03 0x206a6c2c1670c4d 0x182c6bf4d8781f6 0x5742564d7f8ba6)) (q (w 0x362e67882909b13 0x13926c6c96d1155 0x131c2d14d8f9336 0x364621d85a4898f) (w 0x30fa6c9c3890915 0x282c245848708c6 0x1be439f8d9594fa 0x47438e8119023e)))) (q (q (q (w 0x36660e98bf29b2f 0x366e2b58a4b0785 0x36760558159047d 0x367e22c812d1171) (w 0x4941624da18e7e 0x42e115810a9b47 0xb0a6d2c12d0589 0x368440d410b8216)) (q (w 0x9bc2d24da181f6 0x30fc2454da78af2 0x36ae05f85c69b53 0x361a6d6c37f1415) (w 0x2740804d8788be 0x21fe25e887e9b5f 0x1f540938d87020d 0x262429a4db18ebe))) (q (q (w 0x1cfa6d9c5931313 0xa8443a4db19b62 0xa84144862e9b6b 0x36e629088f09b6f) (w 0x15d441385c31b6e 0x1efc12984690b62 0x36c438e875f1a7a 0x36c639f87d50fd2)) (q (w 0x120a6dbc35b1415 0xf3c2b94dbb9372 0x36fe09388d89b7b 0x112c40d4dc191e2) (w 0x17342ac839d01f6 0x16c42b682a10db2 0x370e3df88250406 0x370c2e285151045))))) (q (q (q (q (w 0x1d7c6e087d50fd2 0x20926e0c73f1b62 0x1efc3ea82031b62 0x2bf62b68afc9b87) (w 0x16c42b68a370ab1 0x18b42e680fb1036 0x94c6d888251a22 0xa846e0871d1a7a)) (q (w 0x1d7c3f487bf0faa 0x115c466462d9b86 0x18b46c3873e9b63 0x121a316c75f0faa) (w 0x30fa6c3cae90862 0x3706243848916ca 0x121c2448433187d 0x13e44c585929b87))) (q (q (w 0x1cfa6e2cc45097a 0x4b40854dc788d2 0x7640ef86270e7e 0x372613689348217) (w 0x42e3168dc70215 0x1cfa6e5c5c11a09 0x18b408582c5025a 0x18b66d0875e8217)) (q (w 0x291a6d0cb1f0c4d 0xc442624dcd8a0a 0x8fa6e7c4ad0962 0x2f126e8c1bf021e) (w 0x3dc2e34dd382b6 0x36aa6ebc5d31bab 0x11543634dab8172 0x376e13782c29bb3)))) (q (q (q (w 0x122a474c0ab11d1 0x118c23389b90d8e 0x122c23386c688c7 0x36f42ad4ddd8912) (w 0x1b040ab8dbd8aae 0x180e2e985db0c06 0x18ba24bc49717cd 0x26dc4554b3f967e)) (q (w 0x22aa4dbc15d188e 0x27a45a646838d06 0x175a4f4c2d905b6 0x124c2564ddf80b6) (w 0x87e04c821e9bc3 0xa7a6f1c2890fa9 0x1e0c40e81490c72 0x143c411429f856a))) (q (q (w 0x4ac5744639839e 0x73c0e688230df2 0x208c08c8ae89bcb 0x18f43538dc5057a) (w 0x6e430c886f10d2 0x20942d8857b1bca 0x170c1508203050e 0x379e39f846902ba)) (q (w 0x13e428089b71045 0x4543af49b78b66 0x26dc410819312fa 0x18c431a88e50b7e) (w 0x1cfc2348de71156 0x4562e182a102ba 0x18f429b8a2d0579 0x25f631888f512a6)))))) (q (q (q (q (q (w 0x8ec2e98dab0ebd 0x13e4280882312fa 0x1fec41086390b66 0x170c1508783103a) (w 0xe6453d49b788d2 0x73441186f9145b 0x2cfa341c683039e 0x2cfe15087830ff6)) (q (w 0x139c34c88690629 0x15b427c844d0656 0x11a446689ed0b66 0x1a6623485b2862b) (w 0x49c6f3cd3d0ebd 0x282c5b2843e9bd3 0x12244ec848706b6 0x13e44be823b1bd2))) (q (q (w 0x4542e183150d32 0xa8441384690326 0x73c18a497d8f7e 0x176c34a8b3f12fa) (w 0x64c341815b0c0e 0x1cfc2348de3136e 0x1fa448785c3022a 0x1f541508783103a)) (q (w 0x209c08587a70f7e 0xc5609a8b5c822b 0x452341cddf0c0d 0x36dc2d94115853e) (w 0x115c2448487121f 0x15d407d8b5492fb 0x2cfe6e38a88936f 0x121a4dbc9b70ebd)))) (q (q (q (w 0x2d56234843b024e 0x23dc46689e71bc9 0x1c7469e811d0c5e 0xa8439f846916aa) (w 0x23de3df82030ebe 0x206c23481271171 0x32926dbc0fb0e7e 0x1cfc40d8dc78256)) (q (w 0x27fc02a80fb0df2 0x80c38e8d3d023a 0x23dc2dc8db70f7e 0x36dc38e48f78ebe) (w 0x26dc41288f704a6 0x1e9c3df87d50ebe 0x42e3f481150216 0x2a2208ac8dd090d))) (q (q (w 0x127425c48f788ca 0x18b408549b78a2e 0x22840dd410b8faa 0x97c13486268c5b) (w 0x316e1c88c5a9b6f 0x156a441c8831035 0x361464a4de38922 0x34bc1928b429b0b)) (q (w 0xc942d24b43922a 0x379658d858109b2 0x37a60aa85811411 0x13fa6bccd790df1) (w 0x13a41a68ac99592 0xd3427f4deb98c2 0x81c3608dbc9bdb 0x6e45db85db040f))))) (q (q (q (q (w 0x1b6450985cd11ca 0x20743fd88250922 0x37be0c982a10f06 0x27a4544845f14e1) (w 0x126439f8def0aea 0x208c0e78587103e 0x10f42d449e99042 0x13a221ec26b0992)) (q (w 0x37be24886d90da6 0x1f541508d831149 0x17f400f8dd49be3 0x284c4728061037e) (w 0x202c2e9875f0542 0x37d634a8dce9be7 0x116453d4df78bb6 0x37e6505848294f7))) (q (q (w 0x365428085030735 0x16cc46c848913b2 0x1c746fdc469024e 0xa8415e82590e7e) (w 0x220c3af4dfd8b86 0x1a2634489ec9107 0x2b1232ec21b0cb9 0x18e46fe4ac588ae)) (q (w 0x37fe095873e9bfb 0x16cc27c8d490899 0x36dc4944d4988ae 0x380628385090d8e) (w 0x170c25e89db1889 0x2676197899c93b7 0x3612701c1671929 0x1cfa6c2c10b1b6e)))) (q (q (q (w 0x96438e88d9024e 0x36ea6dbc2a11112 0x3816470857f0d8e 0x122a703c6c7090d) (w 0x121a6ecc4891bb2 0xe3c61f86c708a6 0x178c6f8438f9bb2 0x13e434c4dd98b7e)) (q (w 0x147440f8db70e7e 0x23726f8c8270b86 0x17144f44e09872a 0x269462249e99046) (w 0x208c40f88750d4e 0x170c15085150a3e 0x37644104e0b904e 0xa84289850f1016))) (q (q (w 0x383641385c30faa 0x96424481310e39 0x14e46e286f906ea 0x12f4434895317e6) (w 0x202c40f863f0c82 0x170c28c85171bfa 0x190670587a7104e 0x1f542e182a11bb1)) (q (w 0x19044108df11016 0x382c3d38e0d1046 0x209c44184570faa 0x4c46e146418fd2) (w 0x1c7412c86889b87 0x21d437c86c51b86 0x208c40f81d3097a 0x115c15085150a3e))))))) (q (q (q (q (q (q (w 0x37ca344c8270b86 0x208c41085130326 0x1a243d381cf0c72 0x1fec41385c30c82) (w 0x1fa43ea8783103a 0x38042d946399106 0x3612320c4570216 0x15fc2c08b070a16)) (q (w 0x146c59f89ed0b66 0x220c31c84570a42 0x16cc276844c8d13 0x36164418b3f88ae) (w 0x229430b86d31a91 0x64c28e880b1b06 0x1e9c6c2882113d2 0x1f5415086410d12))) (q (q (w 0x190631c88830fd2 0x16b42a0859b0905 0xe3a2a0ce011a62 0x208c0e986f91bfe) (w 0x18e432081cb0a82 0x1fa4085888308ae 0x150628988f0871f 0x147440f89a51b6d)) (q (w 0x115c6dc87a70b72 0xe3c2a08823119a 0xe3c47887d50fd2 0x115c70289ec8a83) (w 0x1504413863991e2 0x1d7a1c7c38f119a 0x1fa41c785419b2e 0x190612a8734871f)))) (q (q (q (w 0x260a105c6290415 0x2a343034629839a 0x45c45081be8d13 0xe00185ea8f4f) (w 0x17ae16582cf07f5 0x82e09e80890415 0x2f9a441c05d01fd 0x2fd439e48a18ac6)) (q (w 0x27a660682c09307 0x17f2698c05b1519 0x32b43aa4d4980ae 0x25dc5338712995b) (w 0x25dc4d7871694cf 0x34f405b870a92ef 0x18408b49af87d6 0x348a6c2c0b51b07))) (q (q (w 0x9c42d24d23801a 0x15d45384db78b02 0x371650f82dc9b73 0x1d32483c15d120d) (w 0x14044254dd984aa 0x69414a4df1909e 0x37f6111800b1be7 0x37fe38382550ddd)) (q (w 0xd3e02684f3069d 0x2e3a700c141048d 0x348c14c4e0596de 0x16ca706ca6f1c17) (w 0x2e441264e0f96de 0x384669587369723 0x318e0ae8c6317e1 0x1d62709c0fb0e6d))))) (q (q (q (q (w 0x2e4270ac7eb01f6 0x385e2fe85bf0156 0x1cf270cc0fb0df5 0x15470b4e1b80c2) (w 0x1f643ba829c9c3b 0x38860b68c949c3f 0x388e25284a10b21 0x93252bc50714ad)) (q (w 0x6f415e815904a2 0x385670a87ce857b 0x246e148891b1a45 0x246e48d8b6f14dd) (w 0xa72712c2850539 0xbfa713c81d0f06 0xec064806702e6 0x240078d4085ff))) (q (q (w 0x38a61148a6e9a83 0x1f2715c57f0b49 0x5147004e2d8082 0x38be07d88329c03) (w 0x38924bcc9791095 0xa72712c7710f86 0x38c614288390f26 0x387a719c0bf1bad)) (q (w 0x73c53f4e3581f6 0x182c0b24e378b86 0x25ac11f460b8ba6 0x324063863a92d7) (w 0x9c42bc85a4818f 0x33060ae8cc08af3 0x1d3271cc2e70961 0x95440c46418c82)))) (q (q (q (w 0xb9c3a24e3b8f7a 0x38fe22f85b29c7b 0x34004800f0cf5 0x2e4e5c985b29c83) (w 0x15942b380991161 0x3f607e85d69c87 0x1f3a722c1ff047d 0x392610c8e4781f6)) (q (w 0x392e60080fb117d 0x32f2726c1a71a45 0x7c45374e4f82ba 0x35443ee4e519382) (w 0x394e08c885a9aa3 0x212a72ac0fb0eb9 0x212a72bc8470a86 0x396641f88471a0a))) (q (q (w 0x1f6c3ef8d050fc5 0x39760aa8a089cb7 0x1da272fc1d10dc9 0x64c4234d1d9a3a) (w 0x5540fc4e618fbe 0x354c3f04e6382a6 0x1f4c03087569aa7 0x2ee65dc87de9ccb)) (q (w 0x1cdc733cd2b0e59 0x39ae57981f89cd3 0x20b272fce5f0e91 0x38bc3f14d519aa2) (w 0x5542be8a089cdb 0x39c607d870a9cdf 0x243c44e738e2a 0x325273ac00f001a)))))) (q (q (q (q (q (w 0x39de0b684cb1a5e 0x210273cc0fb0fbd 0x38643784e7b85ce 0x1f7c07d882e9cfb) (w 0x3a0607d880c9cff 0x391c3f54e838fa6 0x3a1612f879a9c8f 0x3902705ccf11c15)) (q (w 0x1d92743c1e903ea 0x9844624e899432 0x41c1f380a69d17 0x29bc48e43e78202) (w 0x24541928c6e9d1b 0x35844c14e8f9a5e 0x3a4617388fe9307 0x342443bc15510ed))) (q (q (w 0x28d274ac5431d27 0x306c14b4b25964a 0xa4c22d86d4852f 0x2e9a36ac45f0896) (w 0x3a5e126840f006a 0x45a74cc4010971 0x4247084e1b9c36 0x3a7615f81009d37)) (q (w 0x3a7e08b80551cf9 0x203270dcd611c35 0x388272ac7d31caa 0x9041494e2182a6) (w 0x3a8e0f782c09d43 0x20aa17dc2fb0819 0x22b459e4ea581f6 0x3a9e28481eb0a96)))) (q (q (q (w 0x3aa653780091379 0x136c6168c671d4e 0x33ca26dc5110a86 0x2592679c00d0012) (w 0x339c74a496590ea 0x1847408e649d2b 0x2822740cd61022e 0x29dc2b245478a8e)) (q (w 0x2592753c575122a 0x2f7451a4eab897a 0xf6c2254bdd848e 0x892756c5b10b0a) (w 0x33842c24eaf8452 0x7bc5924ce1932e 0x9340be8cf0964b 0x3aa2758c2c10492))) (q (q (w 0x6ac0fc4ea984c2 0x7444458bf28357 0x223625e888c9117 0x331651a8cc51929) (w 0x2592759ce630581 0x234c33d84bd0542 0x2062329c6530cfe 0x359233fc70700b2)) (q (w 0x4e46ad4d65835e 0x26be11889ae9ab7 0x2292743c1ef1d0d 0x11d45f848a58542) (w 0x11c62388c1c97e3 0x21da60ec5c51b31 0x11d46ab4d998a86 0x357623c8d5c9aaf))))) (q (q (q (q (w 0x226a75ac2731269 0x1704622489b8b8a 0x25661528958988b 0x31a275bc4610b61) (w 0x12842614c69862e 0x33461eb8cd08987 0x2fe2593c13b164d 0x48c6ca4bf988ee)) (q (w 0x11d623a8d848247 0x241a314c2a50c51 0x47c2604907855e 0x36161578e368983) (w 0x2b226cac2691ced 0x17144444ac98946 0x358e2378d629113 0x2fd253fc2a314fd))) (q (q (w 0xabc4b54bf588f2 0x37461598dd092d7 0x35625a7ce23169d 0xa846884d598562) (w 0x226e152889a9a23 0x3ada52ac2b114a9 0xacc23a4e378af6 0x18a62e1862888eb)) (q (w 0x2d9a6cac1531b29 0xa94444446f88de 0x29fe2e18a7e9113 0x318a5b3c2b317e9) (w 0xb6c5824bf5855e 0x2c1661183c507b2 0x32c2631c1a91a45 0x2822658c5b1143e)))) (q (q (q (w 0x398c65f4e778ada 0x3aee0d381a49d73 0x320275ec2610585 0x3aa47584c8183de) (w 0x54426d88769d7f 0x136e56f85111d7e 0x3aa41248c7b1d2d 0x2f0e29f8bc298f7)) (q (w 0x31ec12d8cbf0492 0x136e26d85131b32 0x2fc2754c9e91d61 0x2bba75fc5390cae) (w 0x2bbe372870900aa 0x1b8a485c90b0ec9 0x268a760c7070836 0xa4c63181a91ca2))) (q (q (w 0x2b7c4d1cb8f052a 0x4cc577873e95bf 0x358408c812d026a 0x7443804aef991e) (w 0xb0a728c1931cc2 0x297c21f4ec395de 0x14641a14a5f8916 0x31c43ea4ec589ee)) (q (w 0x194e63c86529d8f 0x1d8437d811b0e3d 0x3b2e08d86e49d93 0x1c22766ca0b0915) (w 0x10cc5744ecb9d96 0x20aa768c4871d9f 0x240c2444ed385ce 0x318c6c5490391ba)))))))))) (q (q (q (q (q (q (w 0x362e5c78d1b0a0a 0x16c476ac4690cf9 0x106c15088790ada 0x33643138d211802) (w 0x121c4cb85b09daf 0x3b5c46785469db3 0x362c76c84610b0a 0x9441308263058a)) (q (w 0x3b0e5778c7d1d86 0x3a2c4998ed51db1 0x275c5778ec318fa 0x2bbc75e4ec395de) (w 0x12f44ab8bf29daf 0x31c437887db0fa6 0x255e3ea87e30fbe 0x1b8c3918cc30e35))) (q (q (w 0x3b6e1bd8bf09987 0x1c922f5c5eb0ff5 0x382a76ec8210836 0x31f444c82c5034e) (w 0x1b1449e88749dbf 0x1f543f1871512ba 0x151c2b68251035e 0x3b0c76b8edf058a)) (q (w 0x1f5657782c304c6 0x24006800f0ca5 0x1543b646538c4e 0x235c20888790e0e) (w 0x1b144728e59114a 0x194c0f488751426 0x72c12881af0a46 0x3b7c16285470ada)))) (q (q (q (w 0x98c7618c7d1dae 0x1f541508aef0586 0x3c63c88788ca7 0x33643138009001a) (w 0x23945f588a498f3 0x21e2770c2a11426 0x7a4770884b1dba 0xa84329851d18f2)) (q (w 0x94476b8c7d0faa 0x15b40e582c304c6 0x194e57782c50a8e 0x255a3eaccc30e4d) (w 0x255e0e58c0103d2 0x20644088bd70e35 0x19fc76d4bd7902a 0x19fe42788450e0e))) (q (q (w 0x2f5c33f895d0fa9 0x208c682881e8cff 0x1b14461867f104e 0x15b443a8a130d4e) (w 0x72c0d781f90f56 0x1184538467f8542 0x12223eac5b113da 0x32ac6cd895d88ae)) (q (w 0x1f542bd8a6f001e 0x255c33f81e919de 0xb0c162825104c6 0x14644f18aef18fa) (w 0x6bc76186530a2e 0x115c57446539dae 0x29bc0078a4b1b36 0x194c4998e8b185a))))) (q (q (q (q (w 0x194e7618aef18fa 0x19fe622886d10e5 0x1c8a3eac2170289 0x1db2436c81f0836) (w 0x255e6b087071c3a 0x35843b48e1d0e05 0x1bfc70e876495df 0x3a1c5774bd79ac2)) (q (w 0x3842c84aef8396 0x179c43480730b26 0xdec5f986af0d52 0x21040e886fe80e7) (w 0x7060e0828e81c3 0x1d92039c4bd00e5 0x2a622f3c7690ea6 0x5f4662475385be))) (q (q (w 0x28ba54cce63192a 0xcde1dc833702f6 0x388263cc1531c05 0xee42244cab84c2) (w 0x2b6656c82dc8893 0x1d32661cc7d0cf9 0x98463c4e03825a 0x3ae45918b8e98f3)) (q (w 0x2c9656f82bf164a 0xb0465f82611c15 0x2c9656f88cf164a 0x31f416182611b15) (w 0x2c964f18b25058a 0x2c944f18ce71d25 0x268e65f89a2964b 0x2c940ec81df1a11)))) (q (q (q (w 0x268e592851b1346 0x7140cc8a431c15 0x86444c849915ae 0x71659289a30a36) (w 0x226615f81351531 0x151a453c8a70ecd 0x3b6423089a38b0a 0x290e0e2889918fa)) (q (w 0x1184202836f0905 0xdbe4cb858507b6 0x16c423e8b5311b9 0x1616291836f13da) (w 0x71449d8653197e 0x290e52182c51486 0x2ac0968983117d 0xb0465f826118f6))) (q (q (w 0x146446781191132 0x71449d86531486 0x1a9c3628db29133 0x350c66c8db5097a) (w 0x9441308c011c82 0xb1463e82c30396 0x290c46781c51132 0x13e417988969133)) (q (w 0x254c2088c45080a 0x2bbc4ab8bd71102 0x126463385231426 0x72c44c85470ada) (w 0x24ec329893d0582 0x274c51a4957838a 0x274c2b0895693a7 0x22641608547026a)))))) (q (q (q (q (w 0x26ec46e49578232 0x290e2b385b10482 0x1da43b6887f0ec9 0x26ec56d8d2a90ff) (w 0x34aa54cc2410ac2 0x21a472d8a991756 0x15b412884990db6 0x2b5e1dc891e9533)) (q (w 0x15b41288a9910fd 0xdc4285835e90ff 0x103c4d989b911ba 0x9042b08a6f1376) (w 0x4b443f8a4286e3 0x12642918957127a 0x22640e2893b0ca6 0x13c0688e0090ff))) (q (q (w 0x13bc276817d049a 0xb043d585af03f2 0x1b9c039875c89db 0x1da43b687650e16) (w 0x1f7c03987d292af 0x385c4ab40738fc6 0x1b4276856d17d6 0x274c10d8133026a)) (q (w 0x46449e82c10396 0x24ec329887f0a32 0x159a036c899038a 0x13b63d58cef14de) (w 0x255e5f58d1d12ad 0x1c545dc80730de1 0x2fac4ab87451a56 0x13b42b68ad700e7)))) (q (q (w 0x98c130812d026a 0x21fc28c806d04b6 0x22640e2893b0ca6 0x2374244406d8232) (w 0x2b4446b89b9084a 0x24ec32984990a46 0x21fe0368899038a 0xb0a4abcecb0e59)) (w 0x7a433e49d380da 0x194c56b80731533 0x739276 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1247533382947192838),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(22,101167351849095),(36,8707673947492133757067),(52,12885680192),(54,5030631862444827142978899457081438),(55,117659959230615),(57,835858323136972478906894196673570954133907238659276867883184058777632),(79,990909026748571795),(99,824242854582894622),(101,968386083359498375),(107,12618090910408166268998),(108,9187568539678377894089),(112,8855473062466562695215),(122,534854176828936409132123234440),(126,14942272563558670942214),(127,3320711202731244797958),(133,117660227911766),(138,14497153184),(145,10537345169),(160,91819019944070),(161,94018043199622),(162,98416089710726),(163,124804368777350),(164,26911473698),(165,92918531571846),(166,95117554827398),(167,99515601338502),(171,194620672491619),(176,1324087980348203014),(177,1324114368627269638),(178,1324114369164140550),(186,819750800968704134),(187,134704738697353),(188,1035923583082487942),(189,14564384972),(202,2435231451799701569542),(203,163834346553387),(210,1053937981860438154),(213,8855504605810728960144),(214,8707673947492268179595),(224,842270998732857511),(226,1117019164378620087),(234,4132521059414798778384),(251,594274090083935937877033230478),(253,1080969475564880016),(254,8634112159971199967296),(256,93694038682141518159069203),(259,123324084731801904668434451),(260,1378133375436873746),(261,513446645296685062),(271,950361788171845811),(272,1089973376620331187),(273,1089971177462849682),(274,1089973376486105234),(289,574474002033400409435051335854),(293,95663820357678),(302,12416393279),(307,864790096045736000),(318,1116998273120780440),(320,9150454355355390812312),(331,8855504637148823773362),(334,6711361570),(335,14362878038),(336,516155),(340,8080646800015084404883),(341,12550774923),(342,132504641339545),(350,435611611727694491975387501541289779003406),(362,14942313105852063088706),(375,30226318681666765529038854),(376,12027736546106405347334),(381,1040450275608486038),(383,8523328107792261324935),(384,1040449725516931207),(386,977398780709625990),(388,1035947225669755014),(394,120960172171409),(396,995413729243398294),(399,1094495120404390089),(406,2028466291749516073564784185065478),(408,1783483732595408971),(411,73450914547251691101208776),(412,120960977576075),(421,12322848430735546228806),(423,130305953980587),(438,1116998273120706712),(439,9150688575523980435636),(440,40712536528825033562530517020243812520),(455,117660630597718),(464,2332724718724998253256492586385414),(470,12470512453668838203410),(499,810735904394248338),(510,968389382498336903),(515,8043645166094993940544),(528,136903762043084),(534,119311441690777),(538,136903761952921),(542,1121523314298642585),(548,1094495670428688586),(557,1794261),(558,16175030477),(561,1121517817142968477),(566,14832697501),(567,34760233285634986286137366),(568,12322906976431257542726),(570,86441406191725022686732313),(585,513468638348206114),(586,136355885244595),(587,1121529913650503862),(588,15705358563),(589,134705611301043),(590,16242262243),(608,316941062212147251161759662097),(609,540489686490611746),(610,1621361844068098120),(611,1121530463808970936),(621,5030636817530895491627318703931542),(630,1099011915513233576),(635,1090000867967975594),(638,490950640211165218),(639,200118633341004),(672,117653516066849),(673,16712081601),(674,284758853980834193189330411567),(675,134156526633137),(676,130307833077937),(696,222109201481812),(697,204517216788564),(700,1121529912375025817),(706,5030636817228811678242339923804321),(708,15839207605),(730,1117022464725639347),(735,237503102304318),(739,1751936541212688390),(740,316949223900415307494430392345),(741,1769950939722170374),(742,3416435),(743,1787965338231652358),(744,91277699689437103546294314),(745,26039058466),(746,4206308040657774854162),(747,1823994135250616326),(748,1842008533760098310),(749,27448344610),(750,20106865613482366968483541731550371862),(751,7084382990303103352984),(752,3514655),(753,3547439),(754,9187577558973267247304),(755,886438216995910086038189817886),(757,1540348726613663766),(758,3318037),(759,3449113),(760,3514649),(761,3547417),(762,516126),(765,819743103379947574),(766,38689094494794762149871630),(767,26374602786),(768,26643038242),(769,916111901088998416896095567906),(770,3187015),(771,27112800290),(772,12550791341),(773,3763586180688917053446),(776,20066369570),(778,8117540288163443466390),(781,166584602312766),(783,2596428235151315378489095767769102),(784,1121528264047395029),(786,3186995),(787,963869287847886934),(788,96718529974000387191210001),(789,1121515066820534441),(790,10588710347877613125646),(791,38689094494807957900247062),(794,3547447),(796,136903896252511),(797,80273610948638),(800,1116992773615525945),(801,2596381181641910286021285139103758),(802,3547457),(803,14765236257),(804,247613398103517356855681761286),(805,12433555911827564068930),(806,1094504467058352298),(807,15052993570294320398402),(808,10551929453568162258958),(809,74961296891865898507026479),(810,118207567044679),(811,3023183),(814,1094498968963309715),(815,3514703),(817,247613398288011824690650169360),(818,1526756559844163590),(819,2454451367623817491130021256298518),(821,3449175),(823,3514711),(825,3416411),(826,492728548786953075409384194062),(827,3514715),(828,14698610896),(829,1080944184179867760),(830,98967590600860),(831,36574286196933771584536624),(833,30225580672271335293075471),(834,968375087236792467),(835,3449191),(836,3689758678594166710278),(839,4132543606553617956898),(840,1053941280395296874),(841,8194979881215310306588647251050566),(843,2973999),(844,1933469),(845,32342381650910976496230442),(848,24227119138),(850,911181903773496907051444265040),(853,2596428235151315392007591835336736),(854,96718234826095207838384153),(856,3383667),(857,8523238036351483216022),(858,3449203),(865,16175014097),(867,16711885004),(868,122408203798455938494070850),(871,118761216123083),(872,911187042852144603715137839207),(873,3416427),(874,1089991520709730461),(875,12953321521),(876,228707009282110),(877,230906032537662),(878,101167352135815),(879,316947410474810426097557692478),(880,103367400792108542938767439),(885,119858445148206),(886,116009685147786),(903,684627416971264024),(920,100949254004974105169363023),(921,102816753819818),(936,16376201325),(937,118761684787223),(951,16174817343),(953,819754099772031039),(955,12483739711),(957,7084387452663326171179),(960,927821796849270862),(962,869297544836251801),(964,981864992377716826),(966,16309256405),(968,12802463769505168965646),(970,1099011915446534354),(973,136903694680245),(975,16376488141),(979,1906700021514556485133593624100878),(980,972895730904776839),(981,16376488109),(982,136903761993935),(983,120411087536328),(986,477436539975327778),(1002,842273747645841542),(1065,1094495120471548102),(1066,864786795631353905),(1067,196819561537603),(1068,14832836817),(1069,12953321529),(1070,91276186993368266130579473),(1071,3383655),(1072,1035947773545725983),(1073,126458468450406),(1074,121510196502728),(1075,2941215),(1076,3449209),(1077,2454451367624075745539355601797145),(1078,8486466127797655748697),(1079,3383599),(1080,105565331505215),(1081,13872496542763753201752),(1082,227057741840446),(1083,136355684163757),(1084,38690090862203211029659704),(1085,3481959),(1086,316947410622438425180156444710),(1087,5030631863655118066695928087052382),(1088,36574286196931022201487422),(1089,222853085791537283609869303823),(1090,119311240405195),(1091,864792845427933242),(1092,299615645646426766220542205984),(1093,316946806048807612779791245329),(1094,316949224232528776009104212016),(1095,116562259992721),(1096,120960977592459),(1097,3547423),(1098,1531947),(1099,1933512),(1100,5030636817228663937638971445608542),(1101,11806425149669892284448),(1102,16308986003),(1103,235304079048766),(1104,9187573052623585460403),(1105,12886392895),(1106,11142315338119512449038),(1107,91282533294896190184472590),(1108,1094477525801844870),(1109,11437526296992653131814),(1110,118211527385238),(1111,316949224232551299505336025136),(1112,837771247731761298),(1113,16375980203),(1114,121508920508480),(1115,1914089222441615402),(1116,14765744288),(1117,1121523864993988761),(1118,136905506832562),(1119,98967590600734),(1120,963850593868234838),(1121,3481935),(1122,1085473625417785504),(1123,132505648308384),(1124,1906744597028558015456429025345550),(1125,3449143),(1126,14631485535),(1127,136355684114605),(1128,864771402066083904),(1129,837749804301860922),(1130,120411020452000),(1131,14497210528),(1132,13892845721),(1133,16711778504),(1134,1810632),(1135,120959232483488),(1136,14698537165),(1137,1794208),(1138,3481903),(1139,11843088944889862602766),(1140,11437814574648274640934),(1141,105558351282222),(1142,116562259992776),(1143,954878032853188672),(1144,14362984543),(1145,8855306449626147848336),(1146,3383607),(1147,16712097997),(1148,2810167),(1149,10588710352276196474902),(1150,2332702436106670082195404007612430),(1151,217903743633626957657296543758),(1152,2547999),(1153,9150675048231417053344),(1154,69519986937908557633470598),(1155,38689426680315922522431502),(1156,2810191),(1157,1035941169831927838),(1158,106114617548960),(1159,120960843391129),(1160,1040432131183337622),(1161,121510733488328),(1162,136905506881720),(1163,986407080079573139),(1164,12215238719),(1165,130304678723752),(1166,136905506963634),(1167,1794258),(1168,16175046865),(1169,15975159621799385546774),(1170,136905372303390),(1171,136352327802910),(1172,136905372663992),(1173,1117010363989803073),(1174,136905507012824),(1175,136352327802993),(1176,2744607),(1177,132504104575136),(1178,12953518233),(1179,12953510041),(1180,117659421892654),(1181,102266259095598),(1182,12483674175),(1183,113261375381550),(1184,8929260079443331440723),(1185,12886327359),(1186,136354072559711),(1187,13208413754460270542886),(1188,136353804124255),(1189,12550791307),(1190,1053905541636317214),(1191,1089999759597133854),(1192,232747236229651964539936358414),(1193,3481969),(1194,102816552321087),(1195,85772108693537),(1196,96718788228417968880746513),(1197,12550856851),(1198,14698545312),(1199,8486484158686758821927),(1200,13687763356659401244694),(1201,12549775403),(1202,38690090808160015501213752),(1203,12550873269),(1204,153521491862228812826698629134),(1205,16624574905800796888285198),(1206,1531955),(1207,1859759),(1208,450396248902615046),(1209,91277847263391892178780174),(1210,12550594707),(1211,1116998270905163831),(1212,9150639005139001606187),(1213,1121523315305357481),(1214,14698152089),(1215,14161502355),(1216,13208332681418425950255),(1217,510078449015331490871541751830),(1218,121510733398094),(1219,113643491664804369251631160),(1220,13577380163331547791408),(1221,15839494261),(1222,69955552220664109067963232467118645286),(1223,1802357),(1224,864757652734271518),(1225,14832853192),(1226,120410617757896),(1227,1117027414004408500),(1228,14698561693),(1229,3481963),(1230,109411771653779054783848495),(1231,163354646046384696539016463816118745096239),(1232,14765695187),(1233,74962330121231251912687793),(1234,1802349),(1235,132505916866767),(1236,16711909589),(1237,1080959577744744497),(1238,1080943079768596527),(1239,83568722632727),(1240,133605428519127),(1241,968389382498779286),(1242,7084382990303170535576),(1243,1089998668676251814),(1244,14228791503),(1245,118211393167510),(1246,8486326530506415587462),(1247,106115221422129),(1248,9150675063626861543596),(1249,14698520778),(1250,936862535503896711),(1251,972891881606955072),(1252,14698561741),(1253,972895731106570400),(1254,15200693639618629337136),(1255,9150454355355659141272),(1256,16174973137),(1257,5030631862444827147487447759192158),(1258,14497194144),(1259,136902151168160),(1260,14765596832),(1261,931042135182645058132356423745),(1262,8855486591412219510928),(1263,13577794500544579829840),(1264,136902151110825),(1265,16308986039),(1266,1094495120471548054),(1267,16711901397),(1268,106115422945453),(1269,15772115083),(1270,1999067),(1271,136905573990569),(1272,118211594494102),(1273,6715398548333900587023),(1274,1094498968359362743),(1275,120960037953681),(1276,38689574245281106435366974),(1277,2028466290842674116885172300431366),(1278,136903627784342),(1279,232749654376493142173167042574),(1280,1035943925054292115),(1281,1080982672120594589),(1282,916185041101089603360561643579),(1283,106115221397657),(1284,134156526633132),(1285,14564294809),(1286,118210788794518),(1287,1099011914909311159),(1288,1974477),(1289,233105055793214),(1290,1035925232752582790),(1291,1067482319538315442),(1292,15503015966),(1293,100067235586094),(1294,13893116057),(1295,16175038669),(1296,14765629643),(1297,1999048),(1298,8892393620597372199057),(1299,316949223531480426020239458329),(1300,118761685926023),(1301,14765654049),(1302,132505916383377),(1303,8486475169637500305608),(1304,9187577558973267239112),(1305,136903963369680),(1306,8486331036855090659496),(1307,14765744211),(1308,15772319944),(1309,15906570445),(1310,16376307923),(1311,1745107),(1312,13208413754460270772294),(1313,73753441132043929677930679),(1314,950360688727310483),(1315,16712098028),(1316,136905507045596),(1317,133605831123122),(1318,1080992019110232231),(1319,16308986037),(1320,130306826453197),(1321,9187514494833246453960),(1322,11437373169657520209951),(1323,9187564044325423358157),(1324,133605428519125),(1325,129207382008015),(1326,13577744960948678754352),(1327,9150548945242827260056),(1328,16376496328),(1329,2028456387322359838346025126608914),(1330,1040450275608510671),(1331,1116992773347090489),(1332,1121530462130938039),(1333,2028466291749552967052931537059858),(1334,450396249506594822),(1335,98968060395688),(1336,9003105606939157643476),(1337,176480206962750),(1338,134706483585211),(1339,119861331779735),(1340,8043600130098720235574),(1341,120410483171473),(1342,13758603409),(1343,4464535439940503601184),(1344,11843386222601269084216),(1345,299615645461891771489036132384),(1346,14765662413),(1347,14765719757),(1348,16712098012),(1349,1121529912576630989),(1350,14942272563556993196038),(1351,9003092074696912765099),(1352,968374537145409671),(1353,14765744341),(1354,1666466560019808338),(1355,118761216082077),(1356,7121253957702868238481),(1357,963853886832238615),(1358,299607786669183913019509448718),(1359,200118633341009),(1360,8892303539259110441160),(1361,12655457293009133510712),(1362,1094477526137757862),(1363,284758853980834210783664201807),(1364,1777877),(1365,14765744203),(1366,120960977674453),(1367,38689906390261073732845630),(1368,120960977658069),(1369,66495642990274712118476856),(1370,133603213615274),(1371,15772115119),(1372,136905037152469),(1373,120960976576587),(1374,106115154288793),(1375,118211594018951),(1376,1630361895557636170),(1377,15839371467),(1378,16175161563),(1379,109412029912708484048838735),(1380,61579966644258),(1381,8929206035155875692742),(1382,16443203765),(1383,132504104468625),(1384,133605831139541),(1385,931043344366741608341088960596),(1386,972895730301067417),(1387,16309248215),(1388,8523368657785053659340),(1390,14698561611),(1391,9150675060325575254199),(1392,968390481809039495),(1393,11437787504121840328726),(1394,133605830910133),(1395,124524082079557739037982752),(1396,132505916833952),(1397,15680723324947468714064),(1398,1121529912576647383),(1400,1089988771796639931),(1401,15772115117),(1402,132505916858528),(1403,25032425506),(1404,1089990971021205705),(1405,8929264583050610270409),(1406,1666466566462398514),(1407,972895730502123655),(1408,133605831155925),(1409,14765744333),(1410,73148646149317541103812746),(1411,599233709292125307270466224332),(1412,136902151168176),(1413,134156593627341),(1414,8929061901822569136274),(1415,120960977551443),(1416,12618090908207934595091),(1417,1666452816124461138),(1418,15772385453),(1419,981904030141407378),(1420,14765629613),(1421,136904768413877),(1422,616564265785070719723181252782),(1423,16711909557),(1424,1765467132109578246),(1425,15906726075),(1427,54979474079787),(1428,2028466290842674116885172300537862),(1429,842273746773524627),(1430,15772385485),(1431,1121523865061089449),(1432,1121523315305275561),(1433,1121528814273003720),(1434,136903627743435),(1435,13651113095330338922539),(1436,981884778284761119),(1437,16376537261),(1438,15839404232),(1439,1925339),(1440,981886985562406943),(1441,9187573055373639614641),(1442,134155184218315),(1443,16309256373),(1444,132504104591520),(1445,16712040629),(1446,136903963279560),(1447,62476312249936261170533370821792563266),(1448,1121526614914212056),(1449,8929206035155875651785),(1450,16711393433),(1451,106115221397649),(1452,121510599155912),(1453,869297543158374545),(1454,120960171901073),(1455,133603213525139),(1456,106115020095641),(1457,1089990971155439762),(1458,990911229328621725),(1459,4722722293080878473238),(1460,1666466560019677234),(1461,16711917785),(1462,106114684625049),(1463,15906332845),(1464,1080994218401956027),(1465,12618090910408166268950),(1466,968389380350853254),(1467,111225898316026437949849648),(1468,120956816359457),(1469,8966090515553747280019),(1470,133603213262982),(1471,106114483224721),(1472,136903896277194),(1473,16174915784),(1474,16711811232),(1475,16309387445),(1476,14765400237),(1477,232749654376493142173167067150),(1478,2974031),(1479,136355684122804),(1480,1072111691361025496014561599502),(1481,15839485982),(1482,120410953392328),(1483,1630433364417462314),(1484,1121523865061097589),(1485,1103514961828012178),(1486,15201184540224685473840),(1487,13577794500544579633200),(1488,15975159617400802197518),(1489,102816082485382),(1490,120410550649032),(1491,8486470663288824971398),(1492,69521315270132641979064454),(1493,1094498968963571890),(1494,73450582456316567458594962),(1495,968391031765778567),(1496,32644945066125572801159182),(1497,267427389981714203185978359822),(1498,1040449725651321031),(1499,3800479675433942835218),(1500,8855274904080005603375),(1501,111829918476942290041921591),(1502,1878064824006098994),(1503,38689094494803559316799526),(1504,11437499272096421175334),(1505,132503299317937),(1506,6643924998),(1507,132504104665261),(1508,128107534688406),(1509,12550529163),(1510,136355214155963),(1511,14698496157),(1512,8080637785668266156178),(1513,120410819158218),(1514,1089991520709853330),(1516,9003092100537382346936),(1517,7895891077217273782329),(1518,8486371569801828384942),(1519,118761148645533),(1520,118761484574880),(1521,136903761977504),(1522,13651113095330943262770),(1523,1121529913650462902),(1524,79170139185167),(1525,113259361722383),(1526,113261375111214),(1527,136903761969247),(1528,12322888959833724805134),(1529,111225898279992691517685777),(1530,2089320948200596116642836349575182),(1531,12617969311018801094687),(1532,26296202859679909463449614),(1533,6774919088359350094984720541106190),(1534,927847080649941007),(1535,7121253958802984001682),(1536,837768498281513018),(1537,12953452697),(1538,102814136221830),(1539,12215091263),(1540,8486466149785069477952),(1541,103367622207080622914215958),(1542,12550807725),(1543,7084391996402578030656),(1544,995415378779332754),(1545,134156123463818),(1546,833262149740863630),(1547,75264598406562216347639958),(1548,16376242349),(1549,1080994218401956011),(1550,13577312602188029632529),(1551,6774904225824438227951665614864398),(1552,101716973584541),(1553,1053962723422486666),(1554,1121502422503882887),(1555,968389932053233811),(1556,1089973926577488018),(1557,16376537265),(1558,1974499),(1559,7600878270131204579382),(1560,8486321992267675230262),(1561,105565331357759),(1562,14765260889),(1563,131953610063935),(1564,1121502421899878560),(1565,131957100322997),(1566,7969961829223346929810),(1567,14228791441),(1568,9187577558973266985127),(1569,932325396946477086),(1570,13577348635934797389872),(1571,111225640025577860217970735),(1572,1085466478122246174),(1573,26599578134329822517215302),(1574,9187564045973885362352),(1575,136905372836057),(1576,136905372696785),(1577,132505916866772),(1578,981843547941068830),(1579,1089999768119959582),(1580,16175038641),(1581,132505379938449),(1582,4908912642396202648349303235002568),(1583,9187460452737296728210),(1584,13355929156955920621615),(1585,130304208887976),(1586,936828446616649777),(1587,133605830877365),(1588,905332938320781454),(1589,134156257919133),(1590,1121502422369714342),(1591,128106997809320),(1592,9150422813659485626426),(1593,9150404799260976144438),(1594,1116941641694035993),(1595,121510599254173),(1596,8929093428670369226921),(1598,106115154485408),(1599,1121523865061171383),(1600,869295344739156113),(1601,869295345141883040),(1602,134704335896755),(1603,1080981022584717456),(1604,133605830836307),(1605,1103483076057931942),(1606,9039854957905986379926),(1607,12953329694),(1608,8597218685024632193230),(1609,106115221545133),(1610,8929061902373466046630),(1611,14765719633),(1612,132505177284623),(1613,1121502422503882782),(1614,16711688345),(1615,9187532497135450030186),(1616,1121514518809747640),(1617,12550840467),(1618,14698152093),(1619,990911229463224480),(1620,118211460300960),(1621,8929264569304701395113),(1622,927841582420713487),(1623,121510733201462),(1624,132505916735669),(1625,121510733488343),(1626,106115020071065),(1627,19949416089176351397003270),(1628,73146875099735434166681735),(1629,106114617442449),(1630,13208386729564038815782),(1631,106115154485424),(1632,108202698242195238399959087),(1633,7121267465752971313308),(1634,599232499111769452597506064552),(1635,69521204589668203077222534),(1636,75264635363083714307678375),(1637,75264635363083714307678358),(1638,106113676853264),(1639,7121168354119737008158),(1640,1080981022718935184),(1641,1765440743830511622),(1642,1103480874954039442),(1643,9150675058121249792105),(1644,1116991675178483832),(1645,13355924648408021327914),(1646,19797934114),(1647,3689592034413173293062),(1648,9150688575523980214422),(1649,106115087212598),(1650,1933531),(1651,132504104657065),(1652,968375087236792473),(1653,13651113095330339184727),(1654,12953518225),(1655,124806650757288),(1656,842273747646120104),(1657,98967590600871),(1658,810742502202335366),(1659,8929151952371149840465),(1660,136902151102633),(1661,9187469461035861795019),(1662,103367400738063698075312153),(1663,100060994592831),(1664,100067639099455),(1665,126456051843135),(1666,113643749955257346237980728),(1667,1099011914909573335),(1668,102816619528360),(1669,1094477526137757831),(1670,6899911046515666509959),(1671,102816619511955),(1672,11437499272096421175318),(1673,119856968753176),(1674,136903225057464),(1675,1121515614361501830),(1676,1878064824006230066),(1677,9150675063626861543601),(1678,1080943078694838302),(1679,121506236194840),(1680,810742502202212376),(1681,98967590625448),(1682,927840490828922958),(1683,8486430115490425069607),(1684,1035913679893553191),(1685,119857236893727),(1686,1121523865396641953),(1687,136905507012792),(1688,122407096840666035289055247),(1689,8633913996085943459883),(1690,10469728315),(1691,13825204315),(1692,12483526747),(1693,963872585039691799),(1694,963870386016215063),(1695,69518842685763405895426071),(1696,810742502202146832),(1697,1035926881885814886),(1698,702640709861367823),(1699,38219077783379907297194162266996858912),(1700,316941062728683098577054122001),(1701,106115355648058),(1702,8633724777281158995983),(1703,9150620988537844391975),(1704,128657491705962),(1705,133053390143579),(1706,133605361377430),(1707,100949106358957323512569887),(1708,11437373169657520111647),(1709,27112939559),(1710,23878056036510077672480790),(1711,532543),(1712,516143),(1713,827014676888993628745944915982),(1714,1080969473349263407),(1715,8855301948225745174700),(1716,136355549028417),(1717,121510598746198),(1718,1035911484024561697),(1719,12953444497),(1720,9187406391946964574286),(1721,972895731106341011),(1722,9150688561780017922200),(1723,120960641663062),(1724,963849490866233359),(1725,747805852612919974604967370790),(1726,6863017558368784269427),(1727,6125540270296251815459789973307426),(1728,1324114368627269655),(1729,708130115142863273691581767702),(1730,36574175430877293685628960),(1731,136905372696736),(1732,13208337187768711438383),(1734,11437823565355056291878),(1735,1914089222441812010),(1736,136905573728409),(1737,118761148645521),(1738,1121523313292009641),(1739,963817603619627039),(1740,133057081778349),(1741,8966135553199758000274),(1742,11437733509854981972018),(1743,14698422429),(1744,9187469458284666486870),(1745,106114684526745),(1746,12953452701),(1747,1121529912375124149),(1748,118761484189841),(1749,14351864157160289329175),(1750,119311039062169),(1751,87971467567251),(1752,14832812127),(1754,227057741840443),(1755,136903694655641),(1756,9187573047676253159636),(1757,120960776306895),(1758,13726043988680449474610),(1759,13892821145),(1760,120957017759889),(1761,14765203601),(1762,132505916833992),(1763,14698127505),(1764,12953493657),(1765,13872496542763753201720),(1766,136905507037357),(1767,108816532174566936611143718),(1768,767614100285683728870908674079),(1769,445886602833879058),(1770,14351864159359312584710),(1771,3689646084755191750662),(1772,1116978473857392695),(1773,136902151151776),(1774,136903157612701),(1775,122406174417886809864421391),(1776,886399526425369468378483572770),(1777,13651108587333000773682),(1778,75264487744095128357609640),(1779,963870386016665623),(1780,136905305702581),(1781,7342509607433160083541756932866082),(1782,200118633341003),(1783,316947410622438425180424880170),(1784,1117023007769755754),(1785,1053945128820244618),(1786,123323642009942486707617830),(1787,886401340035455313957731221538),(1788,120960239370393),(1789,15771869337),(1790,599233708074473546525510582444),(1791,9150404794861318774800),(1792,828762946549137542),(1793,136352395174008),(1794,1117025761045676205),(1795,136903963279520),(1796,14832771217),(1798,102816418201768),(1799,14765482157),(1800,119859250954271),(1801,102265051111455),(1802,119859653853248),(1804,981863887563644944),(1805,708163967906755185847820345366),(1807,1523770),(1809,1693423836756484184),(1810,12550848566),(1811,14362001466),(1812,134702188298408),(1813,136903694917816),(1814,7674750854956036858001),(1815,1117012562408857631),(1816,16107659376),(1817,30225580726326075895046167),(1818,12482994207),(1819,1990869),(1820,13208332681419566997542),(1821,9150512902143969075257),(1822,1035913682041299015),(1823,15839486109),(1824,1080962878159519856),(1825,9003105606937009922230),(1826,11437787504121773080598),(1827,981890284365807647),(1828,73449327915570171038138399),(1829,837768498281513051),(1830,98967926169768),(1831,108203104088588605979025455),(1832,594281947880267333963476230187),(1833,12952477729),(1834,119860593377358),(1835,1053948423730757738),(1836,7626800101776696917023053826572344),(1837,7626800101776549144912080545464376),(1838,134156526633141),(1839,1080949682139963439),(1840,8855491099955487432747),(1841,1080963428250927248),(1842,927843781712404495),(1843,14631010363),(1844,14631256220),(1845,72544219988862842747289744),(1846,1117012566838542367),(1847,133606770819253),(1848,83568991100952),(1849,102264782675992),(1850,981883686357368922),(1851,131957100216437),(1852,1080966172667240479),(1853,8855473044873370263623),(1854,981886983012081680),(1855,1080983769819512863),(1856,5801308950768048489361797980348438),(1857,981897980947316767),(1858,136903694672053),(1860,7114375198),(1861,1085473625350676640),(1862,9187573047673702678696),(1863,1121529911771070632),(1864,2089306092920087722017550950932494),(1866,1090003613928349879),(1867,69521167673662056447795350),(1868,70126220951343373172916375),(1869,990911777272397855),(1870,869296444787630228),(1871,47524322875161557932398246693529968662),(1872,102816753836183),(1873,106115221495953),(1874,1035947767908229151),(1875,9187573047676252913815),(1876,869297544769233046),(1877,316949224232528776009641082936),(1878,1117025763260588212),(1879,1103514962096447634),(1880,7121285486749557293206),(1881,8855306451275885166736),(1882,12953395353),(1883,1999061),(1884,8855306450726129352848),(1885,1053939631262097546),(1886,106115154387104),(1887,2596428235152164041324071425015822),(1888,9150269686874108518416),(1890,73148720008353628869181578),(1891,9150548933144977547322),(1892,981868291314892833),(1894,114362900807833),(1895,1085488471039279257),(1896,132505916407961),(1897,8486484108109022879815),(1898,121508115873960),(1900,1117025763260268704),(1901,100949475365900790123339790),(1903,8965986917367544086688)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573632,get4 s2573632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16cc2448c3f0355 0x2a644ab4adb88d2 0x15b42bd8adb00e6 0x146463e82c509da) (w 0x274c130826310fe 0x1b60e2889900da 0x19fa039c1590bcd 0x216c755426389f2)) (q (w 0x179e0ef82c689db 0x2822276c2a109d9 0x2204128856d1926 0x1d3439b82a11d56) (w 0x1b428d81c50e8a 0x7146a5485b825a 0x226669a876090ff 0x115c241837513bd))) (q (q (w 0xa8450989531cce 0x104409684bd10fe 0x4b43a2874d10b6 0x104476a848690b7) (w 0x350c6008cd909da 0x216c63e890d1906 0x1d22276c06d038a 0x2434720485b825a)) (q (w 0x21fe63c885b18fa 0x216c4868c831c81 0x1264276887f18ce 0x1b60e2806d0a36) (w 0x24ec2898e1b0e59 0x2ac2f0812d0232 0x24ec32984db113e 0x4b473444db8ede)))) (q (q (q (w 0x1b432984db15ae 0x229226dc1c51276 0x144c69280610dae 0xa842df85e3117e) (w 0x31f449986911802 0x24ec28784db1d16 0x1b428a806d038a 0x1b428b8ade80db)) (q (w 0x16445241c593c6 0x346c1308ede89b7 0x13b663e82c50586 0x16fc2f18e5f0375) (w 0x24ec5f5893d0326 0x147439b887f8e8e 0x4d4096806d0a2e 0x11a439b41c5838a))) (q (q (w 0x3b624efced913a7 0x2dfc43f4a9988d2 0x14744ef8a990cfa 0x7142768c7d1956) (w 0x5ea43fc06d0a2e 0x12244efc5b306b6 0x1cdc2348adb890e 0xdec19788c895df)) (q (w 0x1d743738d1d0ec2 0x64c6958beb0ed2 0x24f45778ad71aa2 0x714276893b0ca6) (w 0x21fc036851d0a2e 0xb142a485b289db 0x19f2329c4690912 0x194c2768c8116fe))))) (q (q (q (q (w 0x1b428b81c518fa 0x1b4288806d0a3e 0x71610b868480db 0x348a0f2c1e50591) (w 0x33c48b44ed8332 0x21fe12c8a828d0b 0x2c320c0c18102f1 0x2caa464c24f0132)) (q (w 0x256c4684905920a 0x66c68449179296 0x85c0a14aef852a 0x1da592c2950526) (w 0x1d220c0ca150302 0x2cae2258a1588be 0x343a5ebc84d077e 0x22b41834c798342))) (q (q (w 0x113422f874c98f7 0x346e17388169a1f 0x25661528a7312b1 0xf1c16c83d7198d) (w 0x4f409f855a94e7 0x2e5e0c88b96998f 0x3fa695c2950b66 0x241207fc0c10176)) (q (w 0xe946f14905842e 0xfe468d88429b17 0x29cc5d34d1b96e6 0x86c500856a94e7) (w 0x1340058bd49b67 0x382e4a58b249bc7 0x1f9a522c0991489 0x4640804c099812)))) (q (q (q (w 0x336e2488cda9c2f 0x7fc6444e1b8fce 0x387651d8b3c9913 0x2d144e24e2185ba) (w 0x2d16124824f0b3e 0x1132734c3330d8d 0x2cd44e14cfb99f6 0x10341d782f705ba)) (q (w 0x18e406884270812 0x203259ac8cd0c73 0x34de69b876108f2 0x344213840d05fa) (w 0x1c2a31cc639166a 0x11dc08c812710d6 0x122458089b8966b 0x11dc3964b0191aa))) (q (q (w 0x22ba749c38f1d0f 0x1c2c20884f904b2 0x2cd44be88d719ca 0x1da40e784bd0e5a) (w 0x23c42dc87650a26 0x147423b86391292 0x24e44788069071e 0x16cc2b68262915f)) (q (w 0x4b458042638b62 0x3a1c39f4b3588b2 0x146428e8499166a 0x2a6259ac8f1115e) (w 0x1cb4743c12d18fa 0x3a1c39f4ec38c72 0x22bc31c8ec308ee 0x115c22648af966a)))))) (q (q (q (q (q (w 0x23c429088ae966b 0x194e0968652915f 0x2e92131c41104c5 0x278c4574ba58706) (w 0x22bc31c8adf1d0f 0x217c039824c95bf 0x1a9435586a704a2 0x4c4505848306ea)) (q (w 0x464435870b0192 0x12f403485bd0b72 0x1ce23b87690eca 0x36c4039826311a9) (w 0x1d9447086391292 0x144c23b8769039e 0x2b7c034893911e2 0x282c5ed8a8280e7))) (q (q (w 0x3245c842638822 0x4dc357825100aa 0xe2435286ab0df2 0x36c436a848306ea) (w 0x73c25e85bd0b72 0x1d7c6cb826311aa 0x1a449c88af11c2 0x208c47886391292)) (q (w 0x144c7438073103e 0x14742908adf11e2 0x1ce478851911e2 0x28a420683af15c1) (w 0x11e4408426382f6 0x47438d46a58eca 0x115c58182628dab 0x2052039c07301a2)))) (q (q (q (w 0x1132131c76908f2 0x42409b486b8c2a 0x233256fc0a7115f 0xec45704b9180e6) (w 0x2b860bd8a29081a 0x2f6e41584730ec9 0x93c12684951485 0x3441fe86390932)) (q (w 0x21942d946399722 0xff431c89c506ae 0x34457082d706fe 0x1c1fe83c71722) (w 0x3440398d37175e 0x146469b46399722 0x34da31cc63900e6 0x18e403988658a3a))) (q (q (w 0x244c0748b0080e7 0x4cc74946398872 0x35455288d9024e 0x39c46b491380e6) (w 0x18e433c40ed81da 0x244c1228a4b1372 0x1cc6d980d501da 0x2242076c4990a42)) (q (w 0x26f40a2863988ae 0x126429080731b66 0x23c428c88f101da 0x18ec23c878081db) (w 0x3b656b80ec8f03 0x224631d84730f11 0x2f7415f82610359 0x62c03b41ad809a))))) (q (q (q (q (w 0x91c1b682831ace 0x12c0d681370302 0xafc13080488097 0xdcc031813717ba) (w 0x120c23485ab0096 0x33448e8c6711ae 0x233406788911a6e 0x100c4dc807301da)) (q (w 0x159c2b58a4b14ee 0x126407688cd1a6e 0x20bc23987688093 0x340e5818e8097) (w 0x11c27c850b0cfe 0xdcc2b6806306be 0x29dc26a83350aca 0x1044212840102f6))) (q (q (w 0x3a9c56889b90906 0x34dc28c8bd88303 0xdf442b864a835b 0x18f4251835110be) (w 0x226c44486ab083a 0x9640e780711506 0x15840d68069026e 0xbcc46b84050232)) (q (w 0x347c46e817b061a 0x12f40c0846908ca 0x9141208ea7128a 0x126402486eb18ce) (w 0x16f42dc85190a42 0x34dc1b08bdb019a 0x12c03980cf1122 0x1aaa024c0ed119a)))) (q (q (q (w 0x16f42dc84bd04b2 0x26f42b08a228303 0x233402489bb0a42 0x120a0d6c07301da) (w 0x98403442bf91ba 0x1bac12883711506 0x8440398b75049a 0x217c4a38159083e)) (q (w 0x15b420888730d8a 0x109c4a2840f05be 0x237424481190812 0x26ec0d6856b0aca) (w 0x23340248bdb0096 0xec44d941ad81da 0xb72108c37f1372 0x146424c430d9476))) (q (q (w 0x23340248211035a 0x1260768d3701da 0x3b646084770c75 0x6b640f84770ec9) (w 0x14844668a01123d 0x3b603980ed11e2 0x846005833d17a9 0x12446688f101da)) (q (w 0xd7e1b785b081db 0x1cc3c08457029e 0xdc62088c9686df 0xdbe076804906dd) (w 0x109c31089b91465 0x1cc3c0836f06fb 0x26ca1b7c45701da 0xeec2268ba70666))))))) (q (q (q (q (q (q (w 0x1cc22b836f019e 0x3ae41af436f81da 0x237402483150a42 0x3b469b80cf1376) (w 0x96408c888886bf 0x16cc689890309f2 0x83c2048429083e 0x148437589bd1402)) (q (w 0x26ec46e8bdb00e6 0x83e4a28d37019e 0x10064dd8c271365 0x1241af820f00d1) (w 0xdfc51980ed0096 0x33c4dd88dd0802 0x1cc1b78d371122 0x11cc3b3420f81da))) (q (q (w 0x11cc37d435f905a 0x5ec52885b286df 0x3ab2200c45707fe 0x115c2d9850d02aa) (w 0x10762418a85081f 0x2b7a200c4570802 0x192e0058c7f1636 0x192c19083391699)) (q (w 0x18845198487187e 0x115c066840117de 0x124076820f0c72 0x115c19c840e8803) (w 0x103233fc049041e 0x19fc5f78a3318f6 0x1cc22b86390802 0x205a200c20f01da)))) (q (q (q (w 0x11e4409467f88f2 0x19fc3b548898ece 0x22461d78a2e8cff 0x83c20083411669) (w 0x3ae44cb8a22841f 0x1a418a812d026e 0x26e4244811910fe 0x10a420f84251a26)) (q (w 0x12c5ed80490822 0x3b469b85210dd6 0x16121a0c20f128a 0x100629080491d72) (w 0x344c06689a11365 0x100403488550302 0xdd41c4837f1372 0xd0446b84830232))) (q (q (w 0x34dc290804b17b6 0x606107894501da 0x6021a0c42516a5 0x83c69b834111ba) (w 0x1daa0c0c04901da 0xafa200c83108e6 0x109c2c2c6211372 0x3b469b83410302)) (q (w 0x34dc28c8049041e 0xdbc68e4049841e 0x27b2076c04b03a2 0x14320c0c155132e) (w 0x115c2d9818114b6 0x144c024418191c2 0x2ea21a0c8f1041f 0xce40bd436f819e))))) (q (q (q (q (w 0x1cc1b787810906 0x115c1a0820f1a6e 0x2242481c20f1a6e 0x83c69b89d102f6) (w 0x240c1c683930682 0x83e28e80498092 0x2c0c0bd434191e2 0xd04481c4831123)) (q (w 0x244e12c889a8683 0x26ce3e984790ead 0x83c69b84570681 0x1bdc23c86e68683) (w 0x290e2298ab09403 0xe344788d3705ba 0xe361a083870726 0x7441ba85b9173d))) (q (q (w 0x112c1d78c3f1402 0x24fc1c682630682 0x1244788d370a3e 0x103c5988aee94ef) (w 0x178c45289b30672 0x2fac0e88a770d5e 0x112c1d78c3f1402 0xd0424086850f02)) (q (w 0x22241c6826300e6 0x34dc28f893f0a2e 0x121a024c04911e2 0x23c41a0804913be) (w 0x115c69b88f11362 0x1ef2024c20f1a6e 0x1ce024875508f2 0x23c2107c90311e1)))) (q (q (q (w 0x2da44f6433993be 0x74445286170b9a 0x1cc1018a0117d6 0xe3616b8e208683) (w 0x345405582511a21 0x18d41c682dd115a 0x1a94248855b0d76 0x10741a08bed0a3e)) (q (w 0x19fc2de82030672 0x30fc1ce888900e6 0x112c1d789d104c6 0xe3219cc20f11e2) (w 0xd06478820f13be 0x88c1a082970b65 0x26cc4ef841d163e 0x27441dd80490672))) (q (q (w 0x83c478844b075e 0x23c455889d0852f 0xd0609980688673 0x6f44378b9d0b65) (w 0x1a945f581d102ba 0x280428d8517127e 0x112c13183af187e 0x83c1ba82970672)) (q (w 0x1cc47885bd0b72 0x1d5423b87be80e7 0x144c0c0420f8092 0x120c03988e10d8e) (w 0x98e02a88be8303 0x1cc0c08a931371 0x1d5423987c080e7 0xd0468941818092)))))) (q (q (q (q (q (w 0xa5e0c0825704aa 0x12b40ae85210dd5 0x261c25e86c510be 0x2f6c24885130096) (w 0x122420882970a3a 0x60469b84010906 0x28cc039894506be 0x1b2a19cc073119a)) (q (w 0x16c42b6859315d6 0x235c14b83750b72 0x2f6c25e837f02f6 0x12c4a288cd0a3a) (w 0x1cc69b8339070e 0xd0443285848683 0xe1c1c1837f02f6 0x1cc69b88cd0672))) (q (q (w 0x107c2128a388673 0x34dc28c83388683 0xce64d8807380e6 0x4cc38584770e39) (w 0x83c12b825500d2 0x10064d78de6871b 0x6b449c815d047a 0x1b3431a851d0a42)) (q (w 0x282c2d8856d0b2a 0x16f42dc844d0666 0x104410788f10092 0x2524244838d0906) (w 0x38dc4dc41ad8672 0xce447881ad041f 0x33ec47841ad80e6 0xce60d680731362)))) (q (q (q (w 0x1eb42bb851d0bc9 0xce41c383831372 0x1cc0d689b111e2 0x6e219cc865035b) (w 0x4d468e8c4509be 0x8f425680690166 0x1484375815d10fe 0x178c31a885f12a6)) (q (w 0x12f436686c50d96 0x12c19c8bdb130e 0x16f424481190a26 0x95c208835f1a6e) (w 0x28cc4a284291a26 0x120c0d68181119a 0x1cc0d68d37041e 0x1ce0d68d370a32))) (q (q (w 0x111c1b941ad88ae 0xe3617988dc8673 0x34da207c8dd00e5 0x177220ec1ad0a26) (w 0x287409a8d1f01da 0x23d431e889b00d2 0x2ac08c8297047a 0x237421289bb11ae)) (q (w 0x14845ed86eb02ba 0x16f420e804b0a3a 0x25140c08d3700e6 0x14640d6835f119a) (w 0x2452025c1ad1a6e 0x14641a3406981ce 0x34c002802b06e6 0x2d4c5bd89bb00d2))))) (q (q (q (q (w 0x122c20782d705e6 0x12c2138d370092 0x1792024c1ad119a 0x3b61ec83e514ca) (w 0x1241c383831372 0x233469b804b084e 0x1c6a024c073035a 0x2ed4429404b8836)) (q (w 0x27bc2ef856680e7 0x22c416141818b4a 0x3b621380ec835b 0xd1214bc3170809) (w 0x24c053435f86a6 0x3cc11580a8881f 0x25dc3dc40a981de 0xbc015840c81df))) (q (q (w 0x107606681368457 0x1bea239c11f0dc9 0x12407d85fd00ae 0x47438444779d06) (w 0x57430d81be88f3 0x7b473a44df8092 0x1344597457783e6 0x16e61ca848a8b0b)) (q (w 0x37722dec26b19d1 0x18ac61c45dd825a 0xfc03e45df84ea 0x179e13985e6807f) (w 0x399a30dc9f90e8d 0x4c4245462b88d2 0x170c40c467f872a 0x170c3a646a58fce)))) (q (q (q (w 0x170c3f546af8e72 0x11a435746cd9066 0x24bc6b487f28dd7 0x32e17b80ca8f03) (w 0x124077862f0f71 0x1efe0688afe85ef 0x1a42b382410301 0xc845e48499170a)) (q (w 0x168448a88dd0992 0x64c34d48538aea 0x20642e088148d37 0x212c2e0884690cb) (w 0x20cc2e0882e90df 0x22260f5867c90ff 0x22c63b685c10ed1 0x16e2466c1eb0a95))) (q (q (w 0x170442045b9826a 0x29043b248f1908a 0x17041bd87069207 0x24e621288dc925f) (w 0x1cb2466c5091199 0x1cf249fc73908f2 0x1bba30dc8a30c36 0x1ee24a2c6ff02ba)) (q (w 0x35845fe87ef09be 0x8540cc8a6e9293 0x30f24c3c293052a 0x252c5be49b39ae6) (w 0x10341ce86749403 0x50a33ac0490812 0x9544c64143833e 0xf641ef8a2e931b)))))))) (q (q (q (q (q (q (q (w 0x57469f876487bf 0x232c317823914ef 0x6ea549c0490db6 0x5743e44ad197d6) (w 0x2e2c38f4ad79082 0x2b8602b86f095bf 0x1bfa575c62b1c3d 0x1b6a57fc04912b2)) (q (w 0x232c6c646db8092 0x2bfe57f815d0db6 0x18a60e688e70c51 0x126430d8c891525) (w 0x186c33f8afe8c37 0x1454438824b08a2 0x12412a88c70232 0x12447d8d828c37))) (q (q (w 0x19fc31486fa91cf 0x57447380b30e3e 0x186c3b0882b00c2 0x1454438824b04aa) (w 0x1d3402488c70232 0x24e446e873d0e72 0x1cd43578aeb0a22 0x1d1c4fc87408c37)) (q (w 0xe7428f88710f02 0x1194228893915b2 0x18a630d873d08c2 0x15ac31a80ab15c5) (w 0x27e41ce85bf0632 0x9543a3804908a2 0x1e043a687390932 0x15c0e986428633)))) (q (q (q (w 0x26cc2b546af8092 0x119418c874091f7 0x1cd4314873d0c36 0x263431f43199866) (w 0x12f43de8d271136 0x2974245461b9022 0x186c4c681190d52 0x24e425e81cf1a4e)) (q (w 0x38ec3de88151022 0x186e3c087e71032 0x1d140ae84bd1319 0x1d3412a889b0c7e) (w 0x12412587810e92 0xc6428b850f0a36 0xdec02c861e8c53 0x18fe3f986f31aca))) (q (q (w 0x1d64473c0b311cd 0x18fc33f89770e2e 0x237449c815d097a 0x18a43f787f70fe6) (w 0x146c125861b0f02 0x12418c85170a1e 0x11cc39646298e6a 0x24e42458c3f131b)) (q (w 0x18fa52ec11908c2 0x122c61f87b902ba 0x1fdc3f98939097a 0x18a408c8a5d0fde) (w 0x1e04230824b0c36 0xc6428d85170a1e 0xc6428d88710092 0x186e19380748633))))) (q (q (q (q (w 0x20fc392815d11cd 0x11a418c46298ece 0x28242a382808633 0x21d6024887491cf) (w 0x239a479c8f3139d 0x157425c4a5d94ea 0x122c0ba85470642 0x4cc0658eb5058a)) (q (w 0x147c2888ad914ba 0xb5c0bd82d905ea 0x100c19786748197 0x62c12883290c52) (w 0x14ec29f8a6f0582 0x2b942d78b3b0ace 0x126447d87350932 0x1f0456f876082eb))) (q (q (w 0x14fc160817504a2 0xa4c0ff85610b5e 0x4cc5f588fb0e7a 0x2744463824b0232) (w 0x5ec2dc82d90a2a 0x124065849905ae 0x239c53a88fa82eb 0x157475a89868abb)) (q (w 0x32c24c81750a46 0x114446e82d702f6 0x1932065c31915d6 0x23ea0bac4f509d6) (w 0xb120bac175179a 0x5d40998eb51cd6 0x146c46e89390b72 0x2bac18c80cb0a1e)))) (q (q (q (w 0x31543b340cb88d2 0x11a460380ca82eb 0xc6621388528197 0x3a32275c1851685) (w 0xc6406544f599de 0x228450b8a468633 0x2bac21385a11922 0xc645f385170aea)) (q (w 0x9bc48d43198196 0xd74210891513de 0x15d457583190b5e 0x1e4422240cb8196) (w 0x32a18cc049065e 0x3172065caeb13c6 0xf7e0658a2f07be 0x15762368c7715f5))) (q (q (w 0xfd208bc049022d 0x12422243f58092 0xfe602483f8888b 0xfda1fdc04907f5) (w 0x1241b243f78092 0xd9e024836686cb 0xda21b1c04906c5 0x1242fe43698092)) (q (w 0x18a602489508bfb 0x27fa321c0490c85 0x124317464d8092 0x1e460248a268c5f) (w 0x16fa43cc04910f1 0x12436c45bf8092 0x227e024889e8db3 0xd2a450c0491425)))))) (q (q (q (q (q (w 0x1246da434b8092 0x92e024824a91f7 0x21f248dc04917f5 0x124557487d8092) (w 0x2206024888092a3 0x24ea4c3c049183d 0x1246a3493b8092 0x284e0248a7e93ff)) (q (w 0x2efa50bc0491bdd 0x1244834a278092 0x29760248bf4920f 0x3522260c0490981) (w 0x1246c24a758092 0x2a4e0248b8a94ff 0x222a557c0491d55 0x1243d3488b8092))) (q (q (w 0x2b660248e9e8f4f 0x260a4b2c04912c9 0x12474049838092 0x17ae02485ea95bf) (w 0x2562036c04900d9 0x12468d49598092 0x2236024888c95c7 0x2aca57fc0491b05)) (q (w 0x11a43a540498092 0x2c06236874a9567 0x16b21efc99307bd 0x3162581c57f1666) (w 0x313c2a54b339566 0x2c0a5b4c9d118a6 0x295c3634b0385b2 0x2ccc5818c5316d2)))) (q (q (q (w 0x19bc1fc4a579566 0x34f420087549607 0x27fe4ff87b68803 0x152a599ca8914ad) (w 0x9419449b5936a 0x30b45384025805e 0xbe2ba846108ae 0x2da62d084cf11b9)) (q (w 0xbe2ba802f084e 0x207c3b28bf90f89 0x1c2c5fc8712903f 0x19c25bdc71d16eb) (w 0x1d541fd815d1246 0x248e2dd87651216 0xbe52b802f1665 0x207a599c9930905))) (q (q (w 0x2df63e287db0406 0x2e2e1978d631041 0x29a25c8c12d1ccd 0x13b2534c265191a) (w 0xb044f0829504de 0x2e7602b811689db 0x45a5cfc4c30a71 0x4a43a54ba980aa)) (q (w 0x2ebe4498b9c8253 0x2be23a9c75306cd 0x11642ae4bb588ae 0x2efe096874a8abb) (w 0x26e25e6c4571465 0x1d2a5ecc38301da 0x322c2d24bdb8256 0xc1425c4bed84be))))) (q (q (q (q (w 0x1d2a182c4cb1662 0x281c3a54b31824e 0x1ea606887a897df 0x31025fac06106cd) (w 0x24c41b34bfb8452 0x2f265e484d8983f 0x45a613c1d30e09 0x30ce02a862d8c5a)) (q (w 0x30e6002800b01a9 0x6f4041801f12e1 0x313e44985e3022e 0x206056808101c5) (w 0xaf632285e30579 0x46462ac4690911 0x2d965b289b898b3 0x316662c88590c8d))) (q (q (w 0x316463dc469090d 0x273262cc74b0232 0x4743b549cd90ea 0x35840e8885c98ff) (w 0x230c089836890bb 0x1d6408883fb0cda 0x1faa088c2e7065e 0xa84443411396e6)) (q (w 0x32261348c0e910f 0x23ac3f986670fee 0xa843e788870a2a 0x94445189431ac2) (w 0x97438b80b50fde 0x97c64448878eb2 0x1f3c443841b0fee 0x1c5c45189430542)))) (q (q (q (w 0x256c0a0488784ba 0x1f3c451894302de 0xa843e7819f0542 0x1ac42ad4c8b9286) (w 0x323608d87168d63 0x12c264bc37b0de5 0x85c5824ce999be 0x33ee04b8c2299df)) (q (w 0x1f3c00289171145 0x1f3a48bc9430542 0x1262689c2a1051e 0x5c437689f518f2) (w 0x1bb66858aa511a2 0x1fc4088c3a50221 0x1fbc0e2851b0fd2 0x1f3c0b7817111a2))) (q (q (w 0x245c45189430542 0x34446849f58fea 0x71615087cf038a 0x1fc4088851f0fdd) (w 0x1fa43fa89430a36 0xa843e786ed038a 0x44648b88a31286 0x2a9608882491145)) (q (w 0x2a9410c89f50499 0x228c15087cf0222 0x27d612688a28223 0x1f3c4fa816f1c15) (w 0x27d645189430542 0x33ba552cc7919f5 0x250c45183610a36 0x5bc12382a10f9e))))))) (q (q (q (q (q (q (w 0x1bb40e28aa511a2 0x245c08887eb13ea 0x250c15087cf06c2 0x4466b088eb1146) (w 0x9240b782170281 0x322c6894141849a 0x4420e2c8a3049e 0x1bb64a1851f110e)) (q (w 0x166425e85150fe5 0x44412889430b76 0x124435886c4910f 0x146c3fb87f1110e) (w 0x10441ce8c0f04d2 0x1fd40ff822b157e 0x85c0a2851f0fde 0x4440e28219041a))) (q (q (w 0xa843e789431146 0x3052358c6ed0fd2 0x1fa467082831826 0x974106851b0dda) (w 0x71410c89430222 0x322415087cf1146 0x44410689430d62 0xa843e788a3038a)) (q (w 0x3a8408841c5922e 0x71415087cf1146 0x71621f8a3a8223 0xd92358c51f0931) (w 0x25fc61146ed8cae 0x2fc448486e0910f 0xc160b683049147 0x1ce247cc8f907f1)))) (q (q (q (w 0x11a439c4917824e 0x1c5c13587b893eb 0xa540c8862c954b 0x3056492876c981f) (w 0xd0a63cc4911095 0x6f4125435586aa 0xd8c55d83fa9913 0x18c431988c30cde)) (q (w 0x15c60f8b9c8c63 0x214c5654abb8b76 0x26e424184570a32 0x26e4241838d0f02) (w 0x3b42d848538a26 0x144c16c87810afe 0x214e21380ed90a6 0x107c21288dd1b89))) (q (q (w 0x3b607688530f02 0x107e3fa85c310a1 0x214e3c086eb134d 0x307e42685c50fe9) (w 0x348a645c5c50e91 0x27d2138c27904e2 0x120c4fac4691916 0x33be2bf8eb699c3)) (q (w 0x33841c1837f11b5 0x1714133485390a6 0x322c39c48db9c82 0x214e28988529917) (w 0x1fc2670c4370f01 0x338267dc84b0b86 0x214a685c8530a26 0x2cd41998d0b0f5e))))) (q (q (q (q (w 0x344e23285b08f5f 0x19bc5b980b50eb1 0x344c2b685550d72 0x36e460f83a50922) (w 0x14643f787f10932 0x342c21882dd0822 0x1ebc3f580ed0fd2 0x214c21d85c50e2e)) (q (w 0x344e28e85130f02 0x5740ff8b450f91 0x21ec2e684b10ab6 0x35c019866d0cd2) (w 0x210420882df0612 0x1da2184c823074a 0xc241b9805111fa 0x92c6dc8c1f0922))) (q (q (w 0x21042908499108e 0x20bc393851d0a32 0x2e1408c8d131046 0x10ec47682dd08ca) (w 0x16ec28987810862 0x342c429841101da 0xd5c56143098f5e 0x214a3d7c43105ba)) (q (w 0x2d6451048ed9552 0x214c076843f1416 0x3b647683091a16 0x23b63ef85c50f9d) (w 0x2b0e3f585c5105d 0x2d163b485c50eb1 0x3b25acca210d8d 0x214c68583090f5e)))) (q (q (q (w 0x1c9c2e2871681db 0x1fa42e288228613 0x214e49587e88f5f 0x69227fc69f09fd) (w 0x295c20f469f9bc6 0x170c3638844883f 0x299c077492b8fde 0x295e22b8b0681df)) (q (w 0x19cc2d984510889 0x2a9c1d2866909f2 0x295c366832f0dc2 0x10440bd892b10a6) (w 0x144467d80ed0d4a 0x107c5548a110a1e 0x1fba20fca110d8e 0x249a366c8450b86))) (q (q (w 0x1b8607686a500c2 0xb9c493c8ff124d 0x10442dd85110d9a 0x122408c80ed0d4a) (w 0x1cac0bd88530d86 0x153401786e11416 0x92c2d98507083e 0x302449346cd8b76)) (q (w 0x170c38b8bfd0a22 0x10442dd824b0d9a 0x1b0c244811901da 0x141c0bd88531416) (w 0x107c2a6802f0b66 0x153401786eb0a2a 0x1ac46dc441f883e 0x107c3c08431084e)))))) (q (q (q (q (q (w 0x2102358c44109ba 0x1cc460486cd8b8a 0x1ebc20880ed1896 0xcbc20f8781084e) (w 0x6c04481948dc3 0x12c423784e9140a 0x210448d849105ce 0x266c43d88c3100a)) (q (w 0xfdc33485cd0cda 0x1fba0cac32f074a 0x6542e2852d154e 0x19b4461851f0dc2) (w 0x6bc20880ed07ee 0x1ebc3588c1f074a 0x65620f8781084e 0x2d12237c6cd0fdd))) (q (q (w 0x1ebc0ca8669816a 0x1e0421d8309084e 0x19a41844195883e 0x1e0421387af0876) (w 0xa544764669883e 0x65412581910326 0xd92358c41f0b76 0x3b42e2852d17fa)) (q (w 0x1b3608e84748a5b 0x139c29687f3168a 0x224c461899b0d62 0x19a41fb86710cda) (w 0x109c3d78411074a 0x107c3c0843b0612 0x16ec0ca824b065e 0x10c447b82dc832b)))) (q (q (q (w 0x307c20f878119c2 0xb720cac41f032a 0x1e042188ce11386 0x6545618a21083e) (w 0x10c467082dd08ca 0x20520cac41f0f02 0x14b607687e70b8a 0x11942e28b2d108d)) (q (w 0x33843c0843105ba 0x19a620f852d032a 0x6543348b2d0fe1 0x10c416e84650a5a) (w 0x65620f878119c2 0x107e234812b090d 0x19b60ca86699916 0x230c1fb832d06c9))) (q (q (w 0x17e417482e10cd6 0x16ec08b8abb0bee 0x27d4243432d80ae 0x1bcc1bd832d0232) (w 0x1de43f681950cda 0x49c64546b18fe6 0x10f446e86e1890e 0xdec02b88a308de)) (q (w 0x9ac48a8c1f0fe6 0x1ee40ca80b50e2e 0x10f63c086b10186 0x1bcc6e1867f11b9) (w 0x1ac405a8717087a 0x2ca41b2443d832a 0x17e417486b19186 0x106420a81171576))))) (q (q (q (q (w 0x322c0938309016a 0x6542dd84870232 0xdec21e87790fda 0x19b437980570fe6) (w 0xc342d9443d93ea 0x322c5018a8915f2 0x10f43d789f50906 0x1e040ca80ed0882)) (q (w 0x2e744988364861b 0x185437980ab00ae 0xdd42dd83af187e 0x65424381190906) (w 0x10f6226832b0896 0x2e7432880b51549 0x15c1b286611126 0x30fc16e86f31a2a))) (q (q (w 0x4641ba87810b76 0x120c1a9832b090e 0x116c0ca830d116a 0x22d4226843d0f5e) (w 0xc365a2830d1586 0x1ac221ec1950dc1 0x2e7419685f9082a 0x16ec5a280b500ae)) (q (w 0x120c1ba88390f26 0x2b0c0ca84870232 0xb84174843d0612 0x19a418685c50e06) (w 0x2d455d42e1832a 0x19b43818b45065b 0xdd418685c505c2 0x65424381190906)))) (q (q (q (w 0x22ba170c43d0612 0x28ec52483c70126 0x1e0445684090736 0xb84411843d090e) (w 0x3b4643830d0b8a 0x2d1220ac1950906 0x1c0c20a80ab1576 0x121c08c848306ea)) (q (w 0x105618685c5032a 0x120c3c089a9187d 0x2a24565443d832a 0x10f4643841505be) (w 0x1e0407682e11046 0x654241830d0b8a 0x16c42ce864a85c3 0x30fc3c080d10cf6))) (q (q (w 0x65424380e70906 0x10f62c089ec882b 0x654342841510d5 0x1056170830d0b8a) (w 0x105413d80e710d5 0xb8421e8195090e 0x2c54583427b8f02 0x15d413d844d06a6)) (q (w 0x3b421e88db0b62 0x65424182e10f02 0x3454543839a84f7 0x1e04076827b082b) (w 0x9ee0ca8483187e 0x120c07682790829 0x198220ac781032a 0x18541b280ab175e))))))))) (q (q (q (q (q (q (q (q (w 0x2d1422680570656 0x121c08c83750b76 0x120c61f870305c2 0x10f60ca830d0b8a) (w 0x8f428d815d0495 0x2dc23782e70c62 0x2cbc12887c90a2e 0xb7458383211a2a)) (q (w 0x10f43d7844d06a6 0x27bc2ba84150612 0x3b42dd8c3f04f6 0xdd418685c50f02) (w 0x279c17081950906 0x9ee4fa82e10f02 0x452170c5ab1369 0x16741704115918e))) (q (q (w 0x65449489d118a6 0xf02170c57f0b02 0xc362bf830998ba 0x120c1e0c53d0b65) (w 0x105613d86eb032a 0x92c0308c4917d5 0x16042d5854b0a2a 0x248446e84cf0b42)) (q (w 0x1454125443d8b76 0x16ec21e84831932 0x105413d819501da 0x116e6288482887b) (w 0x2d442a5446f88ae 0xcb6173832c8a7b 0x105413d819508dd 0x16a413c82e088df)))) (q (q (q (w 0x10542c284d113de 0x452170c19504f6 0x185608c827b032a 0x1cdc24883a50d35) (w 0x19d414a8b7d071e 0x16a4073826b04a2 0x69c0ee81370496 0x1444228846903da)) (q (w 0xe4c4638c530a7a 0x6542dd82d9099e 0x10540178615087a 0x225a0eec32f04f6) (w 0x77413d86158a12 0x11a4287874683bb 0x314a0eec27b03ba 0x14240ee86319572))) (q (q (w 0x77613d8415032a 0x18c42808b1f0d21 0x1a442c489288c97 0x14043a346698a1e) (w 0x192e32584690cd2 0xb74267853f0a79 0x19a62838c5313a2 0x10543348cef0829)) (q (w 0x262a334c19504f6 0x1734222855508a2 0xb9c1b486590ce6 0x19661d2832f0922) (w 0x7742888b4b1a85 0x9ec20a866905c2 0x19d61ba83648cdb 0x120c6d0839314a5))))) (q (q (q (q (w 0x19a433686590a22 0x3b417081dd0c96 0x105421e827b005e 0x2d2c33e443d832a) (w 0x16dc1c9830c8c97 0x192c2348483087a 0x3b40ee86690a22 0x1534170846f032a)) (q (w 0x77613d8415005e 0x10542c08b69163d 0x1f5a21ec19504f6 0x9ac3e08295133e) (w 0x24a4125813704a2 0x20b428a8577034e 0x11fc28784cf0a7a 0x14942dd846911ba))) (q (q (w 0x20a43fe802f0b0e 0x39d4288882b022a 0x9ec20a82e1087a 0x18c423781dd032a) (w 0x77421e8e750a12 0x9ec20a846f05c2 0x116c35241dd832a 0x6540ee852d01da)) (q (w 0x77428a852c84f7 0x349460687d285c3 0x9440c28581133e 0xb8412589290b42) (w 0x1fe440785bb0f7a 0x14f43f385c50b86 0x204c46e84cf08fe 0x1a94017827b0a1e)))) (q (q (q (w 0x20442968195022a 0x4da170c0ed03ba 0x16a4692826b03da 0x11a417085851636) (w 0x133c08a847f0a7a 0x3b4352827b11ba 0x14440ca81dd0a5a 0x2b9a076c1dd0a5a)) (q (w 0xe941fd419590ea 0x9ee6af811083bb 0x2562170c8710495 0x31ac39e44158242) (w 0x349428485a1099e 0x2b2221ec5851d0a 0x64c63084e9069a 0x116e15086d90da6))) (q (q (w 0x124422d85150f49 0x1dfc292850f1026 0x7fc2ce8a3488b7 0x7b462d85570a7a) (w 0x105436d86f70d6a 0x16cc28788130922 0x18243d282a50a12 0x15d440b845b0fa6)) (q (w 0x204421e856d0afe 0x7b62c28e851a4a 0x161474286151a49 0x7b412885a9099e) (w 0x144c07685110fce 0x12b40ac8c9483db 0x1f4c15086db0d0e 0x1b6a22dc8170922)))))) (q (q (q (q (q (w 0xa94237c5570d6a 0x182451a87a503fe 0x143c409849108b6 0x1c6c13585a90976) (w 0x3a14692881103da 0x15d440b856d0b0a 0x3b428887e7087a 0x102c40541ed8a26)) (q (w 0x18bc16f80ab07e6 0x169425d82510956 0xe7436d86870b42 0x80c2ab855b0ada) (w 0xa8c36d86b51022 0x14440f687e70f7a 0x34aa21ec0ed0a26 0x10f43e986d90da6))) (q (q (w 0x7b43de82a301da 0x116e28988170fce 0xb7c2d488e90815 0x349c256887d0976) (w 0x204440585150f4a 0xe7436d86871196 0x1444076856d12a2 0x1f9c0f687bd0546)) (q (w 0x2032205c513102e 0x254420583a5130a 0x1ef415180ed0ada 0x144c40b87e703da) (w 0x2e5c2d7440b88b6 0x10f43e9840b052a 0xa8c36c86d3102e 0x144c0f687e70f7a)))) (q (q (q (w 0x2cec6b8440b81da 0x7b448a85750302 0x124420541818a26 0x137424c8181102e) (w 0x60628885131022 0x144c0c0850f1025 0x160439985a48303 0x14e443a86a68817)) (q (w 0x116e71d87e6887b 0x14b620d80b507ed 0xfea29ec1d30a6d 0xb0c07645778cde) (w 0x18c60e781948c2b 0x192e234812d11bd 0x1b6232ccb8b06c9 0x31f46004669977a))) (q (q (w 0x1cdc096890d1906 0x19b6150893d0eee 0x2e7234dc12d18f9 0x4cc3728709016a) (w 0x2b3a352c119026a 0x2f2c03c46b18232 0x1ac42a087e880f3 0xb0c610873e8a83)) (q (w 0x7bc16246b18232 0x4645bf86b10c4e 0x1b8645b88a08d63 0x2302375ce170e7d) (w 0x1d7c08e871d1b5e 0x46439f86b10fd2 0x61c5e580748e67 0x28461f862700f2))))) (q (q (q (q (w 0x1ccc15586eb0146 0x1c7439f838f0232 0x1ac43f4875f023a 0x28608c8d7680f3) (w 0x3cc14a81a71acd 0x19401580a11ad6 0x150408c807500fa 0x30fc03c803b071e)) (q (w 0x1d7c08e871d0146 0x40439f86b10fd2 0xa52032c73f0232 0x281c13980799c9a) (w 0x32d46d18abd0216 0x1be43af811f0fd2 0x1d7a03ec73f00ca 0x1be403e871d0236))) (q (q (w 0x11b4768406580ca 0x226c411407d855a 0x42c1428e268143 0x3ce4cd88a08147) (w 0x40612b896d1525 0x19fa085c0990445 0xaae46e81878872 0x12ec60e45419b86)) (q (w 0x270467c8d228c4f 0x19fe0cc8a090452 0x1ac62b684f913b5 0x1f2375c589171d) (w 0x8cc6e7407d824e 0x1cce32f889e8467 0x152a370c32f0dc1 0x194c076477798b6)))) (q (q (q (w 0x1e9623487348f03 0x1ebe15089550f6d 0x2ee2429c8e51141 0x21c60de81bf1ca2) (w 0x225e3d7813304f5 0x193a451c7330e61 0x39321bcc37906ee 0x22be16282c3030a)) (q (w 0x11fc46e847d0651 0xb9c581889e916f 0x20400a8970918f 0x3b246dc11701ca) (w 0x148440a48e990b6 0x1c0c02a80570f62 0x39023d8c1350ed2 0xb0c162822d030a))) (q (q (w 0x3b4234864b0b62 0xf7a325c8e90e92 0x27021efca33084e 0x34433d48e99876) (w 0x9ec36c48ed819e 0x3cc27448f781da 0x1f8c12a87ce81e7 0x3b40ca875889d3)) (q (w 0x214c0de491b84f6 0x1dac62c865090a7 0x73c0dc49278f96 0x6ec08b8d1c9257) (w 0x1c1a498c5e31126 0x200a4aac6e304ae 0x261616682d109c6 0x375a4c5ca970e95))))))) (q (q (q (q (q (q (w 0x38cc2fe499f80ba 0x267e4cf82b501da 0x17d2094c1290e09 0x1bb429b49a98562) (w 0x221e00588868ddb 0x6240b68e990609 0x393400286b312f6 0xa541328ebb034e)) (q (w 0x26d609389d892f7 0x120a4e1c7d90539 0x49c24449db9566 0x89c45749f588d2) (w 0x22bc14a4a058586 0x288608e8a92940f 0x2882529c613032d 0x10e451c4a2184a6))) (q (q (w 0x96c73a4a678866 0x1841b44a8784c2 0x2a9602a8628952f 0xa4a553c11f1751) (w 0x364406a4aa9848a 0x12442374ab9884e 0x2ae655c85a488df 0x2af613d8d6515a1)) (q (w 0x2b0e3b48bf30dcd 0x204c4088d8b1015 0x381a568c80d102e 0x2b9e2368a7d0256) (w 0x24fa581c2e703b9 0x235a1f3c11907ce 0x1eb43104b1597c6 0x11941a34b1f9372)))) (q (q (q (w 0x44c3f44b2988ae 0x120a59dc7f50227 0x2c7c1b98b2916b2 0x2c645a64b298a46) (w 0x132c264800911ba 0x119458c4b45936e 0x63c0e182949633 0x28242d98a3b0b36)) (q (w 0x2c645378b1908ca 0x134c304800896a3 0x1b1c2d4862105ba 0x8645a28b2916a2) (w 0x9c0168245041a 0xb63ea82410066 0x16ac1aa819d09ed 0x134c241800908ae))) (q (q (w 0x16a431082dd1a2a 0x2cb21aac6c70b4a 0x145c28c835508ca 0x9041068219005a) (w 0x2e0c363402d8faa 0x9040168929086e 0xd560a88aee805b 0x2e123eac02d124a)) (q (w 0x1bfa594c11913a2 0x154380870508de 0x72c0f98b29181e 0x7ce2a1827b01da) (w 0x11c28383910a95 0x63c19380eb02ee 0x78c0f9824a808f 0x168c1f0856d008e))))) (q (q (q (q (w 0xd5453784d10b0a 0x2ac106821903fe 0x9040168005048a 0x14442a1827b0faa) (w 0x2f9441640478a1e 0x2f943a340eb9062 0x17343a2874b02ef 0xa9408841e391ee)) (q (w 0xc9e076889f03e7 0x3ae2ac83a501d5 0xf1a1aac94b0059 0x12744bd439187b6) (w 0x250c160820d0432 0x27ac12083550496 0x27ac29143e1805a 0xb41aa83e10fab))) (q (q (w 0x49c0534355808e 0x78a053c109020e 0x28cc06a8305126e 0x318c60d849d06b6) (w 0x1410c81ff0346 0x29c2b685b3008e 0x83401685b10afe 0x1f52053c295042e)) (q (w 0x237421b85a90992 0x904023802d014e 0x1692023c355035e 0x38aa053cb630722) (w 0x134c57741a38862 0x26e424188dd03c7 0x1468b81a30b52 0x253c68c88f6860b)))) (q (q (q (w 0x11a1aac76b0eca 0x85c120802d060a 0x11e0ec8b08805b 0x3252182c0b5022d) (w 0x36541f0c17d09d6 0xd9a3eac5430582 0xc4c261494386f6 0x4ac1c48ddc8627)) (q (w 0x9ac21d85a88987 0x79609a81e4929f 0x1b24bdc6c70b51 0x2ca613d85bb18da) (w 0x9ec2dd802d00d9 0x2cb45548b28965b 0x2ca629087d29553 0x2aa6554893d0542))) (q (q (w 0x2aa43ce85210f79 0x2aa62fa82b30562 0xac415985210f39 0xac62fa82b10f7a) (w 0x924649816719e1 0x16ec0364b2d849a 0x3aa25a8c27b0562 0xac45548b5104ca)) (q (w 0x2ca449e42b184f6 0x29ba158c2a10562 0x332c0b382291926 0x1b4132824d0492) (w 0x11e023806c9553 0x59c66485811a49 0x11e023806d04ca 0x168c192851f09b1)))))) (q (q (q (q (q (w 0x77c5ff8bed0452 0x1b4636809504ca 0x1b413280470582 0x1b2023c5211552) (w 0x2f722d1c13513ae 0x91403682650a3a 0x2aa62ba8546848b 0x2c247318c950a32)) (q (w 0x9142d1806d04ca 0x6e46a68870848b 0x109c53484088373 0x34ec55245a380da) (w 0xc12438c6f10eae 0x1b94384873f00aa 0x18742f083058e5a 0x4d409688710372))) (q (q (w 0x2c244eb81cb0232 0x9340ac824b126e 0x9142d1806d04ca 0x91609689d68373) (w 0x32045bf8c7d14dd 0x14640dc45a3826a 0x21c6096873c8373 0x275c15880470372)) (q (w 0x23c052404780da 0x16043cd822f07c6 0x7bc0f48cf4811f 0x275c097808f0582) (w 0x31b4124803116ae 0x170466c408f84ca 0x31f45bf80a59c82 0x37a20dcc1351902)))) (q (q (q (w 0x1e6c19284d90a2e 0x11c0dc82651636 0x29a60f48b0887c7 0x23c53483e314dd) (w 0x99475180470372 0x1f52047c0470372 0x3af21f1c26102a6 0xb0a3eac5c11c06)) (q (w 0x9841f187d510b6 0x238c43f43e3808e 0x1f563ef885b01f6 0x1f542e087810e99) (w 0x11c43288b10a32 0x14747478cc4808f 0x1cf23c0c2651d72 0xf8c0478781048a))) (q (q (w 0x37a4692408f808e 0x146c29082651926 0x11e02383e3011e 0x3b046bc408f8a26) (w 0x23c43843e380aa 0x24cc63e8d248f03 0x23c02387811d16 0x23e0168ea8808f)) (q (w 0x5bc67a81c1197d 0x2cb4016824702ce 0x21920e0c2651926 0x11c0e0806d0a42) (w 0x6a44f186ea8383 0x3ae413080a5052a 0x1d220dcc06d0372 0x4b4130c74d0b82))))) (q (q (q (q (w 0x6e43c0c2c30dd7 0x6e6023806d0382 0x9320e0c4b71499 0x99463684b7805a) (w 0x6e4132808e8fab 0x23e0238293008e 0x278c0478e95008d 0x1b543ae4047808e)) (q (w 0x1fd46c587ea811f 0x6e63f887ef0fd2 0x156c195839d089d 0x362c2488a17105e) (w 0x1ad40e788471082 0x7fc07686db032a 0x64428e85190a26 0x1b54318884c8dab))) (q (q (w 0x208a36ac51301da 0x144c07686d50c62 0x554158829507ce 0x6441958a1687cf) (w 0x156c1ce8295089e 0x124436d86b50372 0xf9c3f887ef0fea 0x3b4158825104d6)) (q (w 0x146410b81ff008e 0x1fd210bc9e30a3a 0x3b43f887ef08de 0x112c1ed8b0687cf) (w 0x5ec629444f943e 0x113e22785b088df 0xa62237c45708dd 0x113402685b1092a)))) (q (q (q (w 0x2e7236ac4570896 0x12dc12340ff81fe 0x211c3bb8700896f 0x12da3bbc1cf039a) (w 0x30fa438c16b04d2 0xee406a487f9562 0x73c7304a17877e 0x120c074895c943f)) (q (w 0x263439c40e988ae 0x1dbe3b7827a954b 0x33fc1584ab1986e 0x286e50d824a9637) (w 0x602594c5750ac9 0x150c07641818a86 0x2bfe1598afe965b 0x17421b7c00706dd))) (q (q (w 0xa9c55345d1855e 0x24160038904954f 0x24aa5a8c13111b1 0x199c158492b854a) (w 0x1e9e15987a68ccf 0x1aba56cc2b315b1 0xacc61946af8b8a 0xace159862c96af)) (q (w 0x1a3a196c11b0659 0x1714355462d8942 0x1aae2e0888c8d1f 0xe82034c43b00d1) (w 0x4441f343a1859e 0x22360968a9887cf 0x18fa17bc0ed05ed 0x3584498463f8222)))))))) (q (q (q (q (q (q (q (w 0x1dde0e587769263 0x313a186c59b0619 0xa9415e42a7854e 0xaf60d0867e854b) (w 0x2aba024c5c30091 0xabc26f45c38b82 0x19fe08f86ae89bf 0x3962357c25f1bc9)) (q (w 0x11ec4ef4a9990de 0x2526076894893bf 0x381217bc11105ed 0x15d41864aaf82aa) (w 0x2d6616f83fa861b 0xfda5b1c1cd16ad 0x1722551caa3146e 0x2df60ae8b69897a))) (q (q (w 0x12b24c8c9910ea9 0x115c4484b7f8942 0x2e2e09684869123 0x11c1b08457089d) (w 0x11be1d7846e889f 0x117422b844b089e 0x180431181d6889f 0xcb41b888fe83af)) (q (w 0xdc602b85bb05ce 0x1c0a311c92f0c95 0x1b2325c7070b82 0x209a497c12d04c2) (w 0x2b14227437186e2 0xdc44224b97925e 0x1c8a1b8c72b0e0e 0x1cfc29683f505ce)))) (q (q (q (w 0xc142fb866b06e2 0x1454629824b0822 0xe745cb8a590772 0x4d449785110896) (w 0x11c08c8133025a 0xc1622b806d0b76 0x2921b8caad15d1 0x121c63e83711d7a)) (q (w 0x24be22b806d11be 0xc944668ce7117d 0xee462989d1087e 0x113c2258c6714b2) (w 0x22c42888ac50932 0x115c4978133060a 0x144471e430580da 0x1cfc384841b11fe))) (q (q (w 0x4cc08c85bb008e 0x4b43a48c8f025a 0x32c2d943258b82 0xc940238361060a) (w 0x120a227c12d0e96 0x141c3a580cb02f6 0xc140238361089e 0x2a82227c325025a)) (q (w 0x11fc629874b0762 0x4b422783930902 0x1d240238361064a 0x206a192c5c1025a) (w 0xe4e32c83671da6 0x331451a8bc30581 0x2a1c69a8c00889f 0x4b4182844f04b6))))) (q (q (q (q (w 0x342428885151b32 0xc942a68ce71b32 0x1d3409685c10e92 0x1b9212dc06d025a) (w 0x11c12d8057025a 0x22fa12dc135191e 0x24ca192cd4100ae 0x3a2c661444f84b6)) (q (w 0x39d223fc25b089e 0x11fc34d84819c96 0x113c12d8e8b060a 0x113c23f869b1c1a) (w 0x20aa182c25b1d16 0x206c37d882f1db6 0x11844d182c4889f 0x237c052447f91be))) (q (q (w 0x11a416282c3030a 0x96c182806d18fa 0x1f7c2e087e284b7 0x1b412d82608cb3) (w 0x6244f0406d860a 0x104474285a91a82 0xdec66786e311fe 0x4642dd8265008e)) (q (w 0x96e09a806d126e 0x34340be8ba303f1 0x99425b82c11d62 0xcb46a0430580da) (w 0x11c35788bf1a42 0xf82196c4a700da 0xf860a9806d04ca 0x2ac48a841107f1)))) (q (q (q (w 0x1b4132824d192a 0x92c29781bc8d37 0x1a6c0ac8167095e 0x1a1c182832d02a6) (w 0x198432d85e30cd6 0x24dc09a825b17e2 0x275c02382e70b76 0x34bc655425b80da)) (q (w 0xcb603682650996 0x91a265c3050e8a 0x1b41328a6f19e6 0x14bc75184cb0a5f) (w 0x3ae2265c06d04ca 0x54c35781350a3e 0xf82265c06d0996 0x31f4297832d865a))) (q (q (w 0x27a418243e1858e 0x702182c06d04ca 0x4d418241c18636 0x324c25a8cc4860b) (w 0x24540c48c950a5e 0x99421385a91d0a 0x2c24036465b80da 0x1b413283e08d37)) (q (w 0x233602c870287c3 0x237e03682650c29 0x9942c08cc91d71 0x109c39f492f80da) (w 0x60c3a28b2f04b6 0x15c036852f02da 0x24bc39680470dca 0x60e46f8135025a)))))) (q (q (q (q (q (w 0x2d439f83050cb5 0xb0412581cb1aba 0x1c2439681831926 0x9940238937025a) (w 0x4640ac85bb00da 0x60e46f885b11be 0x325416081ab148d 0x5540a88c9314d2)) (q (w 0x96e03687d504ca 0x1b40a9851f0d5d 0x1cfc17384ca860b 0x1a6c396865b1576) (w 0x1b941f0837b0232 0x91412d85a30e92 0x2ac3ea8c6d008e 0x1b41328183049a))) (q (q (w 0x91628f893c8307 0x1abc2978c931989 0x1b41328b43065a 0x5f42c0807887c3) (w 0x1a6c1f084b71882 0x16a203cc06d04ca 0x6ac2d9847d096a 0x275c0be8171026a)) (q (w 0x1e40368265096e 0x9145f5885282e3 0x1e40c18361026a 0x11c0b8893b0396) (w 0x1b413281590586 0x96c2d181f8808f 0xcb4036804718da 0xc14297404782e2)))) (q (q (q (w 0x5c419680471926 0x1b4584806d04ca 0x1e63998eda808f 0x11e023854300d9) (w 0x19a42e680eb1281 0x1c7c05987c080db 0x1c5412c87e281d7 0x5f6092890c82e3)) (q (w 0x20ca0c1c25710f1 0x8742b5424584ae 0x3ec600425b877a 0xc164c8876c84cb) (w 0x213a196c4e90f6d 0xef63e487f304aa 0xd921f0c66d04f5 0x1b9a25ac4e3171a))) (q (q (w 0x1d64265c76903a6 0x1da4030881489d3 0x15ae17383f48a5f 0x12ba1c6c38d0809) (w 0x144298837305be 0xdd426f85d102ba 0x168e73d88148a63 0x196e3e280c30ec9)) (q (w 0xe3a021c04301e9 0x30bc32d429f853e 0x242c1fb83f517ee 0x9643b6438f87ea) (w 0x71c14a469b8e16 0x100420d88c68e67 0xe54573473f8ebe 0x32ec49f47d59bba))))) (q (q (q (q (w 0x1c2c2fa873e90a7 0x30fc1cc8a028beb 0x29f4654817b0712 0x216e1358d908e7f) (w 0x255a46fc4bd1d7d 0x78401f492f91b2 0x237461f8e2c807f 0x1d20edc1db08c2)) (q (w 0x135c194830b004a 0x10401f867d1b6e 0x32a446e8a0b03b6 0x11942348461187e) (w 0x96290846910a6 0x24342f38dc90cf9 0x11a40128957154a 0x19f413682c8804b))) (q (q (w 0xfe552895703f2 0x9cc505804311b9 0x1194230846902a6 0x32c467847e8083) (w 0x1d32021c15508ae 0x1d243a2826111be 0x122a0edcbeb0e7a 0x397c0ed41e186ea)) (q (w 0x9dc021806503c2 0x10401f8a0b0586 0x2a9402389190496 0x11942348957125e) (w 0x74452e4025804a 0x154325403f80b2 0x2ddc3fb41db9162 0x78607687f30fde)))) (q (q (q (w 0x2eea164cacb1049 0x1cd405b820312c2 0xc2e15087090e82 0x11fe5c484570c55) (w 0x2e2423482950e6d 0xd9223fc47f034e 0x124452044d7865e 0x178407f485385ce)) (q (w 0x11fc16240ff913e 0x24de23a8708925f 0x27ba49ec4c911b9 0x11c4e749418aea) (w 0x268e738871e92c3 0x3a224ebc127020d 0x1bea4f4c4d717e2 0x13d24f7c7eb023e))) (q (q (w 0x30743824a599282 0x772534c7f5109a 0x7763b0876b1216 0xa9a543c16d096d) (w 0x20146b28703023e 0x2a863f987931072 0xb0c556c13503f1 0x11d438b4abb8582)) (q (w 0x266c2714ac58fce 0x1fac3f8832f1142 0x242c4814b0981da 0x2582481c7690eda) (w 0xdec29e4b43825a 0x211c6c588408a7b 0x2dde411884d105e 0xdca5c4c1cf0a6d))))))) (q (q (q (w 0x31bc18d81e3068e 0xa9412880510b52 0x3b424581191136 0x73c3228457008e) (w 0xd8415885210496 0x7fc35a83e716ee 0xe3414985bf0db6 0xac40a889050722)) (q (w 0x115c2b689b906c2 0x11c0768e0f08c2 0x2e3c2d785210d8e 0x2c6428e815516de) (w 0x78c016829283c7 0x14640aa8b6f171e 0x6744f58ec4805b 0x383c22b8b190a0a))) (q (q (w 0x78c304852283c7 0x5ec57d41e3805a 0xe944b68668871b 0xbe45a28b8e92db) (w 0x256c60281a902e6 0x5440aa829515de 0x5ce70788dd03c6 0x118446e89d11899)) (w 0x5cc43b850908fe 0x7ea0b9c9e31c1e 0x1e380ea 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1247533382947192838),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(18,8855473104801653456929),(22,8929305109397996232877),(23,16712081522),(31,279805581928444819058503049233),(32,995401631863668889),(33,614090803189154761862605545632),(35,1581239),(36,8117112376369988747320),(37,7600743172038122463310),(50,14362001441),(52,1121529908683808919),(54,567631201917651216325806397450817454456882),(55,117659959230615),(57,73450766923757856256327884),(60,316946806011882599434980302862),(62,16174522521),(64,84628054252200188509888531),(71,927825091357057057),(79,990909026748571795),(80,792354168587414062539450212384),(81,14362787926),(82,9150666023438097121409),(83,9187568539678109270162),(84,534854175943384603354314457224),(99,824242854582894622),(101,1094496220117393614),(107,12618090910408166268998),(108,9187568539678377894089),(112,8855473062466562695215),(116,120410483138711),(117,8043600154838469697559),(118,1572993),(119,1116998272919207993),(121,4722848421910810181674),(122,534854176828936409132123234440),(126,14942272563558670942214),(127,174239527443238323590284064935332001603601),(128,56521746426765325401006094),(133,1089987120515678387),(136,12885426239),(137,846816881224440323224990384150),(138,16175005856),(139,10551816850933027094542),(145,10537345169),(148,1089977223501201424),(160,6899911046515867697290),(161,842269349062525062),(162,98416089710726),(163,124804368777350),(164,26911473698),(165,92918531571846),(166,95117554827398),(167,99515601338502),(171,194620672491619),(176,1324087980348203014),(177,1324114368627269638),(178,1324114369164140550),(184,9150422813657874776121),(185,12550856877),(186,1053962164874338334),(187,111834272093205015993049138),(188,1035923583082487942),(189,14564384972),(190,869290946961055897),(192,136905372663886),(193,38690090862199910749888537),(195,13490135185),(202,4722659250934043246624),(203,163834346553387),(209,16711852216),(210,1053937981860438154),(213,8855504605810728960144),(214,7121280982050149761170),(220,7505090787060779112545626662371378),(224,131957033328807),(226,74962145536684829408034968),(234,4132521059414798778384),(235,4132521067661337313296),(237,9150666003644001148943),(238,846824135369770964976767582230),(240,911198831170329078187952701488),(241,594274090083949449775426945160),(242,106115221545105),(246,9187564034977695195214),(249,12885418031),(251,594274090083935937877033230478),(254,8634112159971199967296),(256,93694038682141518159069203),(259,123324084731801904668434451),(260,1378133375436873746),(261,513446645296685062),(263,16309166287),(264,1089991520709894283),(267,41376562317024388373935701607399931951),(271,950361788171845811),(272,1089973376620331187),(273,1089971177462849682),(274,1089973376486105234),(277,118761685377159),(281,7302553858654636807933865931235379),(289,574474002033400409435051335854),(290,9150566894760553275417),(293,11677450286),(301,1094498968694907027),(302,12416393279),(304,136355549249665),(305,6641602578033477296143),(306,6862999537922154913823),(307,864790096045736000),(312,1121498023584948377),(317,1572927),(318,1116998273120780440),(320,9150454355355390812312),(331,972895731106586825),(334,6711361570),(335,14362820694),(336,516155),(338,8782736489774992637541603795533838),(339,71946493676246668789299004826024402958),(340,8080646800015084404883),(341,14832312465),(342,132504641339545),(344,639039),(345,14508844018487257410486286),(350,73148867393137990088122539),(351,14497218760),(356,73148055839995283467288662),(362,14942313105852063088706),(368,105565331505198),(375,30226318681666765529038854),(376,12027736546106405347334),(379,74960485185570012660121622),(381,1040450275608486038),(383,8523328107792261324935),(384,1040449725516931207),(386,1116998272918429726),(388,599232500292505204447992463560),(389,4422015950924079328490294111330360),(390,616568194867789459060589969608),(393,540489686490685474),(394,120960172171409),(396,32342160285473544417697806),(399,1094495120404390089),(402,6641602578039987363855),(403,28724166703),(406,9150449853955188408377),(408,1783483732595408971),(411,73450914547251691101208776),(412,66801232157986431163744398),(416,15772360919),(421,1504253408134668358),(423,130305953980587),(426,73148646198845036336398366),(431,1053957225595887754),(433,1504246261309063238),(434,1504246261309063182),(435,1504246261309030414),(436,1504245711217672206),(438,1116998273120706712),(439,8486488680436113793171),(440,1085488471173963936),(444,123314603015258981840576578),(446,9187559539076528529615),(454,8929264583050543071433),(455,103371644007166285533864018),(456,1103514964244193426),(457,827014676889565655717609332750),(464,284756435391235138336973930502),(470,12470512453668838203410),(478,9150666030035837517881),(480,16175038673),(495,9187514494833112236232),(496,1523775),(497,614082942625356764696279244815),(499,73148646198845036336513074),(506,1540279456911474758),(507,1540279456911474710),(508,1540279456911376406),(509,1540278906820018198),(510,968389382498336903),(512,117659959230487),(515,8043645166094993940544),(517,1121515067021893802),(519,954879131560116373),(522,4722659247634904195089),(526,64986847178257875573334160),(527,14496800913),(528,136903762043084),(534,119311441690777),(538,136903761952921),(542,4722875446807511941168),(546,1558296054712647754),(548,1094495670428688586),(551,6774919088359793276237139554197518),(557,9150512907648506642489),(558,16175030477),(561,1121517817142968477),(566,14832697501),(567,1085487921149665484),(568,12322906976431257542726),(569,702640711069343775),(570,86441406191725022686732313),(571,36225641522074530447049402923450884118),(572,702645109115854879),(575,1450157),(576,981886985429156008),(585,513468638348206114),(586,136355885244595),(587,1121529913650503862),(588,15705358563),(589,134705611301043),(590,16242262243),(602,32644945174223510810738702),(603,1121499123901980838),(608,38688024556625135568863249),(609,136903090479249),(610,1621361844068098120),(611,1121530463808970936),(613,1080943079768596510),(619,12322906976431257542670),(621,91277847339953085911261201),(623,4722830383870988599310),(628,1080969473349263390),(629,9187573055373639557289),(630,1121502422638133423),(634,1121529909959033000),(635,1090000867967975594),(638,490950640211165218),(639,213312772874316),(662,12618117929806504124441),(663,1080977167783157775),(664,487334531986583714675317283691045404925994),(670,111225898279994890541080593),(672,1253521),(673,16712081601),(674,284758853980834193189330411567),(675,134156526633137),(676,130307833077937),(686,1089998118249488541),(693,12618036865563303231567),(696,222109201481812),(697,204517216788564),(699,1932092074401251350),(700,1121529912375025817),(706,1121528812863414441),(708,15839207605),(721,8855473096552094556231),(730,1117022464725639347),(732,118760746262673),(734,1121514516997619865),(735,28992077886),(737,4464621029226359275576),(739,1751936541212688390),(740,316949223900415307494430392345),(741,1769950939722170374),(742,3416435),(743,1787965338231652358),(744,11142297321521979711530),(745,26039058466),(746,4206308040657774854162),(747,1823994135250616326),(748,1842008533760098310),(749,27448344610),(750,136903157883037),(751,1121515067424448672),(752,3514655),(753,3547439),(754,9187577558973267247304),(755,869290946692645017),(757,188030850195478),(758,3318037),(759,3449113),(760,3514649),(761,3547417),(762,529893348547321948971647754270),(765,819743103379947574),(766,4722645723640808783886),(767,26374602786),(768,26643038242),(769,916111901088998416896095567906),(770,3187015),(771,27112800290),(772,12550791341),(773,3763586180688917053446),(776,20066369570),(778,12349341825),(781,8006823787224095662222),(783,2596428235151315378489095767769102),(784,1121528264047395029),(785,9150666003644001427535),(786,3186995),(787,13577853039091116417041),(788,14508844000472858901004302),(789,14832844859),(790,504460889471647778),(791,4722645736836559159318),(792,38689795484596856347287584),(794,3547447),(796,14698537099),(797,80273610948638),(799,4868253717377538828800217758162982),(800,1116992773615525945),(801,316932297167877614730114940942),(802,3547457),(803,14765236257),(804,247613398103517356855681761286),(805,1117024658647949328),(806,16926990841650492131688462),(807,15052993570294320398402),(808,10551929453568162258958),(809,15705055389),(810,118207567044679),(811,3023183),(812,1117024661466521658),(813,1035927976699158551),(814,1094498968963309715),(815,3514703),(817,247613398288011824690650169360),(818,1526756559844163590),(819,299615645461891783584133873686),(820,4722888963653842223154),(821,3449175),(822,12953534527),(823,3514711),(825,3416411),(826,1504317179809054734),(827,3514715),(828,14698610896),(829,1080944184179867760),(830,98967590600860),(831,34155069282441684479819793),(833,30225580672271335293075471),(834,986407080079843475),(835,3449191),(836,3689758678594166710278),(839,279805883901577742343670726688),(840,1053941280395296874),(841,8194979881215310306588647251050566),(843,2973999),(844,1933469),(845,1116976274834137118),(847,73148646149317538956542123),(848,24227119138),(850,708160039082588124210381963295),(853,4464621029225822404656),(854,96718234826095207838384153),(855,9187559539074045223080),(856,931042139757982528365619109953),(857,8523238036351483216022),(858,3449203),(865,16175014097),(867,16711885004),(868,122408203798455938494070850),(870,86441406191734919298015257),(871,118761216123083),(872,911187042852144603715137839207),(873,3416427),(874,136354140217483),(875,12953321521),(876,27918336062),(877,28186771518),(878,101167352135815),(879,316947410474810426097557692478),(880,38689611206323248063561770),(885,1117024661936545921),(886,316946806196318514975489785870),(903,684627416971264024),(920,100949254004974105169363023),(921,12550791311),(927,118208238690449),(936,16376201325),(937,100953275899579284265820174),(951,1974335),(953,819754099772031039),(955,584378429263391017159820189743),(957,7084387452663326171179),(960,1117024661936734337),(962,869297544836251801),(964,981864992377716826),(966,16309256405),(968,38690090731581227435180057),(970,1099011915446534354),(973,136903694680245),(975,16376488141),(978,14832549942),(979,14206428078128464511811598),(980,972895730905047175),(981,16376488109),(982,136903761993935),(983,100066296062006),(984,1080970024246444047),(986,477436539975327778),(991,972895730502393991),(1002,136899936362641),(1039,569517102317698549896393785358),(1065,886401642377635721902182555727),(1066,864786795631353905),(1067,196819561537603),(1068,14832836817),(1069,136905573720217),(1070,11142342353119804121105),(1071,3383655),(1072,1035947773545725983),(1073,126458468450406),(1074,1117024662808698958),(1075,2941215),(1076,3449209),(1077,8117553799512282792086),(1078,8486466127797655748697),(1079,1117024664687747178),(1080,1121499123834757255),(1081,13872496542763753201752),(1082,27717009470),(1083,136355684163757),(1084,4722911482202137542712),(1085,3481959),(1086,38689869460746876463071270),(1087,990912328974868625),(1088,4464634545523806371902),(1089,222853085791537283609869303823),(1090,119311240405195),(1091,1053962723153895571),(1092,8892199937224012529820),(1093,38689795660246588066226193),(1094,1117025761448329373),(1095,116562259992721),(1096,14698619095),(1097,3547423),(1098,1531947),(1099,100065826299958),(1100,119857236893726),(1101,11806425149669892284448),(1102,16308986003),(1103,28723642430),(1104,28455206974),(1105,316944992623171196288982704190),(1106,11142315338119512449038),(1107,91282533294896190184472590),(1108,1094477525801844870),(1109,11437526296992653131814),(1110,118211527385238),(1111,106114953076896),(1112,136355549028382),(1113,16375980203),(1114,121508920508480),(1115,1044956622873698440),(1116,14765744288),(1117,1121523864993988761),(1118,136905506832562),(1119,98967590600734),(1120,963850593868234838),(1121,3481935),(1122,1085473625417785504),(1123,38689426653311919024750614),(1124,8929174493463661822102),(1125,3449143),(1126,8855085735304879267855),(1127,136355684114605),(1128,864771402066083904),(1129,837749804301860922),(1130,120411020452000),(1131,14497210528),(1132,13892845721),(1133,3189387696257965523102082052906634163328851990),(1134,1810632),(1135,2596448044912875701541385454092302),(1136,14698537165),(1137,1794208),(1138,3481903),(1139,74962403908207545475842200),(1140,9150675063626861584556),(1141,105558351282222),(1142,8855405529915917942896),(1143,954878032853188672),(1144,1117024664419311718),(1145,614090802155988457352766619792),(1146,3383607),(1147,3408064),(1148,1400667868462891030),(1149,27717009467),(1150,2332702436106670082195404007612430),(1151,217903743633626957657296543758),(1152,2547999),(1153,886440030384621480387759759390),(1154,8486344547653704138899),(1155,4722830383871055749134),(1156,2810191),(1157,1035941169831927838),(1158,106114617548960),(1159,120960843391129),(1160,1040432131183337622),(1161,96718530190178666863132697),(1162,136905506881720),(1163,105563922047040),(1164,12215238719),(1165,864721918002200606),(1166,136905506963634),(1167,1794258),(1168,16175046865),(1169,38219483505843848957755572755376619542),(1170,136905372303390),(1171,10552627581334896435214),(1172,136905372663992),(1173,11142342363015744405542),(1174,136905507012824),(1175,12953428128),(1176,1072128614883190181315853074446),(1177,132504104575136),(1178,12953518233),(1179,708148856186404542789261197343),(1180,14832836823),(1181,12483674158),(1182,136904835915997),(1183,105563586494497),(1184,136905506881705),(1185,12322933991431280402446),(1186,8486322008206566809616),(1187,13208413754460270542886),(1188,69520835551190734189486122),(1189,12550791307),(1190,1053905541636317214),(1191,136904768413849),(1192,4722888963654916128830),(1193,3481969),(1194,9150269686871960772624),(1195,85772108693537),(1196,4722659247634904252433),(1197,12550856851),(1198,14698545312),(1199,8486484158686758821927),(1200,1116998822540869784),(1201,12549775403),(1202,4722911475605067776056),(1203,12550873269),(1204,153521491862228812826698629134),(1205,16624574905800796888285198),(1206,56522004955947568363921470),(1207,1859759),(1208,450396248902615046),(1209,91277847263391892178780174),(1210,12550594707),(1211,1116998270905163831),(1212,9150639005139001606187),(1213,136904768585912),(1214,14698152089),(1215,14161502355),(1216,13208332681418425950255),(1217,62265435670790992851886102),(1218,199027308986435),(1219,827014676003959742973000204302),(1220,13577380163331547791408),(1221,1089989871039742066),(1222,85771571175457),(1223,1802357),(1224,864791192133902366),(1225,14832853192),(1226,120410617757896),(1227,1117027414004408500),(1228,14698561693),(1229,3481963),(1230,109411771653779054783848495),(1231,16616952421097869411162021853980262431),(1232,14765695187),(1233,119856968458264),(1234,1802349),(1235,132505916866767),(1236,516151),(1237,1080959577744744497),(1238,1080943079768596527),(1239,83568722632727),(1240,133605428519127),(1241,7969961829223347151000),(1242,120959769223321),(1243,1089998668676251814),(1244,14228791503),(1245,118211393167510),(1246,8486326530506415587462),(1247,106115221422129),(1248,9150675063626861543596),(1249,12482723874),(1250,936862535503896711),(1251,972891881606955072),(1252,14698561741),(1253,972895731106570400),(1254,4722875449006535196720),(1255,9150454355355659141272),(1256,16174973137),(1257,14832582714),(1258,14497194144),(1259,14765236377),(1260,14765596832),(1261,133055404179570),(1262,8855486591412219510928),(1263,14564384977),(1264,136902151110825),(1265,16308986039),(1266,1094495120471548054),(1267,16711901397),(1268,100948663637100104574550030),(1269,15772115083),(1270,1999067),(1271,8043645186436696907807),(1272,118211594494102),(1273,6715398548333900587023),(1274,13959930009),(1275,120960037953681),(1276,38689574245281106435366974),(1277,2028466290842674116885172300431366),(1278,136903627784342),(1279,4665414777546231610184400822984736),(1280,133603213566086),(1281,1080982672120594589),(1282,106114885968032),(1283,106115422912672),(1284,134156526633132),(1285,14564294809),(1286,118210788794518),(1287,1099011914909311159),(1288,1974477),(1289,544971292731113504),(1290,131956228186224),(1291,8966104024149914738822),(1292,15503015966),(1293,12215238702),(1294,13893116057),(1295,72544183090809514660061227),(1296,2398324455051618361358),(1297,1999048),(1298,8892393620597372199057),(1299,4722645732437975711782),(1300,118761685926023),(1301,14765654049),(1302,132505916383377),(1303,8486475169637500305608),(1304,9187577558973267239112),(1305,136903963369680),(1306,8486331036855090659496),(1307,14765744211),(1308,15772319944),(1309,15906570445),(1310,16376307923),(1311,1745107),(1312,13208413754460270772294),(1313,14698602709),(1314,116010826260627),(1315,16712098028),(1316,136905507045596),(1317,133605831123122),(1318,1080992019110232231),(1319,16308986037),(1320,130306826453197),(1321,222108462825515),(1322,11437373169657520209951),(1323,73148646149317541506957516),(1324,1121529912375017644),(1325,129207382008015),(1326,255041945181199821217651351566),(1327,9150548945242827260056),(1328,16376496328),(1329,2028456387322359838346025126608914),(1330,1040450275608510671),(1331,15772360857),(1332,911197017781428493072353525839),(1333,2028466291749552967052931537059858),(1334,450396249506594822),(1335,98968060395688),(1336,9003105606939157643476),(1337,599232500292500697545736077446),(1338,38688541092472550863323153),(1339,8486186851289478258711),(1340,8043600130098720235574),(1341,120410483171473),(1342,13758603409),(1343,4464621008333423632416),(1344,11843386222601269084216),(1345,299615645461891771489036132384),(1346,14765662413),(1347,9187518983037966016681),(1348,16712098012),(1349,1121529912576630989),(1350,14942272563556993196038),(1351,9003092074696912765099),(1352,968374537145409671),(1353,16926990841650492131713038),(1354,1666466560019808338),(1355,12322780866295170981919),(1356,931005871798913197877985361976),(1357,963853886832238615),(1358,299607786669183913019509448718),(1359,200118633341009),(1360,1072128616654514500039738646542),(1361,544759810438699652340968259606),(1362,105563586428961),(1363,10551830369978246414353),(1364,1121529913986072753),(1365,14765744203),(1366,72542670417323005469589665),(1367,136355683721389),(1368,12214730815),(1369,16242155634),(1370,133603213615274),(1371,15772115119),(1372,9187577528181639495814),(1373,8855306451275415388328),(1374,91282754745906969293742122),(1375,118211594018951),(1376,1630361895557636170),(1377,911196409776455571236798726174),(1378,5801279235974610861471135504269343),(1379,109412029912708484048838735),(1380,61579966644258),(1381,8929206035155875692742),(1382,16443203765),(1383,132504104468625),(1384,7505090787060779112545627602010162),(1385,931043344366741608341088960596),(1386,972895730301067417),(1387,8855473083357954695207),(1388,708167595791243854139286085654),(1389,14765711520),(1390,14698561611),(1391,708167596529302768272017711126),(1392,6862837357200896417807),(1393,846824135369716858559388114966),(1394,133605830910133),(1395,136902620717201),(1396,132505916833952),(1397,14832844986),(1398,1121529912576647383),(1399,102816619495563),(1400,1089988771796639931),(1401,15772115117),(1402,132505916858528),(1403,25032425506),(1404,1089990971021205705),(1405,8929264583050610270409),(1406,1666466566462398514),(1407,10551893420373096783894),(1408,133055739658354),(1409,103367400792108542871592982),(1410,73148646149317541103812746),(1411,599233709292125307270466224332),(1412,579421831926763132888407343166),(1413,134156593627341),(1414,8929061901822569136274),(1415,120960977551443),(1416,12618090908207934595091),(1417,1666452816124461138),(1418,16711803040),(1419,981904030141407378),(1420,1679533),(1421,12214476863),(1422,616564265785070719723181252782),(1423,1121528264047337679),(1424,1765467132109578246),(1425,15906726075),(1426,102816619249798),(1427,54979474079787),(1428,136905506963666),(1429,131956093894768),(1430,16712081537),(1431,1121523865061089449),(1432,133051712741490),(1433,120411020460232),(1434,1794250),(1435,13651113095330338922539),(1436,981884778284761119),(1437,846824134927031085112714854422),(1438,15839404232),(1439,1925339),(1440,981886985562406943),(1441,1116998822540845208),(1443,16309256373),(1444,132504104591520),(1445,16712040629),(1446,136903963279560),(1447,62476312249936261170533370821792563266),(1448,13892788369),(1449,8929206035155875651785),(1450,16711393433),(1451,14508844018487257410486289),(1452,1540340479806816278),(1453,869297543158374545),(1454,120960171901073),(1455,133603213525139),(1456,106115020095641),(1457,19646778751849431402987537),(1458,8117544788464200056989),(1459,4722722293080878473238),(1460,2596448044912875701531488238747673),(1461,16711917785),(1462,106114684625049),(1464,1080994218401956027),(1465,12618090910408166268950),(1466,450656116691009473866453155854),(1467,7505090788874315469965556129333298),(1468,120956816359457),(1469,529893348546997650761049112590),(1470,2596448044912875701531488238821401),(1471,1612345298226266150),(1472,136903896277194),(1473,16174915784),(1474,16711811232),(1475,16309387445),(1476,111225898279994890608189487),(1477,120960776151197),(1479,136355684122804),(1480,119859720757307),(1481,15839485982),(1482,120410953392328),(1484,1121523865061097589),(1485,1103514961828012178),(1486,86441110967250403264217105),(1487,7464243683065815785373643538038818),(1488,15975159617400802197518),(1490,120410550689994),(1491,8486470663288824971398),(1493,1094498968963571890),(1494,73450582456316567458594962),(1496,32644945066125572801159182),(1497,267427389981714203185978359822),(1498,1089992620288647369),(1499,3800479675433942835218),(1500,8855274904080005603375),(1503,133053860290674),(1504,11437499272096421175334),(1506,6643924998),(1507,132504104665261),(1508,8855486620552029077654),(1510,136903896260816),(1511,14698496157),(1512,8080637785668266156178),(1513,120410819158218),(1514,1089991520709853330),(1515,1080984316958097520),(1516,9187559534128390611151),(1517,133051712675954),(1519,118761148645533),(1520,118761484574880),(1523,1121529913650462902),(1524,79170139185167),(1525,113259361722383),(1527,1089977225045024882),(1528,12322888959833724805134),(1529,111225898279992691517685777),(1530,12322785372643577421855),(1531,12617969311018801094687),(1532,26296202859679909463449614),(1533,75264487744095128223375527),(1534,927847080649941007),(1535,7121253958802984001682),(1536,837768498281513018),(1537,12953452697),(1539,12215091263),(1540,8486466157489234174016),(1541,103367622207080622914215958),(1544,995415378779332754),(1545,134156123463818),(1546,132502694854686),(1547,75264598406562216347639958),(1548,16376242349),(1549,1080994218401956011),(1550,13577312602188029632529),(1553,1053962723422486666),(1554,1121502422503882887),(1555,8928872712701510950961),(1556,1089973926577488018),(1557,16376537265),(1558,1974499),(1560,8486321992267675230262),(1562,14765260889),(1564,117657945956491),(1566,7969961829223346929810),(1567,14228791441),(1568,9187577558973266985127),(1569,932325396946477086),(1570,13577348635934797389872),(1571,111225640025577860217970735),(1577,132505916866772),(1578,13959954589),(1579,1089999768119959582),(1580,16241279009),(1583,9187460452737296728210),(1584,13355929156955920621615),(1585,130304208887976),(1586,936828446616649777),(1588,905332938320781454),(1592,9150422813659485626426),(1593,9150404799260976144438),(1594,1116941641694035993),(1595,121510599254173),(1596,9150638968851158327395),(1597,14496825501),(1599,1089933786348789785),(1602,134704335896755),(1603,1080981022584717456),(1604,11142617080943813640206),(1606,7084234306634415071249),(1607,12953329694),(1608,8597218685024632193230),(1609,106115221545133),(1610,8929061902373466046630),(1611,7084198304778652606528),(1612,132505177284623),(1613,1121502422503882782),(1614,16711688345),(1615,9187532497135450030186),(1616,1121514518809747640),(1617,12550840467),(1618,14698152093),(1619,990911229463224480),(1620,118211460300960),(1622,927841582420713487),(1623,121510733201462),(1624,132505916735669),(1625,121510733488343),(1626,106115020071065),(1627,19949416089176351397003270),(1628,73146875099735434166681735),(1629,106114617442449),(1630,13208386729564038815782),(1632,108202698242195238399959087),(1634,599232499111769452597506064552),(1635,203417369329699),(1638,106113676853264),(1639,7121168354119737008158),(1640,1080981022718935184),(1641,1765440743830511622),(1642,1103480874954039442),(1643,9150675058121249792105),(1645,109412029908202684592807978),(1646,19797934114),(1647,3689592034413173293062),(1649,106115087212598),(1650,1933531),(1652,7261357683982152167595585436925958),(1653,13651113095330339184727),(1654,12953518225),(1656,842273747646120104),(1659,8929151952371149840465),(1660,136902151102633),(1662,103367400738063698075312153),(1664,100067639099455),(1665,126456051843135),(1666,113643749955257346237980728),(1667,1099011914909573335),(1670,6899911046515666509959),(1671,136354140340344),(1672,11437499272096421175318),(1674,136903225057464),(1678,1080943078694838302),(1681,98967590625448),(1682,927840490828922958),(1683,8486430115490425069607),(1684,1035913679893553191),(1686,1121523865396641953),(1687,136905507012792),(1688,122407096840666035289055247),(1689,8633913996085943459883),(1690,10469728315),(1692,12483526747),(1693,963872585039691799),(1694,963870386016215063),(1696,810742502202146832),(1697,1035926881885814886),(1698,702640709861367823),(1701,106115355648058),(1703,9150620988537844391975),(1704,128657491705962),(1705,133053390143579),(1706,133605361377430),(1707,100949106358957323512569887),(1708,11437373169657520111647),(1709,27112939559),(1710,23878056036510077672480790),(1714,1080969473349263407),(1715,8855301948225745174700),(1718,1035911484024561697),(1719,12953444497),(1722,9150688561780017922200),(1725,747805852612919974604967370790),(1726,6863017558368784269427),(1727,6125540270296251815459789973307426),(1728,1324114368627269655),(1731,136905372696736),(1732,13208337187768711438383),(1733,111829881547431942942285874),(1735,1914089222441812010),(1736,136905573728409),(1737,118761148645521),(1738,1121523313292009641),(1740,133057081778349),(1741,8966135553199758000274),(1742,11437733509854981972018),(1743,14698422429),(1746,12953452701),(1747,1121529912375124149),(1748,118761484189841),(1749,14351864157160289329175),(1750,119311039062169),(1751,87971467567251),(1756,9187573047676253159636),(1757,120960776306895),(1758,13726043988680449474610),(1759,13892821145),(1760,120957017759889),(1761,14765203601),(1763,14698127505),(1765,13872496542763753201720),(1766,136905507037357),(1767,108816532174566936611143718),(1768,767614100285683728870908674079),(1769,445886602833879058),(1770,14351864159359312584710),(1771,3689646084755191750662),(1772,1116978473857392695),(1773,136902151151776),(1774,136903157612701),(1775,122406174417886809864421391),(1776,886399526425369468378483572770),(1780,136905305702581),(1781,7342509607433160083541756932866082),(1782,200118633341003),(1784,1117023007769755754),(1785,1053945128820244618),(1786,123323642009942486707617830),(1787,886401340035455313957731221538),(1788,120960239370393),(1789,15771869337),(1790,599233708074473546525510582444),(1791,9150404794861318774800),(1792,828762946549137542),(1796,14832771217),(1798,102816418201768),(1800,119859250954271),(1801,102265051111455),(1802,119859653853248),(1804,981863887563644944),(1805,7342742365850772844723108072390698),(1806,118761283231944),(1807,1523770),(1809,1693423836756484184),(1810,12550848566),(1812,134702188298408),(1815,1117012562408857631),(1816,16107659376),(1818,12482994207),(1819,1990869),(1820,13208332681419566997542),(1823,15839486109),(1824,1080962878159519856),(1825,9003105606937009922230),(1826,11437787504121773080598),(1827,981890284365807647),(1828,73449327915570171038138399),(1831,108203104088588605979025455),(1833,12952477729),(1834,119860593377358),(1835,1053948423730757738),(1837,7626800101776549144912080545464376),(1838,134156526633141),(1840,8855491099955487432747),(1841,1080963428250927248),(1842,927843781712404495),(1843,14631010363),(1844,1121516718302814411),(1846,1117012566838542367),(1847,133606770819253),(1849,102264782675992),(1850,981883686357368922),(1851,131957100216437),(1852,1080966172667240479),(1854,981886983012081680),(1855,1080983769819512863),(1864,2089306092920087722017550950932494),(1867,69521167673662056447795350),(1869,990911777272397855),(1870,869296444787630228),(1874,1035947767908229151),(1879,1103514962096447634),(1881,8855306451275885166736),(1885,1053939631262097546),(1890,73148720008353628869181578),(1891,9150548933144977547322),(1892,981868291314892833),(1894,114362900807833),(1895,1085488471039279257),(1896,132505916407961),(1901,100949475365900790123339790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ee3b6841b0e15 0x26a17cc1330559 0x38c001c3d10006 0x2a742f782e9011a) (w 0x15c2fb88ff1526 0x464397873b0d4a 0x2cc09a86e5180e 0x1cd412b841b0e5a)) (q (w 0x18142f442e9808e 0xf4401c809b05e2 0x2342f780e301ca 0x106c08b8a9d0bee) (w 0x20400183f68073 0x18cc2f8866f01c6 0x464397873b0476 0x1cd412b841b0166))) (q (q (w 0x1542908a1a8007 0x4d4372872d0103 0xbc6174873d008e 0x165c2f685510ae1) (w 0x8f41e884a90136 0x21a42f788cb01c6 0x45c54e85f7011a 0x464176800305e2)) (q (w 0x2cc09a86e5180e 0x1cd412b841b0e5a 0x17bc0724003808e 0x45c01c85f7002e) (w 0x95c20d80b31526 0x15428f8a1a802f 0x4640018745002e 0x1cb409a86e5180e)))) (q (q (q (w 0xe17480470e6a 0x1cf4001808111fd 0x301c08c841b05d2 0x11c39681350dca) (w 0x1cd402387388007 0x1f9a00bc25704b2 0x5c3844039811e 0xa5410a88ae802f)) (q (w 0x2f410040818526 0xd241a884e2811b 0xec42118408811f 0x38e235878c8137) (w 0x1f6a100ce430b49 0x1f1a10ac7dd0922 0x64c2e842e99862 0x3b457b8ad285e3))) (q (q (w 0x23aa1e8c7790fda 0xb8c18785390362 0x124465e8a4101e6 0x1b6c343886907a2) (w 0x12f407688a112a6 0x356c65e43d18222 0x1fb41e88b4f05aa 0x1b6c34388690fca)) (q (w 0x44444084bd01da 0x22d42d642d589f6 0xf3c1ea844509f2 0x3b436c867305aa) (w 0x4443f788810ada 0xf4634a84c485ab 0x2afa1eac65f06d1 0x61c4c944238772))))) (q (q (q (q (w 0xe8c175864888d7 0xda4047830f0756 0xcbc26b89f90922 0x23e450899b1186) (w 0xc3e450887b1bc1 0xe8e1c483871ac9 0x27821d5c4bd1c9d 0xa4c55a8a6f09d6)) (q (w 0x1c0c08f876889d7 0x1f464645718fe6 0x1f437145978de6 0x165e2cb811d023e) (w 0x10e621c83830909 0x138c1fb84fb0741 0xdcc38b832b016a 0x1fb43ac8389129e))) (q (q (w 0x19bc3f480130ef2 0x1fdc43e8311113e 0x56465e84bb097a 0x22844cd803510f6) (w 0x124407683610562 0x11c3f887f30fea 0x15b44a8403580ce 0xd420883ed0b42)) (q (w 0x21f425d84bd0fee 0x1fcc3f48159197a 0x21ec3fa87f10922 0x3b41b082b11142) (w 0xca45994035808e 0x1fac1c48033004e 0x15540ff83a5049e 0x12442d0856d07ce)))) (q (q (q (w 0x11c3fa87ef0fe2 0x1b042b940278822 0xfb44a883d30bb6 0x161c01384bb0956) (w 0x1fc424887790fda 0x21ec3fa851d0fde 0x146436c85cd1142 0x11c07683610562)) (q (w 0xca60988d92804f 0x9c3fb841b0e2e 0x16c2013c0470822 0x9340558b73116a) (w 0x170c43982510ada 0x144c3f9851d0fde 0xd8415888750d8a 0x11c07687e90fea))) (q (q (w 0x9a410b8cf08743 0x23ac1268b0d049e 0x271a10bc04706c2 0x2dcc59d83731cd2) (w 0xe2410b80ab0066 0xd401383a10fee 0x144c3f7889f0cde 0xac43fa85190a3a)) (q (w 0x234403380ed06c2 0xb52013c0470fd2 0x139c26187f70836 0x1c5c1b9832b0e72) (w 0xe2403380c90066 0x1fc40c985130fe6 0x22844cd88eb0f9e 0x3b41b082b10a32)))))) (q (q (q (q (q (w 0x371c39c4035808e 0x93c3ac8e490fd6 0x14744f18047006a 0x289a01ac0470fd2) (w 0x14643f8819318ca 0x5640b780290496 0x3b41588389006a 0xd844f187cf00ce)) (q (w 0x11c4688027008e 0x64c42e8758804f 0x239428988eb0fe6 0x3b41b082b11142) (w 0x11c3f887cf0de6 0xcec5e840358a32 0xfcc5db887c82df 0x3b43f287ed0bfa))) (q (q (w 0x116455242178752 0xd841588759042e 0x112c3ac8055008e 0xa4c0ff855b073a) (w 0x3b436c85cd0de6 0x1fd428e87ef0922 0xd4158824b13c6 0x1fc41b087e9004e)) (q (w 0x32da10bc0470a32 0x147410b81b90112 0xac44f186d90b9a 0x1f94076823106c2) (w 0xa1446880130ef2 0x11c28c8027006a 0x15415340278a42 0x201c3b58705006b)))) (q (q (q (w 0xd60e68034842f 0x169a127c2590b85 0xec13580f107d2 0x3aec03b40f18192) (w 0xe864e2824c85ab 0xe821d4c2d50529 0x14321e9c3730066 0x115c0b985b30a26)) (q (w 0x5be470800702de 0x20043c588350069 0x33ac40e43e98dfe 0x129424f88291076) (w 0xfce4f7876087db 0x121623187ad090d 0x2d9424344e39bba 0x2a940128a2b09cf))) (q (q (w 0xac46b281950232 0x1c013804701da 0x94428e8361000a 0x169e290824a8ae7) (w 0x15ce1b082b10ae6 0x1d7a036c06d0db1 0x1943fd8783006a 0x1400380270df2)) (q (w 0x17341f685bf0496 0x3b415885210db2 0xd844f1816f008e 0xf4c01583a08b5b) (w 0x1bfc6c587008743 0xf4c08f8c5687a7 0x17a61f983a50ab6 0x1d943b08d8b0ecd))))) (q (q (q (q (w 0x200c3c782a68bdb 0xfa41e98d8b00aa 0x1ff401a86fa87a7 0x17a42f683d30f0e) (w 0x9c4d5824b0b5a 0xfb42df8005000e 0xac429086d90b9a 0x5bc28e804701da)) (q (w 0x85a1e9c36113c6 0x92c1e9879718b2 0x1400380271356 0x1b642e683ed0b7e) (w 0x11c07682b10a42 0xf4e0b7836113c6 0x15cc1e981ff0db9 0x1543b443d38a32))) (q (q (w 0x144c1e943e98e06 0x2104489872287a7 0x14645044573908a 0x9642ca802d0ada) (w 0x11c07688750d8a 0x1c01383610562 0x33f43b6402d800a 0x209c42888330e56)) (q (w 0xd442b786628b5b 0x1aac623887305ca 0x1c9c06bc0d7039e 0x1c7c38e87190e52) (w 0x19bc03885ad005a 0x21d436286a7064e 0xf4c36c85cd07da 0x5bc2df86450ae6)))) (q (q (q (w 0xd84158804701da 0xb60028007004e 0x1aac62383510cc5 0x1c9c20b8413039e) (w 0xb96158871d0e32 0xb9420d82590141 0x1e64344876c8143 0xb405088091066)) (q (w 0x1c01380130ae6 0x16fc3228071000a 0x17341f688750d4e 0x3b41b082b10db2) (w 0xb61e9816f008e 0x286395811d0ed9 0x106c12c85c30ed1 0xb9406b456f823a))) (q (q (w 0x15bc38f87190e4e 0x19462c8d6d0142 0x1b142e683ed005a 0x21d436c866f0d4e) (w 0x9c02380ed064e 0xf4c0388005000e 0x278c1b082b10496 0x1d2016c51302de)) (q (w 0xec033838b0262 0x1ea03ac3d3005a 0x1ee1c4813103c6 0x1ea050c35109f9) (w 0x11c016803b00ea 0x148428e83d300ce 0x136421a80f0805b 0xe2c1c28381111e))))))) (q (q (q (q (q (q (w 0x21c4033851905aa 0x140a082ff0076 0xf4c14a80c904d6 0x223c1d4403b805a) (w 0x14642898c410afe 0xa41e98067000a 0x24fa014c02d096e 0x19e02381190faa)) (q (w 0x174c31280890411 0x17341f6823116ee 0x6540e787930db2 0x278c579804701da) (w 0x94412f80090a26 0x1400380270052 0x92c438816f050a 0xec03383610562))) (q (q (w 0x148428e83d3005a 0xb601a85be8053 0x174c01dcdd50ed1 0x201441c87930fbe) (w 0x11c0768195039e 0x944009c24b0026 0x1d633783f680cf 0x1ee13580c90491)) (q (w 0x126c6428b291d5d 0x1c1358d9100f6 0x14643ca407b8a3a 0x1c1e185750a3a) (w 0x10c428985e481af 0x15d428e80d705b2 0x3c60038cb881af 0x1aba0a0c12b0fa9)))) (q (q (q (w 0x94464a816f82a6 0x1c01385130026 0xd84158851d000a 0x8261c38b1e83c7) (w 0x94451a8bfb1989 0x144c0f1801302d6 0x14740028007004e 0xd8415880d70a42)) (q (w 0x464271893e8027 0x4e03d80470026 0x4c03dc4270f51 0x35e29089aa8027) (w 0x6541288e690741 0xac40768a2b0906 0x9c014801306c2 0x11c002800700f6))) (q (q (w 0x14740098b1f08ae 0x4a0b5c07b0052 0x78e03d802908ae 0x39a41d0852100cd) (w 0x78c24484830232 0x4c0028007004e 0x1ec01483610562 0x4c1c480d68027)) (q (w 0x1c03d802702d6 0xff2009c513000a 0x2a0444d406781a2 0x24fa03dc2590836) (w 0x35e0238aa516a2 0x1cb44c6854108f1 0x36b4243416b8e72 0x259c16141e38912))))) (q (q (q (q (w 0x109c2454249939e 0xa5e14b8a2e85ab 0x2fca172c90d1801 0x14c6ea42ff8cae) (w 0x1cfa029c2a1022e 0x11a46e043518256 0x4ac61387f48703 0x2d44634385825a)) (q (w 0xa8414987e08717 0xaf415787b28743 0x149413d80470f96 0xa541d082a10fc2) (w 0x213215ec2a10fc2 0x281a15ec2bd0ede 0x2ab21d0cbbf0426 0x8fc0ae8843098e))) (q (q (w 0x1ecc15e85f71196 0x4a21d4c0470f96 0x1f2c549812980aa 0x45a1e9c119008e) (w 0x2e6c15e83a90252 0x464059815502a6 0xf4c12b88510582 0x1ecc0ff876b0586)) (q (w 0xe8411182270f96 0x2fbc3944129808e 0xe8411182270252 0x1b1a094c293008e) (w 0x22ba1d0c48713ee 0x7445ab43a99bb6 0xff615e85be87a7 0x4a641881291aa5)))) (q (q (q (w 0x10d615689931da1 0x4a65df88e30251 0x1d2a23cc0b315fd 0x224c366882506a2) (w 0x20ec3b580350e0a 0x3b41fe8797100e 0x4a43fa872918fe 0x5043a5449b8f66)) (q (w 0xd4382825910a2 0x1e5c403883b0ed6 0x1ca463f80ed07fa 0xff63d981290fea) (w 0xff431885131099 0x1ca463f849b102e 0x1fd407687b3057a 0x150438243fd8252))) (q (q (w 0x4a43fa87b3039a 0x1f43a5449b87fa 0x1e5c2a08216898f 0x4a43fa87b31076) (w 0xaf42df849b07fa 0x4a662c812901da 0x82a10bc6650759 0x39411d80150512)) (q (w 0x224c2f98635124e 0x30c62c82bd100e 0x4a200ac76b0f96 0x146c09440e58a3e) (w 0xff61a785b2875b 0x18d405982890475 0x95c11e449b8b7e 0x138e09981e289b3)))))) (q (q (q (q (q (w 0x1c143a583850701 0x171415e819503a6 0x15be0c881c889fb 0x18ba2b9c5151099) (w 0x16b615a80ed0512 0x121a2e2cda50e95 0x1ca421d8b011662 0x3b4428819504a6)) (q (w 0x316415e82b51426 0x17142a48b3c8bd3 0x1ca405b8ae28b8b 0xdc421988251062) (w 0x3941c389d115ea 0x25922f7c4870822 0x10cc4288cd701de 0x3b407282bd0862))) (q (q (w 0x74c2f445f18822 0x17c461f85e98e0a 0x237424385ef109a 0x227c33787f50462) (w 0x17be15e85c501da 0x17143fa85e91099 0x205c53a876a8bd3 0x1daa2f8cc59057a)) (q (w 0x131c39485f10166 0x2f6c38285e9070e 0x131e2e280ed0bde 0x94c428843b0e51) (w 0x316415e81951426 0x4a22e2c2b501da 0x2efc24445e98a2a 0x17c6263898a8bdf)))) (q (q (q (w 0x17be2638b010bdd 0x1fd42e283850e95 0x17c458084890bde 0xe162f4884d098e) (w 0x61c394825309f9 0x26d20c3c38518b2 0x94c394874b08d2 0x61c38281d3032a)) (q (w 0x61e15e838518b2 0x104421280151049 0x11a4394848304a6 0x16fc118874b00fa) (w 0x61c42689d1057a 0x3b3200ac38505b2 0x1cc416441878266 0xb2607288431062))) (q (q (w 0x543fa86530e95 0x545df80ec802b 0x5455989d8802b 0x4a200ac3ad070a) (w 0x93c39443858a42 0xaf43638a0b10a2 0x11c3fa80e51086 0x93e20880150f96)) (q (w 0x94427c8d151679 0x1fd462c81950a6e 0x3b443a86a706ea 0xaf400a87cb008e) (w 0x30fc2188620875b 0x3941d681d30e0a 0x543e580470fea 0x96427e43ad8a4a))))) (q (q (q (q (w 0x335c53485410e52 0x316429283ad10a2 0x3b443a86a70fea 0xaf400a87cb008e) (w 0x15cc0728385102e 0x106c02443ad8252 0x316427e44c784b2 0x543e580470fea)) (q (w 0x29a42a0872889fb 0x39442184bd04b2 0x543e580470fea 0x17162928385102e) (w 0xd8c418832b1701 0x109c41282e70e62 0x3944218385102e 0x17a6094851b1092))) (q (q (w 0x237422b831b0591 0x21242f484830b52 0x171442881a30a36 0xeb409484fd04a2) (w 0x227c32f88750d4e 0x543e5804701da 0x15cc15e8385102e 0xeb44ed41a38252)) (q (w 0x20941c5876a8593 0xb5c428872907be 0x33dc12785c50a82 0x21d435383ad09fa) (w 0x543e5804701da 0x210c1c28817057a 0xb2420881a301ca 0x121a00ac1290ae6)))) (q (q (q (w 0x147c3d040e588b2 0x46c5ce4129808e 0x93e17f89428347 0x32f4513852b1591) (w 0x3cc1a688a110f6 0x11c47342bd8922 0xbfe4c788808593 0x109446e82b10822)) (q (w 0x1cac38d85130e4e 0x1c6c28e8723084e 0x12244a986d0870b 0x2a0c2cc81190d96) (w 0x1c7a1c5c4bd0b82 0x1644ca86ed065e 0x1b8c24a81d106f6 0x27dc27c83570526))) (q (q (w 0x11c46e88e70b66 0x1c9c2e087110e4a 0x269437643578e56 0xeb60e7837b00b2) (w 0xeb43718a7d0e11 0xeb638b85c1065e 0xeb438f86d51be5 0x1c9439588dd1632)) (q (w 0x14441ab87270e22 0x5ec1c283410a3e 0x1c221abc427084a 0xd5c7394385825a) (w 0xbfa1abc8910e3e 0x1c9c212841111ba 0xd5c39184270e56 0xeb6023827a85ff)))))))) (q (q (q (q (q (q (q (w 0xbfc24ac9a90e26 0xbfe212817b1706 0xa5a27ec1cd0dc5 0x269c2418c530762) (w 0x115c28980ca8ae7 0x171617f85110ae6 0x314c2f4c4690e11 0x269425a45ef85fe)) (q (w 0x143c3928491065e 0xdd42e280150e3e 0x1b8c38580570e46 0x269c38d84830732) (w 0x2e5417f85ef08c2 0xb6628885ef05b2 0xa6614c88cb1c89 0x12d6544893d1259))) (q (q (w 0x30f218fc31f1325 0x107c38445ef878e 0x74c4e645f185fe 0x120c3718375134a) (w 0x17a438b80ed0be2 0xbfc16c8727092a 0xdec0e8861e8bd3 0x1c440ae84bd00ae)) (q (w 0x146428d87230e36 0x11c38984950a2e 0xb6439385c10bd2 0x17a432987088c0b) (w 0x1b8c385872b0c0a 0x102c70646058be2 0xea61d485df125e 0x16cc51d8b2316e1)))) (q (q (q (w 0xbfc1c283a88817 0x32a1d4c6050bd2 0x1d4c5ce431f863e 0x2e2c38445df80ae) (w 0x17a417f831f0c0b 0x17a417f86048c3f 0xd645da839a8c4b 0xb6430f86250be2)) (q (w 0x17c62ee870886b3 0x12621acc5e906b2 0x15d452c82010f56 0x8066d38047096a) (w 0x18122f8c5f10bd1 0xb641ac85f117b2 0x268a1acc5e905fe 0xbfc4dc8a65075e))) (q (q (w 0x1c222f8c3a90e2a 0x181616c82ff1406 0xc844568d9d136d 0x177c385461f862e) (w 0xe6c4ea81190c4b 0x181461f86e30c3e 0x227c44986350cbe 0xbfc00a82030b7e)) (q (w 0x17041d48715092a 0x11c38983590e56 0x17c438d83750bd2 0x1b8a302c2d90e4e) (w 0x197c08c81350c4a 0x16fc44f84871126 0x17c438d8605063e 0x1c9c2e0849505fe))))) (q (q (q (q (w 0x17a41ac872b05b2 0xb142f4449586ea 0x23ec35385390396 0xdd425e83a90e2a) (w 0x1cac2e084950e46 0xe1416c872706b2 0xe1424543598bd2 0xbfe17f85e906b2)) (q (w 0x521acc4f91339 0x2eac00a449597ce 0x80c51b86688be3 0x143416b81c48c0b) (w 0x187e45885f4838b 0x1f343e4866711fd 0x2dd440f8a9318e6 0x1ef2312c4010146))) (q (q (w 0x206232bc6ef00ae 0x21b2331c70700ae 0x198c3d885c11a0a 0x23d433786c507f2) (w 0x189432b8a550c66 0x11c20081190146 0x1d7430f87648c4b 0xc0c63486250eda)) (q (w 0x7fc454803705be 0xb14128806f0526 0x15d42b68785008e 0x38340c5817f1412) (w 0x7240cf82c115ca 0xb04706817f0e66 0x2b9428a8521156e 0xde304851f12de)))) (q (q (q (w 0x383455a857d151d 0xdc0f381df03b2 0x79c55b8a08806f 0x5fe0ef8e0d159a) (w 0xa540d0851511d1 0xdc0bf82c109da 0xf4c37d40378c12 0x2d620bfc761105e)) (q (w 0x11435c88b70cde 0x30a40ff80070ab2 0x10040bf83a50526 0x9dc09a84571436) (w 0x2e3c08c82c10b3a 0x22bc0d3856d0b66 0xa540c888b30352 0x11c05180151b32))) (q (q (w 0x1160a88155006e 0x22cc0d385750501 0x69e0228295008e 0x69c02281330101) (w 0x2f9c27884ea808b 0x15d45238a09092e 0x69e2a18045008e 0x27840c481851a59)) (q (w 0xa5445780451c1a 0x6aa181c5810503 0x89c16082c3026a 0x16bc01b828102a6) (w 0xa0614985430606 0x2e6c00584ef0349 0x16c42d982950526 0xdc02381a70502)))))) (q (q (q (q (q (w 0x11c47941a7808a 0xacc4b1864c8503 0x25145b486fe8607 0x15437187070c96) (w 0x95c39143d387d2 0x18a41818d4f02ba 0x2df43b2430387a6 0x1d543b4876d1162)) (q (w 0x9446ac44eb8e16 0x17dc160815d1196 0xc0c08b81cb01c2 0x38602384eb07a6) (w 0x21a44a989890b21 0x17040e885f70bf2 0x1f243e28117097a 0x31cc4f987cd0dde))) (q (q (w 0x246420084eb01c2 0x28c14081191436 0x38602381a7006e 0xb9c181c5130f79) (w 0x27cc38987c511fe 0x3840d380a318e6 0x11c01b89190232 0x17dc0c8829887a7)) (q (w 0xa660ae81170f4e 0xa6614c851317d5 0x1bfc39180550201 0x69c1e98299108a) (w 0x246450d811901c2 0x1cb40238401006e 0x69c0238249025a 0x38409a824881c3)))) (q (q (q (w 0x1f22070c1a7008e 0x2822080c727016e 0xa6614989c10452 0x1f34051812d0005) (w 0x9240238713034e 0x382001c1a7008e 0x193463a43d38a22 0xde44f444eb96ea)) (q (w 0xacc3b187690eba 0x13ac12882c10396 0xfec1e683a70bb2 0x133425c82df07f2) (w 0x198433888dd0bd6 0x5fc0ac813902b6 0x28c0c8896b1262 0x2fac20081190006))) (q (q (w 0x11c50d80e10a3a 0x71467285b3026a 0xdc14c8a090af6 0xa540d3804507a6) (w 0xa64114855f1c1a 0xf4c0d380451412 0xa4c070851703fe 0xe02381a70492)) (q (w 0x11400187851269 0xde6a285fc8007 0x4643a38ca51059 0x21ba022c11701f6) (w 0xe2409a8b850a26 0x18402a88130e02 0x3b42c38e5681c3 0x3b40968746834f))))) (q (q (q (q (w 0x34444808044838b 0x1f1c2dd80e10166 0x2bd2022c0ed008e 0x1d9a070c1151272) (w 0x11c3e38257008a 0xdc408a404581da 0x23e411e424988ae 0x144441f815d05ce)) (q (w 0x204c20880a3016e 0x714289811501c2 0x11c3e385bb04ae 0x237476742b381da) (w 0x4cc1b8c2ad022a 0x69c4bc82b30e4a 0xa5442381af01da 0x24bc64f41a78322))) (q (q (w 0x21bc0e280ed0c2a 0x1f6a0d3c1a70a4a 0x18d411e815d0a22 0x95c05b84d70cc2) (w 0x10cc378871500b2 0x122457483750732 0x144c3e981150b76 0x3b402380e10146)) (q (w 0x19644e982490fae 0x11c69981af12f2 0x4560d3819301da 0x5405183a50631) (w 0x1bc44968acb00b2 0x1f5c61f8321062e 0x115c23088dd08f6 0x2dca0e2c37508a2)))) (q (q (q (w 0x11343eb84d71212 0x1c5452480b7002a 0x221402c835b0146 0xe6c20884270876) (w 0x276424386f1190e 0x1f4c1ba81c50742 0x4542a18b15170a 0x64c07680471a66)) (q (w 0x4560c88295034e 0x716076826f1d65 0x92620080b30751 0x11c3e485c10f99) (w 0x22546a542b381da 0x4540d3819301da 0x69e3468dce822b 0x7c40f58e291855))) (q (q (w 0x2cc17f41eb81da 0x295411d80a30633 0x1540dd86191196 0xde607680470b76) (w 0x8841378ced1cc5 0xe6607680471552 0x9821d3c6eb01d9 0xb0c0d680911d3a)) (q (w 0x3b40238399074e 0x1e12048c1eb035e 0x11c16189cf08fe 0x2d5c32541ad81da) (w 0x46409981350492 0x11c45882b3035a 0x26ca0d6c1cb01da 0x327421383998216))))))) (q (q (q (q (q (q (w 0x151c11481ad1552 0x3b402380910006 0x37f2048c1eb022a 0x3b40238221155e) (w 0x25d44fe41ad844e 0x88c08581ad0006 0x89c07680470442 0x318c14a8200835b)) (q (w 0x9d45448a4708fa 0x744549872683d7 0xacc325837900aa 0x46408a81eb1162) (w 0x3b409a813304a2 0xde62e28b7a8443 0x2a4c3b2815d12d1 0x11c67143a78b76))) (q (q (w 0x1cd21e9c0ed0753 0x144c5f58379074e 0x4d40d682210a22 0x9441138133025a) (w 0x11c16282c10232 0x7fc08a81af01da 0x2cc38a40918122 0x16ec5e0823d0eae)) (q (w 0x11a4289873c835b 0x1e9c2888d268443 0x1c6c5f5875d0166 0x122408c8133026a) (w 0xf0407680470f7a 0x8861108513022a 0xde62d8822d0581 0x13921e0c54d171d)))) (q (q (q (w 0x57424881bf0d2e 0xde407643f98b76 0x10ce099827e86f3 0x3b402382c50582) (w 0x11ee076854308a3 0x2e1c2348889170e 0x39d2266c0ed0b66 0x1645d8832f166a)) (q (w 0x346a08c01068a 0x13321a2c3610d22 0x3ec4af44eb8a7e 0x46403087a70e6e) (w 0x94420082c51246 0x14440c38093045e 0x15a41ce83c313a2 0x11a406580a30006))) (q (q (w 0x15f45a389ed08c2 0x3b40488115008e 0x13ac228822106c2 0x3b42a184cd0a0e) (w 0x1c7c12b85448127 0x1f0441688331056 0x3b42a180471a6a 0x39941fc422f89f2)) (q (w 0xa4c3ee87b70fb6 0x27442888187045e 0xde422b846108d2 0x24408a80ed008e) (w 0x141c27c822106c2 0x8be049801508f6 0x14946f880450e49 0x11e2022c0ed0a86))))) (q (q (q (q (w 0x1f0438f87611d92 0x17840c38045133a 0x6ec30b861d0da6 0x3b402385bb17d6) (w 0x541108361022a 0x1524049850709f2 0x3b411781f50396 0x5ec2c18a56808b)) (q (w 0xde622b89ed0906 0x1bc419780591765 0xde402287dd0fae 0x7d42a48293068a) (w 0x1424283822f0396 0x45407685bb09f2 0x24c11083610122 0xa4c4e985b2808b))) (q (q (w 0x2262049c0450122 0x16cc32984571c22 0x24c07680910526 0x11e41e94045808a) (w 0x187420085e105b2 0x11c2dd81bf0f4e 0x24e07681330232 0x1140f883d30589)) (q (w 0x7c4162422f81da 0x34a404942d981da 0x8bc16c80ed025a 0x4541108061008a) (w 0xd643b040938a22 0x10044e88bab0a96 0x232c00a823d1496 0x185c30c82030da6)))) (q (q (q (w 0x5745f581bf074e 0x9440c68119026a 0xb0416287650e16 0x1d5c2888c2d16da) (w 0x24c3aa87670526 0x8841b0804503e2 0x45407680470b76 0x194c13040458122)) (q (w 0x3b4160804504ea 0x2d3418b82428127 0x36ec51d852314ae 0x167c2ce849d0906) (w 0x8b422881eb13ce 0xb0422b89ed0b66 0x3842110c0ed058a 0xa4c110822f8ca6))) (q (q (w 0x114049809101da 0x3b4329872d035e 0x8ec72981168127 0x1c2400a80b30406) (w 0x1cd43968c9d1552 0x11c2dd82610e6e 0x1864465804501da 0x72c0dd861d0bc2)) (q (w 0x24c14981150b76 0x88607686530122 0x54422881e903b5 0x11411080ed02aa) (w 0x2941168aba8487 0x7bc0ed42d981da 0x4d40ed434581da 0x282416c8345058a)))))) (q (q (q (q (q (w 0x1140d780ed0486 0x34d40bf41db8442 0x10042d9850d11c2 0x1474213847d13fe) (w 0x72c0c48beb0b52 0xb0408c8135025a 0x11c64e82930586 0x8840228091022a)) (q (w 0x2460ed80ed04ea 0x4d46f482631a81 0x76c110804501da 0x2c5469241158122) (w 0x1146f488bf00c2 0x45404881db0442 0x11423f8092808b 0x61423f81f8808b))) (q (q (w 0x2dac10040918586 0x11a43a340939512 0x74408d8b56822b 0x2e1470483a082ff) (w 0x2441624185826a 0x2cb40768185035e 0x2441c280ec8123 0x88628b804483b7)) (q (w 0x115c14980cb0731 0x109c0e285190816 0x4d40d780470006 0x1140488b2d01da) (w 0x11c5dc89fe838b 0x644762424381da 0x9442d5891f074e 0x32842d0800b0906)))) (q (q (q (w 0x324461e829705ae 0x14645f58047145e 0x7141218203008a 0x4d4596822103b6) (w 0x54048811901da 0x6441d34263884e 0xd0c2d5825109ee 0x2c24185a112f6)) (q (w 0x17bc16b8af90636 0x2fac02383091596 0x146400a82430406 0x24c13184270c42) (w 0x76c1108045038a 0x24408c8135165a 0x76e0228b3f01da 0x98e1288bf91935))) (q (q (w 0xb040fc818912f5 0x16cc282850304c6 0x14645f581af01da 0x98c2d24189808a) (w 0x98e07685050b56 0xb042d4847f13b9 0x16bc2b6830b04a2 0x2cfc0c4847d04c6)) (q (w 0x5410181db0146 0x4b40d780470126 0x2cb411081c50486 0x11428c8beb0232) (w 0x1cd40768091026a 0x244076812d008e 0x24e23482608123 0xa6a0c4c50f0089))))) (q (q (q (q (w 0x16c20e2c6010c6e 0x6bc16c80938126 0x76e048818902aa 0x9fc052847f0581) (w 0x3b4023809103b6 0x2d0c07641db8312 0x2440ed815304c2 0x121a048c0450a1e)) (q (w 0x3b4099804114ce 0x3b20edc0450122 0x10c05142219806 0x7e40d58a5d0b66) (w 0x8840d780470396 0xacc09988f103b6 0x2194311864b00b2 0x2442a080ed143a))) (q (q (w 0x32740c480450a2e 0x52021c0ed0122 0x14541304045917a 0x10c12582c5025a) (w 0x1e02048c0ed0b76 0x7640ef80a5045a 0x10c125809103ce 0x79c04980ed0b76)) (q (w 0x16ec021824b0122 0xc6454d409181da 0x2962a18de88127 0x29433e84691715) (w 0x10c125809119f2 0x9920c4c0ed0b76 0x62421380031bd2 0x2442a181d919f2)))) (q (q (q (w 0x3b42dd80430496 0x24413781ea8313 0x13b469c41ab81da 0x624162812d0122) (w 0x3b42dd80430496 0x16ec02185a68313 0x8ac01881c883b7 0x112c45683bb01a6)) (q (w 0x6a424182dd160e 0x279c2d9859f0a16 0x6ac3a0845713da 0x624023890d03b2) (w 0x76c3298091193a 0x3b42dd80430496 0x2c1422b886a8063 0x39d42bf859f01a6))) (q (q (w 0x2824006800f09ea 0x11c0ed8031184a 0x37a464e818919f2 0x10c12580910a86) (w 0x19f2006c0ed0b76 0x37a4329800d1926 0x92c048854319f2 0x3607685bb0086)) (q (w 0x3e363859f1831 0x1d5c09689ed1ccd 0x3b4006890d0c12 0xc62dd80430496) (w 0x149c028856f09c9 0x103416f84ab1286 0x34440ac80ab0802 0x230c43d899b035a))))))))) (q (q (q (q (q (q (q (q (w 0x155c35d86b70c6a 0x124400780310ada 0x76c28f875d0eca 0x1da412881d9193a) (w 0x33343b380910a86 0x5430487570406 0x24343aa8c930356 0x342dd80430496)) (q (w 0x22fa007c0ed008e 0x150c67c80319bd2 0x10c1258091001a 0x3600780ed0b76) (w 0x92a007c4210f35 0x342dd80430a36 0x10e02b8eda801b 0xfa048c5670029))) (q (q (w 0x11c3e6403f86f6 0x52076c9a904f6 0x4ac1c0418996be 0x246a0d6c74d0357) (w 0xc140e4c7590996 0xab446e8dc283b3 0x79e64d82c283b7 0x7ae37f811f0fdd)) (q (w 0xa4a0fcc00d0879 0x47437142219c52 0x47c385422b8dce 0x25aa090c22b0242) (w 0x8ae09d813d0272 0x1f6a07fc00d01fd 0xd92121c7df1482 0x7bc706426194d6)))) (q (q (q (w 0x7a67328beb03d2 0x7be4a280591a4d 0x3a131c8cd1029 0x37a45a580030a06) (w 0xee400a400f84de 0x8962a6822484df 0x5213ac5650029 0x153424e429b9152)) (q (w 0xace2b18014855b 0xf1a111c54d0445 0x15d400a42d98a9a 0xc662bd80148617) (w 0x16621a1c00d0b29 0x342c94345801a 0xde61d8801486b3 0xf121c0c3b50029))) (q (q (w 0x15341e443858a9a 0xe861df80148733 0x14da1d3c5610029 0x3429943b1801a) (w 0xee60068534876b 0x5210cc2190029 0x86c00a421d843a 0xefe00685388437)) (q (w 0x190a1e2c00d0bf9 0x15344cb43c7801a 0xf4e006862e8793 0x1e421fcca490029) (w 0x38dc00a440b801a 0x11465458014887b 0x21d223dc54d1595 0x3443c447d801a))))) (q (q (q (q (w 0x133600685be893b 0x1b62275c00d0db5 0x3444f44ed801a 0x13d600688a089e3) (w 0x2bea27bca470029 0x2bb400a45058a9a 0x149e2a68af88a17 0x2d4a299ca710029)) (q (w 0x3436f45358a9a 0x14e600688fa8a6f 0x5206cc54d01b1 0x1534586453f975a) (w 0x151e60b80148a8b 0x522a4c00d10f9 0x15344674559913a 0x158600689508abf))) (q (q (w 0x522b1c00d17e5 0x341c00a4565923a 0x15a62a688768acf 0x17222b7ca0f0029) (w 0x15344e04575801a 0x15f669780148af7 0x522c0cd550029 0x245400a45839512)) (q (w 0x164e6cd80148b23 0x289a24bc4970029 0x347114595801a 0x167600689068b33) (w 0x13022d3c00d16cd 0x3453a44c1801a 0x16ee0068e5a8b57 0x222a2dfce6f0029)))) (q (q (q (w 0xcdc00a45c1801a 0x17162a68d98866f 0x260a2e4c00d12c9 0x344ac45eb801a) (w 0x17de32e80148bdf 0x29ca2fec54d1191 0x153444646018a9a 0x8462a682108c2b)) (q (w 0x52034c0690029 0x280400a40cb8196 0x137e00684de8c2f 0x52224c4490029) (w 0x3431f461993c6 0x187e6e680148c3b 0x11da039c0730029 0x15345784477801a))) (q (q (w 0x18960068b9e8c47 0x1a7a317c54d136d 0x153458246338a9a 0x18fe2a68a568c6f) (w 0xa920cac00d0329 0x153418442a5801a 0x190e6dc80148613 0x52325cb290029)) (q (w 0x3420a464d925a 0x19662a68b9a882b 0x231a32eca4f0029 0x340794661801a) (w 0x199600686e081e7 0x6e2333c00d1145 0x153405341b98a9a 0x19ce2a68ad0814f)))))) (q (q (q (q (q (w 0x2b0a1f3c54d07cd 0x15341aa467d801a 0x19a6006866886ab 0x1e2344ca170029) (w 0x15341c84079801a 0x1a462a68bd48723 0x5234bca590029 0x34298469f9362)) (q (w 0xe362a6838c8a63 0x52352cb470029 0x342fa40818102 0x1abe00688de8beb) (w 0x60a29ec00d0a79 0x250400a4183801a 0x96e12d80148d6f 0x25b20eec54d03b9))) (q (q (w 0x38c00a46b9801a 0x1ee006807a81c7 0x18c2016c00d0059 0x340474631801a) (w 0x1534006806c811f 0xfb62a683ec80db 0x52078c54d01e1 0x26c00a46bb93ca)) (q (w 0x1b2e0068b888137 0x52085c54d0215 0x3424d420f841e 0x108e21180148937) (w 0x1572187c00d061d 0x34127455d8a9a 0xaf600682bc849f 0x522b9c5730029)))) (q (q (q (w 0xc7c00a44b5896a 0x8061008014863f 0x23a2302c00d0c09 0x153414c46d18a9a) (w 0x3600680368533 0x322200ac5790029 0x37fc379403790aa 0x11ae2358dc28a9b)) (q (w 0x63a2bcccd105b1 0xa8c088403d807a 0x1fbc70d87ea831f 0x13d42488d8e8547) (w 0xac440888130dab 0x1f742a487da8db3 0x1d9c4a68c608db7 0x4cc04946dd8eca))) (q (q (w 0x1b8625e8cbc8dbf 0xc4e1d883130771 0x1eda375c8e509e9 0x1bb63ee87db1c9e) (w 0x1be63dc820307cd 0x36f2382ce4f0f71 0x1c143f847118d7a 0x80c1e947058fde)) (q (w 0x9ec67c8d008e3b 0x1cc6001827a8e53 0x195c399c52113e5 0x10dc5738755078a) (w 0x1cc41f0473f8e6a 0x1bbc08d873f07c3 0x109c21b8ae71a7a 0x1cc638987350eaa))))) (q (q (q (q (w 0x2dcc1ce844b0f81 0xf84278866f0a5a 0x1d5420880a31a7a 0x1cc43e6871308d2) (w 0x3bc024473f8e6a 0x122409687b904f6 0x1f34234841113be 0x1cc639a873f0e62)) (q (w 0xdd432f84d70f81 0x17ec4be87c70cae 0x15040f189f509e2 0x1cc444b812714ce) (w 0x17ee39a875508d2 0x1cc65b9866b09d5 0x191e39a87a50c8d 0x30fa13ac39d04e9))) (q (q (w 0x315420f85fb01c6 0x1ccc1e2473f8256 0x1cce1b082b10c8e 0x1cca3a5c9d91ae9) (w 0x1cce39f87550802 0x1d4e0968ca71715 0x11b423383831951 0x1e721c1c12d0ea6)) (q (w 0x1bbc32385210bde 0x1ccc1c187b901de 0x143c3e444678e7e 0x1f343dc80ef0716) (w 0xa021c5c79d0f8a 0x146c1c5812d15ea 0x104439f82db087e 0x28c32b8e908503)))) (q (q (q (w 0x191c212875507c2 0xb6e20887bd0e7e 0x191c3aa83e111fd 0x28c17384110146) (w 0x1c4c16d828102f6 0x1ef428b87c508d2 0x15c3aa428188ce 0x119c3de828105b7)) (q (w 0x2722140c73f0dde 0xe2e2fd817b04de 0xe2c0518a371539 0x1d5422c87cd0e26) (w 0x1ebc096827a8717 0x1e721c5c38b087f 0x4b428a87b9005a 0xdd41bd84890f92))) (q (q (w 0x197c200898718ee 0x1f0c14084f1078a 0x1cfc37787bb0ee2 0x1f0421f84670f7a) (w 0x1bbc1c586470eaa 0x1cfc37782db0e7e 0xec2140c4670f7a 0x74c23e86a7134a)) (q (w 0x120c37787b906ea 0x1f24234841f1716 0x1f0216dc5fb087e 0xd9c1718a4313f6) (w 0x2c4056865f06ca 0xf2c1e284f10802 0x314c1ba87bd0cae 0x1f0c2348483134e))))))) (q (q (q (q (q (q (w 0x10fc3aa86470ee2 0x17ec09387130e7e 0x17ec63d82db0f8a 0x120c1ba85de815b) (w 0x2e7403e84010aba 0x1d54323873f0dde 0x17843de80ad0bf6 0xb6e21f84f10cbe)) (q (w 0x1a040ab8cb70ab5 0x20c0108443151a 0x250c07d84d706ca 0x1dc43778657173a) (w 0x17843de86470f76 0x13ac35a84f10cbe 0x1cfc3de86ef06f6 0x1d543e082db0f92))) (q (q (w 0x55e05684a7087e 0x55c22c85fb0905 0x195c555836485b7 0x197c22c87bd0eaa) (w 0x17ec21f84f1083e 0x55e16d837502ae 0x2b60ab851d0159 0x55e09684850bb9)) (q (w 0xb6e05684690b05 0x119a1c5c4590195 0x282a1e5c2db1b7e 0x194c4e785b30a06) (w 0x119e234812d1716 0x121c244890f0501 0x16aa140c2db08d2 0xfac14081270802)))) (q (q (q (w 0x1bbc3de843f0c8e 0xa063aa83cb0e7e 0x1d543db869f1671 0xa0405180ad08d2) (w 0xb6e54289f48503 0x13d2140ce250501 0x142467243cb90f6 0xe5e1cb8a24887f)) (q (w 0x248424584110939 0x24cc0c784690e9a 0x14242d985af0ada 0xdc44bb44858232) (w 0xdc624281191266 0x4646c389211709 0x142434c437186e2 0x157602a859c890b))) (q (q (w 0x32c25d8cc10145 0x8c428983971032 0x17766c487ee872f 0x5440aa8433178d) (w 0x10ce11889330a86 0x1a066ac8bc10ead 0x1af434a82331b79 0x37da119c1490bb6)) (q (w 0xb840ae8b7f02ba 0x1a1c11885250a2a 0x155c09e818f09d6 0x1ad428485af0ada) (w 0x1a56219818f09d6 0x324234cc5131025 0x1ddc267859b061a 0x1ae40c880a30b2a))))) (q (q (q (q (w 0x57434c8361052a 0x18242b6857f05c2 0x124410a882d0b5e 0x63c28482310d2a) (w 0x10fc28785870866 0x1d1421984850e72 0x5da186c4850ad2 0x14242d7856d0a1e)) (q (w 0x80c27586b50e8a 0x10cc0c78485061a 0x17bc38341778a22 0x1a1c3fb8845072e) (w 0x152a186c18f09d6 0xc341ac84bb08fe 0xdc421f84eb10d2 0x1454170856d031e))) (q (q (w 0xf944e888dd0a22 0x142427b85b30b5e 0x63e219823102ee 0x1de43f580fb0389) (w 0x63c1828dd90fda 0x10cc242843f0462 0x5de284817709ee 0x8e20c7c0471a05)) (q (w 0x38420e2c23b1b02 0xb8622b893f0006 0x11941708c3f1951 0x11a408c895708c2) (w 0x12e2170c4690e5a 0x1a042af8159055a 0x133412882770c6a 0xe3407a80650006)))) (q (q (q (w 0x9419083170646 0x24cc46e8a0b030e 0x1184170811902aa 0x191c4d4845708ca) (w 0x120207acaa5008e 0xe3400182c304da 0x119422b82f9004a 0x2a9417081190082)) (q (w 0xb82012c8dd01ea 0x1fba012c0250556 0xdc4a184a90c5e 0x7e42f1865f0976) (w 0x359408884cd09e2 0x1bcc1bd87a10a4a 0x10646184f4806f 0x14fc2f880950b01))) (q (q (w 0x446140873481eb 0x250a0fcccaf0d3d 0x32ec378426d85be 0xaae2cf83c884ef) (w 0xa92161c2b91a21 0xdd41da42a58156 0x34606880f085c3 0x1572078c40f0211)) (q (w 0x4ac07242f983a2 0x34c06b811681cb 0xd84158846b1886 0x25c01580510156) (w 0x2a940c38956861b 0x61c08b872c830f 0x2ac22a8459061a 0x11341b082b100a2)))))) (q (q (q (q (q (w 0x31c00981fa830f 0x49c46b40c78c76 0x1cb41fb80c71872 0xd8415884eb0cd6) (w 0x1d7c04b839d0156 0x18641088398818f 0xfdc20880c68423 0xd8415884eb0cd6)) (q (w 0x31e055839d0ebe 0x1a243ab862b0905 0x1ea44dc80cd0c32 0xdca186c0c707fe) (w 0x13c419e85e1030e 0xac44dc830d08f6 0x1ea431d840306c2 0x61e04b80c707fe))) (q (q (w 0xc361288ab90d35 0x1d641b082b10329 0x484274830d008e 0xf644d384830712) (w 0x11c3ac818707b6 0x31c1ff87a9019a 0x223c1b940c7812e 0x28fc447418780c6)) (q (w 0x4741e2430d86e6 0x14403188d10e1e 0x2ac1b082b1061a 0xffc3d48047012e) (w 0xac41e2430d819a 0x4645f0435986c2 0x31c1ff80ab06b2 0x2ac1ac437180a2)))) (q (q (q (w 0x2a921acc051018e 0x11c1ac81190206 0xf641ee80c7061a 0x944260410386e2) (w 0x11c46880111c02 0x2d8c0c8804e86b3 0x13e09087a906b2 0x293412384b71909)) (q (w 0x1c1c2d28d150b52 0x94402786e304b2 0xac409081950a3a 0x31c04b80ab06c2) (w 0x11c6b280cd07fe 0xdc602a83c4809f 0xe3638b86f30236 0xdcc290824b009e))) (q (q (w 0xac418681030a26 0x31c02380ab06c2 0xac41c6404f819a 0xa5473e4103808e) (w 0x134081812106e2 0x14841258359067a 0x25c05583610562 0x3341ff87a9018e)) (q (w 0x18c4476404d809e 0x47429085130496 0xd8415888d10e1e 0x1ea40638047012e) (w 0x40e12880cd07fe 0x159429a83910bc9 0xc3628e84990a26 0x1dc0c585890505))))) (q (q (q (q (w 0xc341b6850d1ace 0x11c290851306d6 0xcfc19e833500c6 0x1f7c31887ce80c7) (w 0xffc04b80628317 0x40c0268241019a 0xe4451e4063809e 0x107c708410388f6)) (q (w 0xcf408186190507 0x13c1ff80c7012e 0x1ea40318e01009a 0x18c2026c09707fe) (w 0x324700867b04a2 0xce4241404f812e 0x10441f1838900c7 0xf14275866b07ee))) (q (q (w 0x4c014802b053e 0x144c125804f01aa 0x2ac1b082b10a42 0x25c01380c7073a) (w 0xe24241404f809a 0xac427885e115b2 0xd84158824b06c2 0x2ac06a80290a42)) (q (w 0x25c6088b17018e 0x99206ac04d009e 0x5340a787890ade 0x354064814b028e) (w 0x13c1e1839907b6 0x13e02680c7012e 0x107c1c48a7b162d 0x35604b893f0242)))) (q (q (q (w 0x35406485410021 0x25c013804f023e 0x4602680c7008e 0x46406b845903c5) (w 0x11c5bc816a804f 0x9c60883c307ba 0x304474d80c6804f 0x4410883c307ba)) (q (w 0x92a027c097009a 0xd841588521001a 0xe045e7833d030e 0x31c61c80270156) (w 0x13c19e804d012e 0x2f4c1c240278022 0x44027833d004e 0x13c2008c04d012e))) (q (q (w 0xd8415880278aee 0xa7c16f839d009b 0x100c04b80ab0422 0x134460404f8022) (w 0xcc02782df073a 0x2ac04b80110806 0x7842a681948023 0xe241ba83a300aa)) (q (w 0xac423e86a7070e 0xdac5d2404d86c2 0x111c1998df8809f 0xcc037804f06e6) (w 0x4404b80db0056 0x30444d083c28067 0x1792019c033012e 0x26e4031404f8616)))))))) (q (q (q (q (q (q (w 0x1b3c1a34063875e 0x28fc4dc406f86e6 0x1aa031c06300de 0x18c01580d30652) (w 0xffc00880970a42 0xae28c80330806 0x138c24583d91371 0x1341e240638266)) (q (w 0xac412581d90a3a 0x1361c3838906c2 0x1da43ac83050c61 0x121c08c804c80d7) (w 0x762026c9b907b2 0x49c1b082b1001a 0x122c28981190262 0xac412580ab009a))) (q (q (w 0x14069806306c2 0xffc04b80110056 0x3a4069404d8066 0xac04b8011000a) (w 0x1bc16c806880df 0x34c245848307b2 0x25c008802b000a 0x1a6026803307fe)) (q (w 0xf6405380e7090d 0x1a44dc83af06f2 0x34c01983ff009a 0x25c008802b000a) (w 0x94412340058a42 0xae16c80ca8023 0x2312019c4d11175 0x7bc5d0404d84e6)))) (q (q (q (w 0x2752034c595099a 0x2dc26c406f825a 0xf340458216814f 0x1741738661004e) (w 0xe74022408b878a 0xf4c33781ff07ee 0xd9a063c0b709e2 0x343425b40c984c2)) (q (w 0x652069c15504be 0x64c07940d5846a 0xa8416882cd1276 0x3ec3fe40db8fa2) (w 0x1417d40e78eb6 0x2a5c3ad40e994ca 0xb3416583270cbe 0xb2c0208a968207))) (q (q (w 0xf2c258414b859a 0x57416582d1029b 0xabc0ae814c829f 0x144440085150f46) (w 0x17420a6c2d10596 0x52c3ad41878f6a 0x53c400414b855e 0xabc0a587f90a3a)) (q (w 0x53e290814b8f46 0x26120f0c4570d3d 0x12ac1b185290a36 0x13d434388c31336) (w 0xb4416682cb09d6 0x53440288010296 0x5364d4814f0ff2 0xb2c1b183750cf1))))) (q (q (q (q (w 0x147c0a6414f859a 0xa1406d414b8296 0x53430c87d0829b 0x200c0a6c14b0f76) (w 0x18643dd41e38a2e 0x147c0f141ef8296 0x150412c871883c7 0xdec20886f5068a)) (q (w 0x14843fc814f06c6 0x1a2c42f865f0d8a 0xb341658a41097a 0x201402387e505a2) (w 0x53e0a587bb0a2a 0x115c1fc84f91309 0x1bd453d873a8423 0x197c1b1837506f6))) (q (q (w 0x14843fc82110d3a 0xb34165814f1012 0x78c4008515100a 0xf2c520414f8a36) (w 0x20040f982d10596 0x1e8c0a587bb008e 0x85e22b85828423 0x78c0a782111012)) (q (w 0x78c287880483c7 0x200c0a7814c83c7 0x7bc3e880e703c6 0x40e023810281cf) (w 0x2c920a6c14b0f76 0xb2c013414f93d6 0x107c37a41e3859e 0x10443f285ef0e76)))) (q (q (q (w 0x7cc278866f07ea 0xb3c0a587bb008e 0x216c38c41ef8596 0x7bc2c780df1012) (w 0x1584337856d07ea 0xb4416581e309e2 0x11c0f980e7059e 0x172206fc14b0f76)) (q (w 0x1c6412c86310c5a 0x104421384291012 0x1fe406f87fb01d2 0x1f94169877d029a) (w 0x52c3dd804703e6 0x144414c40df894e 0x145c40180db02e6 0x39c0a587bb0b0e))) (q (q (w 0xdd4020836281b7 0xb2c58a8b850ff2 0x36c4048119059a 0x52c3dd804703e6) (w 0x1682020c7a301be 0x20145208809084e 0x1a1c42b84bb0a26 0xb2c2b084eb0ada)) (q (w 0x11c0f982cf05a2 0x1e8c020880101ce 0x1e8a06dc14b0f76 0x1fe40a587bb0206) (w 0x168440440db81b6 0x215c208858b0976 0x19bc2b6868707ea 0xb2c278856109d6)))))) (q (q (q (q (w 0x11c0f982cf05a2 0x2004073814b0f76 0x36c3fd87a30082 0x13ac3438ce88083) (w 0x1df43ff82d10596 0x1040d7814b0002 0x1eec023880104f6 0x147c02040018296)) (q (w 0x1f41cd40018002 0x150446c82db0912 0x3352020c46913b2 0x36e0838109024e) (w 0x2206fc0cb0b05 0x47c0ca400990e2 0x264c2d940e783a6 0x40e22c848c81d3))) (q (q (w 0x1d62083cc3f0905 0x48438b86f30236 0x52e4fb817a8213 0x53640a845b0c61) (w 0x4e406a87c3054d 0x13342d38061037a 0x78e00084f511ca 0x53431881cf060a)) (q (w 0x17c2e341ef856a 0x46d5405f8002 0xa1c14787de83e7 0x174c02f81bf0322) (w 0x8f411c81ff010a 0x1e4c3e48ad7077a 0x232c0a681ef1072 0xad427a88e509d6)))) (q (q (w 0x174c6d5806a80bf 0x2b5c27588cb047a 0xef43e487931072 0x53628e8001056a) (w 0x7be0008d31022d 0x2462108c3ad1561 0x77c1104235808e 0x2adc64982c11412)) (w 0x1ca2110c2350ede 0x66450486d1045a 0x8843b78047052a 0x8863368235156e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,14362878139),(2,14161666199),(4,9187320822455069933703),(6,47153419906512783732367382),(7,1121528261564129461),(8,100617260679225),(9,136903090692231),(10,1121515066619011186),(11,85772108505145),(18,121506504794145),(19,391858252256100374),(20,963884132261617799),(21,66801195282514881545879698),(22,2028404388097684889281752218198033),(23,16712081522),(24,9187559541272330174494),(25,9187564034427402395801),(26,8782530966338704681682979587874833),(27,32902287549173878381097234703038545934),(28,927847086555775009),(29,117576890899117513933864966),(30,70124486732194071538966663),(31,34155954825249060334985233),(32,10738704537),(33,100949475365900790123454481),(34,136903291977842),(35,1581239),(36,8117112376369988747320),(37,7600743172038122463310),(38,1085473624411078809),(39,9187559539076259971186),(41,7890565457472423925014783756255249),(47,5030631862445306753761286249898016),(49,972893531881873561),(50,14362001441),(51,968389382498607239),(52,569514684466248475120794722346),(53,614090802119094907625112076318),(54,579425459663488706752232800306),(55,118761014698141),(57,69823546729544850863652978),(58,1932092624492707862),(60,34155954825249060804501518),(61,299615645498780756036223762457),(62,16174522521),(64,106115422748786),(69,155185874952025959905368638676399080857622),(70,93694961032858202682998803),(71,156547669297411121435583051938136097832974),(72,134155586650226),(73,83566574952471),(77,968391028141899890),(79,990909026748571795),(80,490950640211206178),(81,14362787926),(82,136904902713525),(83,93696215524046854884212761),(84,534854175943384603354314457224),(86,100066095161398),(99,616528597196997198060324315161),(100,55497297290311987246705503494408912910),(101,995415378846400626),(104,7932937721842857205875),(105,1121499123834855559),(106,19647332212727234475327511),(107,113811735674913),(108,9187460451637516640371),(109,1103502867065708690),(111,1121516168412774514),(112,16174997664),(113,14295474290),(114,120411020042385),(115,4169256928722756558865),(116,15839486152),(117,8043600154838469697559),(118,16643981375),(119,1116998272919207993),(120,8117522271563762868376),(121,481939041164967978),(122,8338914727845095194738),(126,14942272563558670942214),(127,14955579717830297036265930266677338129),(128,8855256894083166822423),(129,986407079609893021),(131,120960776306833),(132,105563317993505),(133,950359589014364275),(136,1490998),(137,846816881224440323224990384150),(138,15705284714),(139,10551816850933027094542),(144,83572547919905),(145,10537345169),(148,127005874454574),(160,16711393425),(161,842269349062525062),(162,98416089710726),(163,124804368777350),(164,26911473698),(165,990911229463109777),(166,5030631855493097532009656520925216),(167,129205167120518),(171,136903090774173),(176,1324087980348203014),(177,1324114368627269638),(178,1324114369164140550),(181,12886179873),(183,1121528264047124661),(184,9150422813657874776121),(185,12550856877),(186,1053962164874338334),(187,16174653495),(188,1035923583082487942),(189,14564384972),(190,869290946961055897),(191,34153888587224431340994577),(192,136905372663886),(193,4464634531777159290905),(194,16711688337),(195,6125550174724662433780809840582690),(196,102815746908274),(197,594269254158792084638411382816),(199,126456790040639),(202,292768064398032928),(203,163834346553387),(209,86441110967249853105750033),(210,1053937981860438154),(211,117279012911869340834086950),(213,1286289),(214,16644186232),(220,7505070978810781986962331767668786),(224,131957033328807),(226,767611684168092490685460398126),(228,8855301925677635469342),(234,4132521059414798778384),(235,4132521067661337313296),(236,74962256118053583093760030),(237,132501889818769),(238,846820508149536170096906715158),(240,14698602610),(241,450634052983171788140053790751),(242,106115221545105),(243,1121502421631369246),(244,62266800964111097982738447),(245,8486367044206531452959),(246,9187564034977695195214),(247,8215084018686747763401709110681622),(249,1751930493898842135),(251,594274090083935937877033230478),(252,986406528108871734),(253,1116976276444995614),(254,8634112159971199967296),(256,1121515067424587890),(259,123324084731801904668434451),(260,136904634409167),(261,513446645296685062),(263,14027448434),(264,917567),(266,8634112156672665083962),(267,16711901298),(268,102816619585650),(269,100617327632498),(270,102816350888050),(271,950361788171845811),(272,12952952895),(273,819754100241612915),(274,837768498751094899),(277,247723820377620494),(279,1053962172525658143),(281,503677388429974213412066381604505143140386),(289,886437612163849164542370693178),(290,9150566894760553275417),(292,6899902022266128687127),(293,11677450286),(295,34155991682703462462791694),(301,1017931725836279922),(302,12416393279),(305,8855364976076176875535),(307,864790096045736000),(310,12323321319691535917070),(311,120410953375858),(312,1121498023584948377),(314,134155586125907),(315,7121280978200583159824),(317,1572927),(318,1116998273120780440),(320,12215099446),(321,981903478506004511),(331,8486475169637500330190),(333,842271545871089778),(334,6711361570),(335,14362820694),(337,7342801794834034060705374474338346),(338,1072111384775679615552410804238),(339,71946493676246668789299004826024402958),(340,8080646800015084404883),(341,1103501218133999731),(342,15705333875),(344,639039),(345,124808731189362),(350,2332747007691072294873394737102882),(351,14497218760),(353,93695994064037129299959830),(356,9150684070826116391064),(362,136903627767968),(364,981901281160478835),(368,1657439569421631592),(370,58337533795945429102493754),(372,8634112154473641828406),(375,30226318681666765529038854),(376,91277847448039477437923375),(379,74960485185570012660121622),(380,4169428061659701960721),(383,14429650968),(384,1040449725516931207),(385,132503365599286),(386,1116998272918429726),(388,569518312498392242719450267763),(389,16712114290),(391,282282369328673183423078383650),(393,111225603132089712731619362),(394,120960172171409),(396,16443416690),(399,995413729176305778),(402,6641602578039987363855),(403,28724166703),(406,9150449853955188408377),(408,1783483732595408971),(411,71032878391039900127920242),(416,15772360919),(417,1693419988130136120),(418,1693419987324829752),(421,1504253408134668358),(423,130305953980587),(424,14429692049),(426,70730646814484620961529886),(427,1040450825363849240),(431,1053957225595887754),(434,1504246261309063182),(435,1504246261309030414),(436,1504245711217672206),(439,8486488680436113793171),(446,9187559539076528529615),(448,120410819158130),(449,118211393101981),(453,995413728974577778),(455,103371644007166285533864018),(456,1103501769634365555),(457,827014676889565655717609332750),(464,120410684416114),(467,134704335839346),(468,12953329718),(469,886401642377635721902182293551),(472,1657386792527724592),(474,1657386792527921232),(476,1657386792527921200),(478,9150666030035837517881),(479,1657386792259289136),(480,136355281010803),(482,279240771163570190),(483,19647110820264355939139598),(484,1117027412326383731),(488,1837534626181881928),(489,279253966913945622),(490,1932087675817869326),(495,9187514494833112236232),(496,1753151),(499,70730646814484620961644594),(500,1080943082922696719),(502,1666451723256750181),(505,981890281547448353),(507,1540279456911474710),(509,1540278906820018198),(510,120960105144491),(512,117659959230487),(515,8043645166094993940544),(517,4464503913093844582425),(522,292764765258981393),(526,64986847178257875573334160),(527,14496800913),(528,136903762043084),(529,986406525491798130),(534,119311441690777),(538,132505849299097),(540,990905730965176473),(542,1745010),(546,1558296054712647754),(548,990912328974811250),(551,6774919088359793276237139554197518),(552,1121516718168580210),(557,9150512907648506642489),(558,16175030477),(561,1121517817142968477),(563,1116998822675251357),(565,14698094737),(566,14832697501),(567,1085487921149665484),(568,12322906976431257542726),(569,702640711069343775),(570,86441406191725022686732313),(571,4422075381112613282722858831962134),(572,86441110935733452277014553),(573,8043753311868605218931),(574,3383358),(585,513468638348206114),(586,1121525514999611506),(587,1121525515335155826),(588,15705358563),(589,2287662008308016078873),(590,544999332492329016),(602,136904701575282),(603,1121499123901980838),(608,2398328957001978265617),(609,136903090479249),(610,1621361844068098120),(611,8117112375820232933401),(613,1080943079768596510),(614,3539006),(619,12322906976431257542670),(621,91277847339953085911261201),(623,463901001343385614),(627,990906830879457437),(628,1080969473349263390),(629,3440702),(630,3407934),(632,3506238),(634,3473470),(635,16712040562),(638,5608458752491461664792),(639,213312772874316),(642,8523377665534265466995),(645,1121516718302879858),(659,981902930294153331),(662,12618117929806504124441),(663,1080977167783157775),(664,59489078611643519304379446552884011050),(665,9003029041347177382002),(667,34760417753075723381891134),(668,3383355),(670,13577312604387052888081),(672,1253521),(673,16712081601),(674,6863013045421294633075),(675,75263971167721363864731762),(676,4243233078742872473638),(678,9150449851753615007760),(684,12550561906),(688,522480785270915134),(689,13577312602188029493265),(690,136904365719666),(691,1099002568590942322),(693,12618036865563303231567),(696,1080969473349779489),(697,8892366592403075424370),(698,36573843357957120254591001),(700,72543592907666668718784627),(701,9150666053125447975027),(702,136904768422002),(705,16711909490),(706,1121528812863414441),(712,136903694680178),(713,8338910223695174844530),(714,279249568330498086),(715,8892195420977785741343),(716,206716307021912),(718,463901001410535438),(721,8855473096552094556231),(723,355810211233259542),(725,2914864804417272725521),(726,2398355985198490247190),(730,1117022464725639347),(732,118760746262673),(733,931005871798895159290219675704),(734,1121514516997619865),(735,131957100290162),(736,4169432578454475628561),(737,4464621029226359275576),(738,132504104575091),(739,1751936541212688390),(740,544992735422562360),(741,1769950939722170374),(742,3416435),(743,1787965338231652358),(744,11142297321521979711530),(745,26039058466),(746,4206308040657774854162),(747,1823994135250616326),(748,1842008533760098310),(749,27448344610),(750,886434588446978270551398080559),(751,55501070128021961757398629006233034769),(752,3514655),(753,3547439),(754,9187577558973267247304),(755,869290946692645017),(756,118210386133016),(757,7600761145750876053526),(758,916146359718112981084990226462),(759,292764765259038737),(760,1017933926738837618),(761,3547417),(762,64684246648839161850224670),(763,1017933924591100018),(765,119309226369078),(766,7785363769252576936051),(767,26374602786),(768,569518312461471699435135221875),(769,916111901088998416896095567906),(770,66499000275189672247255095),(771,27112800290),(772,12550791341),(773,3763586180688917053446),(776,20066369570),(778,1116998822540845171),(779,102816082346098),(780,12550856818),(781,8006823787224095662222),(782,594269252609454745176567570470),(783,136904969658482),(784,1121528264047395029),(785,963886882651332723),(786,911160140858051893006644412450),(787,13577853039091116417041),(788,14508844000472858901004302),(791,1044962120431878259),(792,4169256928722756689952),(793,70730241085226080816947315),(794,3547447),(795,70730241085243671257890931),(796,14698537099),(799,70730241085246973819846771),(800,1116992773615525945),(801,9187496482084272898162),(802,3547457),(803,12214255649),(804,247613398103517356855681761286),(805,136904365981810),(806,136904768684146),(807,15052993570294320398402),(808,10551929453568162258958),(809,15705055389),(810,118207567044679),(811,7600878292668978028559),(812,1103481976277581939),(813,1035927976699158551),(814,12550840434),(815,3514703),(816,3800425643785434152982),(817,9150512881256066441231),(818,3984978655114472964138),(819,32342566113845914806902846),(820,522480784197009458),(821,3449175),(823,3514711),(825,7505070978810781986970028349177906),(826,1504317179809054734),(827,3514715),(829,1080944184179867760),(830,111230030490276790905733150),(831,34155069282441684479819793),(833,30225580672271335293075471),(834,986407080079843475),(835,3449191),(839,279805883901577742343670726688),(840,986405979695497331),(841,8194979881215310306588647251050566),(843,1121515066552057970),(844,132506855489614),(845,1116976274834137118),(847,120960977657970),(848,24227119138),(850,14765432946),(853,4464621029225822404656),(854,96718234826095207838384153),(855,299615645461887276137289482254),(856,931042139757982528365619109953),(857,8523238036351483216022),(858,3449203),(859,136903694557298),(861,986407080079573106),(865,16175014097),(867,16711885004),(868,122408203798455938494070850),(869,13577312604387119996975),(870,86441406191734919298015257),(872,9150666053125783519347),(873,3416427),(874,4243237584543737692202),(875,12953321521),(876,70730646877534465519370282),(877,579425458482892557694504747046),(878,896339319089083022074815307806),(879,869283242459783191),(880,108203325485551235583762470),(885,2482238),(886,7261682063565781206096727329161263),(892,579425458704555253046377447483),(898,7261682063566002567025611843829807),(904,14759061656808184365106),(910,4243030392569445408790),(920,4243161012903638188054),(933,74962440711614355907805336),(936,16376201325),(953,819754099772031039),(957,7084387452663326171179),(975,16376488141),(991,972895730502393991),(1002,136899936362641),(1065,886401642377635721902182555727),(1068,14832836817),(1069,136905573720217),(1070,11142342353119804121105),(1072,1035947773545725983),(1073,126458468450406),(1075,2941215),(1076,3449209),(1081,13872496542763753201752),(1085,3481959),(1087,990912328974868625),(1088,4464634545523806371902),(1089,222853085791537283609869303823),(1091,1053962723153895571),(1095,116562259992721),(1097,3547423),(1100,119857236893726),(1101,11806425149669892284448),(1106,11142315338119512449038),(1107,91282533294896190184472590),(1109,11437526296992653131814),(1110,118211527385238),(1111,106114953076896),(1116,14765744288),(1119,98967590600734),(1121,3481935),(1125,3449143),(1128,864771402066083904),(1129,837749804301860922),(1130,120411020452000),(1131,14497210528),(1132,13892845721),(1133,3189387696257965523102082052906634163328851990),(1134,1810632),(1137,1794208),(1138,3481903),(1143,954878032853188672),(1146,3383607),(1147,3408064),(1150,2332702436106670082195404007612430),(1151,217903743633626957657296543758),(1153,886440030384621480387759759390),(1154,8486344547653704138899),(1157,1035941169831927838),(1158,106114617548960),(1160,1040432131183337622),(1163,105563922047040),(1164,12215238719),(1167,1794258),(1170,136905372303390),(1172,136905372663992),(1173,11142342363015744405542),(1179,708148856186404542789261197343),(1183,105563586494497),(1185,12322933991431280402446),(1186,8486322008206566809616),(1187,13208413754460270542886),(1188,69520835551190734189486122),(1189,12550791307),(1190,1053905541636317214),(1193,3481969),(1194,9150269686871960772624),(1195,85772108693537),(1197,12550856851),(1198,14698545312),(1199,8486484158686758821927),(1200,1116998822540869784),(1203,12550873269),(1207,1859759),(1208,450396248902615046),(1209,91277847263391892178780174),(1213,136904768585912),(1215,14161502355),(1216,13208332681418425950255),(1223,1802357),(1224,864791192133902366),(1225,14832853192),(1228,14698561693),(1229,3481963),(1231,16616952421097869411162021853980262431),(1236,516151),(1237,1080959577744744497),(1238,1080943079768596527),(1239,83568722632727),(1241,7969961829223347151000),(1244,14228791503),(1245,118211393167510),(1246,8486326530506415587462),(1247,106115221422129),(1249,12482723874),(1253,972895731106570400),(1258,14497194144),(1259,14765236377),(1260,14765596832),(1264,136902151110825),(1269,15772115083),(1270,1999067),(1272,118211594494102),(1274,13959930009),(1275,120960037953681),(1277,2028466290842674116885172300431366),(1278,136903627784342),(1282,106114885968032),(1284,134156526633132),(1286,118210788794518),(1288,1974477),(1289,544971292731113504),(1290,131956228186224),(1292,15503015966),(1294,13893116057),(1295,72544183090809514660061227),(1296,2398324455051618361358),(1297,1999048),(1300,118761685926023),(1302,132505916383377),(1303,8486475169637500305608),(1304,9187577558973267239112),(1305,136903963369680),(1308,15772319944),(1309,15906570445),(1312,13208413754460270772294),(1313,14698602709),(1314,116010826260627),(1318,1080992019110232231),(1320,130306826453197),(1321,222108462825515),(1322,11437373169657520209951),(1325,129207382008015),(1327,9150548945242827260056),(1328,16376496328),(1329,2028456387322359838346025126608914),(1334,450396249506594822),(1335,98968060395688),(1339,8486186851289478258711),(1340,8043600130098720235574),(1341,120410483171473),(1342,13758603409),(1343,4464621008333423632416),(1347,9187518983037966016681),(1352,968374537145409671),(1354,1666466560019808338),(1355,12322780866295170981919),(1356,931005871798913197877985361976),(1359,200118633341009),(1360,1072128616654514500039738646542),(1361,544759810438699652340968259606),(1362,105563586428961),(1363,10551830369978246414353),(1365,14765744203),(1371,15772115119),(1374,91282754745906969293742122),(1376,1630361895557636170),(1378,5801279235974610861471135504269343),(1379,109412029912708484048838735),(1383,132504104468625),(1386,972895730301067417),(1387,8855473083357954695207),(1389,14765711520),(1390,14698561611),(1391,708167596529302768272017711126),(1392,6862837357200896417807),(1395,136902620717201),(1397,14832844986),(1399,102816619495563),(1401,15772115117),(1406,1666466566462398514),(1409,103367400792108542871592982),(1412,579421831926763132888407343166),(1413,134156593627341),(1415,120960977551443),(1416,12618090908207934595091),(1417,1666452816124461138),(1418,16711803040),(1421,12214476863),(1422,616564265785070719723181252782),(1424,1765467132109578246),(1426,102816619249798),(1427,54979474079787),(1429,131956093894768),(1431,1121523865061089449),(1435,13651113095330338922539),(1440,981886985562406943),(1444,132504104591520),(1445,16712040629),(1448,13892788369),(1450,16711393433),(1453,869297543158374545),(1454,120960171901073),(1456,106115020095641),(1462,106114684625049),(1464,1080994218401956027),(1465,12618090910408166268950),(1474,16711811232),(1477,120960776151197),(1480,119859720757307),(1481,15839485982),(1484,1121523865061097589),(1486,86441110967250403264217105),(1491,8486470663288824971398),(1499,3800479675433942835218),(1504,11437499272096421175334),(1506,6643924998),(1507,132504104665261),(1508,8855486620552029077654),(1510,136903896260816),(1511,14698496157),(1515,1080984316958097520),(1519,118761148645533),(1524,79170139185167),(1525,113259361722383),(1528,12322888959833724805134),(1530,12322785372643577421855),(1531,12617969311018801094687),(1534,927847080649941007),(1535,7121253958802984001682),(1540,8486466157489234174016),(1541,103367622207080622914215958),(1544,995415378779332754),(1545,134156123463818),(1546,132502694854686),(1549,1080994218401956011),(1550,13577312602188029632529),(1553,1053962723422486666),(1562,14765260889),(1566,7969961829223346929810),(1567,14228791441),(1568,9187577558973266985127),(1570,13577348635934797389872),(1577,132505916866772),(1583,9187460452737296728210),(1584,13355929156955920621615),(1585,130304208887976),(1592,9150422813659485626426),(1595,121510599254173),(1596,9150638968851158327395),(1597,14496825501),(1603,1080981022584717456),(1607,12953329694),(1608,8597218685024632193230),(1609,106115221545133),(1611,7084198304778652606528),(1612,132505177284623),(1617,12550840467),(1618,14698152093),(1620,118211460300960),(1622,927841582420713487),(1624,132505916735669),(1625,121510733488343),(1626,106115020071065),(1627,19949416089176351397003270),(1629,106114617442449),(1630,13208386729564038815782),(1635,203417369329699),(1638,106113676853264),(1639,7121168354119737008158),(1641,1765440743830511622),(1645,109412029908202684592807978),(1646,19797934114),(1647,3689592034413173293062),(1656,842273747646120104),(1660,136902151102633),(1671,136354140340344),(1672,11437499272096421175318),(1674,136903225057464),(1678,1080943078694838302),(1681,98967590625448),(1682,927840490828922958),(1683,8486430115490425069607),(1689,8633913996085943459883),(1690,10469728315),(1693,963872585039691799),(1696,810742502202146832),(1697,1035926881885814886),(1703,9150620988537844391975),(1704,128657491705962),(1707,100949106358957323512569887),(1708,11437373169657520111647),(1710,23878056036510077672480790),(1714,1080969473349263407),(1718,1035911484024561697),(1719,12953444497),(1725,747805852612919974604967370790),(1726,6863017558368784269427),(1727,6125540270296251815459789973307426),(1733,111829881547431942942285874),(1737,118761148645521),(1738,1121523313292009641),(1743,14698422429),(1748,118761484189841),(1751,87971467567251),(1757,120960776306895),(1758,13726043988680449474610),(1759,13892821145),(1761,14765203601),(1765,13872496542763753201720),(1767,108816532174566936611143718),(1768,767614100285683728870908674079),(1769,445886602833879058),(1771,3689646084755191750662),(1774,136903157612701),(1775,122406174417886809864421391),(1780,136905305702581),(1781,7342509607433160083541756932866082),(1782,200118633341003),(1786,123323642009942486707617830),(1789,15771869337),(1792,828762946549137542),(1798,102816418201768),(1800,119859250954271),(1801,102265051111455),(1802,119859653853248),(1804,981863887563644944),(1806,118761283231944),(1807,1523770),(1815,1117012562408857631),(1816,16107659376),(1818,12482994207),(1820,13208332681419566997542),(1823,15839486109),(1824,1080962878159519856),(1827,981890284365807647),(1831,108203104088588605979025455),(1834,119860593377358),(1838,134156526633141),(1840,8855491099955487432747),(1842,927843781712404495),(1843,14631010363),(1846,1117012566838542367),(1851,131957100216437),(1852,1080966172667240479),(1855,1080983769819512863),(1867,69521167673662056447795350),(1874,1035947767908229151),(1885,1053939631262097546),(1891,9150548933144977547322),(1892,981868291314892833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x544649825d04fd 0x21a46e54235808e 0xed416086a904a2 0x3b43b984bd03be) (w 0x1a942b684f9046a 0x63c2d885b30b06 0x2c6c0fc851f0196 0xd8410889a907c2)) (q (w 0x246411080470562 0x34c00440ed808e 0x34e25e83448013 0x1922076c0ed04f5) (w 0x104c4fd84450696 0x63e00083a5082e 0x4e409f8e390f15 0x5600a869683f3))) (q (q (w 0x298a108c0ed0999 0x197c19342218002 0xe84022423597ea 0x26604c8b2a808b) (w 0x3b429083e90495 0x211c37588a4848f 0x146412ec0ed0496 0x1f7c290824b1aca)) (q (w 0x97e076824712fe 0x23944b9815b0075 0x146442384f50ba6 0x91c12f80470f92) (w 0x148412588390f26 0x3b4000897f0fbe 0x239434189728077 0x91e076800109ea)))) (q (q (q (w 0xec4478a7b0e91 0xa4a01dcb2b076e 0x1244423425f8132 0x19a41ce8b2a84c3) (w 0x1164082426581da 0x2763a4809d024e 0x154c082c5d70d25 0x106420d887b00ba)) (q (w 0x198427a83c5004e 0x20e43c988410b46 0x3b400080b5102a 0x1742a7810484e7) (w 0x99420c841b10f6 0x198427a83c5004e 0x1fc42085a304e6 0xec40a88390f26))) (q (q (w 0x47441180b517ae 0x11c3f987690e4e 0x247a082c0ed0002 0x92c0828911012e) (w 0x1c9c05a811d0b4e 0x2643b4803b102a 0x3b402387f31046 0x15c5104099813a)) (q (w 0x4b409587f30e06 0x1f241018815194a 0x26404e87270e92 0x2f5c12f87df0076) (w 0xeec595403b8ed2 0x197c064403b8076 0x29a04cc0ed09e2 0x39e204ec0ed02ba))))) (q (q (q (q (w 0x1da401d882f0ab2 0x1da401d8e7e814f 0x3b4016824a8193 0x256c06441058002) (w 0x97e0938dae8193 0xdfc132c5ab1029 0x46c0bd8c770912 0x2f7c132427381da)) (q (w 0x3243e4809304e6 0x97c39387030236 0x26e2132c0ed0ed2 0x15c40a8489013e) (w 0x11a4243841111fa 0x1c0c08d82651046 0x1c9c053803b105e 0x27e076876904be))) (q (q (w 0x1da404984110e61 0x29c12f80c90f92 0x107c076803b105e 0xd444114265813e) (w 0x2dc204fc09f04ca 0x11a42d98ab71476 0x109c65183c884cb 0x92c23482650b62)) (q (w 0x39fc09587030982 0x1c9c09687f304a6 0x1f2412f8093013e 0xec3b480a70192) (w 0x17cc46d427381da 0x3b45b986711126 0x1044132427b8002 0x39fc139882304f6)))) (q (q (q (w 0x1c0c12984c10496 0x464096812b0fe6 0x97c3938093013e 0x1e4c05380c90f92) (w 0x1da401d882f1072 0x122204fc74901da 0x6f2053cca908ca 0x3b40dd40c981da)) (q (w 0x6f607681be8377 0x8ea08bc0ed022d 0x3b411e41bf81da 0x8e607682388477) (w 0xf1211ec0ed047d 0x4536423f81da 0x99607683d284bf 0x11f2139c0ed0815))) (q (q (w 0x3b424e427b81da 0xa3e07684ea84ff 0x13c214cc0ed09d9 0x3b427a42a181da) (w 0xac600086c8855f 0x175a15ac0010b9d 0x42ec42cb8002 0xb3e000864e859b)) (q (w 0x172a168c0010b8d 0x3b429b42d38002 0x92e076824a85b7 0x23fa17dc001176d) (w 0x3b42a4430d81da 0xcd607685608653 0x15d219cc0ed1101 0x3b46bd433d81da)))))) (q (q (q (q (q (w 0xd160008970867f 0x16521a3c0011bbd 0x4105434b81da 0xd6600088828417) (w 0x170a07ec00101f9 0x3b46bf436381da 0xdb607685c086d7 0x1a3a1b8c0ed0b91)) (q (w 0x3b4355437981da 0x126076804886ff 0xa9a1c2c0ed08ed 0x3b45ce42a78002) (w 0x6560768194870f 0x19821c6c0011bad 0x3b44cf439781da 0x3b407943998002))) (q (q (w 0xe86076866481e7 0x19a21d1c0ed0ccd 0x3b403c43ad81da 0xede0768b0880f3) (w 0x2320c1c0ed0305 0x4016408d81da 0x3b4318402d81da 0x3b4000808e8777)) (q (w 0x1b6076806c811f 0x32da01ac0010069 0x402943c38002 0xf16076849a80a7) (w 0x131a187c0ed061d 0x3b400643c981da 0xaf607682bc801b 0x18121e5c0ed0b59)))) (q (q (q (w 0x3b407f43cd81da 0x3b42ef40ff8002 0x68e07681a287a7 0x1a2035c0ed00d5) (w 0x3b4013406981da 0xf66076871c804f 0x1b521edc0ed0e61 0x3b44b943dd81da)) (q (w 0xf8e07686da87c3 0x62a0e2c0ed0389 0x3b4045418b81da 0x3b406340018002) (w 0x31e07680d48117 0x78a06ac0ed01cd 0x3b402f40e781da 0x536076814c80bf))) (q (q (w 0x8ea076c0ed03dd 0x92c56b82110c6a 0x185c12541e38f92 0xfa64a5824a83df) (w 0x7b2116c22d0555 0xac60841ed808e 0xaae14283848057 0x1b943a1872f0059)) (q (w 0xfd614581ba870b 0x2a921fcc2110bc6 0x178c10843ff8b2e 0x102e102823c8807) (w 0x103e1b18655128d 0xace24c82b30601 0xb3e17185db059d 0xb8e0e680590375))))) (q (q (q (q (w 0xc0665e887b055d 0x105e13d86a70c49 0x994150855100e9 0x1d612b80b70306) (w 0x9541a18551037d 0xd0e33782a0816f 0x1bca20ac2590829 0x1fbc3f987590086)) (q (w 0x1d5c36687148833 0x7743af44338fa6 0xb9c588835883bb 0x15b413a443f9606) (w 0x1c9a13ac8730ad6 0x1d242b8811d0246 0x2f22222c7f30ed2 0x1fc2223c64d0d6e))) (q (q (w 0x95c38d44618ef6 0x179c6a044659032 0xb0a23bccb5121a 0xf72161c28f1196) (w 0x43c000447d857a 0xb9c1ea82a088ff 0x1206066869a87ab 0x12166ca8269150d)) (q (w 0x5b60b6818d0c5d 0x169a0c6c2a70421 0x95c1b8448d8166 0x126e4df859c86e3) (w 0x8442f18517114d 0x12a612b8362893b 0x27da25cc3470c0d 0x1306212817b11ba)))) (q (q (q (w 0x130424385b911b9 0x109621285b88983 0x46446e814b090d 0x11a44ab414b884a) (w 0x52e08c8adb0296 0xe2e23685270715 0x121a212c42918f5 0x52c2128429004a)) (q (w 0x18c4e5446d8232 0x10a42458487063e 0x18e08c814b08da 0x10b20a5c15b0719) (w 0xc7e35d826f14a2 0x5ec5ef838b090d 0x10b611a88128717 0x1012236c09f0cf5))) (q (q (w 0xbce4dd82f3000a 0x9ac2d481c10a89 0x4220e0c0cd15aa 0x18c06e893f06a2) (w 0x131c2a085e8898f 0x10455244cd80c6 0x46426385e9099a 0x1504552406380c6)) (q (w 0x47c18244c78082 0xe2c65444cd8a9a 0x62c1e287688717 0x9ec31e82530d5a) (w 0x6360e7818c878b 0x180a15ac2b50661 0x7419443318406 0x80c11e401d8036))))))) (q (q (q (q (q (q (w 0x1366304824a899f 0x264a0ccc1990495 0x138e2c1864d0992 0x20ca275c41b1c5d) (w 0x2dc1fb44ed96e6 0x2de43488cb0cd6 0x1d943ae82db0ec1 0xb4c59043f78ebe)) (q (w 0x13d6165860e89e3 0x13b2284c3870de1 0x44c05bc66b016e 0x30c26741138cd6) (w 0xee01d867a899f 0x1b2276c56d0669 0x1a32036c56d03fe 0xb437b450d85a2))) (q (q (w 0x1bcc13680368a53 0xa8432f8aa1054e 0x92c6b280c902b2 0x6f201bc2110bc6) (w 0xf6a136c13b0272 0x30c08843db8822 0x71666e81c48a6b 0x14de0de8a1f0191)) (q (w 0xa7a29fc5991079 0x1504049454986a2 0x153e28a824a8a9b 0x1cf204dc0ab0135) (w 0x174a01cc03900fa 0x1524709455183e6 0x150438a80931816 0x15041a8874a8aa7)))) (q (q (q (w 0x14f437d812b083e 0x11a42d985b109f2 0x9ec353882f1c22 0x92a2acce35101a) (w 0x148438f86fb082a 0x20cc3a08dbf0356 0x15760568734882b 0x157e37885410e29)) (q (w 0xfce1f985410e3d 0x15622b0c51b0495 0x2d4437845598a22 0x73c153805502e2) (w 0x84428f824b0776 0x156473c87d90eea 0x128c1dc45698a22 0x3ec2b4456b8942))) (q (q (w 0x15be0c9836a8ad3 0x391c2ac85690829 0x47408f855e882b 0xfcc07d84150ab3) (w 0x122220ac415023a 0x15a621e8469187e 0x391a2b8c46916b9 0xb2c3094415882a)) (q (w 0x63402d838c8aeb 0x15fe136838c8aef 0x30c2a08c711545 0xd6610283588b03) (w 0x115c33f85810de1 0x1f7c3db832d0186 0x13d40b245818fa6 0x3dc1f0801f02cb))))) (q (q (q (q (w 0x8c40948bfd0b4e 0x178c3f38779094e 0x182c123401f8422 0x20f43cc8398848f) (w 0x162628f824a89eb 0x1e4a2c5c0bf022d 0x8f22c7c1391256 0x1840c6428d851a)) (q (w 0x1e6440c884f0b2b 0x39940c64597907a 0x16663ec87750fbe 0x45c2f5835117d5) (w 0x14a22cdc2a10bc2 0x8d46638c3f101e 0x102416f839d075e 0x1ad42418375081a))) (q (q (w 0x17a2294c457051e 0x1044214804904b2 0x115c2cd80ab0a52 0x17ac0728bea8a53) (w 0x167e15085e1022e 0x8d4216880f048d 0x3041f783f1198e 0x120c1ba859f0176)) (q (w 0x1ad420a84a70822 0x91e28b8599051e 0x169c5f58dc30e35 0x43c2bf43ef822e) (w 0x91c29f83ef0182 0x115c294829f0792 0x178413d86c50462 0x165c10885e30542)))) (q (q (q (w 0x144428f824b0b32 0x7c3f84247882a 0x7e28b82470f9e 0x114c22a8cb300e5) (w 0x150439340738d3e 0x91e12581cf1356 0xfbc123810f07f1 0x165c2cc85e10792)) (q (w 0xa7c20a84570542 0x78428f85110496 0xf821f8c415003e 0x178c07b80c102ca) (w 0x1cc14f82110b4e 0x1fc409487e717fa 0x7c1f887790f9e 0x8c428b8415094e))) (q (q (w 0x4a608c88e2803f 0x10520b2cca50e71 0x7e00f83f18252 0x10b60b581191949) (w 0x257200fc51d003d 0xd643e9420f841e 0xf64132823f0eea 0x120a1acc0ef0126)) (q (w 0xa7c378841110fe 0xcb42c0853d0092 0x1d3413d86a70fa6 0x16cc27c8749003e) (w 0xf6620a84570a22 0xe62229c54d0dc9 0x1cf439a872f0e86 0xd621ecc01f07b2)))))) (q (q (q (q (q (w 0x238c1ec80ad024e 0x2b600f84150882 0x1243788411020d 0x1f8c19687df01aa) (w 0x41e00f841508ae 0x1d2406a84530795 0x13d2196c7350c82 0xa7a1acc45b04aa)) (q (w 0x30c04985b3063e 0xa041ac83cb0156 0x115c21e8107065a 0x144420a80ad003e) (w 0x1ee404982f6815b 0x41c48b8164820f 0x1ee43e784150406 0x15a2083c0ad003e))) (q (q (w 0x1a7c14f41658256 0x59437980570ca2 0x41c3dc84570e72 0x2b43f382a10bc2) (w 0xfc428e801f082a 0x36fc5ae8108803f 0xe7458940ad8232 0x564128840e820f)) (q (w 0x2e9c30085fd148a 0x1e2c2b7416581a2 0x71217bc83f106a 0x1f14101825514fe) (w 0x232c42088350f16 0x37b4079431f851e 0x1b046de828709ca 0xa3c35a85db0d46)))) (q (q (q (w 0x1b4c1acc491065b 0x1494287884b11ee 0x7c4228799107a 0x2d402943d98fc6) (w 0x5ec3958707053e 0x120c4fa85d30256 0x140c1d883750912 0x1d3423485b309f2)) (q (w 0x1f8c3cc883d056e 0xa842f0827b0d4e 0x3540d687068763 0xa246de41ad8762) (w 0xa3c35a85db0d82 0x212c1d8c4910513 0x1f8c1ec884f035a 0x7c41e8799108a))) (q (q (w 0x1d1403e8722835b 0x14c058838c87b3 0x3442029c5d303aa 0x11a44eb40b18126) (w 0xfc6289871a83ab 0x27d4207c5410dc9 0x18464c805507e2 0xadc28a824b07f2)) (q (w 0x64c6f543f184b2 0x1cbc3a184158922 0x1052229c7470e8a 0x1c0437f86e90dfa) (w 0x7342298469145a 0xfc40ca85150496 0x1b4c2878525035a 0xfc670f801f11ee))))) (q (q (q (q (w 0xadc62280a1077d 0x27b414140a1897a 0x3542b684110de2 0x1a9c05085bb06c6) (w 0x1dd43ec827b0d8a 0x1f6c0d683f10fbe 0x337a141c4dd003e 0x9542a086f1005a)) (q (w 0x5c63ba87d902e2 0x18343eb855302c1 0x15b437885ff13da 0x5c40c585bb01aa) (w 0x85437082430046 0x1f6c3ef82830fba 0xfc40d687d90eea 0xa84337827b0d8a))) (q (q (w 0x5c600f828f0d0e 0x1c8438680a10e45 0x1d120c5c2590e4e 0x1d0c05042439bf6) (w 0x90c6fd87490e5e 0x15220c5c4dd0316 0x35423486ff0792 0x90e42087450e46)) (q (w 0xa0e3a4889b0ac1 0x1c9c029c9ad00a5 0x372c20f87931072 0x16c4024856d0822) (w 0x18f4121828308d2 0xa842f0827b0d8a 0x3542074243832a 0x30d402442838e92)))) (q (q (q (w 0x90c1418469024e 0x12613d86a70316 0x103a0c5c4f905c1 0x6b2121c74903a6) (w 0x5c400f83f10092 0xac42b683388093 0x11a427c84fb0b6e 0x5c622829f0c0e)) (q (w 0x17a4390870d0e46 0x58200bc7250e4e 0x8c372860d005a 0x1b842a085ff1482) (w 0x1d1c39787430922 0xa3c34387490e8a 0x96415b801704aa 0xefa0b0c27b0d4e))) (q (q (w 0xdd47528e7f097a 0x58409389f511c6 0x1a9c12c82b7002e 0x8c669401784f6) (w 0x1b8424885ff0956 0x1cbc3a184bd1136 0x8e3a487450e8e 0x20e439381ab00a5)) (q (w 0x6ac37f40538f26 0x120c0c585b682c3 0xd8c6e584110ada 0x14c06a8161097a) (w 0x18f4058802308d2 0x178413d86c50d4e 0xa3c34388cb0542 0x39fa011c017032a)))))))) (q (q (q (q (q (q (q (w 0x121c752841106c6 0xa0c234812711c6 0x5c402480170046 0x5e00f83f1035a) (w 0x391a011c28b07b9 0x1267238457089a 0x14e7238e3f0e71 0x8e3f880230fdd)) (q (w 0x8c029c4f900a5 0x143c00f80238f9e 0x325c3f34161802e 0x12439c833b14f6) (w 0x12f41da83751c8e 0x1a9c3f787f70fe6 0x5c00f816104f6 0x5c011801700a6))) (q (q (w 0x1ac42d84017803e 0xb437d40498b66 0x1e1c28a8a2d0496 0x276452f40539052) (w 0x15041a8812b187e 0x148472a416188d2 0x58437d8105183a 0x14c41784bd087a)) (q (w 0x20a413d86a708d2 0x3ec419882b0f0e 0x5c00f8e111c3e 0x16cc35889ec80a7) (w 0x144c40c417188ae 0xa8432f88451aae 0x148440c418b8a9e 0x58438381050086)))) (q (q (q (w 0xa8432f818b109e 0x266434f8381053e 0x343c3a6832b08be 0x62e41e8799108a) (w 0x6b638485410709 0x1b8c390870d0059 0xa0e0d68a2d00fa 0x153a145c0c30795)) (q (w 0xa7c29684570506 0x5c48f839d04de 0x14c0c582a10cde 0x1cf2141c01f002e) (w 0x92c37285630a42 0x6b425e85410486 0x1a9c3a487450e12 0x148438d41ad84f6))) (q (q (w 0x1c3439181050086 0x49c37187270e42 0x7c0d68ca502c2 0xa7c29683810cbe) (w 0x247c1ce801704de 0x14c0c582a10cde 0x14e141801f002e 0xb72082c47f07a9)) (q (w 0x150437f418b8872 0x153438141ad8e46 0x9441b142438f92 0x9bc35d8e970822) (w 0x19c0a285f08507 0x19e2fb863904de 0x2fc41b483490569 0x14c72342b18182))))) (q (q (q (q (w 0x106c02b830c856b 0x49c09587170de6 0xa7c60488b90e72 0xb863f3845703c2) (w 0x113414f832b0209 0x1de439c84590d3e 0x27c419b41058882 0x5c170430d84de)) (q (w 0x14c15a801f0fee 0x19c07a42e18a32 0x1fbc08287e680cf 0xccc093818a820b) (w 0x1164296844d0e2e 0x247c39c839d0702 0x19bc0828067053e 0xad417084990542))) (q (q (w 0x7c00b80530fee 0x2c0c060818e802f 0x197c16d82e701f2 0x14e15086770cde) (w 0x4742ac80fb07e5 0x110c1fd4067802e 0xefa082c2e707aa 0x10441ba83630576)) (q (w 0x4642348c7b0912 0x10b400b418b897a 0x5c2168e4700ce 0x178c13682a6802f) (w 0x17602e858a80cf 0x138a0c7c42b1639 0x3042bf42b58a16 0x8442f187d3047e)))) (q (q (q (w 0x117c07842db901e 0x16f439e89991486 0xdbc00b816f044a 0x7e423f884081e3) (w 0x1682112c28f0d0e 0x7cc0d342e19922 0x17941ce8a94834f 0x263c2ab41f3945e)) (q (w 0x2c407d8244866f 0xa3c465842906ae 0xcee5c58e10848b 0x1bc21a4c50511ba) (w 0x1f8c3eb81a30aa6 0x10a412283570126 0xa8433785e10692 0x4b4037838a86d3))) (q (q (w 0x9143e9406f9c22 0x792122c34906d2 0x232c1558d1104a2 0xf6c20f4349851e) (w 0xe1c1a487d70de2 0x2b7c7088e550496 0x1784122829f0186 0x916023855d0542)) (q (w 0x4b413b83510555 0x11e40d18e110496 0x10a41ab8e550126 0x32c15085e10676) (w 0xaac3784245848a 0x4b41c3824b1976 0x9de7088e5515be 0xa7c06182a10bc2)))))) (q (q (q (q (q (w 0x9160238b41048a 0x283424382f51325 0xda605586df0126 0x8f407b813909e1) (w 0x80c25383690b36 0x178402e828f1196 0x7944aa405d8542 0x12340d182510496)) (q (w 0x10a41ab80930162 0xa842f0824500ba 0x2e2a0f2c28f1196 0x2c21abc73d08b2) (w 0x7941ab842908ca 0x2c6122828f1196 0x15c0f2cd6f0de1 0x1f4c2cd823f0496))) (q (q (w 0x2c412283690703 0x10a40498380870b 0x1192058c0b1070a 0x58c2d38beb08d6) (w 0x4e400d82d30c1a 0x8fc46580f7099e 0x30c1018265051e 0x1c54638807482c7)) (q (w 0x8fc02b86f108d6 0x58c3e987e30186 0x91425380b1053e 0x121c2dc89928163) (w 0x11c058855c82c7 0x17aa039c24500e6 0x4d40b140b19b3e 0xb4e06180b082c7)))) (q (q (q (w 0x147c1258073053e 0x1ce0238111048a 0x9da037c42700dd 0x1784037829f0186) (w 0x11c5a080730542 0x10040bf871280df 0x10ec37787c91a66 0x12d40c28543092e)) (q (w 0x92c15a829f05a6 0x1bc03980470a3e 0xd5c02e838082ff 0x1bc039842706d2) (w 0x10dc573405d82fe 0x16242cf85eb17d6 0x17414f80c30ca2 0x1bc03982a10bc2))) (q (q (w 0x176023817f0aba 0xbd454b89931555 0x49423b406f85be 0x4cc46a40738dc6) (w 0x17628e805c82ff 0x10d2122c0fb01d5 0x12c40c42778266 0x1d603a87148097)) (q (w 0xb4e24489d90735 0x1cdc2f38cb505c9 0x46e08c811b0e2a 0x4644df810d07e9) (w 0x99412882110bc6 0x18c03282030186 0x52a172c0470c8e 0x43411583e10e86))))) (q (q (q (q (w 0x19410885e30186 0x464652874700c6 0x11c02e86470496 0x3ec764414b845e) (w 0x145c28f814a8457 0x10441cf8bf68297 0xddc54b848b0442 0x3e426b832f06ea)) (q (w 0x1f4c73281290fae 0x1f6408c824b0a3a 0x197c0a587dd0eea 0x18c03282a10cde) (w 0x147c023805d0c8e 0x144428b814b0fbe 0x4942f38d4280bb 0x126a092ccb502fa))) (q (q (w 0x43c0758251025e 0xbe411e8bc10df6 0x3ec4308e7f12be 0xa3c465824b008e) (w 0x137a075c20300ba 0x4340a5c15d051a 0x5f603180650186 0x8f402d820504bd)) (q (w 0x8be14788cb047e 0x82e11e805b0415 0x81423e82ed04bd 0x1f640ae823d07c6) (w 0x1f743db87db0eea 0x82a146c28f1196 0xb2c529420b82ba 0x2e405f810f09be)))) (q (q (q (w 0x45a197c24b05eb 0x45e44986350416 0x1dd426e851b065d 0x11c3db805d0fb6) (w 0xe1c0f2824a8417 0x14643e9820b0b4e 0x12a20f2c2a10bc2 0x2184736871f09d6)) (q (w 0x5fa105c0fb1cfe 0x30c049829f0852 0xc5c15480a882ff 0x2754643839b0646) (w 0x11ac21484250916 0x30c04986df053e 0x11c2ae80a98156 0x79428d80ea8553))) (q (q (w 0x11c2ae85190552 0x14d4186829e8553 0x10a419d430d8156 0x30c049829f0196) (w 0x11c154830d1682 0x1b92154c05d0a32 0x1582186c73d070e 0xd2407540b18162)) (q (w 0xaa405880471682 0xa7a075c1e50a32 0x39543c383510002 0x3ec1558e1110c2) (w 0xaa405880eb00ba 0x34a058c1e50a32 0x204440c84650096 0x1a94233404b902a))))))) (q (q (q (q (q (q (w 0x2c2069c04708d2 0x58c37840b18a1e 0x1f4c1cb80430822 0x19406187db0fbe) (w 0x18c150865f0c8e 0x1f4a075c05d008e 0x3ee3ed87d71606 0x367c3a241638686)) (q (w 0x18d4075864702fa 0x158402e80470422 0x3ae28785190162 0x218208dc11b0de1) (w 0x107c0258411072e 0x9ec36280c30246 0x5f60758e108097 0x113a025c7d50095))) (q (q (w 0x2fac4308e55020a 0x30c08c817d0096 0x197c075864700ca 0x18c28c82a10cde) (w 0x158402e80470162 0xfc378404b8a1e 0x122201fc7db0fa6 0x2c6096845909ce)) (q (w 0x264a075c17f0e69 0xe246c983150c36 0x8fc0068051026a 0x11c05880eb0162) (w 0x83a006c5210496 0x464058873705ca 0x36290824b001a 0x1cf402b8d6f0dc9)))) (q (q (q (w 0x12c0068523047e 0x1cd2058cd9f00ba 0x11c6cf80b10152 0x32ec29140a9801a) (w 0x46402e804b001a 0x2c3c1c7404b8152 0x1224169841106a6 0x12c22b8047090e)) (q (w 0x2a408c806300ca 0x174150866f001a 0x17ac04987348097 0x12c13b8b490496) (w 0x2a66cf8047001a 0x2c615085e10619 0x4d405886df0751 0x366cf800d0152))) (q (q (w 0x3408c8acf12ad 0x3602582771b3e 0x1f7c38a84a90fc5 0x104414f820b0fb6) (w 0x36fc5ef83830097 0x11c140812d02ae 0x34708805d001a 0x1f54025841e8153)) (q (w 0x4b400683510246 0x12e02e80470502 0x24c0618425053d 0x3ae09680470502) (w 0x3ac15585091ca9 0x1784054800d0096 0xfc12540eb8542 0x19402e87df0236))))) (q (q (q (q (w 0xc9403c403f80c6 0x49465a8e411a4a 0x37448685e700e6 0x2fac0a5886080e7) (w 0x1e610886350496 0xfc03c80730455 0x18c03280c30096 0x11c140812d01d6)) (q (w 0x3844054805d001a 0x4b4567403f801a 0x8fc1558ae08097 0x41472a40739caa) (w 0x18c032810d10c2 0xa8433780731d92 0x1f4049804b0a26 0x34023805d0502))) (q (q (w 0x360068e11007e 0x1d9436e815d0579 0x64c3a782990da6 0x12e290824a807f) (w 0x22fa02ec2bd18c1 0x1d942fa804d16c2 0x34023875d0eda 0x15b41e6404d8a86)) (q (w 0x87c32540738b62 0x2b7407940798aca 0xa3c35a855b073a 0xfe01f854e8127) (w 0x235c385841106e1 0x19f2054c00d143a 0x12f42a080eb8dae 0x3aa082c76d0ed2)))) (q (q (q (w 0x1a9c08285f50982 0x1d743ab80470a72 0x1da43b284bd0152 0x34647800d0eda) (w 0x3ae25e833c8153 0x41668e8beb0b39 0x61422b8a5b0ac2 0x79a086c00d0eca)) (q (w 0x2c54082824b121a 0x4345c881850eca 0xcda082c00d0eae 0x29403c894d0406) (w 0x343ab804708ae 0x1d5c0ab8e66814b 0xa3c35a8765014a 0x43600681050932))) (q (q (w 0x101410080970af1 0xa7c16f8427081a 0x1d741bd83a308e2 0x1b9c0528761021a) (w 0x1da43b28767030a 0xa8432f8499001a 0x25e082828f0d6a 0x12f418740a58152)) (q (w 0x136070804c8153 0x343b3803f0ead 0xfc07a8e66807f 0x134099812d0bea) (w 0x1d943b685130eba 0x11c0bb800d0eae 0x150c052850f0932 0x13628b803f814a)))))) (q (q (q (q (q (w 0x92c68e8beb114d 0x135c5f48588814b 0x1d9c05384c106ea 0x1d743b082a10cbe) (w 0x1c2c65a861481c3 0x1db410182731cce 0x3d4069889881eb 0x238c28e80e1053e)) (q (w 0x134647800d0eae 0x1f8a069c00d007e 0x92a03acec700ea 0x68412540e182ce) (w 0x4160b4824a81eb 0x92a086c1af0349 0x77c125411b833e 0x4960e3824a8247))) (q (q (w 0x92a096c1af0a45 0x6bc0bc414b8386 0x59e4b7824a82af 0x92a0b4cbff0495) (w 0x33e412541799522 0x5fe0d781f682fb 0x24120cfc1af1379 0x6bc31941a1835e)) (q (w 0x70e0d78eba834b 0x9720a1c1430495 0x6bc0f141c7835e 0x78e0d7849c83bf) (w 0x63a01bc1af006d 0x594125418f835e 0x7960d7824682cb 0x292068c0d10495)))) (q (q (q (w 0x18c03240a5835e 0x6be2df807880cb 0xd1201fc51d007d 0x100c05241e7817a) (w 0x162401f800d009a 0x150c0698185012e 0x36023811101a6 0x1cb201fc15d0151)) (q (w 0xd8c0e48411083e 0x1d94287804d8ed2 0x3400b8231060a 0x132c1bd8378812f) (w 0x1cb418c81610dce 0x2a63b484bd13da 0x34e08c8c7b02d5 0xfc0b5807d0ed1))) (q (q (w 0x18d411d8bc10802 0x1d8c3a782310422 0x158404b806302ba 0x8c43ab8765060a) (w 0x1db4006801709ba 0x324201fc00d002e 0x25e2d485a515fa 0xd1200ac61f0029)) (q (w 0x8f4046813b018a 0x1f6a046c15d0ba2 0x180a0c2c775030e 0x614101808d0f16) (w 0x84431a85e3039e 0x155a046c28f0d6a 0x15d20c2c4a5093e 0x6409d8197010a))))) (q (q (q (q (w 0x17445e082390476 0xcc200cc15d0b3a 0x73c00c87db0f16 0x620cbc2b9030f) (w 0xdec1e94019839e 0x7242a089ae83ef 0x84431a828b1a22 0x6c09c838c8403)) (q (w 0x1c2a00dc651099e 0x6c105c72d16aa 0x18d4449820104a6 0x1ad410181850422) (w 0x29f449f401b851e 0x34c21d86c70212 0xf14016855e8403 0x1dd43ec87cf0eae))) (q (q (w 0x1534379420f801a 0x1d640ae82f9047a 0x84431a87ef0fe6 0x109c28c8096843f) (w 0xeec04682510146 0x6142c384dd0462 0x25e01f828f0d6a 0x1da411e802d0485)) (q (w 0x87c04b879315ae 0x341078203030a 0x1ad410886350462 0x65a04bc561051e) (w 0x25a0cbc203030a 0x25e01f800d0402 0x4643a483bb0bb9 0x11a425d8321170a)))) (q (q (q (w 0x160c027864d04a2 0x1e7c24786c70b22 0x1a1c04b830b092a 0x8c40068561051e) (w 0x12ec5cc403f807e 0xb7c1ce84af075a 0x8f4055840d0812 0xa3c34382110c6a)) (q (w 0x1bca027c0a3085e 0x25e213835103ee 0x1bc438a825301a9 0x1bc206ac4c31b7e) (w 0x1d5c39b811f0faa 0x118c05641f78232 0x7dc3e7420f8232 0x143c01f41f7801a))) (q (q (w 0x87e0068e14807f 0x71201fc517007d 0x84431a8bc10272 0x80c14786b5030a) (w 0x71600687388273 0x8ae062815b0479 0xec2121c1cf0771 0x1ad410181850b0e)) (q (w 0xc7c4224247851e 0x97635f8dbc8497 0x247c1ce84ed0b61 0x9ce01f821508ae) (w 0x5c00d837d0145 0xfc118800d0ece 0x1c8c6df87448037 0x124413bc13904a6))))))))) (q (q (q (q (q (q (q (q (w 0xfc00681fd0036 0x1d9c1cc88128503 0x94c09387228517 0xa2c24881390e8a) (w 0xa3c35a8203030a 0xfc00681fd027e 0x98613088408273 0x115c19b82810271)) (q (w 0x80c14786b511c6 0xe64408413984e6 0x61409f84910eca 0x4fe14786b50406) (w 0x15b405180d91461 0x3842139c5571b16 0x343e7801701aa 0x35609c87570fbe))) (q (q (w 0x3543e98b2719b5 0x1f6c3ec82990da6 0xfc09c87d70fba 0x7f4139801681ab) (w 0x1fbc3ac87eb0fe2 0xa3c35a8231001a 0x45400d4281807e 0x3541018281007e)) (q (w 0x4ac2b8401b8272 0x5c0ec872d0257 0x91a154c231001a 0x124415482730f0e) (w 0x8c414082770036 0x80c09c828f0d6a 0x109c170401b81aa 0x1fdc1678a40848f)))) (q (q (q (w 0x13ec1ce83cf048e 0xedc0dc855b0ada 0x1f9c3f881fd0df2 0x8c43bc87ef0fe6) (w 0x1ad410181850d0e 0x1e3c14541b9851e 0x1db4182804c84e7 0x136118800d002e)) (q (w 0x19cc2f681f90731 0x61434382310146 0x9de14786b50406 0x136118804d0495) (w 0x15b4026824704ed 0x4fc2ad8557073a 0x1ad4101818504e6 0x35400d81b9051e))) (q (q (w 0x6e006803f0272 0x4640fb88d900e9 0x5a026c06500c6 0x13410185ed0402) (w 0x4644718065001a 0x13601f828f0d6a 0xb9c6c5823707c5 0x1f743eb81630fa6)) (q (w 0x17b203ac03f0fb6 0x1ad4032800d002e 0x804101803f051e 0x34471804d00ea) (w 0x19408c828f0d6a 0x814388401b8036 0x24ac00e825f0292 0x1f7c0ae84bd0a6e))))) (q (q (q (q (w 0x85437687dd0f9e 0x343ba87d90fb6 0x1a1c10885e30462 0x6c01f828f0d6a) (w 0xbc42958c60809b 0x1fcc3f881fd0e0a 0x13a03ac2310fde 0x1c94046815d04a2)) (q (w 0x8c4423883f030e 0x1ad410181850c6a 0x1b4c00d804d00ea 0x178c14786870532) (w 0x161c006803f0422 0x211c53f86ad1096 0x13403a827b0c7a 0x1a1c14c86d30036))) (q (q (w 0xfc10885e3051e 0xadc5e0408d801a 0x257a06ac15d05e2 0x56c27c80fd1c7e) (w 0x73c49583130c0e 0x354420831f0e8a 0x1d404681930b1e 0x340268203030a)) (q (w 0x178c13d86a70462 0x1ad434382110c6a 0xfc14c86d3051e 0x1d43e7404d8036) (w 0x1a1c10885e3001a 0xfc14c86d3051e 0x97c49540758036 0xa340ae80c5017a)))) (q (q (q (w 0x8c43ec87db0fbe 0x6c01f82110bc6 0x95400c408d80ea 0x178c423883f032e) (w 0xa3c35a82110c6a 0x23403a801b007e 0xb0a062c04d00ca 0x23406280d50cb6)) (q (w 0x178c118804d00ca 0x1d400d82110c6a 0x39fa026c5890037 0x1ca03ac46d0c72) (w 0x1f3c70a873908be 0x7c0354073801a 0x1ab42af401f801a 0x1f643ef8757006a))) (q (q (w 0x9ec31e82110eea 0x163a046c073009a 0x15dc10540c58276 0x61413d863d0d5a) (w 0x3f614786b50406 0x374407b8dd3066d 0x1d24730876908d2 0x18d4046820301fa)) (q (w 0x6c00f828f0d6a 0x178c03980c50462 0x6e026803f0422 0x178c03980c51385) (w 0xb0a00fc04d0422 0xa3c35a818503ce 0x84431a82030456 0x1cc062801f00ca)))))) (q (q (q (q (q (w 0x6c02682110bc6 0xfc11881ae8037 0x13841b2401f8036 0xb8c29e805906f6) (w 0x3400b8768809b 0x1ce0e884da80b3 0x23600f85890931 0x5c3ac40fd807e)) (q (w 0x5843964139801a 0x10f4006801703b2 0x23409fc2310036 0xfbc385408d807e) (w 0x237420082510116 0x10dc21d857d0146 0x14742598411084e 0x8c400f8499096a))) (q (q (w 0xfc19385e10036 0x22e09f808d001a 0x2982039c0730de5 0x1224169856d06b6) (w 0x58413f80ad13b2 0xc143b6841108d2 0x22c08c80d302d6 0x5c118801b087a)) (q (w 0x1ca046c00d01fa 0x4e45c288ef187e 0x46470f801b087a 0x8442f187f10fe6) (w 0xfc046808b001a 0x10f40b0816a80e7 0x4846df80a4815b 0x5c056800d02d6)))) (q (q (q (w 0x8442f1800d0036 0x234039803f0116 0x1b2c21b8750815b 0x2e1424c8375096a) (w 0x6c056801f0616 0x9ec35380730232 0x111401f808d0116 0x112a00dc08b001a)) (q (w 0x7e22b845d08de 0x28b2039c54f0035 0x1b9c396808b88d2 0x178c289875d05c6) (w 0x1d5c3b381930422 0x6c0068017007e 0x1312046c0730272 0x57402e40ad8d42))) (q (q (w 0x1fc43f781fd0326 0x17614c86d30ef2 0x56c0da857f1249 0x178c0bb8bc1032a) (w 0x80c0c282110c6a 0x1cc02e828f0d6a 0xfc0468e1f0036 0x13c39240fd801a)) (q (w 0x8c40ae80d5099e 0x80c10886350bc6 0x1e2c5e2832c809f 0x64c07b8dd102b6) (w 0x178c2c3804f107e 0xa6436982110c6a 0xa3c35a8203030a 0x3f41288253124a))))) (q (q (q (q (w 0x149401f800d00ba 0x23400d8e1f02ee 0x14ec2be404f80e6 0x159403c822709ee) (w 0xfc1188499009e 0x1d1201fc08d0036 0xfa027c6ff0116 0x80200dc01b0a22)) (q (w 0x6c046803f801a 0x17603e8aa48037 0x442039c005088d 0x62c55240798036) (w 0x36410482be811b 0x2343ac40d5884e 0x1a9c050408d8ed2 0x5aa06cc3bb04f6))) (q (q (w 0x1db43ac87650316 0x27d439640fd8ed2 0xeec1bf869b06ea 0x1db43ac8765039e) (w 0x48600680170ed2 0x3423041398096 0x9ec35380fc827f 0x144c00680170272)) (q (w 0xdaa09cc51701fb 0x5260e782110bc6 0x1d8c3a784a70ed2 0x4e428987670326) (w 0x1d5c00d80fd0096 0x3f600680170eb2 0x2364084812b127d 0xba4144412b8232)))) (q (q (q (w 0x12640d787c30ee2 0x6c3db80fd0b0e 0x58e25381488273 0x1ee428c8d330272) (w 0x1f2400687c30ee2 0x4e6289804b0036 0x146400680230eb1 0xd1c1e1825c8047)) (q (w 0x6342e6818580b6 0x854469807f11ee 0x6c00687750fb2 0xec02585190b0e) (w 0x18e409c80fd0026 0x15b45e28b36830f 0x1fc0ac8c410696 0x94402d8e011afa))) (q (q (w 0x23dc1dd83f90b9a 0x4c01d81cf001a 0x4e40b7804b0c72 0xee011818701fa) (w 0x1d5c36e84f91725 0x3447b803b0da6 0x87c01dc04b0a32 0x173407c818480b7)) (q (w 0x8543eb88f7031a 0x1dd43ec87df0eae 0x3f42c3801b001a 0x12e203fc04b0a32) (w 0xfe413d86a70ad6 0x3dc73f804b039e 0x12c10885e3018a 0x3de01d805b00fe))))))) (q (q (q (q (q (q (w 0x17342ed820705f5 0x73c0c9834b11ee 0x1da43b2894d0ece 0x1fc07b874f0ec6) (w 0x3f42c3800d00b6 0x16e01d804b0a32 0x11207bcc110b05 0x51404840458436)) (q (w 0x4c31c8045028e 0x147401140458616 0xec428c8d508047 0x178c1f680c505ee) (w 0x1fc47b82110b9a 0x6c006803b01aa 0x73c28c80fd0b0e 0x8e28e804b0046))) (q (q (w 0x3f409c801300e9 0x26ec51840238046 0x12643258533000a 0x147401dc30b087a) (w 0x14640118045808a 0x58a011c0fd0272 0x6c02d87630e9e 0x64c3b4800d0eb2)) (q (w 0x1d5c02585190ece 0x4e407e80450046 0x5646be40238a32 0x3410780d6808b) (w 0x144c01180fd0272 0x16e00d87348047 0x1cf203ac4c9031d 0xacc0bc407f8046)))) (q (q (q (w 0x3a5c5d385470ac2 0x6c2ae409184de 0x5641b7854481ab 0x1d9c4298301053e) (w 0x1db425e875d0ac2 0x3400b87690eca 0x8c06a82af10f6 0x3f62a081fa81af)) (q (w 0x35c0b2829f07ee 0x1b9c06a82af10f6 0x1d743b684bd183a 0x1d5c3b285390d4e) (w 0x5c3ac87690046 0x5c43b640d5801a 0x1b1435387690eb2 0x5c3ab87650a72))) (q (q (w 0xd4439640d7801a 0x2ac06b81dd0273 0x19bc60e86e701aa 0x14e415084bd0d4e) (w 0x1d5c3ac875d0ed2 0x5c01187650eda 0xc5c5e640d5801a 0x516213840d060e)) (q (w 0x8c00680f10eb9 0x7cc1ca8bcc81e3 0x109c1a887470922 0x1c020a3c28f0d6a) (w 0xa5a0b1c767070e 0x1ad42138483020e 0x124422b8107851e 0x224c078814702c6))))) (q (q (q (q (w 0x3440a280ab0422 0x35401180790ac2 0x51e1a8874481e3 0x9444a986270b51) (w 0x1bfc0d1867f0bf2 0x1d943f78811028e 0x17a40a280ab01e2 0x109c00686850382)) (q (w 0x8c06a807901a2 0x28cc194811481e3 0xb7c18b81590ac2 0x10342fe83b30612) (w 0x34421389fd0c02 0x3c401180d500f2 0xa5c5758a3281a3 0x344067862105b2))) (q (q (w 0x354213802300f2 0x33e078886301e2 0xe5c39c841101c9 0x10642358717016a) (w 0x8c00687590fce 0x34ec21f823e81a3 0x1f4c07f86f108d6 0xa7c01187750eae)) (q (w 0x39622082a10cde 0xa22078c5fd123d 0x7e417384ab0942 0x5043a3849100fe) (w 0x1584157887b0b0e 0x203c1d8881280ff 0x17f44cc40ff8efe 0x10c380832902b2)))) (q (q (q (w 0x230c01180ff05ce 0x9440224115855e 0x724485832902de 0x116011800d0ece) (w 0x2ac013839d123d 0x161c07f82e7022a 0x2ac05841158046 0xca40ac811501e2)) (q (w 0x3fc17380430e02 0x161c072807f008a 0x33c15788c3053e 0x35401180790ac2) (w 0x2c60a0874480ff 0x30744a18311082d 0x1bfc0e9805706f6 0x1fbc3c588110162))) (q (q (w 0x161c006807f0eca 0x35415788c312a6 0x150437840578046 0x1f4c07d80431a76) (w 0xabc461829f0eae 0x1fe01182a10cde 0x34d2058c1411c21 0x35405887610282)) (q (w 0x10c70c40b180ae 0x161c011856101fe 0x112021c2af1186 0x1fc05880430ac2) (w 0x354067829f00f2 0x10e02b886300ae 0x9840118a15020d 0x11602180d50ac2)))))) (q (q (q (q (q (w 0x151438180ab070d 0xca43a481590282 0x211c022829f0b46 0x205404f87690ac2) (w 0x224c00d87c91082 0x35401180430422 0x10e02187691cfe 0xa0c066869b0151)) (q (w 0x9d2022c75d0eda 0xa7c481848f01fa 0x19bc60e86e7008a 0x12f44a9887b0d8a) (w 0x1d74157827b0542 0x3400b876d0eb2 0x116021802300f2 0x17c4648824112f5))) (q (q (w 0x109c048826f08a2 0x11642c1405782ce 0x10c10b804480f3 0x5c03c8744808b) (w 0x10c00680450eca 0x10ec0938102808b 0xd9c39383750e92 0xabc00088c3016a)) (q (w 0x15c14f85a3044a 0x1da440a8841002e 0x110402287c90f26 0x10c011801b001a) (w 0x1a6c0fd83628003 0xa7c2a080458eda 0x254c60e86e70272 0x1d743b482af097a)))) (q (q (q (w 0x3400b876d0eb2 0x8c06f40578046 0x190a03cc0010086 0x403c807f887a) (w 0x10c02b85610932 0x158424c807e80af 0x15c3b2801700f2 0x6021800d0002)) (q (w 0x1fb43ac80370fcd 0x239455e813b17d6 0x8c0068001055e 0x8c2cc87568087) (w 0x2fac02183f900af 0x400681411aca 0x1cb2021c02301ae 0x73c2b5873d0b2a))) (q (q (w 0x1d240e280c500f3 0xabc4a988e50086 0x1b9a021c0010046 0x2a434d854106da) (w 0x1d643ae8769097a 0x3400b876d0eca 0x10e02180010046 0x3440e28097053d)) (q (w 0x1fcc3ac87e70fde 0xfe203fc023001a 0x504048cd6517d6 0x402b8023001a) (w 0x25c03c8748812f 0x230c2f0807f018a 0xabc150895311ca 0x10e00080230086))))) (q (q (q (q (w 0x24203cc1210001 0x402b8023001a 0x1fc0a08e6680ff 0x10c03c821f00ae) (w 0x441dd40018002 0x10e2c480008023 0x129c0a481931431 0x1d5c3ac87630e9e)) (q (w 0x10c00680170036 0x145c0e340798002 0x8c0008d6504c6 0x1da203fc7df001a) (w 0x1e6006801700f2 0x50455e8517027d 0x23940068001038a 0x8c0218079055e))) (q (q (w 0x13e430184f68123 0x5240c982870626 0x73c02b80c50ad6 0x4253801b0122) (w 0xabc47289530b0e 0x10c03c828f0d6a 0x15e0a087388003 0x403f81410e91)) (q (w 0x1b9a000c04300f2 0x15040464043849e 0x194157804512a6 0x1d943ac80010eda) (w 0x10a022c00d002e 0x24fa021c75d17d6 0x150400680010356 0x15845f581e280f3)))) (q (q (q (w 0x5c03c84e9008a 0x162203fc023001a 0x1fc15788e5014a 0x5c011804500f2) (w 0x36a2022c059001a 0x10ec42d8dc307ca 0xb7202cc7d5127e 0x9ac6438d1513aa)) (q (w 0x2a940848ddd0876 0x11408c8023001a 0x16400d80010c8e 0x191c0228119001a) (w 0x1444000c01b0002 0x1660458000808b 0x17ba03cc54f0001 0x403c807d0d36))) (q (q (w 0x5c02c86e70eb2 0x4c40ed4059801a 0x5c02c872c80ff 0x1fc02e4017801a) (w 0x16600b800d0002 0x164084808b127d 0x5e00680170002 0x10ec02d826b1251)) (q (w 0x166000801700fa 0x16e21381ed0001 0x314a02ec4691465 0x109c00083af08ae) (w 0x6c12287b680fb 0x38441ba805c8037 0x16400d805b046a 0x2ac20682df001a)))))))) (q (q (q (q (q (q (w 0x109c03c80230b36 0x2ac4fe807d002e 0x8c03c80170b36 0x8c0068ac48037) (w 0xb6c0a08bea80b7 0x17600b80230e7a 0x11d41fc814109f9 0xc9c2f08061126e)) (q (w 0x178402d843300ba 0x16400b800d064e 0x6c14f802300f2 0x143c1ac87668037) (w 0x1d5c2c380010a4a 0x1b4c3b287630e9e 0x6c00b800d11ee 0x11400b8001005e))) (q (q (w 0x401f80168003 0x3607b864a8003 0x200bc2850001 0xd3c2da401b852a) (w 0x2f3c149845f1332 0x64400d40238002 0x3c0be8e0c807f 0x834000400f8002)) (q (w 0x1661098000808b 0x202dc19d0001 0xa6c000405d81ea 0x1f6148800080f3) (w 0x203fc2930001 0x664000408b8432 0x24608d8000811b 0x204bc21d0001)))) (q (q (q (w 0x256c000409f8336 0x2a64f58000814b 0x2058caf30001 0xfa400040b58312) (w 0x33e26c8000819b 0x2068c9670001 0x5c19f40d599e2 0x396359800081af)) (q (w 0x2078c0170539 0x68400040f595de 0x3f6592800081f7 0x207fc1ef0001) (w 0x188c00041038c32 0x4564438000820f 0x208dc65d0001 0x5c2ea4121896e))) (q (q (w 0x4c60b98000824f 0x2040c0810001 0xa4000413984b6 0xe00180008053) (w 0x7a209fc2490001 0x50c0004141802e 0x5165ad80008287 0x2004c0090001)) (q (w 0x38c40004147829e 0x52600b82f48003 0x61208bc017022d 0x117c1fe4017802e) (w 0xba42ad414f979e 0x21605c8085010e 0xb02043c30b1411 0x372c128845b02d2))))) (q (q (q (q (w 0x21a0b1c8111032 0x3840904087811a 0x31e442240e184d2 0x35606a807e82cb) (w 0x16603f80590af5 0x1d620b4c6591411 0x1fa0b8c7551426 0x64403e417383fe)) (q (w 0x21e2a7808680fb 0x6c22b83fd0899 0xd7c24141798096 0xa8c3f8417d889a) (w 0x50c2a78058830b 0x1fa02cc08d0ac2 0x164003854f02d2 0x1d8202cc08d0ac2))) (q (q (w 0x1d943b3875d19b6 0x16602c801a8287 0x10441d0827f1065 0x2a640b18a2909f2) (w 0x9442b683a70b66 0x32c09c800101fe 0x1fc16082c90096 0x1b1424c81910006)) (q (w 0x48c5b6805d04f6 0x5e4046811b1a46 0x1944088412380b2 0x9f401e813682c7) (w 0x10a426a80a701b6 0x306c51d82d706b6 0x1c0658c130b66 0xa842f08162807b)))) (q (q (q (w 0x95420c40a78146 0x195c3318a5508b6 0x18d4150865f014e 0x442053c0a30422) (w 0x29c2a080ef14aa 0xf4051859303fe 0x84431a804b0122 0x48c07f8105000e)) (q (w 0x348c0bc805d0932 0xf604680590236 0x1242a080cb0be9 0x7643b487590eba) (w 0x1b1435387650eda 0x52c01e404984f6 0x12c09181790092 0x5c43b6403d80b2))) (q (q (w 0x6c2a7803c8093 0x18c001812a807b 0x20202ec03d00b3 0x52c16240818232) (w 0x24601e81190036 0x30c05b841101a5 0x191c03281850286 0xabc4cd828f007a)) (q (w 0x5e4048856100ba 0x6ac084405d807e 0x5ac048c1190082 0xf602e803d0102) (w 0xf40468543001d 0xe3c051400f8036 0x5f202ec411084e 0x308c1ce805d08ae)))))) (q (q (q (q (q (w 0x1584150866f0096 0xa5a02ec0cd007a 0x4da040c5270612 0x11a42d4827100ee) (w 0x28cc16a831b063a 0x52c23d808107be 0x33c2138621024a 0x1fc0368a0880ef)) (q (w 0x158401e80770146 0x33c025805d001e 0xaa007c54f0036 0x192c21e8583016a) (w 0x59c2b0804b010e 0x3e01e800f00ba 0xcd2015c173037d 0x20344098491074a))) (q (q (w 0x15ec045403d9022 0x1584007807f008a 0x348a025c01b011a 0x3c070808d02de) (w 0x16242a7804b0036 0x2b5c42e8944801f 0x2fac03481bd1a3a 0xb02025c2af11ca)) (q (w 0x14640e18c13045a 0x1c0058409174e 0xc111810b012a 0x1e00d800f00fe) (w 0x1db442282f90e0d 0x8e453b826480bb 0x2522034c28f1196 0x150438b406d8a32)))) (q (q (q (w 0x12f429883b480ef 0x1fbc3fb87b91292 0x95406c87c48103 0x3141dd856b1a9e) (w 0x9ec35381cf1256 0x64403682af11ca 0x1b6007800709ba 0x1b43f9814d00bd)) (q (w 0x5fa02fc007001e 0x1b2c0dd837500a2 0x13e42798081039e 0x1a9c02d81910782) (w 0xabc43d88e504f6 0x17c0038119001e 0x2b5c1de8d5880a3 0x191c028805b8ed2))) (q (q (w 0xa3c465805f00ca 0x15ea028c007001e 0x3c202fc3c10352 0x14402f406d818a) (w 0x217402c806a80a3 0xd2c4728ad7128a 0x3c6b282af0096 0x12e0c8800700a2)) (q (w 0x6a028c149047d 0xeac3f8404b8096 0x1663f787f70f72 0xbe404e80770de5) (w 0x232c3ac87ef0fee 0x1332035c00f051e 0x6b400c80ef0a82 0x191c007811f023a))))) (q (q (q (w 0x1db44c880188103 0x232c03580810eca 0x3c157828f11ca 0x12a00cc64700ca) (w 0xbe4379800700ae 0x1c3ac87ef0f72 0x17440d6406b801e 0x1ab401f800f039e)) (q (w 0x2394062802d0c7a 0x1a9c0e7856b055e 0x206007806b04f6 0x39c04085190f79) (w 0x21e007806b039e 0x1d540ae861101ad 0x31426e80870eca 0x73c2b582af11ca))) (q (q (w 0x3c13d86a700d6 0x6440448092810f 0x5c07c801b0f82 0xa9c04082e90f8e) (w 0x1734108804b0b0e 0x2394062800711ee 0x1ac0e7856b055e 0x21c007827b0d4e)) (w 0x2f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1966192),(1,1753281),(2,14161666199),(3,1035934029382582387),(4,136901479989383),(6,9187496482084272357490),(7,46),(8,55314924035919190256115744),(9,136903090692231),(10,1121525514328285298),(11,594280738807035927121830871071),(12,614087779804545900193663238177),(13,170),(14,517972787932028935),(15,16175030487),(17,1117013117936951453),(18,121506504794145),(19,47834259308566),(20,117661637206151),(21,170428060852246),(22,30225543778783187941187601),(23,16712081522),(24,9187559541272330174494),(25,9187564034427402395801),(26,1072086299564918101250582765585),(27,326702976636951502266725780632827003658254),(28,1085480772779491361),(29,75264487762134817983553650),(30,579425459663894031270331211854),(31,43),(32,10738704537),(33,510074821684515373414462382110),(34,12282405043),(35,1581239),(36,9150449851747172352030),(37,9150666050926559002739),(38,7464753769368126177029977337618449),(39,132506587021328),(40,262474420197709230964245520398),(41,2454456319384417372527687511588895),(43,136902083747904),(44,59487983428382149631265757362351767599),(45,51512615468527934865267476648446844975),(46,74961886966965239848296495),(47,9150666053125447966835),(49,1761313),(50,704545),(51,1072086299564922611997035716622),(52,8486186851839771033647),(53,72544035498905752822489152),(54,1360219035572641839),(55,827013769789359056078831476767),(57,616566683599771424287813656690),(58,9187519004480523280431),(59,105562847576088),(60,98415552807026),(61,299615645498780756036223762457),(62,1458219),(63,178),(66,916146359717950851494646571027),(71,2332742054721878788405404268511246),(72,12886188065),(75,12013690994),(76,2028466291749552971558727704526862),(77,968391028141604887),(79,11611234443),(80,7464226349789387355821756234801186),(81,14362787926),(82,1499283),(84,1925259),(86,4427723038579629817890),(88,1925293),(98,1360219033223684131),(99,2398324453952643661847),(100,1360113478899384334),(101,995415378846400626),(104,1515701),(106,12282331304),(111,1121516168412774514),(113,14295474290),(114,1040432681274671254),(115,55009039670789640770813983),(116,15839486152),(117,36574175471421784959795225),(118,1002817873374779577945752330262),(119,1116998272919207993),(120,819234),(121,58830449360938),(122,12282298507),(123,9187460451088028811378),(125,1035928529676689455),(126,12282052742),(128,8855256894083166822423),(129,1499250),(131,117661972979827),(132,105563317993505),(133,950359589014364275),(134,1053936882281431087),(136,1490998),(137,69955653855569445169670854628402978838),(138,128657558978707),(139,1072090532207275337998464704534),(144,136901547188390),(147,513465336524455954),(148,1794081),(150,1080992568866095151),(152,1499309),(156,124259243548786),(159,819738698756382743),(160,7600927852064342925327),(162,106113610752145),(163,15772082310),(167,120410349068445),(171,1035920284480225327),(176,136353670209681),(178,9150639029324633497699),(181,12886179873),(182,8523287576497140080755),(183,1121528264047124661),(186,1053962164874338334),(187,16174653495),(189,14564384972),(192,136905372663886),(193,544999332492271641),(198,279804674422274725315143262222),(202,35737886392352),(207,8486326530504804843567),(210,70730241085224981237751855),(211,59485386977857125768486055215932629015),(221,1360113478899417102),(222,1360112928808026126),(234,1286297),(235,4132521067661337313296),(239,72544035498868365467181078),(240,14698602610),(242,1080899647985541144),(245,8486367044206531452959),(246,1121528812863414350),(254,8634112159971199967296),(256,16711680033),(264,432),(272,247614305093061503704348508178),(273,819754100241612915),(279,2332724709052263382128670418395158),(281,503677388429974213412066381604505143140386),(284,1396146674501828646),(285,1396146674501730326),(286,1396146124410372118),(287,17594266599438),(289,13577312604388730609711),(303,54978467217414),(307,864790096045736000),(310,166029410197518),(311,120410953375858),(317,413),(327,420),(331,8486475169637500330190),(332,416),(336,428),(337,7342801794834034060705374474338346),(338,1072111384775679615552410804238),(339,8782530966035846037480816169443342),(342,15705333875),(343,424),(344,3724368744993824620565539639631365104235331598),(346,1121523315506864242),(356,9150684070826116391064),(357,222653386473478),(358,224852409729030),(360,213857293451270),(372,8634112154473641828406),(375,30226318681666765529038854),(377,118761685901513),(381,463925740354986002),(383,14429650968),(384,517972787999858726),(385,132503365599286),(386,1116998272918429726),(389,16712114290),(403,28724166703),(404,517972787932479526),(412,544999334170386520),(416,15772360919),(419,14942074387581001416719),(421,26391433527334),(424,14429692049),(426,70730646814484620961529886),(456,1103501769634365555),(457,827014676889565655717609332750),(467,134704335839346),(477,508942495779250208),(480,136355281010803),(483,19647110820264355939139598),(488,1837534626181881928),(492,132506587021336),(494,517973337956999210),(499,70730646814484620961644594),(502,1666451723256750181),(507,69521278372140892583297054),(511,1085473072976502815),(515,8043645166094993940544),(517,11437499269896189689875),(526,64986847178257875573334160),(528,136903762043084),(529,986406525491798130),(547,75264487744112722690883698),(548,990912328974811250),(569,702640711069343775),(570,86441406191725022686732313),(574,34760565381048965578145826),(576,74961333740300453238218782),(578,136904701305001),(582,2914833287466285522969),(585,513468638348206114),(588,15705358563),(602,136904701575282),(608,118210453307537),(611,105563854938145),(619,12322906976431257542670),(623,463901001343385614),(635,16712040562),(639,213312772874316),(646,198464130662406),(662,12618117929806504124441),(663,1080977167783157775),(672,1253521),(680,450390201588768791),(690,136904365719666),(691,1099002568590942322),(693,202317723639856),(697,8892366592403075424370),(701,9150666053125447975027),(705,16711909490),(706,1121528812863414441),(711,11142914320168420458531),(714,279804674938864631319263182879),(718,463901001410535438),(721,8855473096552094556231),(723,355810211233259542),(738,132504104575091),(744,11142297321521979711530),(749,27448344610),(752,3514655),(753,3547439),(760,1017933926738837618),(765,119309226369078),(768,569518312461471699435135221875),(771,27112800290),(782,594269252609454745176567570470),(788,14508844000472858901004302),(794,3547447),(795,70730241085243671257890931),(796,14698537099),(799,70730241085246973819846771),(802,3547457),(803,12214255649),(805,136904365981810),(808,10551929453568162258958),(809,15705055389),(815,3514703),(823,3514711),(826,1504317179809054734),(835,3449191),(840,986405979695497331),(844,132506855489614),(845,1116976274834137118),(854,96718234826095207838384153),(855,299615645461887276137289482254),(858,3449203),(865,16175014097),(867,16711885004),(872,9150666053125783519347),(873,3416427),(876,70730646877534465519370282),(880,108203325485551235583762470),(991,972895730502393991),(1002,136899936362641),(1068,14832836817),(1075,2941215),(1085,3481959),(1097,3547423),(1101,11806425149669892284448),(1109,11437526296992653131814),(1110,118211527385238),(1111,106114953076896),(1119,98967590600734),(1125,3449143),(1128,864771402066083904),(1134,1810632),(1138,3481903),(1146,3383607),(1157,1035941169831927838),(1167,1794258),(1170,136905372303390),(1183,105563586494497),(1190,1053905541636317214),(1200,1116998822540869784),(1213,136904768585912),(1216,13208332681418425950255),(1224,864791192133902366),(1229,3481963),(1241,7969961829223347151000),(1260,14765596832),(1264,136902151110825),(1270,1999067),(1282,106114885968032),(1288,1974477),(1289,544971292731113504),(1297,1999048),(1308,15772319944),(1318,1080992019110232231),(1335,98968060395688),(1340,8043600130098720235574),(1355,12322780866295170981919),(1359,200118633341009),(1360,1072128616654514500039738646542),(1363,10551830369978246414353),(1365,14765744203),(1376,1630361895557636170),(1379,109412029912708484048838735),(1413,134156593627341),(1431,1121523865061089449),(1445,16712040629),(1506,6643924998),(1507,132504104665261),(1525,113259361722383),(1534,927847080649941007),(1546,132502694854686),(1566,7969961829223346929810),(1567,14228791441),(1568,9187577558973266985127),(1583,9187460452737296728210),(1585,130304208887976),(1622,927841582420713487),(1624,132505916735669),(1630,13208386729564038815782),(1638,106113676853264),(1639,7121168354119737008158),(1683,8486430115490425069607),(1696,810742502202146832),(1697,1035926881885814886),(1703,9150620988537844391975),(1707,100949106358957323512569887),(1710,23878056036510077672480790),(1718,1035911484024561697),(1757,120960776306895),(1759,13892821145),(1767,108816532174566936611143718),(1780,136905305702581),(1786,123323642009942486707617830),(1806,118761283231944),(1824,1080962878159519856),(1831,108203104088588605979025455),(1838,134156526633141),(1851,131957100216437)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573632 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1d943aa803f0ba1 0x239403581cf002e 0x5e000800f055e 0x5a035c1ff00f9) (w 0x1e02580070402 0x88c287800b0219 0x2e00d807f0b8a 0x5e00385010781)) (q (w 0x8bc04280bf04bd 0x1fb43f8815d08fa 0x1d643f787b90ef2 0x1392025c28f0d6a) (w 0x8fc27c8085178a 0x20fc0da81b10782 0x353c0ae815b1426 0xa3c35a82af1336))) (q (q (w 0x8141a3407d801e 0x212c41b86071156 0x144c3bf40818f1e 0x184040808788fa) (w 0x20614788cb09be 0x2fc18084a104bd 0x1ad411f8051010a 0x8ca044c13b051e)) (q (w 0x654509883d02ca 0x20409d80890366 0x1ad4157887b0a4a 0xd1c0de4081851e) (w 0x81430380bf04be 0x211412a88ab0476 0x1f4040878b106a 0xa3c46582af11ca)))) (q (q (q (w 0x13e41e0407d801e 0x6c4033408b87ba 0x8412f4067836e 0x6cc11f8085011b) (w 0x19c258828f0d6a 0x21ec17482110f86 0xc0a049c7c5055e 0x1f1c045809301ce)) (q (w 0x1f6007807d0f8a 0x574045806b0471 0x1d543b687671322 0x232c025807d0eca) (w 0x1c0058017051e 0x69c1174017801e 0x1fc40fe815d08fa 0x1fbc3dc87790fda))) (q (q (w 0xabc43d85250eb2 0x184043869880d7 0x8ca03ec15d09be 0x6542488e4f0942) (w 0x22403081b30d32 0x14940ae807d0276 0x1ad4157887b0b0e 0x9e4019407d851e)) (q (w 0x123406187230146 0x350c28988110b4e 0x13fa019c17700fa 0x3cc0af834d05a2) (w 0xabc47281bd07ba 0x373c175850c80fb 0x20c03e81b10652 0x6042d3806101ce))))) (q (q (q (q (w 0x1f142fd82e90f8e 0x161c29280330ee2 0x3052019c2af10f6 0x1ac019875502ee) (w 0x2c00b85870a1e 0x142005c007001e 0x5e15788e504da 0x21405f82cd1be9)) (q (w 0x57414786b5047e 0x5c24882af10f6 0x5e15788e504da 0x8418882cd07a1) (w 0x75a019c3290602 0x1462ce82bb0fda 0x1ae3f7811d07b1 0xb1c1ff807100a1))) (q (q (w 0x464292859d0396 0x7c46a0405184a2 0x21e5e382c703ea 0x15404385130071) (w 0x94409e805100c2 0x4640ae823b047a 0x232c03286470186 0x1aa01cc00f051e)) (q (w 0x18c00380390006 0x97c23e40398016 0x1d3c4c8823b017a 0xbb414788cb0ec6) (w 0xc056815d0652 0x1d9c72783290622 0x574157887b0a1e 0xe43a787630eca)))) (q (q (q (w 0x2c03180650c8e 0x1e0038525001e 0x1fc11484ef0b5d 0x3972005c0070036) (w 0x2c01cc07f0452 0x5741a54051800e 0xabc47281ba80d7 0x22605c840a810f)) (q (w 0x8fa049c0d10581 0x144c40840958aa2 0x20d43c5809500c2 0x25600780510eca) (w 0x1b62035c03f00d5 0x18427c81b30a26 0x161c4928b4b002e 0x5e2928155001e))) (q (q (w 0x8ec23e82050119 0x305418283291156 0x2043a787630ece 0x72c04980170096) (w 0x55404a815d00d6 0xa3c4658051000e 0xbea00bc00f0016 0x2394064823f010a)) (q (w 0x12e14786b5055e 0x1f0c02585131959 0x12c2025c7550f8a 0x21416582fb0042) (w 0x1ad4157887b047e 0x6cc23e4021851e 0x181c010806b836a 0x1d5417487c70096)))))) (q (q (q (q (q (w 0x5c3b887c30f8a 0x5e00780510016 0x32c2010c4690049 0x464003802113b2) (w 0x15046b64021802e 0xc3b281eb0fde 0x224165402580c6 0x128430382ed0eda)) (q (w 0x393c19486e1018a 0x57402d801900b2 0x232c00180251bd2 0xabc14788e510f6) (w 0x19432380210016 0x3c003801700c6 0x2e0978144800f 0x5e0388ccd0981))) (q (q (w 0x6609d858f0ef1 0x203400d814f0e79 0x184407860701da 0x8442f180191126) (w 0x3c003851d021e 0xaa010c0070a22 0xb0438d82510166 0x2fac31a81410016)) (q (w 0x144428e82110072 0x1c00780610042 0x102421782fe8017 0x6c03f805f0216) (w 0x2cc06180a30072 0x2a5a010c23f0156 0x3c16f806f080e 0x862888020804b)))) (q (q (q (w 0x82015c0c70191 0x1b9a005c0070016 0x13438580218a82 0x1a9c31e800f0d5a) (w 0x1d8463180e88097 0x1d40e584d713c2 0x22bc02f8087199e 0xc01c801b0322)) (q (w 0xab4003804b0eb2 0x197c10885e304f6 0x1da400787670542 0x14743ae404b8016) (w 0x12e00580070096 0x12c028c511000d 0x1ab42a0870a8097 0x1da413d863d0eb2))) (q (q (w 0xa02cc00f17d6 0x3c5f58059002e 0x147400580510096 0x29e454b400b800e) (w 0x3c20682df00de 0x197c05587b90006 0x1dc4150823f031a 0x17ec3de800f0f86)) (q (w 0x14428e87c90f8e 0x5e0058755000e 0x2c00b851d1959 0x1c28b8007001e) (w 0x5e011801a8017 0x18410882a50b4d 0x204405088188047 0x2932028c56b0097))))) (q (q (q (q (w 0x9a4597812109a6 0x3904537801080b3 0x4c4004815704ce 0x109c02c804702de) (w 0x10744564011801e 0xa5c1d78a39187e 0xd0422b8483090e 0x1ce202dc047002e)) (q (w 0x2ff43f6803706a2 0x8442f180190fce 0x17e007800b008e 0x226c0e7802300a1) (w 0x9ec35382110c8a 0x2a841a8874880a3 0x6402f80510a5e 0x3c02382110bc6))) (q (q (w 0x145c005801109ba 0x2c00480fc8023 0x12a028c0a90162 0xeec0e7856b0b2a) (w 0x51a025c27b0d4e 0x1da02fc1310012 0x1fb43f4803708ea 0xa842f087e717fa)) (q (w 0x11c10885e30032 0x355a01bc00f0016 0x2ec158406f9556 0x210411f80530b46) (w 0x14bc40a884f1046 0x178c00c804b1072 0xa8410880370cbe 0x1374007800b008e)))) (q (q (q (w 0x4602885170022 0x242c38585410085 0x16c25e875f00f6 0x145c3b2805f0eda) (w 0x11c3ac8769039e 0x10e008800f0016 0x164208842707ed 0x2843b6816f117e)) (q (w 0x10c13d83bb0d4e 0x1d3c26e800f0262 0x2c02387590ec6 0x4428b87650ed2) (w 0x10e0e780228023 0x1214025c13101a9 0x44007812d0016 0x940b680e480a7))) (q (q (w 0x1fc4098804b006e 0x197c3f385a70156 0x3c00580470542 0x54c2bd40258022) (w 0x1c6a01bc1310096 0xeec37b82590a82 0x203c3bf8819005a 0x3c00580250086)) (q (w 0x44007812d00a6 0x4c46f48e40804b 0x1b440724043890a 0x10c11f80ab0262) (w 0x2c012852f025a 0xc2012c011001e 0x9400884850262 0x13401040318016))))))) (q (q (q (q (q (q (w 0x178c32f86a70d36 0x844150827b0776 0x443b3875d0062 0x1da400580470eb2) (w 0x44096800f004a 0x862888011801e 0x29bc0ac82690241 0x20c0cf8033008a)) (q (w 0x1fc43f785a70156 0x242c380470ef2 0x1b0c283854a804b 0x9a4268858512f6) (w 0x2ac0cf804514de 0x3c01185a70396 0x149401281310012 0x2600781310a1e))) (q (q (w 0x2c2c48f856d0079 0x1b1c405810711ba 0x7b421384370862 0x44005850f0012) (w 0x1bc3f440098042 0x8e3f3801f08ae 0x1b4c011803f0545 0x1fc415082990cbe)) (q (w 0x11c3f7800f0a1e 0x8e01080110016 0x120a012c50f0021 0x1a441eb832b0cea) (w 0x7c48f84570c7e 0xb4027401f9422 0x178c030826d106a 0xe44511402d8422)))) (q (q (q (w 0x5ec30084090f7e 0x2084563881a8063 0xcc06082ca8067 0x181c2ed86a3153e) (w 0x18413682990da6 0x169c04182110bc6 0xc41c983ed001e 0x294508801f005a)) (q (w 0xa3c35a82a10cbe 0x14942d380ab00c2 0x234194401f801e 0xa9c041807d0362) (w 0xb62488211047e 0x22c2c680671979 0x1fc0ff80450aae 0x1244016806b032a))) (q (q (w 0x203c3bf88191026 0x1a1c35a801f1022 0x2c0128211051e 0x8400780110a4a) (w 0x2492004c0230012 0x2400580110262 0x4400b872c8023 0x2b0404740178012)) (q (w 0x1d3c00b876102ea 0x1b4c4a687670ec6 0x1d943ae80250532 0x32f200bc0090042) (w 0xd54045858d036e 0x65403f81ff008a 0x1d643a7801700d6 0x443b6800b008e))))) (q (q (q (q (w 0x9414786870ece 0x240108765001e 0xf9c0a88e768013 0x67c46881ff01ea) (w 0x11c11f80ab01f6 0x4628e85130026 0x1bca009cc410241 0x3c008805500ae)) (q (w 0x240058051008e 0x178c00c80f08023 0x20e200bc0470422 0x7e25084a30486) (w 0x3c2898011002e 0x2c004827b0d4e 0x5e31c80fc8023 0x22010cdbf0e71))) (q (q (w 0x146401b40238a3a 0x144c00580090022 0x146400440118012 0x12fc00e82ee804b) (w 0x73c25684b10192 0x484240824c803b 0x1d3c1f5801d02b2 0x94402387590ec6)) (q (w 0x15b40098036803b 0x5c3b083a50aaa 0x94400e875f0052 0x1d641b087690776) (w 0x8442f1894d008e 0x1d9414786b50d0e 0x4401287670046 0x144c0058009001e)))) (q (q (q (w 0x2e09480098012 0x4603f8a050035 0xddc11040138232 0xe9407c8099004e) (w 0x1fcc08987eb0826 0x1f9c5fe87790fee 0xa3c35a83ed0186 0x178c03640178006)) (q (w 0x9ec353801f0422 0x18dc04f81a4803b 0x145c03181150036 0x80200fc00f0012) (w 0x8e00480630006 0x1943238063002d 0x3c004801f0046 0x1c288800f003a))) (q (q (w 0x5e0238200800f 0x1fdc29680410e2d 0x1fac1d28739002e 0x11c150866f0232) (w 0x240058065000e 0x11cc2a0893e802f 0x11c048401d8012 0x1c00b8047003a)) (q (w 0x4c00440078012 0x641f680f08027 0x84414785e30d6a 0x2c004800f00c6) (w 0x1e00385130026 0x1c3b1874f01e1 0x582004c103000f 0x1c0b5810901c6)))))) (q (q (q (q (q (w 0x1c6c12987bc8017 0x5e2d3800e8027 0x6606f80070569 0x2cc00ec1170421) (w 0x5e09f8016803f 0x442011c7b90fce 0x744084017802e 0x4fc1dd80010a22)) (q (w 0x1c00b87bd0026 0x2a009c023001e 0x4640b581090faa 0x8ea009c0130017) (w 0x1a40ae8127015e 0x18d43b485110eca 0x3c00382110776 0x1c2c12987630e9e))) (q (q (w 0x4c3ac800b0eaa 0x1c00c40098012 0x5e003802e8027 0x661dd810103bd) (w 0x3aa011c5190011 0x1fcc3f787f702ba 0x3bc00c87170f72 0x9628e80088033)) (q (w 0x1c5c3dc801f0fdd 0x1c081800f0eb2 0xc2c2b3803a803f 0x8c01284990012) (w 0xeec00f4027800e 0x4012802701de 0x144c0038103001e 0x27b407b401f8012)))) (q (q (q (w 0xc2c2b2864b012e 0x1c01280230932 0x3c0128019003e 0x1c081801f0146) (w 0x6428980088033 0x216422440098016 0xbf4211833306e6 0x17c461e80790842)) (q (w 0x1c081826f0272 0x13bc00d400b8c72 0xc0f080cb0b66 0xa00cc0070012) (w 0xe9c4d9401b83c2 0x7e001804700fe 0x10443a681830e69 0x4c164856d003e))) (q (q (w 0xc32982ff0a22 0x4e0038009008e 0x4b400f850702f5 0x32c2d980130b62) (w 0x3c00180190036 0x1474009c009000e 0x1462f84468033 0x13dc005864b06ba)) (q (w 0x126409c85130b06 0x1c00480030a32 0x4d412b805c800b 0xc000806905fe) (w 0x3c289803912c2 0x64002807f03fe 0x2e00980090a32 0x2c3e283390f99))))) (q (q (q (q (w 0x1fc1d38c3d0822 0x4e400282c90ada 0x146428980010932 0x2402380070006) (w 0x3a001c0190026 0x52002c007003a 0x2602004c003000e 0x168c420865110ce)) (q (w 0x20e424987690a5e 0x2e00780070f26 0x2062009c0350ddd 0x8ea00acd4f1aba) (w 0x18f403088f51a4e 0x5412a889b078e 0x3c28c8015839e 0x1606180048033))) (q (q (w 0x26001843b0011 0x163dc80050fdd 0x30c00780150015 0x1ef41bd86ae8017) (w 0x1f343e286ef0f92 0x79428c8beb0016 0x28c28b80050a1e 0x1c007854103c2)) (q (w 0x2426e800301ba 0x1fcc25e861c800b 0xc3f385410a1e 0x1fbc0ae80090fee) (w 0x6e00787b90a2e 0x6e00d80210005 0x2ac4568e1d0735 0x15cc2418001002a)))) (q (q (q (w 0x145c00784290196 0x560018541000e 0x54051850f0015 0x24002851709ba) (w 0x36ea002c1110036 0x446e80190136 0x1c214850f05e6 0x9546a740018006)) (q (w 0x1540e683c70c52 0x405180c30dca 0xc00785411b7e 0x2400d80050a2e) (w 0x2402440018222 0xc2a086e7039a 0x40c00780010eb2 0x4642634001800e))) (q (q (w 0x60018001000b 0x34217807301bd 0x1c2b2864b012e 0x10ec25a40098006) (w 0xa005c003000e 0x1c2c1400d83aa 0x5422b8008802b 0x1f0c0094009802e)) (q (w 0xac55340138ee2 0x23943728055039a 0xc9c2f08739055e 0x84439c8013001e) (w 0x340018541001e 0x2c24c8008801b 0x1d6437381cd0092 0xc0078541001a)))))))) (w 0x40c00180050002 0x4cc0084001800e 0x30002 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h61 h62 h79 h95 h97 h111 h112 h114 h123 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573632 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4091,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1247,Z2205,Z3489⟩,⟨(R u13 (R u1 Z411 1) 13),Z1445,(R u112 Z2479 112),Z3773⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z1792,(R u126 Z2781 126),Z3913⟩,⟨(R u82 Z999 82),Z2041,(R u126 Z3004 126),Z3994⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1283,Z2252,Z3546⟩,⟨Z497,(R u63 Z1557 63),(R u34 (R u18 Z2557 18) 34),Z3813⟩,⟨Z794,(R u98 Z1837 98),(R u127 (R u119 Z2852 119) 127),Z3932⟩,⟨Z1064,Z2067,(R (R Z3118 u123 123) u128 128),Z4019⟩⟩,⟨⟨⟨Z185,Z4154,Z185,Z185⟩,Z1370,Z2276,Z3617⟩,⟨Z530,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2670 u20 20),Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),Z1898,(R u119 Z2891 119),(R Z3951 u14 14)⟩,⟨Z1156,(R Z2111 u97 97),(R u63 Z3269 63),Z4040⟩⟩,⟨⟨Z320,Z1425,(R u126 (R u112 Z2367 112) 126),Z3688⟩,⟨Z585,Z1751,Z2710,Z3886⟩,⟨(R Z938 u20 20),Z1958,Z2948,(R Z3971 u79 79)⟩,⟨Z1214,(R u98 Z2157 98),Z3337,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1256 u26 26),(R (R Z2219 u111 111) u123 123),Z3496⟩,⟨(R u13 (R u1 Z423 1) 13),(R u30 (R u13 Z1453 13) 30),(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3789⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R Z1796 u97 97),(R u126 Z2794 126),(R Z3918 u14 14)⟩,⟨(R u82 Z1009 82),(R u112 Z2046 112),Z3082,Z3998⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1323 82),(R u112 Z2256 112),Z3560⟩,⟨(R Z510 u66 66),(R u63 Z1566 63),Z2604,Z3828⟩,⟨Z817,Z1850,Z2871,Z3937⟩,⟨(R u82 Z1109 82),Z2080,(R (R Z3122 u123 123) u128 128),Z4024⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4159,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z546,(R (R Z1658 u94 94) u128 128),Z2681,Z3861⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u34 Z1906 34),Z2901,(R Z3957 u14 14)⟩,⟨(R Z1176 u95 95),(R Z2116 u97 97),Z3318,Z4046⟩⟩,⟨⟨Z342,Z1429,(R u126 (R u112 Z2371 112) 126),Z3718⟩,⟨Z598,Z1764,(R (R Z2726 u55 55) u61 61),Z3898⟩,⟨Z949,(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125),(R Z3977 u79 79)⟩,⟨Z1222,(R u98 Z2163 98),Z3412,Z4068⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4108,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1265,Z2223,Z3517⟩,⟨(R u65 Z440 65),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2499,Z3795⟩,⟨(R u13 Z736 13),(R u34 Z1802 34),(R u127 (R u119 Z2837 119) 127),Z3922⟩,⟨Z1023,Z2053,(R Z3092 u59 59),Z4008⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1341,(R u112 Z2261 112),Z3577⟩,⟨Z517,(R u63 Z1572 63),(R (R Z2620 u55 55) u59 59),Z3833⟩,⟨(R u112 Z821 112),(R Z1877 u5 5),Z2878,(R Z3942 u14 14)⟩,⟨Z1130,Z2093,(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128),Z4030⟩⟩,⟨⟨⟨Z300,Z4165,Z300,Z300⟩,Z1394,Z2329,Z3642⟩,⟨Z558,(R u34 (R u1 Z1669 1) 34),Z2691,Z3868⟩,⟨(R u82 Z906 82),(R u34 Z1917 34),Z2922,(R Z3962 u79 79)⟩,⟨Z1192,(R u34 Z2126 34),Z3322,Z4051⟩⟩,⟨⟨Z353,Z1436,(R u63 Z2396 63),Z3724⟩,⟨Z615,Z1769,Z2733,Z3902⟩,⟨Z961,(R u119 Z1996 119),(R (R Z2990 u26 26) u62 62),Z3983⟩,⟨Z1226,Z2179,Z3437,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4112,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1274,Z2232,Z3539⟩,⟨(R u65 Z452 65),(R (R (R Z1499 u77 77) u95 95) u125 125),(R (R Z2537 u97 97) u114 114),Z3805⟩,⟨Z777,(R u98 Z1827 98),(R u127 (R u119 Z2846 119) 127),Z3926⟩,⟨Z1051,(R u112 Z2057 112),(R Z3096 u59 59),Z4013⟩⟩,⟨⟨⟨Z159,Z4145,Z159,Z159⟩,(R Z1363 u59 59),(R u112 Z2267 112),Z3602⟩,⟨Z524,(R u30 Z1618 30),(R Z2644 u123 123),Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,(R Z2884 u55 55),(R Z3946 u14 14)⟩,⟨(R Z1151 u55 55),Z2102,(R u63 Z3235 63),Z4035⟩⟩,⟨⟨Z310,Z1413,(R u112 Z2359 112),Z3682⟩,⟨(R Z563 u79 79),(R u98 Z1736 98),(R Z2696 u114 114),Z3882⟩,⟨Z917,(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61),(R Z3966 u79 79)⟩,⟨Z1210,(R u98 Z2148 98),Z3327,Z4057⟩⟩,⟨⟨(R Z403 u70 70),Z1440,(R u63 Z2402 63),Z3741⟩,⟨(R u13 Z631 13),Z1782,Z2753,Z3907⟩,⟨Z966,Z2017,Z2995,Z3987⟩,⟨Z1231,(R Z2195 u59 59),Z3464,Z4079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4093,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1248,Z2211,Z3491⟩,⟨(R u13 (R u1 Z417 1) 13),Z1446,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3784⟩,⟨(R (R Z719 u70 70) u77 77),(R Z1793 u97 97),(R u126 Z2787 126),Z3914⟩,⟨(R u82 Z1000 82),(R u112 Z2042 112),(R u126 Z3010 126),Z3995⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1285,Z2253,Z3547⟩,⟨Z498,(R u63 Z1560 63),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨Z814,(R u98 Z1838 98),(R u119 Z2855 119),Z3934⟩,⟨Z1069,Z2070,(R (R Z3119 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨Z187,Z4155,Z187,Z187⟩,Z1375,(R u13 Z2294 13),Z3618⟩,⟨Z531,(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2671 u20 20),Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1900 u97 97),(R u119 Z2892 119),(R Z3953 u14 14)⟩,⟨(R u119 Z1159 119),(R Z2112 u97 97),(R u63 Z3271 63),Z4042⟩⟩,⟨⟨Z330,Z1426,(R u112 Z2368 112),Z3691⟩,⟨Z588,Z1752,(R (R Z2721 u55 55) u61 61),Z3895⟩,⟨(R Z940 u20 20),(R Z1979 u55 55),Z2958,(R Z3973 u79 79)⟩,⟨Z1215,(R u98 Z2158 98),Z3339,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4103,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1260 u26 26),(R Z2220 u123 123),Z3498⟩,⟨(R u13 (R u1 Z424 1) 13),(R u30 (R u13 Z1455 13) 30),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3791⟩,⟨(R (R Z723 u70 70) u94 94),(R Z1798 u97 97),(R u126 Z2799 126),(R Z3919 u79 79)⟩,⟨(R u82 Z1010 82),Z2047,Z3085,Z4005⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4127,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1328 82),Z2257,Z3572⟩,⟨Z512,(R u63 Z1568 63),(R (R Z2615 u55 55) u59 59),Z3829⟩,⟨(R u112 Z818 112),Z1852,Z2872,Z3938⟩,⟨(R u82 Z1115 82),Z2083,(R u126 Z3220 126),Z4026⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4160,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1391 u123 123),(R (R (R Z2325 u77 77) u111 111) u125 125),Z3635⟩,⟨Z547,(R u34 (R u1 Z1663 1) 34),Z2682,Z3862⟩,⟨(R u82 Z901 82),(R u34 Z1910 34),(R Z2911 u128 128),(R Z3958 u14 14)⟩,⟨Z1182,Z2117,Z3319,Z4047⟩⟩,⟨⟨(R Z347 u79 79),Z1430,(R u126 Z2374 126),Z3719⟩,⟨Z600,Z1765,(R u119 Z2727 119),Z3899⟩,⟨Z951,(R u119 Z1987 119),(R (R Z2964 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨Z1223,Z2170,Z3417,Z4069⟩⟩⟩,⟨⟨⟨⟨Z88,Z4109,Z88,Z88⟩,Z1267,Z2226,Z3524⟩,⟨(R u65 Z441 65),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),Z2511,Z3799⟩,⟨(R u13 Z738 13),(R u34 Z1811 34),(R u127 (R u119 Z2840 119) 127),Z3923⟩,⟨Z1038,(R u112 Z2054 112),(R Z3093 u59 59),Z4009⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1343,(R u112 Z2262 112),Z3578⟩,⟨Z518,(R u63 Z1573 63),(R u119 Z2621 119),Z3835⟩,⟨(R u112 Z822 112),Z1880,(R Z2880 u55 55),(R Z3943 u14 14)⟩,⟨Z1132,Z2094,(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128),Z4031⟩⟩,⟨⟨Z305,Z1400,(R u112 Z2356 112),Z3649⟩,⟨(R Z559 u79 79),(R u34 Z1714 34),Z2693,Z3875⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),Z2932,(R Z3963 u79 79)⟩,⟨Z1202,(R u34 Z2131 34),Z3323,Z4053⟩⟩,⟨⟨Z378,Z1437,(R u63 Z2398 63),Z3735⟩,⟨Z616,Z1777,Z2736,Z3903⟩,⟨Z963,(R Z2006 u111 111),(R (R Z2991 u26 26) u62 62),Z3984⟩,⟨Z1227,Z2185,Z3439,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4114,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1277,Z2233,Z3540⟩,⟨(R (R (R Z484 u2 2) u14 14) u26 26),(R (R u30 (R (R Z1522 u22 22) u26 26) 30) u62 62),(R (R Z2538 u97 97) u114 114),Z3806⟩,⟨Z782,(R u98 Z1828 98),(R u127 (R u119 Z2847 119) 127),Z3928⟩,⟨Z1057,Z2060,Z3111,Z4014⟩⟩,⟨⟨⟨Z172,Z4147,Z172,Z172⟩,(R Z1364 u59 59),(R u112 Z2268 112),Z3613⟩,⟨Z525,Z1623,Z2647,Z3841⟩,⟨(R u18 (R u1 Z836 1) 18),Z1892,(R u119 Z2886 119),(R Z3947 u14 14)⟩,⟨(R Z1153 u55 55),Z2103,(R u63 Z3236 63),Z4036⟩⟩,⟨⟨Z317,Z1421,(R u126 Z2361 126),Z3683⟩,⟨(R Z564 u79 79),(R u98 Z1739 98),(R Z2697 u114 114),Z3883⟩,⟨Z934,(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61),(R Z3967 u79 79)⟩,⟨Z1211,(R u98 Z2151 98),Z3328,Z4059⟩⟩,⟨⟨Z404,Z1441,(R u112 Z2472 112),Z3756⟩,⟨(R u13 Z634 13),Z1789,Z2756,Z3908⟩,⟨Z969,Z2021,(R u126 Z2997 126),Z3988⟩,⟨Z1232,(R Z2196 u59 59),Z3465,Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4095,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1251,(R (R Z2217 u111 111) u123 123),Z3493⟩,⟨(R u1 Z420 1),Z1447,(R u112 (R Z2483 u111 111) 112),Z3786⟩,⟨(R (R Z720 u77 77) u94 94),(R Z1794 u97 97),(R u126 Z2788 126),Z3915⟩,⟨(R u82 Z1007 82),Z2044,(R Z3015 u114 114),Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1286,(R u112 Z2254 112),Z3553⟩,⟨(R Z507 u66 66),(R u63 Z1562 63),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z815,(R u98 Z1839 98),Z2859,Z3935⟩,⟨Z1072,Z2076,(R (R Z3120 u123 123) u128 128),Z4022⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4156,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1381,(R Z2297 u61 61),Z3619⟩,⟨Z532,(R (R (R Z1656 u94 94) u95 95) u128 128),(R Z2673 u20 20),Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1901 u97 97),(R u119 Z2895 119),(R Z3955 u14 14)⟩,⟨(R u119 Z1168 119),(R Z2114 u97 97),(R u63 Z3273 63),Z4044⟩⟩,⟨⟨Z332,Z1427,(R u126 (R u112 Z2369 112) 126),Z3706⟩,⟨Z590,Z1754,(R (R Z2722 u55 55) u61 61),(R Z3896 u14 14)⟩,⟨(R Z941 u20 20),(R Z1982 u55 55),(R (R Z2959 u123 123) u125 125),(R Z3975 u79 79)⟩,⟨Z1216,(R u98 Z2160 98),Z3341,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4104,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1262,(R (R Z2221 u111 111) u123 123),Z3500⟩,⟨(R u1 Z426 1),(R u13 Z1464 13),(R (R u112 Z2487 112) u128 128),Z3793⟩,⟨(R u13 Z726 13),Z1799,(R Z2802 u114 114),Z3920⟩,⟨(R u82 Z1011 82),(R u112 Z2051 112),Z3086,Z4006⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1329 82),Z2258,Z3574⟩,⟨Z513,(R u63 Z1569 63),(R (R Z2616 u55 55) u59 59),Z3830⟩,⟨(R u112 Z819 112),Z1854,Z2873,(R (R Z3940 u14 14) u79 79)⟩,⟨(R (R Z1126 u70 70) u94 94),Z2089,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4162,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1392 u95 95) u123 123),(R (R (R Z2326 u77 77) u111 111) u125 125),Z3639⟩,⟨Z548,(R u34 (R u1 Z1666 1) 34),Z2683,Z3864⟩,⟨(R u82 Z902 82),(R u34 Z1911 34),Z2912,(R Z3959 u14 14)⟩,⟨Z1190,(R u34 Z2119 34),Z3320,Z4048⟩⟩,⟨⟨(R Z350 u79 79),Z1432,(R u126 Z2375 126),Z3721⟩,⟨Z601,Z1766,(R u119 Z2729 119),Z3900⟩,⟨Z952,Z1988,Z2965,(R Z3979 u79 79)⟩,⟨Z1224,Z2172,Z3418,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4110,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1268,Z2227,Z3536⟩,⟨(R u65 Z446 65),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2513,Z3800⟩,⟨(R u13 Z739 13),(R u34 Z1813 34),(R u127 (R u119 Z2841 119) 127),Z3924⟩,⟨(R (R Z1044 u5 5) u22 22),(R u112 Z2055 112),(R Z3094 u59 59),Z4010⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1349,Z2265,Z3579⟩,⟨Z519,Z1606,(R u119 Z2627 119),Z3837⟩,⟨(R u112 Z823 112),Z1882,(R Z2881 u55 55),(R Z3944 u14 14)⟩,⟨Z1135,Z2096,(R u126 (R (R Z3228 u94 94) u125 125) 126),Z4032⟩⟩,⟨⟨Z308,Z1401,(R u112 Z2357 112),Z3665⟩,⟨(R Z560 u79 79),(R u34 (R Z1729 u2 2) 34),(R Z2694 u114 114),Z3880⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61),(R Z3964 u79 79)⟩,⟨(R (R Z1205 u20 20) u22 22),(R u34 Z2134 34),Z3324,Z4054⟩⟩,⟨⟨(R Z401 u70 70),Z1438,(R u63 Z2399 63),Z3738⟩,⟨Z617,Z1780,(R u119 Z2739 119),Z3904⟩,⟨Z964,Z2011,(R u126 Z2992 126),Z3985⟩,⟨Z1228,(R Z2191 u59 59),Z3446,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4116,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1280,Z2239,Z3542⟩,⟨Z486,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2539 u97 97) u114 114),Z3808⟩,⟨Z783,(R u98 Z1829 98),(R u127 (R u119 Z2849 119) 127),Z3929⟩,⟨Z1058,Z2064,Z3112,Z4017⟩⟩,⟨⟨⟨Z173,Z4149,Z173,Z173⟩,(R Z1366 u59 59),Z2269,Z3614⟩,⟨Z528,Z1631,Z2652,Z3847⟩,⟨(R u18 (R u1 Z838 1) 18),Z1893,(R u119 Z2888 119),(R Z3949 u14 14)⟩,⟨(R Z1154 u55 55),Z2106,(R u63 Z3246 63),Z4038⟩⟩,⟨⟨Z318,Z1423,(R u126 Z2363 126),Z3684⟩,⟨Z565,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2700,Z3884⟩,⟨Z935,(R u98 Z1948 98),Z2946,(R Z3969 u79 79)⟩,⟨Z1212,(R u98 Z2152 98),Z3333,Z4060⟩⟩,⟨⟨(R Z405 u70 70),Z1443,(R u112 Z2474 112),Z3763⟩,⟨(R u13 Z637 13),Z1790,(R (R Z2778 u22 22) u62 62),Z3910⟩,⟨(R u82 Z997 82),(R Z2033 u48 48),(R u126 Z2998 126),Z3989⟩,⟨Z1233,Z2198,Z3467,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1254,(R Z2218 u111 111),Z3495⟩,⟨(R u1 Z421 1),(R u30 Z1452 30),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3787⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R Z1795 u97 97),(R u126 Z2793 126),Z3916⟩,⟨(R u82 Z1008 82),(R u112 Z2045 112),Z3071,Z3997⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4122,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1316 82),(R u112 Z2255 112),Z3559⟩,⟨(R Z509 u66 66),(R u63 Z1563 63),Z2594,Z3826⟩,⟨(R u112 Z816 112),(R u98 Z1840 98),Z2870,Z3936⟩,⟨(R u82 Z1103 82),Z2077,(R Z3121 u123 123),Z4023⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4158,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z1389 u95 95) u123 123),Z2307,Z3620⟩,⟨Z541,(R (R Z1657 u95 95) u128 128),Z2678,Z3860⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1903 u97 97),Z2897,(R Z3956 u14 14)⟩,⟨(R u119 Z1171 119),(R Z2115 u97 97),Z3317,Z4045⟩⟩,⟨⟨Z333,Z1428,(R u112 Z2370 112),Z3716⟩,⟨Z597,Z1763,(R (R Z2724 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨Z948,(R Z1983 u55 55),(R (R Z2960 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨Z1217,(R u98 Z2161 98),Z3399,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1264,(R (R Z2222 u111 111) u123 123),Z3505⟩,⟨(R u65 Z434 65),(R (R (R Z1494 u77 77) u94 94) u95 95),Z2488,Z3794⟩,⟨(R u13 Z735 13),(R u34 Z1800 34),(R u127 (R u119 Z2834 119) 127),Z3921⟩,⟨Z1021,(R u112 Z2052 112),Z3087,Z4007⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1337 u94 94),Z2259,Z3575⟩,⟨Z515,(R u63 Z1571 63),(R (R Z2619 u55 55) u59 59),Z3832⟩,⟨Z820,Z1866,Z2877,(R Z3941 u14 14)⟩,⟨Z1129,Z2091,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4029⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u77 77),Z4163,(R (R Z244 u70 70) u77 77),(R (R Z244 u70 70) u77 77)⟩,(R (R Z1393 u95 95) u123 123),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3641⟩,⟨Z554,(R u34 (R u1 Z1668 1) 34),Z2690,Z3866⟩,⟨(R u82 Z903 82),(R u34 Z1916 34),Z2920,(R Z3961 u79 79)⟩,⟨Z1191,(R u34 Z2125 34),Z3321,Z4050⟩⟩,⟨⟨(R Z351 u79 79),Z1433,(R u63 Z2394 63),Z3722⟩,⟨Z613,Z1768,(R u119 Z2730 119),Z3901⟩,⟨Z960,(R u119 Z1990 119),Z2968,Z3982⟩,⟨Z1225,Z2174,Z3434,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4111,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1273,Z2231,Z3538⟩,⟨(R u65 Z447 65),(R (R (R Z1498 u77 77) u94 94) u125 125),Z2525,Z3803⟩,⟨Z749,(R u98 Z1826 98),(R u127 (R u119 Z2843 119) 127),Z3925⟩,⟨(R (R Z1048 u5 5) u22 22),Z2056,(R Z3095 u59 59),Z4011⟩⟩,⟨⟨⟨Z139,Z4143,Z139,Z139⟩,Z1355,(R u112 Z2266 112),Z3601⟩,⟨Z522,(R u30 Z1617 30),Z2630,Z3839⟩,⟨(R Z824 u79 79),Z1886,(R Z2883 u55 55),(R Z3945 u14 14)⟩,⟨Z1141,Z2097,(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4034⟩⟩,⟨⟨Z309,Z1404,(R u126 (R u112 Z2358 112) 126),Z3680⟩,⟨(R Z561 u79 79),(R u98 Z1735 98),(R Z2695 u114 114),Z3881⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61),(R Z3965 u79 79)⟩,⟨(R (R Z1208 u20 20) u22 22),(R u98 Z2145 98),Z3325,Z4055⟩⟩,⟨⟨(R Z402 u70 70),Z1439,(R u63 Z2401 63),Z3739⟩,⟨(R u13 Z630 13),Z1781,(R Z2751 u125 125),Z3906⟩,⟨Z965,Z2014,Z2994,Z3986⟩,⟨Z1230,(R Z2193 u59 59),Z3463,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1282,(R u112 Z2250 112),Z3543⟩,⟨Z492,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R u34 (R u18 Z2551 18) 34),Z3810⟩,⟨Z785,(R u98 Z1836 98),(R u127 (R u119 Z2850 119) 127),Z3930⟩,⟨Z1063,Z2065,Z3113,Z4018⟩⟩,⟨⟨⟨Z184,Z4153,Z184,Z184⟩,(R Z1367 u59 59),Z2273,Z3616⟩,⟨Z529,Z1649,Z2653,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),Z1894,(R u119 Z2889 119),(R Z3950 u14 14)⟩,⟨(R Z1155 u55 55),Z2109,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4039⟩⟩,⟨⟨Z319,Z1424,(R u126 Z2365 126),Z3686⟩,⟨Z575,Z1746,Z2707,Z3885⟩,⟨Z936,(R Z1955 u70 70),Z2947,(R Z3970 u79 79)⟩,⟨Z1213,(R u98 Z2154 98),Z3335,Z4061⟩⟩,⟨⟨Z406,Z1444,(R u112 Z2476 112),Z3765⟩,⟨(R (R u13 (R Z643 u5 5) 13) u14 14),Z1791,(R (R Z2779 u22 22) u62 62),Z3912⟩,⟨(R u82 Z998 82),(R u112 Z2039 112),(R u126 Z3003 126),Z3993⟩,⟨Z1235,Z2200,Z3488,Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
