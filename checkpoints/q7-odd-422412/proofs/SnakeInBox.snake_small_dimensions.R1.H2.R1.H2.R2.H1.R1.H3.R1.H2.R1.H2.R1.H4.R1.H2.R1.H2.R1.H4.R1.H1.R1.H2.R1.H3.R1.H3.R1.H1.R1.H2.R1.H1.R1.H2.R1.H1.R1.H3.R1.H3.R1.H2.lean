import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2567062 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 1441222253261226016) (lf 1085497268139327664) (lf 15033172003)) (node (lf 14161207443) (lf 14027432139) (lf 3473695) (lf 14630559834)) (node (lf 6509830161) (lf 14430036119) (lf 3359079) (lf 6509830161)) (node (lf 166029477330958) (lf 1612345848116297798) (lf 126453501706256) (lf 166029477330958))) (node (node (lf 10134610055) (lf 56630151012359) (lf 1675405039932047444) (lf 117659958689846)) (node (lf 30238650327047) (lf 114363102478478) (lf 3440943) (lf 16643981413)) (node (lf 1859747) (lf 1794139) (lf 3309933) (lf 1859747)) (node (lf 63225610002451) (lf 136905372803303) (lf 10201374744) (lf 63225610002451))) (node (node (lf 2080514063) (lf 1035941177416278150) (lf 1056863) (lf 128655343566906)) (node (lf 118208171532423) (lf 114912858284177) (lf 3506497) (lf 118208171532423)) (node (lf 127005875298439) (lf 6510338139) (lf 3277173) (lf 127005875298439)) (node (lf 31339772698647) (lf 1630361895557480490) (lf 1278053) (lf 31339772698647))) (node (node (lf 44532435656719) (lf 58829979639883) (lf 3293443) (lf 123159127523406)) (node (lf 18144022421519) (lf 50033618214931) (lf 3359063) (lf 18144022421519)) (node (lf 129204227498123) (lf 1843409) (lf 3441023) (lf 129204227498123)) (node (lf 1531963) (lf 15906726093) (lf 126454441230366) (lf 1531963)))) (node (node (node (lf 1204363) (lf 811075) (lf 1666395641519816754) (lf 15436374118)) (node (lf 99516339626131) (lf 1941709) (lf 3178789) (lf 133055537627226)) (node (lf 88521357598865) (lf 15101255833) (lf 3506535) (lf 88521357598865)) (node (lf 925745) (lf 128108608643271) (lf 136349106503696) (lf 925745))) (node (node (lf 13355901063) (lf 98531217821732469624815622) (lf 16712114357) (lf 126456051843126)) (node (lf 84023517546404981246148614) (lf 53331750412365) (lf 3277107) (lf 131957099724906)) (node (lf 1482915) (lf 14698561738) (lf 3408241) (lf 1482915)) (node (lf 133602945179827) (lf 136904835915945) (lf 133051108442136) (lf 133602945179827))) (node (node (lf 5301854223) (lf 7047094345) (lf 1056889) (lf 13825065027)) (node (lf 7896026202252887867526) (lf 123709085556881) (lf 3195205) (lf 7896026202252887867526)) (node (lf 12416524455) (lf 6376087639) (lf 3375481) (lf 12416524455)) (node (lf 1396146674501730326) (lf 129758144512202) (lf 16241623154) (lf 1396146674501730326))) (node (node (lf 936845490254913678) (lf 129206509478091) (lf 3482023) (lf 131955220676686)) (node (lf 10805829775) (lf 120410953375891) (lf 3490135) (lf 10805829775)) (node (lf 1053936882281627786) (lf 106994141352965631956762658) (lf 83572547584016) (lf 1053936882281627786)) (node (lf 3959840811) (lf 132507057627309) (lf 136350046027806) (lf 3959840811)))) (node (node (node (lf 1105927) (lf 11953940565911115726914) (lf 133605898215603) (lf 16107462768)) (node (lf 17044108140551) (lf 12322848423588720623686) (lf 3309861) (lf 128657893703776)) (node (lf 1335331) (lf 16711950537) (lf 3342697) (lf 1335331)) (node (lf 132503030800529) (lf 127008761233574) (lf 10939990040) (lf 132503030800529))) (node (node (lf 92919001391241) (lf 127008023060679) (lf 1693423836756607080) (lf 136351656640566)) (node (lf 87421443301511) (lf 62127843434513) (lf 3424567) (lf 87421443301511)) (node (lf 98967590600866) (lf 1794253) (lf 3506545) (lf 98967590600866)) (node (lf 133603213598867) (lf 136904835670185) (lf 1335452) (lf 133603213598867))) (node (node (lf 87420906365063) (lf 13490512009) (lf 3162371) (lf 827459)) (node (lf 3959676947) (lf 132505178546321) (lf 3211591) (lf 3959676947)) (node (lf 15637815465) (lf 6376054815) (lf 3506553) (lf 15637815465)) (node (lf 1515577) (lf 129207784521898) (lf 100066161770526) (lf 1515577))) (node (node (lf 188435) (lf 120410416439435) (lf 3162383) (lf 123159664394326)) (node (lf 2214846489) (lf 133055538421906) (lf 3318163) (lf 2214846489)) (node (lf 15906250925) (lf 133056343859362) (lf 10939924496) (lf 15906250925)) (node (lf 1532087) (lf 13577380161132188991536) (lf 12483584058) (lf 1532087)))) (node (node (node (lf 2617434119) (lf 47834058006599) (lf 133605831098546) (lf 16644333688)) (node (lf 47832447000599) (lf 114912858300615) (lf 3244331) (lf 15435874405)) (node (lf 811043) (lf 136354475983048) (lf 3506539) (lf 811043)) (node (lf 131953274978448) (lf 66528037642313) (lf 113259898847256) (lf 131953274978448))) (node (node (lf 13624270987) (lf 118211393151111) (lf 16712114409) (lf 119859250413626)) (node (lf 118209782161559) (lf 132505178595533) (lf 3350935) (lf 118209782161559)) (node (lf 6912532487) (lf 15101173917) (lf 3424627) (lf 6912532487)) (node (lf 12416622771) (lf 59930564976683) (lf 13825704014) (lf 12416622771))) (node (node (lf 113810124955783) (lf 1646729) (lf 3227907) (lf 16241279043)) (node (lf 155035032076306) (lf 1728595) (lf 3359055) (lf 155035032076306)) (node (lf 7181131819) (lf 1585337444088922192) (lf 3416479) (lf 7181131819)) (node (lf 8120639513) (lf 1639371844329701452) (lf 117658348077086) (lf 8120639513))) (node (node (lf 679955) (lf 1053962173263995018) (lf 3277079) (lf 131955757547606)) (node (lf 6509830175) (lf 1540282755446358038) (lf 3514795) (lf 6509830175)) (node (lf 3288653839) (lf 893029) (lf 113259361976336) (lf 3288653839)) (node (lf 466993) (lf 132506990739664) (lf 14362001443) (lf 466993))))) (node (node (node (node (lf 1138823) (lf 581699) (lf 1990771) (lf 15033720928)) (node (lf 14161436819) (lf 1679563) (lf 3490079) (lf 126458467762266)) (node (lf 10625756950164884619280) (lf 118211594469526) (lf 3408231) (lf 10625756950164884619280)) (node (lf 166029074677774) (lf 1612345848116297766) (lf 128652524994576) (lf 166029074677774))) (node (node (lf 11208351879) (lf 56630687883271) (lf 16712114419) (lf 119858981978166)) (node (lf 47832447049751) (lf 114363102445710) (lf 3457327) (lf 128658296356966)) (node (lf 19596607522) (lf 6107586635) (lf 3342701) (lf 19596607522)) (node (lf 63225878437907) (lf 132506789404873) (lf 126454038577176) (lf 63225878437907))) (node (node (lf 5301739535) (lf 1035945575462789254) (lf 25636634718) (lf 131953878499386)) (node (lf 118209782210711) (lf 132506252353743) (lf 3522881) (lf 118209782210711)) (node (lf 819747502366670982) (lf 6510338135) (lf 3309941) (lf 819747502366670982)) (node (lf 30239992635415) (lf 130307900334283) (lf 15436316774) (lf 30239992635415))) (node (node (lf 792721505079378056) (lf 12175256455500821782594) (lf 3326211) (lf 13825253454)) (node (lf 2080563215) (lf 63227757748243) (lf 3408215) (lf 2080563215)) (node (lf 129205167022219) (lf 1859683) (lf 3473791) (lf 129205167022219)) (node (lf 3959840811) (lf 15906726061) (lf 128653464518686) (lf 3959840811)))) (node (node (node (lf 1335435) (lf 630851) (lf 1666395641519685682) (lf 15704342563)) (node (lf 99516339658901) (lf 1695823) (lf 3195173) (lf 136354072559706)) (node (lf 123705863954585) (lf 16711868617) (lf 3539303) (lf 123705863954585)) (node (lf 7583703057) (lf 127558852821190) (lf 10470227992) (lf 7583703057))) (node (node (lf 13356032135) (lf 118211393167559) (lf 136355885498548) (lf 128655075131446)) (node (lf 87421443301523) (lf 53331750412361) (lf 3309875) (lf 136355146301546)) (node (lf 1417385) (lf 15101288653) (lf 3441009) (lf 1417385)) (node (lf 102816485367955) (lf 136905372803273) (lf 136349643374616) (lf 102816485367955))) (node (node (lf 9961593097067841052678) (lf 14027399367) (lf 8657969249) (lf 14362001475)) (node (lf 7896026205551489900678) (lf 132505178579089) (lf 3293509) (lf 7896026205551489900678)) (node (lf 15637749927) (lf 6376087631) (lf 3424633) (lf 15637749927)) (node (lf 1396146124410372118) (lf 129758144512170) (lf 16644276344) (lf 1396146124410372118))) (node (node (lf 7674638256168252850312) (lf 113813212455051) (lf 3514795) (lf 133054732320846)) (node (lf 10671546511) (lf 133605092909203) (lf 3539287) (lf 10671546511)) (node (lf 1053944578863022218) (lf 106994141370980030466244642) (lf 10470162448) (lf 1053944578863022218)) (node (lf 12550824107) (lf 1080994218401956012) (lf 12214255651) (lf 12550824107)))) (node (node (node (lf 1543626759) (lf 1679561) (lf 134156727894226) (lf 16241279011)) (node (lf 30238650343447) (lf 12322848423588720623630) (lf 3326245) (lf 131956428636256)) (node (lf 319523) (lf 15101141145) (lf 3391851) (lf 319523)) (node (lf 97318323159184) (lf 1908841) (lf 100065759117336) (lf 97318323159184))) (node (node (lf 110511187435657) (lf 118210990497927) (lf 13872528070710125199416) (lf 12482797626)) (node (lf 118208171548823) (lf 62128917192781) (lf 3506487) (lf 118208171548823)) (node (lf 1368103) (lf 14698520733) (lf 3539313) (lf 1368103)) (node (lf 6863008549520194945170) (lf 1117020816129196200) (lf 12215091254) (lf 6863008549520194945170))) (node (node (lf 113809185431687) (lf 1712329) (lf 3187075) (lf 15435874371)) (node (lf 6107160595) (lf 132506252353681) (lf 3342663) (lf 6107160595)) (node (lf 12416524425) (lf 6375989279) (lf 3539321) (lf 12416524425)) (node (lf 3825655833) (lf 1941613) (lf 102265185058846) (lf 3825655833))) (node (node (lf 3422740499) (lf 129206509461643) (lf 3211535) (lf 14362124374)) (node (lf 53328528793625) (lf 7852433491) (lf 3375457) (lf 53328528793625)) (node (lf 129754184655018) (lf 133056612294818) (lf 100065222246416) (lf 129754184655018)) (node (lf 1532063) (lf 13577380161132188794928) (lf 548899) (lf 1532063)))) (node (node (node (lf 4764917767) (lf 56630151028807) (lf 2007157) (lf 102266795671606)) (node (lf 30238650327059) (lf 113813078204559) (lf 3309867) (lf 15704342629)) (node (lf 1368227) (lf 123159665246360) (lf 3539307) (lf 1368227)) (node (lf 1466419) (lf 13282160193960349040712) (lf 117657945423896) (lf 1466419))) (node (node (lf 13624500363) (lf 127007486173319) (lf 136905574121656) (lf 123157785346106)) (node (lf 100615985488019) (lf 114912858316945) (lf 3375425) (lf 100615985488019)) (node (lf 10847144912192639614982) (lf 1843357) (lf 3473779) (lf 10847144912192639614982)) (node (lf 16443154611) (lf 1630362445917470794) (lf 14362574934) (lf 16443154611))) (node (node (lf 711647915559436422) (lf 15638012041) (lf 3252619) (lf 16643981379)) (node (lf 10738704532) (lf 50033618231379) (lf 3457359) (lf 10738704532)) (node (lf 1342130966965346338) (lf 1585337444088922144) (lf 3359103) (lf 1342130966965346338)) (node (lf 136901614297269) (lf 16175177963) (lf 119857371365406) (lf 136901614297269))) (node (node (lf 5570453523) (lf 1679437) (lf 3277083) (lf 133055269191766)) (node (lf 2214797329) (lf 1540282755446259734) (lf 3539297) (lf 2214797329)) (node (lf 2886000655) (lf 958565) (lf 119856431841296) (lf 2886000655)) (node (lf 466977) (lf 132506990739632) (lf 14362632278) (lf 466977))))) (node (node (node (node (lf 1204359) (lf 614467) (lf 64329148424243) (lf 1335397)) (node (lf 945853788350218387) (lf 15906480331) (lf 3522847) (lf 128657491050586)) (node (lf 88521357631641) (lf 15101255881) (lf 3424615) (lf 88521357631641)) (node (lf 1450033) (lf 1612345848116068390) (lf 131951059927056) (lf 1450033))) (node (node (lf 13355835527) (lf 98530627489893313900199942) (lf 136905641320629) (lf 123157516910646)) (node (lf 47832446984199) (lf 113813011087502) (lf 3506479) (lf 131956831289446)) (node (lf 1384611) (lf 1558297154224275530) (lf 3285391) (lf 1384611)) (node (lf 11289668611578869858322) (lf 132506789404841) (lf 128653061865496) (lf 11289668611578869858322))) (node (node (lf 2080497671) (lf 1646665) (lf 8658034801) (lf 133053390143546)) (node (lf 6715326495144419672198) (lf 123709085573265) (lf 3547567) (lf 6715326495144419672198)) (node (lf 1035927981128999074) (lf 6510338127) (lf 3342709) (lf 1035927981128999074)) (node (lf 1396146674501828646) (lf 130307900137643) (lf 15704752234) (lf 1396146674501828646))) (node (node (lf 936836693155233928) (lf 12175328519691929477186) (lf 3350935) (lf 126457662455886)) (node (lf 10551960966121102950414) (lf 102157552558725185994768402) (lf 3424599) (lf 10551960966121102950414)) (node (lf 837764100167843978) (lf 63229100089443) (lf 3506559) (lf 837764100167843978)) (node (lf 483379) (lf 16175177933) (lf 131951999451166) (lf 483379)))) (node (node (node (lf 1335443) (lf 827469) (lf 1666395090623021106) (lf 15704809578)) (node (lf 1237015) (lf 44535523139655) (lf 3227941) (lf 15033213024)) (node (lf 123705863954577) (lf 14430052505) (lf 3211625) (lf 123705863954577)) (node (lf 7583703057) (lf 127558852821158) (lf 86871619387416) (lf 7583703057))) (node (node (lf 7305658333200028598407) (lf 127007486189767) (lf 2039929) (lf 131953610063926)) (node (lf 100615582834835) (lf 62128917192783) (lf 3359031) (lf 136355548954736)) (node (lf 1482921) (lf 1843419) (lf 3457393) (lf 1482921)) (node (lf 133603213615283) (lf 136905372803241) (lf 10604478494) (lf 133603213615283))) (node (node (lf 87420906365067) (lf 1646791) (lf 1056881) (lf 14630469699)) (node (lf 1253401) (lf 132506252353737) (lf 3342661) (lf 1253401)) (node (lf 12416589993) (lf 6376087583) (lf 3449251) (lf 12416589993)) (node (lf 12282290327) (lf 129758144315562) (lf 10603487262) (lf 12282290327))) (node (node (lf 936845490254913672) (lf 129207314784459) (lf 3547567) (lf 136353267253326)) (node (lf 87971601760398) (lf 133605361344659) (lf 3391835) (lf 87971601760398)) (node (lf 11879686315) (lf 133606435250403) (lf 86871082516496) (lf 11879686315)) (node (lf 12550815914) (lf 1974385) (lf 12215148598) (lf 12550815914)))) (node (node (node (lf 2617368583) (lf 1671368) (lf 134156727894194) (lf 16241680498)) (node (lf 47830836387863) (lf 12322848423588720590862) (lf 3162407) (lf 133055940280416)) (node (lf 352291) (lf 16711950489) (lf 3441003) (lf 352291)) (node (lf 131953275011240) (lf 66528037642343) (lf 102264782405656) (lf 131953275011240))) (node (node (lf 900812294652502150) (lf 127007083520135) (lf 1693423836756607032) (lf 113262180548666)) (node (lf 100615582834823) (lf 62128917192777) (lf 3522871) (lf 100615582834823)) (node (lf 3691307015) (lf 1794205) (lf 3359091) (lf 3691307015)) (node (lf 8929043885775664726162) (lf 1117024664621220008) (lf 12483526714) (lf 8929043885775664726162))) (node (node (lf 113810124972175) (lf 15638077641) (lf 3195139) (lf 15704342595)) (node (lf 6107389983) (lf 8265082710607389065360) (lf 3244363) (lf 6107389983)) (node (lf 15637749897) (lf 1843297) (lf 3187075) (lf 15637749897)) (node (lf 8120639543) (lf 62129722712141) (lf 10603749406) (lf 8120639543))) (node (node (lf 5570224147) (lf 129207314768011) (lf 3293455) (lf 126458199326806)) (node (lf 2214846481) (lf 1761367) (lf 3440993) (lf 2214846481)) (node (lf 3288686631) (lf 827491) (lf 102264245534736) (lf 3288686631)) (node (lf 1499295) (lf 13577380161131920359472) (lf 13825064995) (lf 1499295)))) (node (node (node (lf 4765048839) (lf 56630687948871) (lf 66528306159701) (lf 12214362166)) (node (lf 47830836371475) (lf 114363102478534) (lf 3359023) (lf 16107044965)) (node (lf 1400995) (lf 136353804779672) (lf 3178861) (lf 1400995)) (node (lf 32439284424723) (lf 13282196222757368004680) (lf 119856968712216) (lf 32439284424723))) (node (node (lf 111062084075659) (lf 127008023044231) (lf 2007277) (lf 12483076154)) (node (lf 118208171532435) (lf 123709085573321) (lf 3440961) (lf 118208171532435)) (node (lf 127005875314855) (lf 1679517) (lf 3539315) (lf 127005875314855)) (node (lf 1499191) (lf 1630362445917470762) (lf 14631010394) (lf 1499191))) (node (node (lf 927820697673220230) (lf 1663051) (lf 3260675) (lf 117661569302606)) (node (lf 1302559) (lf 63228026200147) (lf 3490127) (lf 1302559)) (node (lf 102815948431499) (lf 12987084341976450596896) (lf 3383707) (lf 102815948431499)) (node (lf 136901614297257) (lf 132507057873101) (lf 123155906297886) (lf 136901614297257))) (node (node (lf 14161191059) (lf 7315497035) (lf 3359007) (lf 136353804124246)) (node (lf 53328528744465) (lf 12617996332616565440534) (lf 3162467) (lf 53328528744465)) (node (lf 166029477363750) (lf 1892455) (lf 123154966773776) (lf 166029477363750)) (node (lf 401441) (lf 132506990543024) (lf 14630469667) (lf 401441))))) (node (node (node (node (lf 1335431) (lf 680003) (lf 1666395641519816786) (lf 15435874339)) (node (lf 86321931657363) (lf 1712333) (lf 3293473) (lf 131956025983066)) (node (lf 88521357631633) (lf 16711950551) (lf 3457383) (lf 88521357631633)) (node (lf 401425) (lf 1612345298024710182) (lf 133050571571216) (lf 401425))) (node (node (lf 11208417415) (lf 98531217785703672605851654) (lf 16443662517) (lf 12214640694)) (node (lf 84022336846697872777953286) (lf 1712209) (lf 3522863) (lf 136354877866086)) (node (lf 1417379) (lf 14698569931) (lf 3375473) (lf 1417379)) (node (lf 11289920815357025861650) (lf 136904835915977) (lf 131951596797976) (lf 11289920815357025861650))) (node (node (lf 5301723143) (lf 7047028807) (lf 8658034785) (lf 136351925076026)) (node (lf 7896026205551489900690) (lf 132505178595473) (lf 3178821) (lf 7896026205551489900690)) (node (lf 11879653543) (lf 6510338079) (lf 3252619) (lf 11879653543)) (node (lf 1396146674501828630) (lf 129207851638955) (lf 16107405424) (lf 1396146674501828630))) (node (node (lf 936845489248256136) (lf 120410416455883) (lf 3449251) (lf 128656685744206)) (node (lf 10805829783) (lf 133605361377491) (lf 3473751) (lf 10805829783)) (node (lf 1053944578930204834) (lf 106993846205060452603936802) (lf 3539327) (lf 1053944578930204834)) (node (lf 483371) (lf 16175177901) (lf 133051511095326) (lf 483371)))) (node (node (node (lf 89070240874630) (lf 827477) (lf 134706483716275) (lf 16107044899)) (node (lf 30238247673875) (lf 44535523139599) (lf 3260709) (lf 126458870415456)) (node (lf 88521223381137) (lf 16711868569) (lf 3309929) (lf 88521223381137)) (node (lf 132503030833297) (lf 127558852591782) (lf 10200834072) (lf 132503030833297))) (node (node (lf 84122371432583) (lf 113812943986823) (lf 66528306077753) (lf 133053121708086)) (node (lf 118207768879251) (lf 53331750412305) (lf 3408183) (lf 136355683172466)) (node (lf 1482925) (lf 15101288605) (lf 3482023) (lf 1482925)) (node (lf 133602945163411) (lf 132506789159081) (lf 1277987) (lf 133602945163411))) (node (node (lf 113809185431691) (lf 15638012103) (lf 1056865) (lf 15033172035)) (node (lf 6789122479188201341064) (lf 123709085524113) (lf 3162439) (lf 6789122479188201341064)) (node (lf 11879653513) (lf 6376054863) (lf 3473785) (lf 11879653513)) (node (lf 828762948696850582) (lf 1062978719843958954) (lf 10940039198) (lf 828762948696850582))) (node (node (lf 1204243) (lf 129207314800843) (lf 3383707) (lf 119861129461846)) (node (lf 1318945) (lf 119861130453138) (lf 3490139) (lf 1318945)) (node (lf 15906218155) (lf 128658297348258) (lf 9663963152) (lf 15906218155)) (node (lf 2588730) (lf 62129722695729) (lf 12482723875) (lf 2588730)))) (node (node (node (lf 4764852231) (lf 1630279) (lf 134156727763122) (lf 16643981347)) (node (lf 30238247673863) (lf 12322848423038629232654) (lf 3162411) (lf 136354475212896)) (node (lf 417827) (lf 16711753881) (lf 3457387) (lf 417827)) (node (lf 131953275011216) (lf 62129454243913) (lf 10201096216) (lf 131953275011216))) (node (node (lf 11476787339) (lf 127008023109831) (lf 1693423836756508728) (lf 117660227125306)) (node (lf 118207768879239) (lf 62128917192721) (lf 3244349) (lf 118207768879239)) (node (lf 6912663591) (lf 1843405) (lf 3391859) (lf 6912663591)) (node (lf 8929061900174174208146) (lf 1925227) (lf 1278019) (lf 8929061900174174208146))) (node (node (lf 113810124955787) (lf 1908937) (lf 3219847) (lf 16107044931)) (node (lf 6107389971) (lf 8855446076609772716176) (lf 3293515) (lf 6107389971)) (node (lf 1400875) (lf 53332689952801) (lf 3219847) (lf 1400875)) (node (lf 66524279136281) (lf 1639370194860933196) (lf 113260301500446) (lf 66524279136281))) (node (node (lf 417811) (lf 981897982156300426) (lf 3211543) (lf 128657222615126)) (node (lf 53328528793617) (lf 1540282755446358086) (lf 3490145) (lf 53328528793617)) (node (lf 3288686607) (lf 860261) (lf 9664225296) (lf 3288686607)) (node (lf 12483739806) (lf 132507057856689) (lf 13825761358) (lf 12483739806)))) (node (node (node (lf 13355786375) (lf 47834057990151) (lf 1675403390463279188) (lf 113261912113206)) (node (lf 47832446984211) (lf 936862535504150670) (lf 3408175) (lf 16241279077)) (node (lf 1466531) (lf 136354475868312) (lf 3244397) (lf 1466531)) (node (lf 63225878470707) (lf 13282196226605860028488) (lf 123155503644696) (lf 63225878470707))) (node (node (lf 1171471) (lf 963883583378350214) (lf 1999084) (lf 126456320278586)) (node (lf 100615985488007) (lf 132505178595529) (lf 3473729) (lf 100615985488007)) (node (lf 127004935774343) (lf 123159933714588) (lf 3228021) (lf 127004935774343)) (node (lf 31339772796967) (lf 1630362445917274154) (lf 15033663584) (lf 31339772796967))) (node (node (lf 1187857) (lf 50033081294923) (lf 3285391) (lf 119860592590926)) (node (lf 2214846479) (lf 63228026216531) (lf 3277139) (lf 2214846479)) (node (lf 129205167038635) (lf 12987084341976450596896) (lf 3408255) (lf 129205167038635)) (node (lf 833265998702641304) (lf 132507057873069) (lf 10604027934) (lf 833265998702641304))) (node (node (lf 12013723795) (lf 7315529805) (lf 3440927) (lf 123159932829786)) (node (lf 6509830169) (lf 14430134471) (lf 3342691) (lf 6509830169)) (node (lf 166029477363726) (lf 57731273252903) (lf 9664503824) (lf 166029477363726)) (node (lf 3825606689) (lf 132506722107568) (lf 14631067738) (lf 3825606689))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf5a358c18b0af9 0xd1414846b386f2 0x8241c046b5855a 0x4641c146b78406) (w 0x94c10a46b98226 0x1af615382a08d77 0x1afe152824b0541 0x1402360c04102fd)) (q (w 0x157423e46c38aba 0x1b162a684a088fb 0x1b1e34783950d2d 0x191a364c55d0975) (w 0x1b2e34585e901aa 0xa82366c03700b5 0x11b426146cf8576 0x11fa368c2010987))) (q (q (w 0x1302369c5050a9a 0x1b56241820108d6 0x12f42a5c54d0a95 0x1b6610084330daf) (w 0x85236dc36d0715 0x157424e46dd861a 0x11bc2ad84428dbf 0x1b862ae854888df)) (q (w 0x156a371c55d09e5 0x110c27986e58aba 0x1522374c35f0dcf 0xadc2b646eb8d86) (w 0x11a428346ed8bca 0x1792377c3870a0f 0x1bc6343864301aa 0x110c372c6e50a91)))) (q (q (q (w 0x804364849c8de7 0x1b2637084ac893b 0x1aea370c14b0769 0x149a37ac2a30502) (w 0xb0410a46f78aba 0x124409146f98576 0x1bee23684848923 0xf5c24685470a3d)) (q (w 0x12dc0f743d78246 0x7be091848d08b6 0x80222dc13702f9 0x159422144b78312) (w 0x110c23685668acb 0x14bc2404485890a 0x12740be44818946 0x1bf610b82a2893b))) (q (q (w 0xd7a37fc0d50bb9 0x19ba380c2b701fa 0x19fa381c3410686 0x1c0e38186710692) (w 0x176a382c6f50549 0x1772383c341068e 0x1c26383867f069a 0x174c385c15902fd)) (q (w 0x3e407a857c8e1b 0x1c46279835e8e1f 0x1c4e08f81b1001d 0x140238ac1d50389) (w 0xae410a45018dee 0x39237bc24b0482 0x6ca38bc0f30126 0x5bc21f47198372))))) (q (q (q (q (w 0x1c761ed83f88e37 0x3a38fc423082d 0x13e427b47218bf6 0x136a392c4c10e47) (w 0x113c2ee44db8a5e 0x137627c84dc8e4f 0x113c2df44a5894a 0x119e23384b08e53)) (q (w 0x18ea395c3490bb5 0x113c33f472d889e 0x17fe2ff800e8e5f 0x3a301c603001d) (w 0xaf410a45f18be2 0x8dc14e42bd866e 0x15862b084428e63 0xc4c399c3370429))) (q (q (w 0xd2c1a7866e8e6b 0x17fc02b865e8e6f 0x1cee23484a28e73 0x198239ec4bf0302) (w 0x3a39fc60300ae 0xd0c2fd865d00ae 0xd3c33845fb8e7e 0x17ee2fd8741868a)) (q (w 0x722256c55d0959 0x12b425d46c98d92 0x12ca3a2c1c90e87 0x120c0e4874788d6) (w 0x13962a684e48e93 0x1574270474b88fe 0x1d36233847e89c3 0x1d1e24187470395)))) (q (q (q (w 0x3a3a7c4a10301 0x14bc2b145ed8bda 0x604251c4430946 0x11b623684a68ea3) (w 0x129e31081d50cf9 0x13ca3a9c3310429 0x11ac24144e189c2 0x18940ea869688d7)) (q (w 0x69c22f84a88907 0x131c108445f891e 0x48c23284928953 0xd441a185dc88cb) (w 0x60436f84f28927 0x18ec1a186368eab 0x1d6621184148eaf 0x13623adc36d0795))) (q (q (w 0x1d7627984d98aba 0x13b23afc2cd0e65 0xf941fe44ed8ab2 0x113c22486968ec3) (w 0x12c636284b08ec7 0xa8c14e803900b5 0x1d9614182148d8b 0x17623b3c2830079)) (q (w 0xd34337472b8e56 0x3921a6c72b06a2 0x17dc00746d58daa 0x19c41a385d88bef) (w 0xd942f144938926 0x60424080e48e57 0x51c0a583fe8903 0xfec12a83b28ed3)))))) (q (q (q (q (q (w 0x1214072476b87fa 0x94c12b83fe890b 0x94c14082d68edb 0x14b216bc2a3054a) (w 0x1dbe1fa846988d2 0x8023b8c23b0545 0x1cf41004773830e 0x14e239ec441030e)) (q (w 0x157429a45398a9a 0x15760a681928a6b 0xb20a2c1490289 0x1cf42bd47758472) (w 0xd0432f8055026e 0x1a0a3bbc03f068a 0x1cf23bcc623026e 0xa9c151477b826e))) (q (q (w 0x1dfe080873c8efb 0x19fa3c0c4b10305 0x11423c1c6610696 0x424487858aaa) (w 0x115400047878246 0x1542ba445588ae 0x14da22bc6350ba6 0x5640c145378ab2)) (q (w 0x1e2e0ea86aa8f13 0x114622984510001 0xa8a229c24b0485 0x114c150478d8052) (w 0x156424f4453854a 0x74c0ea85aa893f 0x1e460ac86468f1f 0x19ae34a83450cd5)))) (q (q (q (w 0x1e4e31283450c3d 0x1e0c1a083450cbd 0x1e5615f82148f07 0xe1a3cbc1d30b35) (w 0x4841b84799826e 0x1e6e13782a486e3 0x1e7601b803907a1 0x1e7e33083430cb9)) (q (w 0x16e23d0c1d50401 0x7543bf47a3866a 0x1e961ed83ca8eff 0x1e7a3d3c19f0819) (w 0x1d0c0e347418e82 0x1ea604d87868f3f 0x10fa28bc52f0a2d 0x156428947ab87a6))) (q (q (w 0x12be1e084af0ab3 0x1eb630183450bed 0xfe23d7c2bf0545 0x4d43c347b18746) (w 0x1ed619a85ba8f67 0x1ce224fc49f0a25 0xa2c02c873f0682 0xd0431d45138f06)) (q (w 0xd0434147398c72 0xd04342473f8d1e 0xd1433247b78d22 0x9bc19447b98d1e) (w 0x6240c385848f77 0x1efe11682a28f7b 0x14123e0c2e70651 0x8dc15245058a9a))))) (q (q (q (q (w 0xcae19582148a9b 0x10ca3e1c22b0429 0xac18147c58d92 0xa1c35d47c7804e) (w 0x90612682408d77 0xfe41fe81510765 0x1f2618282148767 0x8523e5c2390605)) (q (w 0x1f3e18187cd849a 0x12c60e484b102f9 0x65a3e8c3110429 0x1d4a0cbc1990256) (w 0x14041c241998456 0xefa280c44107ea 0x164400747d38a2e 0x43c284c68b23))) (q (q (w 0x6743c344c78422 0x7240e381350f0b 0x496092800e8fab 0x19723ebc3630829) (w 0x197639b865f0692 0x1cde33a83490d05 0x1f662cd83490b39 0x1f6e33c83490d0d)) (q (w 0x1f7633383450d21 0x14c23efc05701d9 0x9bc14e453189f2 0x1f8e12683028fc3) (w 0x48a3f2c0410ae5 0xa0c194445f88be 0x110c37284348fcf 0x1b9e373835a8dcb)))) (q (q (q (w 0x110c19284ed0abd 0x1fae12f84c68fd3 0x1fb612a824b071d 0x1d360e3874d01c9) (w 0x1fbe00f82510069 0xd7a3f8c3a107fd 0x131a270c2fb09c2 0x852263c2e105b6)) (q (w 0xe4c1ff43138626 0x80421b81850fe7 0x8dc18147f583b2 0xa8c01186c48fef) (w 0x1fe61f083c88d8b 0x14c427b47fb84d2 0x14c62af844289ef 0x110a266c4cd0421))) (q (q (w 0x14b4297855f8ac6 0x156c37183588a5b 0x13a627c84e88a5f 0x159c25ac4c50969) (w 0x75c262c443038e 0x3fc373455b8132 0xa84012829c8ac7 0x1ff614e82430dc7)) (q (w 0x8523ffc2ad07e5 0xe541c0480187c2 0x13d427282f89007 0xea409e838c89eb) (w 0x10940d48414900b 0xe34015823e900f 0x1b841c848098716 0x108c21f46e18716))))))) (q (q (q (q (q (q (w 0x203613487fc9017 0x110a265c4cb0421 0x13e4277452f8a5e 0xf2401d827689df) (w 0x87435a44f98796 0x20461d083f8901f 0xdba409c1d30401 0x47c0db436f8242)) (q (w 0x50e08d8142836f 0x6d21b9c12106e5 0x4740b241b5823e 0x59e08e816682cb) (w 0x6ca0b4c11d02d1 0x4740b541b3823e 0x1c6608f871882d7 0x512289c5130e11))) (q (q (w 0xddc1cd41458236 0x107e1bd841e8737 0x992114c2030451 0x8141314265840a) (w 0x56e08a815a84c7 0xe7a1cec3770739 0xdec210439f86ee 0x69e08b81a68843)) (q (w 0xf620d2c1170349 0x81c17243d986f2 0x4ee089813a85cb 0x892113c203044d) (w 0x4641b442258406 0xd9e08c836686d3 0x1c5a1b5c11906d5 0x17ec2494717868e)))) (q (q (q (w 0x17ee22587008927 0x1e1a380c7770e0d 0xd0c2704707822a 0x1dde10287ea89c3) (w 0x1c42263c207098d 0x118400047118892 0x118e231800088c3 0x222cc4590001)) (q (w 0x1224091400188ba 0x1226245812288bb 0x48a245c48d0245 0x13241084123891e) (w 0x110e2b384428423 0x133a246c55509f9 0x1554238448f8aaa 0x12562aa849488e3))) (q (q (w 0x122224bc555092d 0x155c10844898aae 0x13262a3853e8423 0x122a22cc54708b1) (w 0x1494000448b8a8e 0x48e29281228003 0x121a23ac4f108e9 0x13c426b448789e2)) (q (w 0x11862788460899f 0x118a265c4f10995 0x46c00744638972 0x4a6094800e8237) (w 0x3a090c121001d 0x47400741118222 0x47e08f800e823b 0x3a093c127001d))))) (q (q (q (q (w 0x173c00744b98c0a 0x13c6304800e89af 0x3a27ec615001d 0x16c400745258c22) (w 0x151e30c800e8a7f 0x3a2aac60d001d 0x1c098400f8ae2 0x2e0058130800f)) (q (w 0xda2006c00d0261 0x8241b341318412 0xda6104836a86cf 0xd9a098c3750261) (w 0xdd41b4436786ea 0xdae0a081b286d3 0x155e0058007023d 0x10522b3c2830541))) (q (q (w 0x12ea2b8c2ef0106 0x118425545b188de 0x173e13387fc8957 0xeca302c2e70fcd) (w 0xe413c460987ca 0x1846151829d0c1b 0x5a230ac46309fd 0x16c41004619806e)) (q (w 0x80436b84368fd7 0xfe40c283930daf 0x66c3eb481587fa 0x1224286839a8faf) (w 0xeec28b84e6902f 0x98410e836505ee 0x94181481985be 0x20761c983f89037)))) (q (q (q (w 0xeea297c2ad0a5d 0x9843f4481f87b2 0xe6e1cd84309043 0x1032411c33d0429) (w 0x1194291482586c6 0x20a61f28214904f 0x20ae127824b07f1 0x20b61fe825507f5)) (q (w 0x1052417c36d0791 0x20ce0d48831884e 0xb9241ac3630715 0xb96204840700f6) (w 0x20de1ee826d0791 0x10fa41cc4650a21 0x10f41fc483b87b6 0x1f8c0e6838e907b))) (q (q (w 0xca20e6c2310746 0x974149483f84ba 0x210e02880ec9083 0x93c1c648458162) (w 0x13d41ad48478722 0x212640e838089eb 0x20bc425c28309f1 0x95c38e484d86da)) (q (w 0x71a428c253109f 0x6b420a48538336 0x12ec1004855884e 0x2166043808490af) (w 0x216e13b800905dd 0x85242ec21d05ed 0xab4374485f8666 0xe2c015814290c3)))))) (q (q (q (q (q (w 0xf741e4402b871a 0x21961d5821490c7 0xe2a433c30b0429 0x9344044869874e) (w 0xc5c10a48098716 0x10a40ed843a90d7 0x1fe613687f890db 0x21be2b08539080d)) (q (w 0x212e1ed884b0791 0xf3a438c16d0325 0xf8421f43cf84ba 0x21d635d871c90e7) (w 0x106242ec2df10b9 0x63c200487785da 0x21ee143821490f3 0x10fa43ec33110cd))) (q (q (w 0x15c4209487f87ce 0x220603884608ae3 0x220e1b4848d08b9 0x221614e824d0ff9) (w 0x852443c3170ea5 0x5bc0b2488984d2 0x2236214843e9117 0x89a447c3a70ea5)) (q (w 0x224617c82f70036 0xc62449c0370541 0x9a4431489590a2 0xe4141827890c7) (w 0x225e11b87310546 0x392202c405038d 0xe4c1c748998146 0x227613982a09137)))) (q (q (q (w 0x1b3a44fc2ed0651 0xa141fc46cf84d2 0x228615c83a10e62 0x1e52451c2690539) (w 0x84c40647958572 0x22964288214901b 0xffa368c6d109f5 0x183415148a7829a)) (q (w 0xc62306c2370e62 0x8ac30848a98426 0x22b627b835e9157 0xe3a3bec2170ef9) (w 0x1b82457c1410476 0x21a2370c38b04ae 0x51c0a14869845a 0xea40ee843a9163))) (q (q (w 0x22d627b83f49167 0xbda45bc2df05f1 0x214430848b985be 0x10da45dc213049a) (w 0x10e421f46f38de6 0x22fe38e83db117b 0x10fa460c3110e65 0xa241fc48c3884e)) (q (w 0x22ec39948c5842a 0xafc3a948c78586 0x232e0b8843e9193 0x233622e849702b5) (w 0xca210fc21f0f0d 0x233e17483030536 0x1c12468c1d90c61 0x34c23048d38472))))) (q (q (q (q (w 0x3400585ec91ab 0x22c601188b091af 0x1fba46bc00711ad 0x23660328069029e) (w 0x1b5e0c483950dad 0x1bae21b86eb0709 0x236e029804f0bd9 0x105246ec2570429)) (q (w 0x187a46fc1ad084a 0xadc156857300aa 0x238e116821491c3 0xc3c2cf48e58662) (w 0xa7a473c1d30906 0x2122474c23900a6 0x14c15148498a0e 0xcd42d648eb8472))) (q (q (w 0x1352477c70911db 0x16fa478c2630916 0x23bc1a388f3866a 0x217c2df43478e12) (w 0x1d1410047098f06 0x23be06086028e8b 0x106420981bb0365 0x906120830291eb)) (q (w 0x106247bc2e70831 0x23e617384130376 0xb9c47c81b30831 0x23ee3f3821491f3) (w 0x17fa3a2c1d30e89 0x50a47ec0c1017a 0x23fe1c583910296 0x1ece23687b30301)))) (q (q (q (w 0x23fc1b1840d0a7a 0x15ec3448187033e 0x15402c806f05d6 0xb64382803f0a26) (w 0x17f434083470fee 0x1c0c3c182370c9a 0x12d43ea453d8c46 0x1a140ac83c10a36)) (q (w 0xd8c0e9825d04e6 0x3ac47f859d054a 0x23406080b311fa 0x7cc31186390a7a) (w 0x1e0c1a3823703ea 0x19342fe86810e06 0x1a1c163857a8a7b 0x1672480c189030e))) (q (q (w 0x1dfc0e9868b061e 0x1542bd81010ef6 0x188c09b8705007e 0x1dfc2bd490383ea) (w 0xa823bfc03f00aa 0x241637b83b3050a 0x62436b83570a01 0x1dfc4828687072a)) (q (w 0x1b74187868b03aa 0x8e410b81370882 0x23642bd43578456 0x1a22280c1871202) (w 0x66c0cf83630832 0x12b436181c5070e 0x1c0428082010976 0xd5c2ce80ff03a6)))))))) (q (q (q (q (q (q (q (w 0x7cc31c844105fe 0x85c0fa8623026e 0x18541b445019206 0x4c039819f0c2b) (w 0x7240e2838702b2 0x12b4361817d0302 0x110410084bb0dbe 0x140439f4689826e)) (q (w 0x1e0c381867f0a7a 0x3fc2ce4501868e 0x1b0e0ac817c8a7b 0x2162380c8e70c49) (w 0x3ec34a859f05d6 0x71439e819b033e 0x128423385bf0e02 0x18ec0fa86250302))) (q (q (w 0xfc38180bd03e6 0x1e0c02a857d030e 0x1cf62808341068e 0xa9c349876f0a75) (w 0x67c45182b9081a 0x95c34a8373042a 0xd8c16c82eb0726 0x8dc47f87f7071e)) (q (w 0x1cf409981370d1e 0x110402a857d030e 0x18ec0fa86250f06 0x14280834103e6) (w 0x3b43818347017a 0x14ee1a38703017a 0x144c39ec0ed068d 0x1c0c180876f8a76)))) (q (q (q (w 0x1dfe163857c8603 0x21660c481870d26 0x80434980fb0efd 0x156429484c307ea) (w 0xd8c1c983c10a36 0x4dc34788ff071e 0x56442c84b10266 0xa9c12e82730d22)) (q (w 0x74c18082a3054a 0x30405986030b3e 0x14ec289876f011a 0x7d40f986250c76) (w 0x1e0c38185010682 0xf02180c3470882 0x23cc180450186c6 0xb641b187a68a27))) (q (q (w 0x1f0419483d10cd6 0x5643ee451b8e82 0x8c447f451b8a36 0xf4444583c88a53) (w 0x1dbe24f83be8a77 0xc023bfc257071d 0x1f7628983450f46 0x164242cc7e311f5)) (q (w 0xe42445c59b017a 0x1dec27888e7846e 0x124c090800f0236 0x16402a8057007e) (w 0x3ac1a3477b868e 0x7541878546920f 0x3c28981010ef6 0x15c02c849300aa))))) (q (q (q (q (w 0x16402b85ed068e 0x16440fa83470fba 0xd1c3ee805900ae 0x233e46787b48927) (w 0x144c1a183010926 0xc02249c9070fba 0x1f742898343119e 0x74c3bd48cf920e)) (q (w 0x16402b81f50bda 0x233c00780fd068e 0x15c02a80590926 0x3f628983470fba) (w 0xd0c3cb44938e7a 0x4dc258473d8a26 0x1fb415f86750f7a 0x19dc0ac885f0582))) (q (q (w 0xa8c152875704de 0xa439e85bb03e6 0xc041a380b1004e 0xd0c3a0808d01fa) (w 0x92c43d44b18a26 0x9c439ec2a50542 0x2fc25886208eaf 0xd1c3a087570e42)) (q (w 0x3f428983430602 0xd9425740bf8926 0x74c0ac84fd0392 0x4840f985f111f2) (w 0x13c42aa85ed026e 0xa941c8825d04de 0x12be3ab811b0242 0x12bc115885f0a7d)))) (q (q (q (w 0xd0c059888b011a 0x1e8c06087570186 0xc041a38493017e 0x2fe07e8513068a) (w 0x2fc07680bd0f69 0xd0c180834701fa 0x8dc47f40bf8a26 0xc0609c878681fb)) (q (w 0x10fc249c289067d 0x6dc0dd843a895f 0x12c610b8688836f 0xba446987570b21) (w 0x1b72289c59d10b2 0x1172344c73d04ce 0x6243a24721892e 0xba413885ec8e83))) (q (q (w 0x7d442c88d30e7a 0x18941a0862301ce 0x1dee1a381f5017e 0x5f2205c5370815) (w 0xd042ce479788da 0x39c05f47dd8b3e 0x17c2483c347119f 0x2426469885905d2)) (q (w 0x13f2485c2e910b1 0x242c469885905ce 0x12ec25681c5033e 0x242407781d30402) (w 0x24360cf81c49213 0x1a2428987571211 0x240a289c1f30642 0x19fc32686390962)))))) (q (q (q (q (q (w 0x1b7c0be811503e6 0x3bc22082010976 0x12c609b8347017e 0xd04327868d0f0d) (w 0x1b7c0be81150962 0x80404780970976 0x3bc22081d30e82 0x23e0c48137017e)) (q (w 0x240a258c3410b7d 0x414258867f06ae 0x624289808f0fba 0xdf405f8441026e) (w 0x23e1a389070ef6 0x854278811b108d 0x9bc133827106e6 0x216439e82e705d2))) (q (q (w 0xd1c05f80e711a6 0x62440942e9811e 0x18941a0862286af 0x8dc37a854c8963) (w 0x23c174873f0a27 0xba617f8704811f 0xd0634983410d0d 0x74c0ac81850939)) (q (w 0xa143ee87b707fa 0x2414150830f04d2 0x3bc22082150dee 0x234c0478341017e) (w 0x1cfc09b81f30e72 0xc0c0fa84b10a26 0x23e1a382e90fc6 0x1e1a1a0c26b0541)))) (q (q (q (w 0x23a24ec20906ea 0xf2047c347119e 0xba442c416782ce 0x1e0a047c08f120e) (w 0x95c1fc42e98ea6 0x7cc42881668963 0x12c412b83ff02e2 0x23c1a386bb05d2)) (q (w 0x12ec25681c482cf 0xb4100813305d3 0x166412c818503a6 0x8cc12b86dd07fe) (w 0x59c3d687530426 0xd1431a8669033e 0x1e4c0f980ef0882 0x1aec3e0866b03ea))) (q (q (w 0x23c3c18347017e 0x5f40ab851a82cf 0x1e4c3c186df0a6a 0x1c02119c34703ea) (w 0x1ee2258c34703ea 0x4cc09b8363071a 0x14d4119851b881a 0x61425882010976)) (q (w 0x67c384825707fe 0x1aec0b386930c76 0x1f04194866b05b2 0x7cc3c180ef0882) (w 0x23c0fa8793017e 0x146c0e24167868e 0x80425d84ad0a6a 0x2fc07784410962))))) (q (q (q (q (w 0x1e4c0f9863b033e 0x2162119c34703ea 0x16e2258c783064e 0x15362cc851b820a) (w 0x59e04784b102cd 0x12c607783570a99 0xd1405f851b068d 0x1ee442387528a37)) (q (w 0x74c0e28133026e 0x10341b1851b0b32 0x12c425d84ad0a6a 0x11041a28635033e) (w 0xb640fa879303e6 0x2fc42c82e70cd6 0x23c1a381670f06 0x8cc12b87088963))) (q (q (w 0x19ac0b381890962 0x1e0c42c82d905ce 0x23c3c1890b011e 0xd1a047c347119e) (w 0x23e04780bf01d2 0x9601180250721 0x2fe181823111f5 0x22aa074c29b0a75)) (q (w 0x3220b3c21304a6 0x1a3a064c0030012 0x8bc3d74233826e 0x23c3da87028537) (w 0xd1c1a188f2868f 0xe32047c08f0e06 0xa9c3f943478742 0x110404c87448963)))) (q (q (q (w 0x15ec3ec81870883 0x23c077810d0216 0x1102085c349069a 0x1cd42ce444181f6) (w 0xd2404784410a37 0x1542b383128883 0xa8a29ac08f058a 0x23c16283390f9a)) (q (w 0x11042bd80550b7a 0xb161a4865d069a 0x1ac15181550fdd 0x1f6c02a853507fe) (w 0x61c0c489010af6 0x19741a682c5030a 0x23a085c10b0692 0x8b43bf42c58e66))) (q (q (w 0x1cdc09982c50883 0x42e32e810b026e 0xd3408581f50c45 0x8b4399410b8692) (w 0x153619d85bc8a6b 0x90a2b3c24f0485 0xeac1fc4243849a 0xc9c43385708cbb)) (q (w 0x104c20a81eb07a2 0x237421d466b8846 0x20c33587190d13 0x21cc21184150826) (w 0xa141e8466b8846 0x1242b646f58796 0x1042bc46f78086 0x121237bc6f70bae))))))) (q (q (q (q (q (q (w 0x8cc31247038092 0x1c2605182f88467 0xf2a38cc0930da9 0x1b4387473787be) (w 0x1c2f8473981de 0x135a39fc00d0016 0x1d0600680070016 0x8fa3a2c42b087d)) (q (w 0xdb41c84757908e 0x1e0e1b6838c8ef7 0xffa3c9c3e30795 0x11ec06c47ad8ebe) (w 0x136414940d98002 0x1ebe1ed83fa88f7 0x18a23dbc2eb0481 0x97c26347b986ca))) (q (q (w 0xfae14483ea84bf 0x10fa045c08b01b5 0xf342f143eb87d6 0x5fc149815704c2) (w 0xb3c10a47d98086 0xab41ae42c98592 0x1f6e1ca83f0859f 0xe341c5824b0ed1)) (q (w 0x23b42ed43af875e 0xfee1d083fa8fbb 0x1f623f7c8230b59 0x13cc23684d91082) (w 0x404227835d09f6 0x23c15381850dee 0xafc2eb82cd0bba 0xf9c41682d10ada)))) (q (q (q (w 0x1fba3ecc87b0fba 0x158a3eec3ff0756 0xd540478563889e 0x3fc368835a8fe7) (w 0x21ac0e8858d089e 0x10a41aa808f0876 0x204e46085dc8da3 0x1f740c283f70da2)) (q (w 0xfde44682890d76 0x1aec368c3ad114d 0x1f7441e843a8fbb 0xfdc3a083ad0d76) (w 0x1f76168821487ef 0x1b6a41ec1590779 0x20ba420c257049a 0x8b410a826907c2))) (q (q (w 0x229e01d816490e7 0x93c11f80bf1099 0x1fc453812b0056 0xdb40028083035e) (w 0x213205fc3c510e6 0x852455c873078a 0x135c11a88ab04da 0x2fe0f5803b017e)) (q (w 0x22ae11f800505dd 0x233e11e82eb09ad 0x9b610a826d1155 0x8d427c82ed09ad) (w 0x1064467826d0426 0xdb41e2803b017e 0x9d426b40bf90e6 0x602136c85b05da))))) (q (q (q (q (w 0x10f420943c5894a 0x21cc118823504da 0xdb405f86f50796 0xdb405f86f5042a) (w 0x2fc400882e817f 0x1c6c3ad40bf849a 0x6a4402874107c6 0xdb4211866b082a)) (q (w 0x23fc41987408353 0xe440a5800302c2 0x58605f86db06da 0x109c20a81ad02c9) (w 0x52c0b78741035b 0x2fc36d836d0722 0x4bc0d6423582c2 0x135a0d6c16106da))) (q (q (w 0x6bc47f426d86d6 0x9b61c8826d000a 0x9742f284450fd1 0x17a416c8235105e) (w 0x105421182eb069a 0x9b420c82ed0bb6 0x6b43a0815f02c2 0x1b6c1b683910296)) (q (w 0x1f641fe436b817e 0x152c0ea843287c7 0x15b40c5817d0942 0x940a080670ba2) (w 0x111412a825b09ae 0xf8c2f283b506d6 0x105420d84230bd2 0x1d040b6815f04da)))) (q (q (q (w 0x55c0b08235035a 0xe440a581330726 0x58605f86db06da 0x2fc0d483db0dc1) (w 0x2fe1b681610796 0x1faa0b0c26f0541 0x6a607f844f03a6 0x6b61b286ef0abd)) (q (w 0x1afa11ac0bf0bcd 0x174a136c21304f2 0x17721b5c1f103ea 0xf8e387856d0202) (w 0x129631682ad0c3d 0x187a377c8d90545 0x1c3e02487e50576 0x16ca38dc0490c3d))) (q (q (w 0x35431187e9866a 0xc1419548018c36 0x42e17a810a8657 0x19722abc00d0aad) (w 0xd443844833857e 0x216e1a488b68e13 0x22ea42ec34b10b9 0xd4444c487384a6)) (q (w 0x127608c849c86a3 0x173a167c44b059d 0x112c29745cf8426 0xc0608983008a5f) (w 0x1fd240ac4491029 0x1406547f58892 0xd2445c40c7818e 0xb3e1a282ce8197)))))) (q (q (q (q (q (w 0x14ba1a4c44d06ad 0xd2c4104345868a 0xd3e1a7881886af 0xa52297c44d0dad) (w 0xd0c10e82af0086 0x69625581a48687 0xe0a36bc0211035 0x9bc39e481986ca)) (q (w 0x2086391835a9037 0xed21c2c21d0709 0xf2244cc38d108e 0xe72453c3cb114e) (w 0x16414d439d9072 0x1a8c1ca86aa9157 0x2c0068546916f 0x1d5c1c848b9800e))) (q (q (w 0xc13984528eaf 0x19fc42d86709177 0xf4c3d848cf8d2a 0x237613083c091a7) (w 0x21fa203c2df080d 0xce43e4487f8856 0x2c006812091f7 0x3408d4901800e)) (q (w 0x24161ca84329207 0xca2483c2e70825 0x10ac1f5427584ea 0x179c05f85e29213) (w 0x71e0cf81c6817f 0x7760ed81dd1201 0x243e2b284dd052d 0x222a488c32d011d)))) (q (q (q (w 0x1552489c2f50182 0x2456006800b000e 0x245e00680070239 0x246633281370c3d) (w 0x16f20b5c16b02e5 0x127c41e417381aa 0x1dbc385449f82fa 0xe84015476f82b2)) (q (w 0x2476211843a9237 0x247e33082610cfd 0x248605180930b35 0x248e30d81590c55) (w 0x180a492c4470dd1 0x249e005800d000e 0x1882494c0d50b59 0x24864908593012a))) (q (q (w 0x2c006800709e1 0x1e5e3cb84429257 0x24b631881370d4d 0x2162497c2c707fd) (w 0x28c0e4485985ce 0xe0c20d87d69263 0x119c28284330e2a 0x57c3c947d78a96)) (q (w 0x24ce04687ce8f27 0x1d8a0cec19d0395 0x35433f49358852 0x24e60248660926f) (w 0x1b5249dc0490901 0x19ba49ec1870082 0x4dc35147b58f6a 0x24fe0c0870b0c56))))) (q (q (q (q (w 0x250622684490d59 0x1a4032814f0329 0x168c07885e0832b 0x1fae0ea87ea9287) (w 0x5f24a2c21d0529 0x5409d494782b6 0x58209dc17d02fe 0x125409d4161807e)) (q (w 0x145c1de413b88ba 0x25260a3802a892b 0x10ea4a5c2a70dc5 0x9a41e6494d8742) (w 0xc4a4a8c3dd129f 0x19c42dd83138672 0x254e078859b01f2 0x16ea4aac2ef0831))) (q (q (w 0x11424abc66f065e 0x21c06d49598142 0x1ea605087a892b7 0xd32210c2f30841) (w 0x20f24aec08f065a 0x1e7439e495f86c6 0xe1c123839e92c3 0xa2410a49638706)) (q (w 0x259e1fe876d12cb 0x25a60c180e30395 0x25624b5c0d108a1 0xce43e849598136) (w 0xff4416887a8673 0x1024210840c92db 0x12342a283670843 0x19aa4b7c45d08ca)))) (q (q (q (w 0x4c3c2497186da 0x1c540e481e30306 0x25ce2fc86730c96 0x17e4339864b0f09) (w 0x25d444084c492eb 0x12d44b981350922 0x129c227844308da 0x188404786710cfa)) (q (w 0x192c33985f90c6e 0x21ac0d4859a894f 0xdbc1ed86790312 0x202c19e83350ae2) (w 0xdf4338808f0846 0x7e40f3817c8cfb 0x12d433e867b121a 0x23c09b844308da))) (q (q (w 0x19f62dd8671089e 0x20f407f88210a31 0xdb443586770b36 0xcf419a857106c6) (w 0x23c211880b07a6 0x19d633a8671089e 0x7140fc86c312dd 0x35c3da4677833e)) (q (w 0x19dc09a849108c2 0x110c29b846d096a 0x19f433a867b0a62 0x23c2fc86730c96) (w 0x10b42dd8671089e 0x129e3108637094e 0x1182310c7ed0f61 0x220c1c14675808a))))))))) (q (q (q (q (q (q (q (q (w 0x20e04181b28cef 0x17620d9c3db07f9 0x19d4248467b9242 0x129c19d85ba8cfb) (w 0x5b40b883cc894f 0xffc1f488648b77 0xb2c3ee43e987fa 0x10321f4c3e90597)) (q (w 0x95c41146c386ca 0xb443d847b5923a 0x1fb6279835a8fbb 0x19c4227808f0dcd) (w 0x21960fa85d89043 0xf62413c82707b1 0x11b409d488184fa 0xe8c16883fe92e7))) (q (q (w 0x25de12e829e92eb 0x10824bcc3a110e9 0xfaa0d1c1a30a8a 0x1f74411497b8852) (w 0x14c42ac83c092fb 0x3e4432497f86ca 0x208633884a71042 0x2606232851112c5)) (q (w 0x18dc25380d510c9 0x21960d788768c6f 0x18de410863712ad 0x5fa1a6c1f50699) (w 0x7542d948218086 0x69e25581a690ef 0xbf2255c1870f41 0x69a4abc203040e)))) (q (q (q (w 0x1e620d3c11700ee 0xaac2704983843a 0x11446a49858432 0x10ec12b831a930f) (w 0xeb40c883fe9313 0x1c6c2e843ad858e 0x1e3c46885928e37 0x248404c858c91a3)) (q (w 0x124072498b85ea 0x245e0058916931b 0x253a4c7c4230ae1 0x22241e4494f87c2) (w 0x14b629683f49323 0x172a3a8c1370ea1 0x7542b9499383aa 0x6243ff49958b12))) (q (q (w 0x1ffc27b82ce8fff 0xab445a82ce89ef 0xb3c39284b6916b 0x19341ab8654932f) (w 0x113c3384999840e 0xc9403c84508ce3 0x1e1a147c047051e 0x16d24cdc09f014a)) (q (w 0xf144a2499d82e6 0x17bc0f743c5826e 0x24dc31d49458c7a 0xdec1bb8430926f) (w 0x26860f3817e933f 0x19be33780a30c45 0x1a23a1c7431261 0x1d0c10049a3831e))))) (q (q (q (q (w 0x7ba3a1c0f9089e 0x268a2fcc6730bf2 0xc5c41149a3858e 0x269e019806c934b) (w 0x7ba3c8c7910d55 0xffa4d4c6630bea 0x183c0f749ab874a 0x2a24d6c1e10d3a)) (q (w 0x3544a240a988ee 0x11240c487ea88ef 0x1e063c081ca935f 0x26c6025845508e5) (w 0xe124d9c1010ad5 0x75421b4385826e 0x95443d49b5889e 0x172a12ac7af0366))) (q (q (w 0x75433647af90ee 0x75445c48778c3e 0xb7c20648b991ae 0xcc03248d7833e) (w 0x26e60c78588936f 0x131a4ddc0d708c1 0x26424dec2a90556 0x25ea4c8c21507c2)) (q (w 0x5b448b497b825e 0x20624e0c151137f 0x56435449c3826e 0x1242e949c58c86) (w 0x5cc2d649c78c6a 0xfaa4e4c5b502e7 0x169a4e5c12f084e 0x3fc2c649cd81fe)))) (q (q (q (w 0x35432149cf81f2 0x274e10e86a493a3 0x190c4eac0d50d0d 0x276606a865e93af) (w 0x9bc29d49db8c6a 0x24741d8831a93bb 0x21fe097887e8763 0x22ea4efc3db114d)) (q (w 0x8dc370479d8f3a 0x13cc157847a93c3 0x278e0b183d088f7 0x240e00580071205) (w 0x39402489d9138d 0xfae46583ea93b3 0x232e181824d063d 0x16624f2c3950de5))) (q (q (w 0xe5429649e7855a 0x27a618087968a5b 0x4f609e81510719 0x27ae2e383450b71) (w 0x262a489c0b31225 0xd4c49d498b837a 0x12de22684b69277 0xe723edc4450fb5)) (q (w 0x3d449e439d86ee 0x209e1bc8826927b 0x265a3c2c1170f09 0xd4c3814997889e) (w 0x1c0e1a5890e86a7 0x22d2147c34b051d 0x11343ff434b8896 0x12ae22484aa8fff)))))) (q (q (q (q (q (w 0xfa23f5c4490fd5 0x113427b43e9831e 0x22d6026853e89ef 0x245a487c2f10dad) (w 0x5b40b4491782de 0x255e4ab864a93db 0x176a386c70d0bc5 0xcec2da49299252)) (q (w 0x27c60c4817c93df 0x13d24f9c0ff0b29 0xfd2194c32905b2 0x13c44e44f5915a) (w 0x27d60198822915b 0xb0441149f780ca 0x17824fbc04f13ee 0x27dc2eb82ad0a5a))) (q (q (w 0x7d44e783e30b5a 0x1b9c077818901f2 0x43c06749f786aa 0x7d426b49f9810e) (w 0x2b44fa89f893f7 0x7d44e783e30b5a 0xd5437981d113f6 0x3e40fa85e1072a)) (q (w 0x171a056c9f70dce 0xcd42e349f5820a 0x17944fdc9d713ef 0x2b605681f103ea) (w 0x175a4fec0f90b59 0x3e42f049ff81f2 0x280e07c84d69403 0x172c19a81f50d95)))) (q (q (q (w 0x1a2a056c0ad03e2 0x16c43b946cb866a 0x45c08c840c8b63 0xee01d8892940b) (w 0x902361c2df0d85 0x182410a489385e2 0x277a0b3c167140f 0x4743d24a0990fe)) (q (w 0xa141d94a0b8242 0xa16308829d0426 0x15a2506c7950539 0x27a2507c10101fe) (w 0x178c0ac80d703fa 0x174c44a85d50bb6 0x15241aa899f01f2 0x59a4f4ca0108de))) (q (q (w 0xb641ab4a11858e 0x178c50882410bae 0x213c5034a118bb6 0x2844509c2cb109f) (w 0x2b44f480b901f2 0x7d41aa83e3139e 0x27f205cc1f10dce 0x1b9c05c81f5066a)) (q (w 0x27a616382a28173 0x592508c0f10b31 0x28561fe83cd0b76 0xb12487c005121d) (w 0xd34162c08f060a 0xc14399434d9222 0x23e047895d060b 0x19ea44ec0571139))))) (q (q (q (q (w 0x4dc38a467b9316 0x15ac07d858a92bb 0x18b44ae86a49317 0x1bbe02a86ee942f) (w 0x286608d81251131 0xd3416281f3094d 0x23e488810b011e 0x1692085c23b0f35)) (q (w 0x3d42b542c582b2 0x175c1ab85e2869b 0x27fc330479b8bb6 0x27fe07c86909223) (w 0x176a50dc1010b05 0x27fc2f14a1d81f2 0x287e078858a93ff 0x1a42510c0ff0b49))) (q (q (w 0x11ec1ae4a1b9436 0xd7604782af0086 0x283c2cf80fb0af9 0x4dc251818288f7) (w 0x287433f44a3811e 0x1d861438760941f 0x1d82304c2870c11 0x1712511c2830b76)) (q (w 0x11242e54a2586ae 0x1b9c33f4a278676 0x158c2cc4a29811e 0x288651086908ac7) (w 0x16fa29ec53d1451 0x1fc20c49fd93fa 0x124c4264a2991ea 0x15362a6867e8927)))) (q (q (q (w 0x1792515c213067d 0xeca516c5d7055a 0x155a517c3db10f6 0x106c21384311372) (w 0xe941c484130832 0x259c50383f90726 0xabc16c83030d76 0x15241ac85b9144a)) (q (w 0x1d8c2b2846f0e46 0x2cc2df833f0512 0x23c1828a2b063e 0x16fc3b186e713fa) (w 0x1822213c08f060a 0x16f2218ca2b0926 0xc1419f8431084e 0x104c0ac8500884f))) (q (q (w 0x1b942ac82d90836 0x247c330853106ae 0x167c0ec808f0d22 0x1d8c19e86970dba) (w 0x1662218c4270676 0x28a43e744938fe6 0xd5c1e082d906c6 0x28840ac849304c2)) (q (w 0x156437381e10dba 0x1d8c0fa808f0a62 0x14044e786e68a03 0xcec3b1833d0dba) (w 0x10c62138431011e 0x140633f86dd0a79 0xcf43b188a50862 0x16fa213c4270676))))))) (q (q (q (q (q (q (w 0x10c621389eb060a 0x30c0cd84c50c49 0x106c3e78417011a 0x1bfc1ab86e505b2) (w 0x76404786910cc2 0x1a3a061c6970b3e 0x764061884113ca 0x1a4c41186dd0b3e)) (q (w 0xcec21389410d2e 0x30e0478431067a 0x14f64e683450ac5 0x158e04786e70dba) (w 0x23c4a0853d0dcd 0xcf421380c30dba 0xcec19e85010862 0x30e21389410862))) (q (q (w 0x12ba213c8d10401 0x30c218c423060e 0x30e061830b1046 0x15ca280ca1f0b59) (w 0x198229ec581026e 0x64439f44938926 0x123c1144609831e 0xa5c22e80910556)) (q (w 0x1bec26c898d0526 0x164c1ad84fb09e6 0x23c31385eb0092 0x23c23e87ec8123) (w 0xd2e0c4834a8453 0x167c0c480490e31 0x189434987010bba 0x17742cf80f1011e)))) (q (q (q (w 0x13660ea87d6891f 0x1bfe35281370c59 0x6241fa84d90a55 0x30c4a24719872a) (w 0x158604785608e7f 0x1d2604787491319 0x106425a808d10a5 0xd5c16c84430f9e)) (q (w 0x1b9c2df47d7811e 0x7cc4fe8763011e 0x8523f6c3050e7e 0xcdc45247f39082) (w 0x12dc26c84bc90a7 0x19941ca861f1232 0x26e61ca84d8923f 0x19b443b891f0cd1))) (q (q (w 0x12f409b84d8923f 0x265c25b868f0d8e 0xe541a5499783aa 0xd2e31286290c5a) (w 0x24ca249c30d0925 0x17741ab874905b2 0x1d8c33f86910906 0x11c03980d89267)) (q (w 0x1c540e481150092 0x1b7c256817d0302 0x26640ea82010976 0x3640c2876c81b3) (w 0x8c41d1838f0266 0x1c5c36e85aa9333 0x26642f480490452 0xe8c1c781331266))))) (q (q (q (q (w 0x8c43b180c303e6 0x26bc34942298926 0x158c249c08f0d2e 0xcec3b1833d0452) (w 0x8a639f87ed1046 0x7cc2e8830d0121 0x18941be882305ea 0x187c31582610676)) (q (w 0xcec3b182290c46 0x1a42048c7ed0e7e 0x269a114c67f0fae 0x94c2d28563821e) (w 0x6140c380930b06 0x1a8c09b80d90e92 0x1672499c1d50bc6 0x24c2bd82530ac6))) (q (q (w 0x3643a48185030e 0x1f5c34185db026e 0x30c0ea81f31266 0x208c19d8763067a) (w 0x1b9c34b40d986de 0x1d8c06189a901b2 0x1cfc04887ed0676 0x1b9c3124091811e)) (q (w 0x1fb419d87630122 0xc342d34091811e 0x179409b87490126 0x3660ea89970d4a) (w 0x62416780490ea9 0x1ab434b892d0bd2 0x158c06c834a8ac7 0x2294420891f03e6)))) (q (q (q (w 0xcec3b1833d0122 0x2463f6873f1046 0x22c406cc25900c9 0xe3c1f1897505a2) (w 0x3bc19d81f30746 0x123a1a5c8230462 0x273a247c1f3061a 0x244439f848f061a)) (q (w 0x1a5c07c85e8891f 0x189407c85d08ac7 0x1d8c1a5848e8eab 0x24439f81f31046) (w 0x178a1a5c7ed0676 0x8a407c8a1d0fae 0x1d8c19e834b06de 0x158c3aa81d51222))) (q (q (w 0xcec048873f03e6 0x26e43a742298fda 0x177409b81890092 0x1c621a5c68f0d26) (w 0x280451685e5026e 0x2294420834b01f2 0x24442b187550452 0xcf4411809103e6)) (q (w 0x1fb419d87630e7e 0x219a114c4310123 0x2460488229067a 0x1cfa114c2891015) (w 0x16b2048c09103e2 0x23c072434b869a 0xbde04782f681cb 0xd6a1a6c08f06bd)))))) (q (q (q (q (q (w 0x23c2fd435b811e 0xc96047832486bf 0xbea1acc08f06b1 0x23c17e42fb811e) (w 0xbe604782f885fb 0xa4a218c08f0e21 0x23c14a4293811e 0xa460478290852b)) (q (w 0x121214bc08f052d 0x23c2404485811e 0x123e04786d48903 0x1b9a2fdc08f0e99) (w 0x23c26246d5811e 0x156e047855a898b 0x1b92237c08f08dd 0x23c22146e5811e))) (q (q (w 0x14c604785308887 0x157a2b2c08f0ac9 0x23c448455f811e 0x1ba604786e88dcf) (w 0x21ba0d6c08f0359 0x23c0d44711811e 0x1c6604787ea8353 0x25fa39fc08f1249)) (q (w 0x23c3cb474d811e 0x1d4604787508e9f 0x24f21e2c08f0789 0x23c4d74797811e) (w 0x1fae04789e48faf 0x2762379c08f0de5 0x23c4ab47ed811e 0x13d604784f490df)))) (q (q (q (w 0x16c205cc08f0171 0x23c05645b1811e 0x21860478860815b 0x2632296c08f0a59) (w 0x23c1944891811e 0xca619d85c8811f 0x1742458c4e905f5 0xff233dc9210cf6)) (q (w 0xbf21efc3df0b76 0xaec433474b8e96 0x13c151491f8e62 0xacc279834c9243) (w 0x1c400c8786924b 0x1bec23680e50302 0x24f61d583fe9267 0x255e40881710fe1))) (q (q (w 0x1eca359c1590d65 0xfc221897f83fa 0x1a7c4c6c06f01da 0x18bc22786130cb2) (w 0x3e42f380ef03ea 0x14402684fc932f 0x4042c3899701da 0x13f607780f90bce)) (q (w 0x1f540ea89a50d5d 0x196434f8443096a 0x16a4046844f0c26 0x7cc32285c901fe) (w 0x179c0fa862f09fa 0x1c8c1ac44fd81f2 0x1b22c3c4470aca 0xcec34a45a98d76))))) (q (q (q (q (w 0x19227ec5c909fa 0x1bec07245c9809e 0x184e12c80348bcf 0x12dc260872306b5) (w 0x3b2260c44903b2 0x1d7414a462f80aa 0x1f8214ac2ad069a 0x1b52322c253049a)) (q (w 0x62c36046598896 0x138c27683248317 0x13b641185be89c7 0x1aaa357c3f70bd1) (w 0xa0c13b46c186ca 0x1f5622789268ebb 0x265e227844d0d25 0xfe24ccc8230e51))) (q (q (w 0x1e541f288bd917a 0x269e183899710ce 0x269e4d383050ec5 0x26624d4c2bd132d) (w 0x26664d482c3057e 0x171a4d4c44f0d1d 0x14d4308444d889a 0x265c19d844c935f)) (q (w 0x854408880c9373 0x1a424ecc8330f2a 0x67c32149e5889e 0x287e2278694943b) (w 0xc464a08311132d 0x1d8c21e855d0875 0x94c1fc83e7065a 0x21cc12b83110eda)))) (q (q (q (w 0x1d8c39983118622 0x1ff441488108877 0x1aec4d383110876 0xc4618887651372) (w 0x1dbc39681ab03d9 0xfc02986190252 0x2834382892104ba 0xf6c10a89e5049a)) (q (w 0x1f540c283d307ca 0x259c3b183ad07d2 0x10fc4cb83111332 0xeb41f487d5126a) (w 0x6ae1888763132e 0x6ac188c32d118d 0x6ae0d5833b089a 0x10ee0d5844f0cc1))) (q (q (w 0x21741e9884909cd 0x11361b2821d069e 0x147c26481e90841 0x156429b88dd07b2) (w 0x1d8c21683810a06 0xd9421d899707da 0xf644dd852083d3 0x156446e811507b3)) (q (w 0x1ae41ec44c98a06 0x7a410182210992 0xd9421d899707da 0x886227868c83d3) (w 0x118c26682dd0649 0xe0400e821b01ae 0x13bc35b86b90706 0xeec28a85190a0a)))))))) (q (q (q (q (q (q (q (w 0xf941fc839303d2 0x1134338886704f6 0x8843b1899706ca 0x15c200ec43b04c2) (w 0x7450f84230186 0x763b181ab0e5e 0x279400e83350e51 0x1d8c45f836f1352)) (q (w 0x22fc3b1401d932e 0x22f43b140c3932e 0x263c50f40d7932e 0x10ec3b1872f069e) (w 0x140444841e98ce2 0xbec27583350df6 0x7c40f987270cf6 0x8740f486710876))) (q (q (w 0xf9443588670ce2 0x27941b780d707a6 0x26a400e872d0186 0x7621d89970ec6) (w 0x7b43968159093d 0x4cc0a1800302d2 0x6e410a824d071e 0x24740a681dd0faa)) (q (w 0x219c404836306e6 0x6141e983e513ca 0x1fc440889570e3a 0x1d8c0d5801d0742) (w 0x138a00ec6bb132e 0x230451340c385be 0x174076401d803a 0x35e237885680bb)))) (q (q (q (w 0x24fc31f87510c35 0x6ae14186e282d3 0x7761e4828109f1 0x157a0f4c7a30cbd) (w 0x6341f9421b88d2 0x9ee27482fc8443 0xff216ec40b0a61 0x7cc2ec434f858e)) (q (w 0x157a1c0c9530c6e 0x7842fc43d98fa6 0x145c2af440b894e 0x11360bc81c88877) (w 0x127e0e4807308bd 0x129e39983a30f59 0x1b62264c1bf12c5 0xff41fc81850726))) (q (q (w 0xdc41d28874899b 0x15415143a586e6 0xf6613083d889c7 0xa72273c33b0b65) (w 0x1aec14e44eb8506 0x12ec2a487f489f3 0x87445885648a07 0x131e26382f68a2b)) (q (w 0xa84151824d0ec9 0xda409c83868a33 0x148600e853086d3 0xf02061c0c30195) (w 0x19bc2ed443b8876 0x191a298c0cb05f6 0xf9c3b545f983aa 0xeec32a46198256))))) (q (q (q (q (w 0x2762337c2050412 0x9bc4b0467187ba 0x1ae60c483f48d6f 0x7ba36cc26f0d7d) (w 0x126c0ad47278c7a 0x33c12c82148e53 0x1cb637c87be819f 0x1202397c049052d)) (q (w 0xf8443547638082 0x1d2c1a8476b911a 0x1aec4b3474b8146 0x5c432e81968edf) (w 0x167c07885dc82e3 0x742b24197939e 0x279a3d6c8b10cbb 0x1242f047bf81fe))) (q (q (w 0xe76124839c8fa7 0x25322f3c03f0bcd 0xc6a0edc1db084a 0x10963f8876d0ebe) (w 0xa8a3eac09905f5 0x1772140c2a50502 0x1ac634986b10902 0x12da3faca110bad)) (q (w 0x69c0e542e985d2 0x20a602489328ffb 0x27f2424c0530535 0x6244e24857866a) (w 0x104a42ec1830302 0x57c39b48b18846 0x2e622380b88e6f 0x1fb245ec44b1249)))) (q (q (q (w 0x112c27a47ed81ba 0x205e1bb881689eb 0x14b245fc0f30da9 0xbd4298452d888a) (w 0x136622484d88a63 0x2e2224c4490999 0x11143f540b9885a 0xa562258294888b)) (q (w 0x1962225c44b10c1 0x7542e840f381e6 0x89e1bf8226899b 0x1b8232cc3770705) (w 0x1afc41146e1847a 0x1be447546bf8122 0x3f401285128fd7 0x231e130863890c3))) (q (q (w 0xfe2475c9f30c75 0xf740ee83fd1382 0x76432341dd8dea 0x75c37249218b2a) (w 0xbac0d88418924b 0x3dc15786e8926b 0xabe26685e881ef 0x1ab22fcc5f90c35)) (q (w 0x17a249fc62d03aa 0x27e2482c5e1120a 0x24e42ee4941815e 0x179402486689273) (w 0x216057808492a7 0xf424b0c21d05ed 0xf8a1e8c3c9122e 0x85c061491783ea)))))) (q (q (q (q (q (w 0x30e15082a304ba 0x17824cbc9d30cd1 0x23124ccc6290146 0x26cc2df48c58d76) (w 0x4641048614934f 0x17a230ac9830233 0x14520ecc58d03b2 0x1aaa4d4c5d90cf6)) (q (w 0x27223d0c62b0f42 0x74c2ce49b38676 0x16241ca85809373 0x88615882209383) (w 0x22224e4c18907e5 0x4042c449d38456 0x143db49d98d2e 0x67604f819c8f6f))) (q (q (w 0x24f610a87951279 0xcc414187310121 0x279e306809093cb 0xb9c3e381cd0285) (w 0xe8c1c7876913ce 0x279410a88a50462 0x20dc0ee41438d76 0x25e04b849c839b)) (q (w 0x7762c580ff0b7d 0x1da632083650c7d 0x116a3dcc7b90c55 0x7422147c782b2) (w 0x279e00e835a93cb 0x246a4f9c2b91145 0x28361a383fb028e 0x19de2af85070ced)))) (q (q (q (w 0x2622508c3951385 0x287e211886b0fa2 0x3c407a83130ad1 0x15a643d871c81eb) (w 0xb56129828705a9 0x23c210dc21b07e9 0x24ca478c37904fa 0x19a512c1870082)) (q (w 0x61406b406793da 0x1a7c203867293db 0x101e1bd83750d02 0x1a4a339c27f07ad) (w 0x6aa34fc5e501f2 0x289e43581ab8d76 0xdaa514c2690a75 0xa8c10b82fb012a))) (q (q (w 0xd7c153857500a6 0x190c2ca863b0dd2 0x13a45138637003a 0x2560f8865d0e46) (w 0x11744b581f50bb9 0x44327868d0c02 0xdae00e86d486bf 0x85204ac09506be)) (q (w 0xd7e45783a70356 0x85236ac1f5032d 0x7d44d948af9146 0x6da4b5c1f1065a) (w 0x64c2ae81cf0762 0x21240b886c50042 0x24f411783ab0536 0x289c0f88005042a))))) (q (q (q (q (w 0x5c61af85cf12d6 0x5c20dbc0210f19 0x21cc18d417183ea 0x5c64b58a2702e2) (w 0xd7e371830b0ec9 0xafc276417182e2 0xa9c51386d50dd2 0x5c64b5801d02e2)) (q (w 0x25ac04a82a706bd 0xd7e00e86e902e2 0xc2c37c876511d1 0x8e40b882d68763) (w 0x279211cc3b112d6 0x1642ee82d7944a 0x193c1d8857d0472 0x25ac1af86010d1a))) (q (q (w 0x2560b8896b012a 0x25ac04a8a270da9 0x5c637c8064812b 0x5c211cc22f0631) (w 0x3bc48b8053005e 0xc660c484f482e3 0xf320b8c1710da9 0x140201dc2730076)) (q (w 0xec64fe835f8e6a 0x35a1a0c04f0681 0xfc3a543cd8312 0x5541da44ed842e) (w 0x134076415584b6 0x240c480834684b7 0xed64a4838c868f 0x1d9227ac2810429)))) (q (q (q (w 0x8dc14e88971082 0x157604887950122 0x254413483df02c9 0x2f43fb43df8572) (w 0x16402b812105d6 0x41c12d45cf8a26 0x13d611b84f48d8b 0x20ea35bc6b713b9)) (q (w 0x742d846d58836 0x35e00e80d68b63 0x1594391835b0d29 0xca600e832909fa) (w 0x722087c10f12b5 0x1df41a6435b83ae 0x11f427284f305f6 0x51c1c744fd88fe))) (q (q (w 0x794262414782a2 0xfbc4134695803a 0x157c28388190e9e 0xfbe1b2843b04fa) (w 0x14023a5c33b0b15 0xf4c4af47658676 0x1dee3bd83288efb 0xe842d387bf0d71)) (q (w 0xe3c1c989b50b56 0x145429385490b46 0xda412f46b988de 0x1234147829704c2) (w 0xd6415582a90952 0x157c27787230a0e 0x87416d82df0cba 0x163c32e84dd04bf))))))) (q (q (q (q (q (q (w 0x167c22785a10b2e 0xaae0608842851f 0x1ec228436981de 0x23409b81cb08ba) (w 0x163c0fa82410b26 0xa2c16c85a10b2e 0x273c22184b506fa 0x166c1b4859f089e)) (q (w 0x167c23d89cf051e 0x4e40fe818080f7 0x110c236807b008e 0xa4203dc59f089e) (w 0xa9c32e84dd0646 0x134077821711b2 0x90623d859f139e 0x19403481470c25))) (q (q (w 0xc02682410d76 0x3bc23d807b0b46 0x14ea0a3c59f139e 0x97413085a506da) (w 0x90632e84dd052e 0xc0c11e898d0b21 0x7d42c981471226 0x113c2d085970b1e)) (q (w 0xb64077859f139e 0x1b120a3c07b0b46 0x26f41ac40c98192 0x16842c78241008e) (w 0x11bc27982df0652 0x163c0f9821f089e 0x168c17085a10b2e 0x51c064859b00f6)))) (q (q (q (w 0x11ec2cf89cf0b16 0xc94146835880f7 0x13cc27484ef05ee 0x51e227846f0aca) (w 0x169c12a83570b49 0x110c3d981850312 0x113c2d085970b1e 0x8a61148328843f)) (q (w 0x222c076803f043d 0x3bc2c8806f028e 0x1ae42cd4147939e 0x2344898029004e) (w 0x113c0a3805101da 0x3bc14581f50b26 0x1e3c2624029939e 0x208c194830b033e))) (q (q (w 0x1b14064808d0122 0x7d42c9844f0052 0x23ac1458321139e 0x162c0fa807b03e6) (w 0xa623d859f139e 0x1ee15d88d90501 0x1be410a822b09c5 0x15410fc07b028f)) (q (w 0xa3639688228483 0x169c0c489b10ea1 0x85c11184e3058e 0x168c09b819d070e) (w 0x165c2c78363051a 0x110c25a859900aa 0xca2147c55f0a0e 0x16ac06182918cd6))))) (q (q (q (q (w 0xf4c4e487db054e 0x1f1c0ab85a50796 0x154227818913e2 0x30e2c98137139e) (w 0xa840b287a504f1 0x1ec19082c71346 0x3bc37789ce82cb 0x27c41e482c484f3)) (q (w 0xe341c581330532 0x86c4e4839307a6 0x30c2d18279054e 0xa3c0b285a70312) (w 0x23ac120859b0192 0x164c08080f903e6 0x149c221846d00aa 0x7d4014859908de))) (q (q (w 0x3bc23d89cf0b16 0x1672014c59f089e 0x30e2c58029066a 0x18b2064c8f70651) (w 0xd320b2c5a70132 0xcb44d74241888e 0x167c04c88ce84f3 0x28c02086b0851f)) (q (w 0xa5e31282330afa 0xca214cc0930e95 0xb7c19242bb8832 0xb8629c896e858b) (w 0xca21abc84d0651 0x1edc19443c98e3e 0x9e619b82788833 0x3a221c0990185)))) (q (q (q (w 0x7410d44478202 0x45c08987808437 0x22dc354444f822a 0x12a63ad8328891b) (w 0xca2173c2e70651 0x104c1944415882a 0x105e20b83288827 0xca21b6c36d0651)) (q (w 0x100c1b945658e26 0x103e207832886e7 0x802208c4110651 0x100c0da4201803a) (w 0xbc620182f0836b 0xca21a6c01d0699 0x7421a44238846 0x10de00e8436886b))) (q (q (w 0xca2219c01d0865 0xbac19442ed85da 0xfce00e83f285d7 0xd621f8c01d07e1) (w 0x6c41944359803a 0x6be0d783288363 0x12121fac01d07e9 0x742474485803a)) (q (w 0x162e3e08328891f 0x13821b8c40306e1 0x7426244e1803a 0x156e00e855a898b) (w 0x11ba2cdc6db0651 0x74372446f803a 0xe6e00e839a8c27 0x157a2b0c01d0ac1)))))) (q (q (q (q (q (w 0x20bc194455f803a 0x1ac640583288cd7 0xca22b8c5710651 0x23e419446b9913e) (w 0x1b9600e86e88db7 0x10aa374c8df0651 0x740d6442b8806 0x1bbe00e8710835b)) (q (w 0xca2388c7590651 0x100c43f4713920e 0x1cb641883288e3f 0x24223a2c4030e89) (w 0x247419447598806 0x1e0647a83288eb7 0xca23c6c8590651 0x7438147b790aa))) (q (q (w 0x1ed63da83288e07 0xca23dfc8070651 0x25c419447c192aa 0x1d3600e874c900f) (w 0x267a3a7c01d0e9d 0x743b9480b803a 0x1d4600e87508ee7 0x26121a9c01d06a5)) (q (w 0x743cb482f803a 0x20c600e88be8f2f 0x1bca375c01d0dd5 0x7405646f3803a) (w 0x21064328328815b 0x23a421c4031411 0x100c487408f803a 0x213620188929093)))) (q (q (q (w 0xca21aec01d06b9 0x7425140918122 0x109e00e84268947 0x1e6a26cc4d90651) (w 0x740b4479b803a 0x21564c7832882d3 0xca242cc8b10651 0x7428a47838f06)) (q (w 0x1f1600e87c48a2b 0xf6221dc01d0875 0x100c1d243d9803a 0x76e0ed8328874b) (w 0xca216ec01d05b9 0x744d446bf8d7e 0x88600e822090cb 0x249243fc01d1209))) (q (q (w 0x24d4194488b803a 0x1e8600e87a09127 0xca22aec55d0651 0x744f641438286) (w 0x227e50f8328912f 0xca23f9c7f30651 0x741e645cf8b9e 0x3de00e80f6879b)) (q (w 0x2722203c403080d 0x181419448b1803a 0x19de00e86768c0b 0xfba27ec01d09f9) (w 0x7412f43ef803a 0x97e201828e803b 0xca2147c8c30651 0xd9424a43299396))))) (q (q (q (q (w 0xf6431c44038abe 0x6b431f44958c6a 0xe5440c48b78c82 0xfcc1ce83f0917f) (w 0x18fc4e1861a873b 0x3fc01448c38c82 0x233e2a084208053 0x74c46cc19f0989)) (q (w 0x184a46fc5a70c5a 0x84c18f48e98836 0x23d6225862c863f 0x216c47bc4e50ac1) (w 0x23e6273862490b7 0x23e2480c4f30699 0x1892482c59301fe 0x241e2d9833b0202))) (q (q (w 0x18ac3b681850e15 0xfc470862d114a 0x161c4f2846d00ca 0x186c35d83170c62) (w 0xcec312833d03e6 0x15cc3aa88230066 0x24142d9833b120e 0x66c20b431781de)) (q (w 0x181630287c88eab 0x1db61aa89a706d5 0x1a5a470c3e70d61 0x11bc25d49058dca) (w 0x269c38c85ca920f 0xcb419a8185031e 0x1ac43a983e7105a 0x10c3a8490987ce)))) (q (q (q (w 0x74c44b490f830a 0x21ac4f384010b3e 0x1d4c1d583310d76 0x11bc27983e7065a) (w 0x21e616888788b3f 0xeac43c89a70b3d 0xcd419683e70ea6 0x10fa2cfc9090e3e)) (q (w 0x23a64ec83e711d2 0x23a40c783e712d9 0xcec30985ca91d3 0xf9c21f841b11d2) (w 0x3bc12d89d891d3 0x2426474812703aa 0xf9c0c7825502d5 0x33a489c1f30012))) (q (q (w 0x244c4d38087067a 0x3bc474878f03a2 0x244e0808994819f 0x211447481bd0906) (w 0x3bc3c780cf1212 0xcc43d40cf91d2 0x63c026806300d2 0x2ac093891300c7)) (q (w 0x120c3c780cf0162 0x33e0de80ef11d2 0x23a424180f9055d 0x1e3c39a80cf037a) (w 0x7cc0b540cf91d2 0x7744fe80ef00c6 0xf9c4d3818f04aa 0x5ae1d5887880c7)))))))))) (q (q (q (q (q (q (w 0x30a1d5c3e71046 0x11ea3c7c0ff134a 0x33c03183ab134a 0x246a031c0cf1182) (w 0x139412f40cf8256 0x21ac205856106d6 0x1ac419d833d10ce 0x18c2cf83e7037a)) (q (w 0x191c3e386a684bf 0x23a612f871e90f7 0x18c0ea88970c31 0xe14205461984be) (w 0x21e433680910726 0x21e60de818f069e 0x16240c387c703dd 0x1584236850510f2))) (q (q (w 0x1aac353882313ca 0x167c30c86a10c2e 0x18661f388e904be 0x208c3d882a71209) (w 0x1c6244bc3e70676 0x225c411882d030a 0xf9c12f80630c32 0x20b6283855e8c33)) (q (w 0xfe41c988978706 0x24b41ae866d0f2a 0x1c6435386970b12 0x9743d284a906c6) (w 0x16ec0c2818f137e 0x4bc0de861904aa 0xcec12f80630256 0x108212fc3e711d2)))) (q (q (q (w 0x11942a085110992 0x4dc4c0435d8246 0x14141f681370cb2 0x106c20481170ac2) (w 0x158429c83e7087e 0x132651188a48953 0x199c21c88331189 0x243c2c1443987ce)) (q (w 0x10e41f3896d07d2 0xf9c2548365087e 0x1c7c2e184c9085a 0xb34515443984be) (w 0xe8440883730ad2 0x10e438f83e7019e 0x33e12f859f037a 0x1a9c43c85b10b11))) (q (q (w 0x10ca166c5610a0a 0x15842a582cd103a 0x1ec420d80630b3e 0x1ac421f875f0e66) (w 0x97c4c980cf07ce 0xb361f380cf0d62 0x63c0de876d0905 0xb3419f828707fa)) (q (w 0xf9c358825f0b3e 0xff40c280d7019e 0x97c166833f050e 0x18e1f3859f00c6) (w 0x249a036c18f00d9 0x1b439c81910116 0x3e407781970066 0xcf410a83e30596))))) (q (q (q (q (w 0x107c1cd40cf93fa 0x844265850d0a86 0xaa416f82db003a 0x1374488879b0a92) (w 0x1974439846f0b0e 0x17342ea85df07da 0x214412285db0bba 0xcd40cb830d0702)) (q (w 0x65c019806d0d5e 0xf8c165833d042a 0x7606780ef13fa 0x1dfa036c3950ced) (w 0x216c4dc40cf849a 0x12d44f2418f838e 0x63e1c08443031e 0x63c108c1f5062d))) (q (q (w 0xcec0cb833511d6 0x63c0f98196831f 0x234262418f8676 0x2f4477424d84b6) (w 0x97c17887e284bf 0xfc4bf89e4859b 0x97c166806f01da 0x3bc0e9819f049a)) (q (w 0x3fc327868d0c02 0x8540f988eb0422 0x63c0cb80c308f6 0x63e19d8335067a) (w 0xc942c787770b31 0x29404c8377083a 0x1bcc30984ef013e 0x15416f865d10b6)))) (q (q (q (w 0x10b418e824500ca 0x1f4446885cb04b2 0x262c0ee850101de 0xb2410881bd0702) (w 0x1f244c581dd0a02 0xcb419b87330b7a 0x1cd40c7c18f03ba 0xcb442b424593fa)) (q (w 0x32403f878c849b 0x106c3aa425f8db6 0xb6e26d855e859b 0x139c312831706d5) (w 0x187c47a8624866f 0x14e42b0433f862e 0x10760fd81c68737 0x63615b818d07e5))) (q (q (w 0x13c1f9ca030c05 0x1be414f443387c6 0x1d940cb429f809e 0x9ee13d865c8873) (w 0x157a221c36d11fd 0x26dc10a44a98e76 0x1be4027829f04d6 0x179415783cc84d7)) (q (w 0xc9e19382ee853f 0xccc264c2f10121 0x73643181cc8667 0xf221adc09906b5) (w 0x13a40cd82f905b2 0x26604c865d098a 0xdfc1c9838f0bc1 0x1f543798133042e)))))) (q (q (q (w 0x12d42c681d706b6 0x176432e84e913ca 0x132e17f8242871f 0x18720e0c1c101ad) (w 0x12140e0850d83e2 0x12a438586330302 0x163e2ac85208ad3 0x209a2b4c1890ad1)) (q (w 0x19bc2b485f30416 0x21ba105c3b70b1e 0x10ea2b4c64b0146 0x18cc104820502b2) (w 0x167e0f985d48b1f 0x19742c784dd0e5e 0x16ee32482050406 0x15dc1f180410415))) (q (w 0x17541fc82c70586 0x186645088668417 0x19bc1e983a10415 0xedc2dd85210ab2) (w 0xcb3 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(14,132506184826913),(18,127008760782983),(20,1008889885925007393),(21,1044962122311057576),(29,1062978718636040331),(46,62265583384411803342684294),(49,16174653495),(51,70729835063185730297741448),(54,299615948062362642307487154210),(61,7637875372410497278094),(65,950361788171845811),(66,7933045805483658739859),(69,99516541018265),(71,8080583684741665128470),(72,119861197521010),(74,136903090692231),(75,445886601357352978),(76,9186992006897391296537),(84,118477903405421912725274630),(86,9150666050926625734753),(92,1035928528602734689),(95,1040418382992457758),(97,123155503128600),(99,963870386419859607),(100,1017933926738837618),(101,1540294300586926150),(103,15503794342),(107,3758489632),(108,936859234150260878),(114,1288047087694561294),(116,71032730763035317487394954),(121,62128916783129),(122,1013396237485088799),(123,53331615801361),(126,8523413693780991590534),(133,8671010166567827783815),(135,86321931640977),(136,80273610948643),(140,513468638280433670),(141,91819019944070),(142,94018043199622),(143,98416089710726),(144,124804368777350),(145,26911473698),(146,92918531571846),(147,95117554827398),(148,99515601338502),(152,194621209362531),(157,91277662967085192211415074),(158,1040455771018895529),(161,132506655055986),(162,126456253825191),(163,968387733029642385),(170,136355549880457),(173,163834346553387),(176,1058466322915647503),(178,8855256894083166822423),(179,614091105900292572029304570063),(180,91282533493061179851276302),(181,9187564045973415370897),(184,1008920128266493985),(185,119857371906107),(197,1360149212691685393),(198,1657386792527863825),(199,10201489441),(202,8855373998671816433806),(203,123155906756641),(204,120410953343175),(206,11437373171306787553299),(209,123324084731801904668434451),(210,19949416089176351397003270),(211,513446645296685062),(212,53330005327897),(213,13893214343),(214,517972787932479526),(215,100617327632498),(216,102816350888050),(217,132506923434160),(218,819754100241612915),(219,114363102060679),(224,247724370401951767),(227,11437499272096421175318),(230,1085496717980836020),(236,1116979579207491614),(237,9187564043223428407410),(238,123155772538913),(244,13825163342),(247,6711361570),(256,175925618933792),(261,72846488539933122291916867),(264,10670751777),(269,62129386946608),(271,64987400476996195650248846),(272,1657386792527716369),(274,12027664488512367419398),(275,98531328466168114862940166),(276,16711786610),(281,1035951071812124711),(282,1058472916629209118),(284,9150593984538105929863),(288,1585333595798110240),(289,126458200121478),(290,86871888519201),(294,14698135585),(298,16175161520),(301,720663361621205131),(303,8338914727845095194738),(305,1486237360290627659),(306,1486246157188956235),(309,7637843847213172793483),(310,8634058125027780444298),(314,129207314825355),(316,1053969321498902735),(317,47834259308566),(320,113813212414094),(322,614091105900292572028834799814),(326,1040445323913339022),(327,15839174770),(328,1121525514999611506),(329,1504246261309063182),(330,4169401053257620783118),(331,39881505382408465625774246879419432991),(332,1013393482733314071),(333,1085481323139809415),(335,9150666024536668110878),(341,968361891486376071),(343,1116992773749678110),(349,124258908258418),(350,15101206735),(354,1558308699096408138),(356,15101206673),(357,16174948497),(358,115456573587507),(359,1585329197751590944),(362,123159329751184),(363,3689646071011162185745),(365,335),(366,63779392602162),(368,1042381785096107204935806238754),(370,916177787583101432530488442964),(371,120410953375858),(372,4169216392477416931360),(373,118211661160562),(374,120410684416114),(376,119860928594035),(379,188022327492678),(380,188022327492630),(381,188022327394326),(382,1540278906820018198),(384,463925741630054418),(386,1843415),(392,16175079631),(393,15100780697),(395,12214255649),(396,508963939007725600),(399,136354475909272),(402,190221619183690),(403,117661905805458),(404,131957100290162),(405,15101288663),(409,7933050324479938633874),(411,1490998),(412,16711950493),(415,1080987069697146934),(416,936862535705043083),(417,12322888965331752706065),(418,7584096335),(419,9187564043223227007144),(420,1441214006856777753),(421,86871888756769),(422,193520556703776),(423,1085497266461343889),(424,10551929453568162258958),(425,43432857034774),(427,8707921675711564857458),(428,23623114832),(429,11437526309087280939033),(430,503677388429974213412066381604505143140386),(431,123705662603297),(435,194620672491619),(436,968361340790956065),(437,794656),(438,129208120270962),(439,15705358563),(440,15436898419),(441,15705333875),(448,14362001441),(450,13208337187767973437495),(455,7895918115859816964126),(461,371),(462,111225603132089712731619362),(463,1621361844068098120),(466,132506386243699),(469,1121528809977520273),(470,1121528812259319953),(471,1085494518957547689),(472,10604478497),(473,9150670557827942711496),(474,1044962122311057585),(482,31133049948876931300982798),(484,136903291977842),(486,7583760416),(487,1062978719843696715),(488,1058470170803470504),(491,490950640211165218),(492,486447589735653418),(495,8892389103253648261258),(497,123155906691105),(500,136905372311697),(501,134156526633137),(503,34760639186070445251412002),(504,1657386792527921200),(505,8264852994036614610977),(506,1657386792259289136),(507,1121528809910419486),(509,1121528814205984944),(513,517973337956999210),(514,93696068076206599713513494),(515,1666451723256750181),(517,14362787926),(519,134705409581170),(520,124808731189362),(521,134155586912370),(522,134155586650226),(523,134154512908402),(524,8486470661086043594866),(526,11437499272096353886230),(527,204517015437396),(528,13726043988680449474610),(529,16712114290),(530,9187564043225508741272),(531,11807033199947459985440),(533,136355884990579),(536,1855549573440340000),(537,67707483562114764608946209),(538,206716307144760),(539,206716307046456),(540,10604445729),(541,58830449360938),(544,127007486189734),(545,8671010155021277905010),(546,66528037625912),(547,5387097863744826122273),(548,72846488431799449416040480),(549,62128917176352),(550,11437233557518913028111),(551,30238918754318),(552,1751936541212688390),(553,8486466158039661658246),(554,1769950939722170374),(555,6862832853051513225232),(556,1787965338231652358),(557,1360143716006101034),(558,26039058466),(559,4206308040657774854162),(560,1823994135250616326),(561,1842008533760098310),(562,27448344610),(563,3449143),(564,3481969),(565,3514655),(566,3547439),(567,413),(568,3186959),(570,3318031),(571,12482994207),(573,123155504037921),(574,3383583),(576,1771058585456223633422),(577,1117015865104793657),(578,17594266599438),(579,3318049),(580,26374602786),(581,26643038242),(582,9150666053128802877545),(583,2066251526631850164238),(584,27112800290),(585,9150666047622251733024),(586,65894058065284569856688170),(587,3186987),(590,6643924998),(591,6287829257686260463036423700004898),(593,56628540162062),(594,8855364996965891448886),(595,132506655137968),(596,303),(597,1441218404903288849),(598,3383607),(599,134155452760220),(600,132502963167313),(602,3547447),(603,175929444204576),(604,80273610948709),(608,544997683828621337),(609,3547457),(610,30790016974870),(611,6936831699963000833059737747865606),(612,981902930428412050),(613,126457998794886),(614,819742001720664094),(615,3318091),(619,711649014735487006),(620,127243907139973097386860582),(621,3481935),(622,3514703),(624,3579060207452397240342),(625,936862535235395729),(626,3449175),(627,15100985398),(628,3514711),(629,114363102503110),(630,60149335686491133622616095),(631,3514715),(632,1035908187906162790),(634,1040449725315743886),(635,508966138030972960),(636,13893189830),(638,86748065148960638278828054),(640,86871888822305),(641,15201202598604196544537),(642,3449191),(643,3481959),(646,12549906486),(649,127008023109774),(650,56630687948822),(651,3481963),(652,13960339598),(653,123709688594456),(656,416),(658,1080944184179867760),(660,8523413693780588937350),(662,544997684231667760),(663,544997684231471136),(664,103371201177208933120139334),(666,127008694198471),(667,3416435),(668,3449203),(669,1058470170803519626),(670,1035927979517337616),(671,85771705991302),(675,1116972981198831736),(677,3449209),(678,14630518874),(682,1053922586415644778),(683,98968060395688),(684,3416427),(685,544983387359035417),(686,1085494518420791410),(687,424),(688,420),(689,1117015863494377505),(690,842271545871089778),(691,1049465171377447046),(692,1540348724801626143),(696,1099002568523825266),(707,8120967248),(709,120410953302130),(711,12483125315),(712,684627416971264024),(717,1058473471284658290),(719,12549906462),(724,96767761850504),(728,3758358545),(733,13825302595),(740,7674777867756701311112),(743,8523418197380618772594),(755,1950137255880548374),(758,819735405792378934),(760,837749804301860922),(763,927821796849270862),(764,1116994974383554617),(765,16926990841650492131688462),(767,981864992377716826),(769,1008886590141939808),(770,123709756727410),(772,8892168412026620747834),(774,70730683825120790760251596),(776,8634058125577939419334),(777,8121122872),(778,7261384920476589719399252239728646),(780,1121528813870309583),(784,1085497268072161446),(791,932333094467453073),(795,14362820694),(802,129207314800841),(812,9187564043221750079555),(814,428),(821,1062978720179503218),(823,199027308986435),(824,9187564045424532250829),(825,490950640211206178),(826,14942159955973921456143),(829,963870386419859479),(830,3689646071011094970383),(836,136905573892280),(842,32439351566358),(847,1080987066475348001),(855,1085462078800461854),(856,16712040562),(857,1639370192847331371),(858,12322934001327489499206),(859,1058470171944542394),(860,120410080436338),(861,209),(862,113813010628689),(863,8043748801118460821618),(864,9150638968851158327395),(865,111829881547431942942285874),(866,716158662482206859),(867,9150621011627119288416),(868,1697887849535553558),(869,136349978919002),(870,770202407363797126),(871,1058459725644046478),(872,1121528812326559913),(873,2941215),(874,16175161461),(875,118211594018951),(876,1058466322848489614),(878,14430077081),(879,3383599),(880,9150666051479267893383),(881,114363102478471),(882,6510215200),(883,103375185313601849316196424),(884,1121520564580032626),(885,4464580496828504932390),(886,8855148803293056737310),(887,63779392733266),(888,1080983769819889776),(889,8121024568),(890,129207784546474),(891,113260302041103),(892,14027448465),(893,3547423),(894,114363101986887),(895,1080990366620844071),(896,1008924526245576761),(897,409871001766641678),(898,13893157006),(899,450396249506594822),(900,1540278906819895327),(901,1360145915297792014),(902,91282533294887394091450382),(903,7711662360793385787407),(904,136904365719666),(905,1099002568590942322),(906,1396182408629731366),(907,10551974489564368805902),(908,66524144861216),(909,927841589400092687),(910,132506923630800),(911,136355616497779),(912,20066369570),(913,3514721),(914,2892097),(915,12482723874),(916,222108462825515),(917,8633787858466026315806),(918,124256962101362),(919,1504245711217672223),(920,1040449725382910154),(921,1843400),(922,1843353),(923,1085496717980688557),(925,3481903),(926,13893189774),(927,66526963695648),(928,810742502202261534),(929,29319661111355401872654367),(930,136355281010803),(931,1292563332980850710),(932,23878351220444054044270614),(933,15100739608),(934,517972787932512298),(935,3221569574),(936,56628540211214),(937,1794248),(939,8523413693231168536710),(940,9150666053125447975027),(941,136904768422002),(942,119860593516682),(944,16174915760),(945,1771058585456223633425),(946,123705662570529),(947,112711351517323),(948,8634112156672665083962),(949,136904969724057),(951,1974448),(952,1040445877024571527),(953,175925618802705),(954,64987400504012844940984455),(956,1035947773277192231),(957,1058472919313989746),(958,1630433372470599739),(960,8338874179505261527154),(961,1058473471284396146),(962,3689646084756601200646),(963,450396248902615046),(964,1360145915297710094),(965,1117021357562339383),(966,120410952876146),(967,1121519463054450721),(968,1117021362931564587),(969,129207784399021),(970,16174948559),(971,30788406132753),(972,1612345298024710199),(974,8671005666816961405067),(975,1445686270402904086),(976,96723216208173269390852128),(977,14698528846),(978,132506923581610),(979,13651108582383788974135),(980,3689646082556168495127),(981,1998957),(982,5839044630),(983,136351656935481),(984,1085497268072218825),(985,1072086299601847625891736338446),(986,136901546975346),(987,124257364779122),(988,8634112154473641828406),(989,129207314825423),(990,16107307057),(991,1121520564311597170),(992,8338910223695174844530),(993,118211393192135),(994,36574286156372784414244886),(995,11142315362309506523184),(996,15101255884),(997,968389382498336903),(998,1671367),(999,118211594518678),(1000,16711950540),(1001,1035914782559559695),(1002,1540278906014588953),(1003,66528037232672),(1004,1085482420772519966),(1005,13577348635934797389872),(1006,1085497268072161425),(1007,932333094467453067),(1008,1058466322915647686),(1010,819734300642762767),(1011,14698561741),(1012,14698332214),(1013,118211392708743),(1014,86446239810705903323439126),(1015,13423067166),(1016,1121528813870252208),(1017,129208120082546),(1018,927828394858102817),(1019,1040449725517127830),(1020,129207784661197),(1021,129207784562893),(1022,767557281178026244116104527878),(1023,1657386792527863887),(1024,102266795638815),(1025,13208413754460270772294),(1026,1121523315976364201),(1027,1121525515335155826),(1028,1044962122311319758),(1029,25233924197),(1030,8671005660219488985293),(1031,100949475365906288218857546),(1033,136899801645086),(1034,8892393607397393236000),(1035,504460889471647778),(1036,13208386729564038815782),(1037,129207314800782),(1039,110025605532102609328504906),(1040,1360130521396756497),(1041,1638557),(1042,1666456664415027250),(1043,61579966644258),(1044,1072086300081512511404085870623),(1045,132506990485703),(1046,359),(1047,3579060206902842753046),(1048,6509813785),(1050,127558852591715),(1051,1085496717980950733),(1052,24227119138),(1053,16376537323),(1054,1630362445917470779),(1055,14698561611),(1056,1017933924591100018),(1057,9150670557277918281843),(1058,720663361822531719),(1059,127008761258150),(1060,981902925864427635),(1061,1085496717980942542),(1062,569518312461471699435135221875),(1063,1117025214511497424),(1065,16175161569),(1066,1121520566660677746),(1067,123160000446497),(1068,136904365981810),(1069,63228026216470),(1070,11142914413086481104910),(1071,14698479773),(1072,1040455773166624950),(1074,64684246675877802044678174),(1075,16711868620),(1076,1121523315976560841),(1077,16711778457),(1078,136904768413877),(1080,97318256050320),(1081,132505782575305),(1082,16175161576),(1083,1117005969499996217),(1085,747790745615525802462866235440),(1086,16711901399),(1087,931005871429635980159749652510),(1088,200118633341003),(1089,513468638348206114),(1090,1035945575999725770),(1091,16711901337),(1092,129206509461704),(1093,66528238559257),(1094,16712040629),(1095,136904835915995),(1096,1288072926284996630),(1097,1017931725836279922),(1098,1117025214511448278),(1099,57181517660198),(1100,9150666051479267508390),(1101,127006881923177),(1102,1058460275534192779),(1103,1121513968651141234),(1105,1058460275534569670),(1106,16175161548),(1107,1062978719843827884),(1108,136354475983053),(1109,1085481323139948679),(1110,1058460275534078091),(1111,1058460275534528710),(1112,202317723697232),(1113,1121530463137489065),(1114,5866767257255587995782),(1115,70730646787462470421659686),(1116,9150404814659709632569),(1117,8671005660219421343883),(1118,1855545175393804320),(1119,108203325485551235583762470),(1120,2040033),(1121,886435798775119776134854410298),(1122,16175136968),(1123,8043618144497229717562),(1124,132505849700559),(1125,9150593985088062685334),(1126,477436539975327778),(1127,14759061656808184365106),(1128,136351656902713),(1129,1085494517749588077),(1130,14942272563556993196038),(1131,111829881506892948957519927),(1132,517946396499173398),(1133,7637771781922016583734),(1134,13355924648408021327914),(1135,72542264476330953554747414),(1136,136905372311666),(1137,127007486214343),(1138,127008291545287),(1139,1040455773166624934),(1141,1008908581313396769),(1142,14698135582),(1144,490941842641739810),(1145,15034179680),(1147,343),(1148,12214599734),(1149,15101255837),(1150,8043748777478558138458),(1151,1040455772025569414),(1152,226505905537056),(1153,98967590600871),(1155,321),(1157,120410952876179),(1158,11437499272096421175334),(1160,1008919576832491553),(1162,1053941280395296874),(1164,1035941176207327271),(1165,9187564043226314096808),(1167,9187518998432672465041),(1168,1116994972370288697),(1169,1053944579600334891),(1172,981871590654828574),(1173,1035926881885814886),(1174,1117019163639873575),(1175,1085495067438088337),(1176,11437373169657520111647),(1177,1072086299601816092997629239310),(1179,1008926175781453855),(1180,1008919576832638991),(1181,2914801757321091604502),(1183,1117024661197946937),(1184,64986551913254707258335368),(1185,1035914785915191329),(1186,1523770),(1187,11143175551487534563366),(1189,113813010571345),(1190,1121530463808970936),(1191,129206509478058),(1193,1080977170870697999),(1195,1121528813870252205),(1196,14351864157160289329175),(1197,87971467567251),(1198,1396182411850997810),(1200,1540287703248683087),(1201,108816532174566936611143718),(1202,1941704),(1203,16174940336),(1204,93702893101279751723859999),(1206,16175169712),(1207,916111901088998416896095567906),(1209,130869983559464297683042338),(1210,1085494517279621265),(1211,936862535235256395),(1212,136905372819687),(1213,136905305702581),(1214,1085497268071800977),(1215,1072086299601847618195087835150),(1217,13208332681419566997559),(1219,14942272563556993196047),(1220,9187577550176100221080),(1221,85772108693537),(1224,129207784562888),(1227,8855473096552094556231),(1228,8486322015906839584791),(1229,3689740664197066539031),(1230,119859250954271),(1232,166030215610382),(1234,16711393433),(1235,123155772473377),(1237,1085494517749383337),(1238,16107659376),(1242,1693419987324903479),(1245,14942272563558670942214),(1248,9150620967646654177296),(1249,13208386729564038815799),(1250,1080992565912535083),(1251,927843788423381007),(1254,1080947480969617441),(1256,1080966172667240479),(1257,1058464123825250503),(1258,1080983764853022751),(1259,1080983769819512863),(1260,1117015862554853409),(1261,981897980947316767),(1263,1085496717980680364),(1264,9150666051479267893455),(1265,1058470170803527819),(1266,432),(1267,23623114784),(1268,1085481322938507406),(1269,131955221037153),(1271,15101018170),(1272,166033839439910),(1273,1085496716705767622),(1274,1080952431926517872),(1275,16107921520),(1276,55616380669045303061651592),(1277,131953878499359),(1278,123155906789409),(1279,1053965468711075873),(1280,1035914782559707169),(1282,203417369329699),(1283,1117025214175772872),(1285,1085496712611577990),(1286,9187564045975429071030),(1287,1008926173902356513),(1288,108203325485551235583762487),(1289,1117025214511497361),(1290,72846488553444473883279498),(1291,93700606493217119598936114),(1292,74962256293718157952106630),(1293,1053965467771551777),(1294,8855274888140710928435),(1296,1053965468308422689),(1298,130869909619354619324129297),(1300,8670987641972487307402),(1302,8855364983771751915550),(1303,1117025214511497416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567062,get4 s2567062 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567062 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75410583930de5 0x19bc1e986590cb6 0xedc2dd85210ab2 0x952105c58f03e6) (w 0x75410085bb830a 0x81c10487a68cb3 0x80c16d872e8cdf 0x28c13d42db840a)) (q (w 0x229233bc2070406 0x192c36dc23713e6 0x19de10586550cee 0x167c33b82db0c91) (w 0xdb403188a685b7 0xf6c105865505b6 0x19ba105c20b0caa 0x82e105839b8736))) (q (q (w 0x82e10582db0c65 0x1eea16dc0d50ba9 0xe6c319466f85ce 0x4dc41683868cef) (w 0x1ce632982030412 0xcb4327420b8416 0x82410187988eab 0x724070859e8ebf)) (q (w 0x82c32b81890302 0x1cd42cb40e183aa 0x175407c80f10c9e 0x1ac432d87d703e6) (w 0x157c28b83bb07a6 0x82c32b8209040a 0x145c3d583ba8b3f 0x167c377855f0836)))) (q (q (q (w 0x167e1038209040a 0x193419a81f30489 0x19743eb84ef064a 0x82c32b8207040a) (w 0x65c1a443258cb6 0x15a418783070b2e 0x11bc25d856109ca 0x7cc10586570baa)) (q (w 0x194a192c325060f 0x233422d4569900e 0x12d407084b68b2f 0x200c28584c308da) (w 0x195c1048203026e 0x1172070c1d50416 0x56c24b85f30ca2 0x106c21a420983c2))) (q (q (w 0xdb40e2819b082a 0x10da24bc4670a96 0x4cc3c184c38726 0x125e250854b092e) (w 0x15da2eac54b086d 0xfd4153806100d6 0x5540a885d50a56 0xfc3c188990726)) (q (w 0x125c0be817f0266 0x82c32b81890412 0x384329836d03aa 0x18607786550cb6) (w 0x1fca0a8c4370cb5 0x4cc4f881570dea 0x152c0a883930f06 0x80425d84bd0dbe))))) (q (q (q (q (w 0x384329836d00c2 0x624183865b03aa 0x167c32a820b0cae 0x4fc3bd4061864a) (w 0x546145809081c3 0x142426e86b50ea9 0x97c1b686530ebe 0x6f4102820302a2)) (q (w 0x163c32a820b0cae 0x184319839b00c2 0x556030867682a3 0x80c2b084e505ed) (w 0x5460a8864b040e 0x21820bec36d0d6d 0x1d7c2b4420586da 0x5540de85610a0a))) (q (q (w 0x826030858f0caa 0x80e103820305ed 0x1ce41b686e101f9 0x195410482030c96) (w 0x6f42c7815511ee 0x54432480610416 0x54619a85b680c3 0xb6a0aac0610a19)) (q (w 0x1934030861d03ea 0x1860aa863302a2 0x1dc20a8c8170de5 0xf4437a8277057a) (w 0xaec3c081bb03d6 0xc2cd814b0826 0x5041b68025000a 0x144c04841558ef6)))) (q (q (q (w 0x14012815505de 0x8d20aac44306da 0x7c40fa833b133a 0x2442b8415582aa) (w 0x5541b68535087a 0x80e11688888377 0x5540dd866b06ae 0x6ee16583fc82ab)) (q (w 0x1ff2103c7d31231 0x209a104c061096a 0x3ec3b9420b8312 0xc0c17384c881f7) (w 0x1411e80250a26 0x21dc1e6427786da 0x189c49942db8cd2 0x1240c081130382))) (q (q (w 0x157c39d89e506a6 0x1cd446842f780c2 0xc1c1678482860f 0xb6c32e8723079a) (w 0x1840238450860f 0xd5e0308958864b 0x190c1ab81f30bc9 0x1174192818303c6)) (q (w 0x24fc0e481c500e6 0x1a74307862d0dfe 0x158423382db060e 0x190a183c55f0e76) (w 0x104e0f1839b83e6 0x104c251801308a1 0x24fc0e480730d4a 0x119c50b845d0dfe)))))) (q (q (q (q (q (w 0x1ab4316869d0ac2 0xa7a209c0610c1e 0x72422e841312b2 0x1a7437f856108ce) (w 0x18449f862d0c1e 0x228c1b982ea8827 0x13c02986f90a4a 0x169c28982370dba)) (q (w 0x24c20587f713c2 0x18b42428351011a 0x722221c65d08d6 0x1ef422181790f52) (w 0x1a742b0871908ce 0x24fc356862d0c1e 0x3b2209c0610826 0x5e41044443820e))) (q (q (w 0x12144f280d7008a 0x261c07242098146 0x8f43bd449780c2 0x1212013c277004e) (w 0xd34349423d8146 0x1f8213bc2a7057a 0x1c2a1a6c81b09da 0x1e22254c6a90952)) (q (w 0x1842af873b0cfa 0x13b605787ce8993 0x25fa154c2a90dc9 0x18407780ed007e) (w 0x27d44ad85c68a13 0xdb407488fe8a1b 0x1ef425487510d4a 0x18b4004800500aa)))) (q (q (q (w 0x18ba074c03f0c86 0x74c07d41098212 0x3f416c882481f7 0x74c486452b8fee) (w 0x169c002852b0dfe 0x279425a819f0a1a 0x7d431685210a6e 0x72c04b83868a57)) (q (w 0x169c037819b0dfe 0xc0c10b86a50a1a 0x141c4f284b50c5a 0xbac3fb81f50abe) (w 0x108c35640978a56 0x25c20b841b1116 0x7d4316850d0b4e 0x72204bc52b05d6))) (q (q (w 0x105e0de81d30dfe 0x3ec07484430b09 0x5940f085a711be 0x18b423784bb0a1a) (w 0x171c04b867903ea 0x9b403d8214812f 0xaec07d836d0b0a 0x39c20b80eb11be)) (q (w 0x11bc4f284bb096a 0x2ec040807f0c5a 0x169c0048097011a 0x205a03dc9f70a1a) (w 0xbec28a84370432 0xce433c86ad02ca 0x11bc2a4860f11f6 0xdaa040c65d09d2))))) (q (q (q (q (w 0x171c0408693139a 0x169c0fa862d03a6 0xe6c03d86690a1a 0x20609b835a80f7) (w 0x207a04bc33b0b8d 0xbac04240bb84c2 0x39e0308706810b 0x2074c06108b1)) (q (w 0x184230400180c2 0x866030846281f7 0x1152136c06108a1 0x18446a439b80c2) (w 0xc060308300882f 0x19d2228c0610f0d 0x1843c2445580c2 0x69e03081a688b3))) (q (q (w 0x24ca230c0611375 0x1843d9446380c2 0x14ae03088288a1b 0xb5a29ac0611335) (w 0x18451242d780c2 0x18603081a48ad3 0x1bfc4f284b50391 0xb3426241a58c5a)) (q (w 0xd5401442cd8c26 0x15c606e83b08053 0x15de4f2846d1341 0x163e2b681870e19) (w 0x3d61f180f50695 0x13e214bc2970bb9 0x90a0ccc19904e2 0x13e40cc800311ca)))) (q (q (q (w 0x11f4480419984e2 0x9c61a68351054e 0x20821a5c1a10395 0x20b440c434d830e) (w 0xf7401d83de89f3 0x101421a403b8572 0x1aec45142b983aa 0xf7e180818087bb)) (q (w 0x3c434983130b4d 0x10162f285c701f2 0x110a2cfc8450a49 0x3e42e940ab8156) (w 0x1584233841c8b6f 0xfbe1f78402883b 0x18b213dc32304f5 0x13cc1674323943a))) (q (q (w 0x105e20b8490859f 0xfd22eac1911355 0xe6c05445f38a66 0x187604983528153) (w 0xaa317c4550921 0xe6c268463386da 0x192e119874e8c93 0x1b5c1848333134d)) (q (w 0x1402880590dba 0xbc617883028c9b 0xc0e2c081010d1d 0x304077864d01d9) (w 0x193e07780ec8c9b 0x11ea328c22910cd 0x212432680510656 0x14606080ef01da))))))) (q (q (q (q (q (q (w 0x1443e481ab0121 0x1814326836908f6 0x1934028836908f6 0x306500868e80a3) (w 0x1402983330dad 0x1b74077802f00ca 0x14418483e313fa 0x6ae2db863a800b)) (q (w 0x65c195c8fb0a01 0x1aec02880050667 0xd7c1978856800b 0xcbe05e890a80a3) (w 0x269c05988b501d9 0xcbc002833503ba 0xd7e126832d01de 0x27942d785c10a11))) (q (q (w 0x7d418b853f00de 0xda60ee80b3000a 0xda2280c6f90541 0x7744d380b304b6) (w 0x236404841dd81de 0x2cc01488fc84b7 0xda602a864e8053 0xa437c8341028d)) (q (w 0xd2014c35f06d2 0xd60328069029e 0x772034c50913c9 0x1b740c7414f867a) (w 0xd7c014814f0122 0x180c03780688053 0x7d418b80050d8a 0x774014868d0c02)))) (q (q (q (w 0x74c10f825a829f 0x23405980eb0186 0xc5c014863b029e 0xa61af80ef03ea) (w 0xbac1b983dd0db9 0xc0c3fb80fd046e 0x11ec00281bd0ea2 0x3b401f821101d7)) (q (w 0x142be81870c06 0x3bc23d80b30fbe 0x6143b787bc829f 0x111c076803f01d6) (w 0x1f7c0a781f5062e 0x11ec059800501de 0x14077805c81d7 0x208a02ec47b0166))) (q (q (w 0x2442682f10462 0x14075809100ba 0xa41af847b0166 0xcec4c5402983ba) (w 0xa6182802880bb 0x1062075c30d1045 0x3ac4fe414f815e 0xa419980290612)) (q (w 0x3ae19d83b08053 0xcc129803900c9 0x1f9c276885f07e6 0x1407782e70b16) (w 0x7761f189fd032e 0xfcc2b280870109 0x27f40cb8029000a 0xf42198090810b))))) (q (q (q (q (w 0x21400481dd000a 0x19635d8064807b 0x57401b800b0062 0x27f404283e30116) (w 0x87e0778029032e 0x1d9c04887c304d5 0x21410f803d0072 0xf8c0cb80ef03ba)) (q (w 0x2160da81ec807b 0xfcc0ae81b583e2 0x14077812f12b6 0xf44fe81970052) (w 0xa404581b482bb 0x27f4004803d01de 0xdc032403d832e 0x22c0058031007a))) (q (q (w 0xf8c4fe819701de 0x5342d4400b82ba 0x22c00680311282 0x14077800b07e6) (w 0x5741f189fd032e 0x14066832a800b 0x2c39a874a8017 0x1601481f3000a)) (q (w 0xf62005c30f1171 0x1e942aa820b02b2 0x47409081890a4a 0x1642006c5f70222) (w 0x35c0d4800b8016 0x49409485ed000a 0x95c42f4029824e 0x14942ff82cb07fe)))) (q (q (q (w 0xa40c28189001a 0x17c400285f70552 0x74c005400d83ea 0x1d840a3400b8bda) (w 0xf3406b8525030a 0x4a409281270016 0x7d40028603001a 0x112c2d3400b83e6)) (q (w 0x1418787010b32 0x41c155800a801b 0xffc12b89648017 0x1ea014c2cb0376) (w 0x5a40c280290312 0x2794236875d0a76 0xcbc0fa841906e2 0x2f42218055007e))) (q (q (w 0x1f408380da8053 0x6441a340378016 0x232c16587f107d2 0x41c06d80870112) (w 0x112c2cc403d817a 0x12ec1e683490e02 0x36c043833f08de 0xa401b803d00f6)) (q (w 0x41c0f981f5000a 0x2c05e844300aa 0x1aec06c80348017 0x2cc0268003020e) (w 0x1d3a001c00b0d8a 0x118c4f2400b8602 0x211450d40298312 0xd544ff80ef1442)))))) (q (q (q (q (q (w 0x18ac0fd8694806b 0x2340f9864103ea 0x27fc50d85c50d8a 0x43c01a855506aa) (w 0xd545108a1b0b8a 0xde05b87ca806b 0xf637284b10de5 0x6b2026c19f12dd)) (q (w 0x205200bc015002e 0xdb44254065854e 0x139415c82f880fb 0x1982043c54b08ce) (w 0x6143f8408986d6 0x3540d5408b854e 0x1a0c4cc885a817b 0x454089818281b3))) (q (q (w 0x1ab4156835881b7 0x1e2c315410f8cda 0x69a088c43b01ae 0x202c350411d83ca) (w 0x10ac0968192824b 0x1c7c12a883b12fa 0x6c381412787b6 0x190424a826101ce)) (q (w 0xa2c1fe81b307a6 0x61415381298c7a 0x18f432384630e7e 0x1fb406a893701a6) (w 0x36c32e846b0516 0x2f44f2846d0092 0x6422840bd81ba 0x99400d872e8033)))) (q (q (q (w 0x51e24884cf01f6 0x1fb406880190f12 0x19fc50786390552 0x12406d80bd0d02) (w 0x279423584dd08da 0x6614580dd0cba 0x15d40c282d30251 0xd4c16b846301a6)) (q (w 0x27942f7863d0092 0x1cd414c40bd8032 0x3ac06a80bc8253 0x259a05ec01901ba) (w 0x5362bd818505a6 0x16f407883130b39 0xb5c0a6846282bb 0x279434085fd0092))) (q (q (w 0x6600c80bd02ba 0x2f606e815d141d 0x18ea0a6c01913b5 0x5a606a815d86d6) (w 0x18ea0d9c7350b29 0x140c2ca873513ce 0xb5c3918575058e 0x17bc31e865d08de)) (q (w 0x21cc41141b58c8e 0x5360da814c83bb 0x184208dc11b11cd 0x3540a641b589d6) (w 0x1ec41c488ae829b 0x7963ca83db0e3a 0xa8c099803f0f11 0xdac33f420b8722))))) (q (q (q (q (w 0xb1c281859d0e6a 0x17f423782d70af6 0x53432f868b0d02 0xc4c2dc414d8032) (w 0x87e06e87f51222 0x6410f8311126d 0x117200cc14d01f2 0x112c33f414d86ae)) (q (w 0x6423b865f0d0e 0x8c419d899c8463 0x8de15b84308463 0x94e1e687351241) (w 0x1a2c34387d70c45 0x96e07c893684af 0x2742132c03f0a25 0x5a600c816904a6))) (q (q (w 0x94e1bb837907e1 0xa820b4c0d502d1 0xfc15382a30406 0x1a2c0c485770e7e) (w 0x56409d42038d0e 0x2794236818904d7 0x80c155c6850533 0x17f411881bd06fa)) (q (w 0x5a434386390d02 0x80e0b4854d0032 0x95a118c7d70c85 0x6600c820302d2) (w 0x3c406e81b30355 0x283a0b4c0d50032 0x3c406e81690a36 0x3dc2ba40198032)))) (q (q (q (w 0x51a07bc6350c76 0x121432e84dd01a2 0xaa44f2846d01b6 0x61c2be85790afe) (w 0x37407b86f70aee 0x3de00c83b70642 0x3dc1ed87dd0ea5 0x3ec24d40f78032)) (q (w 0x5a60088450828f 0x3dc22589f70031 0xa20d5c0190f46 0x1a4c34686010092) (w 0x3de07b81ab0cc2 0x9bc1ed88c91429 0x6ae07b80190332 0x80e014803f0e79))) (q (q (w 0x1ab430b86a104de 0x95e0d580f70032 0xa439f803f0d79 0xaa631e85ef0c86) (w 0x1cfc2bb82a702c1 0x9bc15489f70312 0x6407b81ab04ae 0x1a34101869282c3)) (q (w 0x9bc0d581610c02 0x9c207bc01901ee 0x3da0b0c03f05b2 0x6207bc019065a) (w 0x6ae07b80dd10ae 0x80e11682c10539 0x6406e80510355 0x279c2df401981ee)))))))) (q (q (q (q (q (q (q (w 0x118a028c46f09e6 0x27c430740f78c5e 0x23416641ab8226 0x1fa417381d50fee) (w 0x9c641f843a84af 0x17bc32189c70051 0x9aa14ec0dd0c7a 0x9ae35186990c0e)) (q (w 0xaa635287d70c51 0x172a15cc3010991 0x220421d42c18676 0x151421081e3077a) (w 0x158429c84650a46 0xc4c2d142cd86ca 0x19cc1fa42d38b86 0xbc61ca81f90fb6))) (q (q (w 0x24da184c33b0b85 0xc364ce836b0676 0x23ca190c7950545 0xb4c347432b865a) (w 0xc341b5832a85a7 0xa5407184e0861b 0x1e540b34295855a 0x1c7412783b282cf)) (q (w 0x4a4349424f87b6 0xa6c50341298c5a 0x213a15dc2bb023e 0x274c15142d585aa) (w 0x96c186432f8542 0xcce07881b284b7 0x3c419980d50a35 0xcaa12dc30d04b6)))) (q (q (q (w 0x96e186825b01f2 0x17541a3886d1235 0xc3616583a112ae 0x7da195c0cf1189) (w 0x118a0e7c40f039e 0xc02199c46d01b6 0x22cc1a3433f81a2 0x76e0ed842311c2)) (q (w 0x1e944ef816d04a9 0x7443da85b882db 0xdcc1864347879a 0x240a186c3a110ea) (w 0x48408d413f827e 0x144c2f384fa8237 0xb9c3fb808d13ce 0x4cc44d86f286ab))) (q (q (w 0xda6137808e86bf 0xe261d183af0c65 0x2be05780b70235 0x217a08dc8a90fe5) (w 0x106c16e43918c8a 0xd601a869085bb 0x5521c4c36d0711 0x5843dd4155865a)) (q (w 0x192411241619036 0x89605180a10136 0x72c02281a101cd 0xf662b08467090a) (w 0x69e0e58045034d 0x6841f7822301cd 0x4dc0e588b707bb 0x186c31f85ef0c7a))))) (q (q (q (q (w 0xfa62b084670c82 0x1ca20d3c137034d 0x28407184a301f6 0x1fec36e43fd8136) (w 0x12d40d380e4881f 0xe6c23944198df6 0x1c4009839b8096 0xf6c41587e08857)) (q (w 0x1892218c8c90ea6 0x1b54204443386d6 0xc2c27a444386c6 0x1c4404188588617) (w 0x103416c82708107 0x1bca138c5610a72 0xb663ea835b06fe 0x4621bfc9970f31))) (q (q (w 0xf4c1e74119814a 0x111e0908a18879f 0x159a1c0c0050701 0x20a00fc06b003e) (w 0x15c45d43298652 0x46608c898288e7 0x1ac223bc4870921 0xdb223dc83d07a6)) (q (w 0xd7a243c36311ae 0x27c228435f842e 0xabc22285e4892b 0x96c2f485e1037a) (w 0x154439183588937 0x19621acc395086e 0x7432c44b1920e 0x17a424d846f0976)))) (q (q (q (w 0xdc435b449b84b6 0xaa425a895c8993 0x25140cf81bd13ca 0x18fc22286428553) (w 0x13860898508899f 0x23404f8715080e 0x158426284b50a72 0xe0400281d513ca)) (q (w 0x75415484cf033e 0x632154c49b0992 0x11c41e5804b07a6 0x72c22e801302ae) (w 0x62409b875108b6 0x11bc293819f0516 0x1a9c4f284b508da 0x1a5c30b86a10d5a))) (q (q (w 0xdc412d82a90c8e 0x13260ea84ce8553 0x1a2275c1bd060d 0xe0404f81370d32) (w 0x754262808d09d6 0x279425a87150226 0xaa424d84c9033e 0x11bc279810e80d3)) (q (w 0x210c15480690d2e 0x133c323406986e2 0x12f2087c1bd0bf2 0x17e425b82a989b2) (w 0x4dc3238395037a 0xa8c15383f48993 0x1bac2a7821708d2 0x132408089b508ae)))))) (q (q (q (q (q (w 0x17e41ca81370312 0x18ec31f86430c8e 0xa2c034825b037a 0x1b609b806c87eb) (w 0x1a4a22bc1d50de5 0x1b9a264c36b0fae 0x1504268841f05e6 0x181c179c1230912)) (q (w 0x107e1bb84450732 0x107c03d859f0b09 0x1974379861309d2 0xe0408080ef0516) (w 0x11cc0ea80ff0186 0x1b43494489800a 0x1224300868d0d1e 0x1a424d83b70992))) (q (q (w 0x1acc0c6804a80db 0x72c238851f0026 0x12d40f1845d0916 0x1d443a78527117a) (w 0x96c0c4846f13ca 0x1ab435086170516 0x2ac42285468913 0x3fc23980550186)) (q (w 0x3bc00289d90b96 0x1a5c353892d0912 0x126c0de83f500da 0xfd61a2841e80db) (w 0x19a40d2819d0231 0x14141fa86a50dfe 0x1bcc30984e9096a 0x43c32e89e50ac2)))) (q (q (q (w 0x13241c081d5037a 0x43e1db806900da 0x1984363821d0dd5 0x43c34786930466) (w 0x6f4264838103aa 0x67430a410f80da 0x27942b084b50a0a 0x13ac1c083c5008e)) (q (w 0x1a9c49682ad0312 0x191c34b866d0d5a 0xedc0de806d021e 0x194120406980d2) (w 0x1b650982d480cb 0x28ba087c4b100d1 0xe4c38e8119857e 0x1a9c2b085050706))) (q (q (w 0x6f4087892d00da 0x43e034816d06c6 0x1c74120c2a70b0d 0xa8a156c6f30726) (w 0x1444a424f849e 0x171a034c069021e 0x1964087c33b0fae 0xafe034846f0976)) (q (w 0x20439a84450b4d 0xafc1c089e5096a 0x1a4184806903aa 0x166215fc06910a6) (w 0x13a44f284b505b2 0xb0403442d58cba 0x21f40484069857e 0xa1e143880c857f))))) (q (q (q (q (w 0x45416cc0a508a1 0x4dc22d81cb033a 0xf160de81f68613 0x107e2f785970c7d) (w 0x67c184860712dd 0x12d42368189083e 0xc262b0853913ca 0x1bfc292819d02d1)) (q (w 0xc24307807b0c86 0x219c2058473080e 0x6f41b886b70ff6 0x279425a842d076e) (w 0x5a603485610a72 0xf340e887b5095d 0x164292441f8846 0x1ec13b889d065e))) (q (q (w 0x227a13bc66f083e 0x1c12222c3cd03a2 0x1e6402c8489842e 0x111403d86a50a4a) (w 0xd8c13b8473050e 0x6f41e281690522 0x1584282846f09e6 0xdd4204405980d2)) (q (w 0x6f4006407b86f6 0x1a641c28662801b 0x34205830906ee 0x10b40de8349079a) (w 0x1584282846f0976 0x674052826c801b 0x169c0b4c30f0816 0x24340e5845d03a6)))) (q (q (q (w 0x1a7432186ff0646 0x12d40de800d0c1e 0xf84358400d93ca 0x1a921bac44504ef) (w 0x102c1ba837f86fe 0x341488363057e 0x14141db81bd00b2 0x51a006c0690ac2)) (q (w 0x4c08a815b00e6 0x116c48681c50392 0x13202cc1370ea2 0x62402c863f0c0e) (w 0x11b41db804d83f6 0x14e420389e5096a 0x1adc00680050ac2 0x51e034842d06e2))) (q (q (w 0x72c0ff842b0a19 0x374080890d033a 0x183c32186ff0646 0x101c0a384050d26) (w 0x12d40de83710d6e 0x142b0853913ca 0x51e145800d0702 0x21ac0e880990185)) (q (w 0x225a04cc3810eb6 0x21ac0614323826e 0xe4c191868f01fe 0xa4414383630132) (w 0x1403481bd028e 0x62402c40c3801a 0x1ffc1e7880e80b3 0x72a07fc63b0c6a))))))) (q (q (q (q (q (q (w 0x67c0ce807b05b2 0x116c08a815701fe 0x3fe0c48371026e 0xedc07f86990099) (w 0x3fe1c08069085a 0x190c37f81fb1219 0x11bc29381bd01fe 0x13744f284b508da)) (q (w 0x342b085390cba 0x4041cd40ff8186 0x17d411180dd033a 0x1d4448886350cc2) (w 0x12d409b89830f32 0xe042b0850513ca 0x1a3c3c785c281bb 0xa441b1818901ba))) (q (q (w 0xd8c1bf8069037a 0xe0406180ff0522 0x6f42b08505001a 0x3603488c100d2) (w 0x1360cf807b0099 0x1422061c30f0815 0x3761c0808d013e 0x229207fc3390761)) (q (w 0xec45241478ff6 0xa1e214883a8077 0x5b216cc32508b9 0x1ac2191c00d06e2) (w 0x1a4006837f87b6 0x260c31a400d8646 0x1c9403240698c7e 0x14d41c040658cb2)))) (q (q (q (w 0x177c1e6819f098a 0x13342f285d30b9a 0x191a191c1bd0bd2 0xdac34942318462) (w 0xb861708560870b 0x13241e7c6170d42 0x67c006837d076e 0x67c1e7810f0462)) (q (w 0x341be83b70462 0x243403d84e0821f 0x12d429c808d013e 0xe044f28561098a) (w 0xc8c4a28231833e 0x754087800d0032 0x10ae0fd8230879f 0xc8c08783cf0c8e))) (q (q (w 0x5b200cc00d0032 0x67c2b085390886 0x12c409385ca821f 0xf3e16384e28647) (w 0x191c2fc82ad0c75 0x29409a81ca8887 0x64087844288e7 0x6600c8853037a)) (q (w 0x2c417d821711fd 0x183c0a840b1811a 0x1bca087c1d5079a 0x43c34986e50492) (w 0xdf4087c1d5079a 0x3400c836d02da 0x22f41eb839c82a3 0x1a8430b846f0a4e))))) (q (q (q (q (w 0x54434b86ad0312 0xdb40b6837d076e 0x340aa800d0032 0x1408d41518032) (w 0x3400c81510237 0x6600c800d02aa 0x16520a8c88f0055 0x6241f8415590d6)) (q (w 0x21ac0b2885a8493 0xac1c982490d0e 0xf5e2378527037a 0xea41c5c7cd0715) (w 0xea41e983d68753 0x8521ebc8a707c2 0xf440158283074e 0xb82095c12f0256))) (q (q (w 0x18ec300868d033e 0x10b41be83b706d6 0x542141c019001a 0xe020a8c7f90752) (w 0x4ac00c800d07ae 0x3400c81bd02a2 0x21ac0c7412b8506 0x64141833102a3)) (q (w 0x16d424385bc85c3 0x5421d3c381001a 0x14e417083a7067a 0xa0c00c812b0ac2) (w 0x2304006801912f2 0x28a410a412b8032 0x201c00c40098012 0x3609581bd001a)))) (q (q (q (w 0x233a00cc5430841 0x5c07381230342 0x4dc1ca885d13e2 0x1da446186410c86) (w 0x6f42f7863d0c7e 0x14e428289e508da 0x30a091c00d0ac2 0x6f435485a50612)) (q (w 0x48c29c819f00f6 0x1aac216800d0ac2 0x12ec35487d70692 0x2432095c00d08de) (w 0x54609b87c703f2 0x4d423083350ef1 0x1a942e189f10922 0x4ac0ac81ab02a2))) (q (q (w 0x6f4091819f00f6 0x14e44f284b508da 0x39c4f841238ac2 0xfa409b80a5013e) (w 0x6f431e863f0c86 0x4ae00689e508da 0x1a8c02681d500b1 0x279425a846d0d52)) (q (w 0x4ac00685610a72 0x2662026c1230702 0x54420e81ab01ba 0x67c03d804d02b2) (w 0x6f409183810256 0x14e44f284b508da 0x984162404d8ac2 0x48e434882281bb)))))) (q (q (q (q (q (w 0x18ea095c1150355 0x12dc2fc836b062a 0x165423784bb0c86 0x12ec0de86430692) (w 0x6243d041ab88de 0x2c420542618d52 0x41416d88e701da 0x1ebc1678133007e)) (q (w 0x27c438584270906 0x11bc25d8189096e 0x2794236865d09d2 0x1ab2058c159037a) (w 0x984058810f821e 0x12ec1be8373037a 0x1ec4b740b188de 0x4ac2b08539033e))) (q (q (w 0x10fa141c9e508da 0xf4c136807905ba 0x27c422e839d026a 0x1ec23785270312) (w 0x11b409585610a72 0xb160cf815913ca 0x1a1a091c3730245 0xc205833501ba)) (q (w 0x48c334834d0b0a 0xa0c0ac82c50b8e 0xdf40de80b1085a 0x197427789e508da) (w 0x25c3eb82c48163 0x12ec0de826101bb 0x374141412388de 0xdf40588123085a)))) (q (q (q (w 0x6ac1e2800d009a 0x11b40958726809b 0x125420e40b193ca 0x11cc2b0853900f6) (w 0xe044f284b5033e 0x2794236812b0162 0x6f4194404d809a 0x13da058c04d001a)) (q (w 0x218206ec6b107a6 0xee414941238b9e 0xd3411080430562 0x123422b86aa8087) (w 0x6ac0c4887a8357 0x344f2846d0fae 0xfd430941ab870a 0x192c43d89b503aa))) (q (q (w 0x152402681bd0312 0x13a44f2846d08de 0x25140ac83810cba 0x88600681ab006a) (w 0x88435281fd0f8d 0x279423681ab006a 0x23c20d5c00d128a 0x4d4098811108c2)) (q (w 0x27c41ce849109fe 0x1a5c3c88465059e 0x4ac0c487d70d42 0x11bc4f2852708da) (w 0x2514026800d037a 0xdf408781ab06fa 0x154146410f8356 0x88604f83248223))))) (q (q (q (q (w 0x494309839905e5 0x13a42378549136a 0x23c2092c1d50cba 0xe6411383d5098e) (w 0x4c421b883d0782 0x1a3423284ff09a6 0x19742748549024a 0x27c409a85210ab2)) (q (w 0x7544f2846d02b2 0x156c081412588de 0xd14346847708b2 0x27c409a81250086) (w 0x149c1c0837d0256 0x13744f2846d08de 0x10e01a81590cba 0xcd402588dd0d15))) (q (q (w 0x117427f84710262 0x40e30b86a108ca 0x27c4080870b026a 0x10c2e586970312) (w 0x1484236855902b2 0xdf412d894513ca 0x43c01a804d0356 0x8842624043801a)) (q (w 0x11c092c45908ba 0x44433481fd0952 0x24fc2f281010b0a 0x183c34e86930b8e) (w 0x3408783810086 0x6f40d5825b128a 0x43e11484448087 0x1564087847b0d51)))) (q (q (q (w 0x25140fb81230a42 0xdbc1b1804d037a 0x44600680430162 0x74406e87b50b7d) (w 0x27aa06ec3cd068e 0x19a446e8687066a 0x3743548693138a 0x13408885210ab2)) (q (w 0x3402180b106c6 0x14842ac847a81bb 0x2c41b180dd006a 0x2514026800d0086) (w 0x1361af87d48087 0x25a058c2bd04f1 0x6f439a88d1079a 0x230402140dd8086))) (q (q (w 0xfac03540dd81ba 0x1c2c309803f0836 0xc742e585c504b2 0x1cd419d82c911a2) (w 0x11b400280ef037a 0x172088c18913ca 0x10c4a281110e6a 0x10c460800d01ba)) (q (w 0xe32021c043012e 0x7c271405d8efa 0x77200fc92f058e 0xf431d4097866a) (w 0x1174038826c81bb 0x243403d8113026a 0x12d406e819f038e 0x6142b0853913ca))))))))) (q (q (q (q (q (q (q (q (w 0x1c60ea80430e32 0x41c00fc055003d 0xf141b5857d0006 0x61402181d50b62) (w 0x97c04840dd8e32 0x6741924091837a 0x8cc330845d0f12 0xdac300868d0d22)) (q (w 0xdbc06e80910816 0x12d4236800d037a 0x1c6038815d13ca 0x160c12588351079) (w 0xf4c1d1897507fe 0x574038896d1046 0x14842ac85b1001a 0x7540218719030a))) (q (q (w 0xb64336405180a2 0x41c205801f033a 0x24b430b86a10006 0x61c2c48185037a) (w 0x24b43c485cb0007 0x191c1e281bd10f6 0x279425a846d0d56 0x1c6021800d00a2)) (q (w 0x614048c9751045 0x16c406b858901bb 0x208c09980ce8223 0x33e08881f90e9e) (w 0x1c2c3a780150205 0x1443c880ce8207 0x172c0388043001a 0x85c1e7405180a2)))) (q (q (q (w 0x4043cc80690aea 0x8c431d863f0ed2 0x1a600683810086 0x18fc09b849f0e29) (w 0x12d40ea85ef0c7a 0x1724278407193ca 0x208c0558251045e 0x168c01f82c709c6)) (q (w 0x1f1c38581a90606 0x3bc0de81fd0c96 0x1c40ac89e508da 0x7542b0850500d2) (w 0x14401a8043078a 0x5409240ab801a 0x181c34c8665019f 0x7f43e3870b0e9e))) (q (q (w 0x279423681d50702 0x170a088c03502b2 0x2ac091c1fd0f8e 0x141403480710222) (w 0xf144f2856108da 0x7540068051006a 0x8fc1d7802a80d3 0x234422810911fe)) (q (w 0x340de8373010e 0x25c02140718086 0x2ae46383ba810f 0x2aa084c0910085) (w 0xac19a83d306c6 0x4243048191051e 0xe4c03880870c6a 0x16d408089b50aea))))) (q (q (q (q (w 0xf140de863b11d6 0xd41c0800501de 0x156423785490ac2 0x1a400680430a42) (w 0x174310402b80a2 0x1d3c41181330746 0x564290855903fa 0x130c1fc405d806a)) (q (w 0xa8412e83bf07a6 0x11bc2a482c700aa 0x33a038c5210ab2 0x1c2c3a785c10b5e) (w 0x269c03885b903fa 0x1a4015815900ba 0xd41c083c503aa 0x14402189e508da))) (q (q (w 0xc3c4402b801a 0x11b40de887b125a 0x191c02189e5096a 0x2440c281028007) (w 0x404001837d0856 0x1a5c3c889d90b96 0x11b42ac802b0c8e 0x14401a89e50a42)) (q (w 0xf14021825b001a 0x204182840a8007 0xc0de863f0366 0xb5402384588057) (w 0x7c25187150816 0x4dc182810d0e6a 0x170c2e0856b02b2 0xf14015833b0b8a)))) (q (q (q (w 0x279425a81d50b62 0x340018719030a 0x6142538043037a 0x7e02180030e32) (w 0x7e00f82c10005 0xae4f284b50055 0xac19d81230b89 0xc4f2846d003e)) (q (w 0xd84469402b801a 0xcec2e2883d0e66 0x1bcc1c9880906c6 0x14842ac802b0622) (w 0x7c4f78005001a 0xb040ea80430006 0x219c44f40038006 0x1c4404181b90452))) (q (q (w 0xae41c839e803f 0xf9443588670849 0x11e1d08a0d076a 0x146372808b01ad) (w 0x1a0a02ec619057d 0x1244034c461066a 0x44c09b81350b86 0x1ec4f284b5121a)) (q (w 0x25142b08539033e 0x16940b4845c80e3 0x4dc0a881cb0c16 0x279425a846d037a) (w 0x158429c819f00f6 0x54034408183a6 0x170c248870b0e9e 0x1a8c303815903f2)))))) (q (q (q (q (q (w 0x67c03d80710102 0x14e44f2846d001a 0x7c00189450ac2 0xc00681bd06de) (w 0x16fc06e857c802b 0x7442d8805101ae 0xe8402383730eb6 0x10c00681bd002a)) (q (w 0xdcc023401f8006 0x10c001800d037a 0x24c4099832a801b 0x102c1d0875b03a2) (w 0xa02ec1bd00ba 0x5200fc01f1182 0x84c462400d801a 0x1a43e8809880d3))) (q (q (w 0x7c00a83a1001a 0xd6a001c0430006 0x279425a81d7009a 0x1d4a006c65d09d2) (w 0x174200ac37310d2 0x139a00fc0031002 0x2e42ee40438006 0x149c178404d82e2)) (q (w 0x18a4034c46f079a 0xc5c316863100e3 0xedc00185eb0c4e 0x177c03485e08103) (w 0x96c2f285e90b9a 0x1a604083b703ea 0x1362f480eb0099 0x204034808384b6)))) (q (q (q (w 0x12a034c08103ea 0x1c2c23a8625046e 0x234423684910e6a 0x1d3c23789e50272) (w 0x18a43158189079a 0xc5c31689230c62 0xc30d85eb0c4e 0x12e034825b0516)) (q (w 0x2d43ba82390059 0x177405686ed005e 0x4cc385833b007e 0x7643a7846d0b5a) (w 0xf340ac89e50a5a 0x174c2f185e10312 0x1a412d85e50bd2 0xbe02581f50096))) (q (q (w 0x12c01781f50099 0x140c2c6402f84b6 0x11bc12d85e90626 0x12e12d82c30b5a) (w 0x177437282a7049d 0x13612d802f0096 0xf6c1b881cf087d 0x15b42d881d102da)) (q (w 0x13401080530046 0xbc02585dd0172 0x96c00185d10bd2 0xefc1e983b28043) (w 0xa9c011c6e304ba 0x14842ac829b0dca 0xbc02585dd0172 0x56400185d10bd2))))) (q (q (q (q (w 0x96c2e980210bc6 0xfc029858e809b 0x177405c8021009a 0x17a44f2846d0096) (w 0xbc12d80030ba2 0x15cc46885b08043 0xc0768107020a 0x102a026c0030b66)) (q (w 0x85c2c982fb0166 0x1cfc15382a30a06 0x1974274846f0c62 0xbc02688f9011a) (w 0xf7a026c0030042 0x15cc2f6818700de 0x13401f805500ae 0x189c01089e508da))) (q (q (w 0x28ba026c0030c52 0xb0c11940559156 0x15cc0c3874f0dca 0x18ac01182a7058e) (w 0x156445580551246 0xbc0018521009a 0x8601081f50042 0xc0108083062d)) (q (w 0xc010831703ea 0x86c13f86b28043 0xd9c204842f0492 0x11940f184ff0a46) (w 0x149c23685390276 0xf3423789e50ac2 0x7940b640238312 0xedc11a80230bca)))) (q (q (q (w 0xc1be85cd0bbe 0x96c01085e90ba6 0x6244b989e48047 0x17341be85e5005f) (w 0x1362f181590bbe 0x1341b5804b0bb9 0x174c00180210046 0x423c402384b6)) (q (w 0x32c00d804b814e 0x1bc1c885db10b6 0x33412088ad09ae 0x27f40b883e30bba) (w 0xe042e685e9032e 0x19742748021046a 0x96c00185d10046 0x8a026c02301d6))) (q (q (w 0xa9c10d4055803a 0x4f4018839300d6 0x140202bc899071a 0x15c1b1843b04ba) (w 0x624077819707c6 0x17944f8803f0266 0x3ac4f2846d02b2 0x842f281890e1a)) (q (w 0x178c4f2846d0ba6 0xc2e88023009a 0x85c105402184b6 0x82011c3730196) (w 0x86010831100aa 0x25ba026c0030865 0x7d4026405583c6 0x7d40218021009b))))))) (q (q (q (q (q (q (w 0xc01082110042 0x1b3c07981548043 0xb5c0148575007e 0x18f432185d30c76) (w 0x18ba02bc0210bde 0x17fc014806980de 0x11b409580d50d0e 0x79c005406b93ca)) (q (w 0x178426b818900de 0x14dc203806b0bca 0x1fec433879d0a42 0x1adc010801f012a) (w 0x107a005c05706e2 0x15e01083750cde 0xe12035c3c31109 0x16a005c00b00ae))) (q (q (w 0x9bc3a986d90406 0x247c36640578332 0x219c1858269129e 0x206071885a80b7) (w 0x190c2e986390052 0xba041c5ef0c7a 0x11b4203812b00aa 0xc29089e50a6e)) (q (w 0x15c1be83b7085a 0x8400f809500b6 0x16c31b80830de2 0x8400f809500ae) (w 0x47c3e0402f8016 0xf44134827310ce 0x201443487bf0012 0x2c017836d02fa)))) (q (q (q (w 0x2304010801f012a 0x269401040098042 0xbe4fe800b832e 0x8400480ff0012) (w 0x115403080188013 0xa429b8019808a 0x1da42f8806f0a42 0x10b400185ef0c7a)) (q (w 0x8404a89f70012 0x1f3202ac199003e 0x1be428082a304ce 0x15fc03782b880c3) (w 0x9ac0308583001e 0x11b401f80410256 0x62400189e50aee 0x7c0cc809513ee))) (q (q (w 0x23b402a80210012 0x14dc0698018801f 0x1da431c85210052 0x17bc31e86430ba6) (w 0x24010842d0006 0x149c129862e80ab 0x275c0c4857708de 0x2794236812b01a2)) (q (w 0xc02030c00f00aa 0x148429b84650346 0x178c0c481590e9e 0x177c2f285e10e56) (w 0x10b402a80610b9a 0x3e00780090042 0x6240ac833f0e9d 0x15542f884f10972))))) (q (q (q (q (w 0x2540cc884113ee 0x275a02ac36f0042 0x7c0108055083e 0x107a02ac00f0012) (w 0x1c440d7811f0332 0xdbc00780550bca 0x24010801f012a 0x1d4c0408638801f)) (q (w 0xa401f830b0c6e 0x11b4095863d0c86 0x841b9886913ca 0x5600a802080ab) (w 0x62412980d50555 0x11bc293837d0006 0x4ac02a801513aa 0x43a00ac9e508da))) (q (q (w 0xa402ac03f0616 0x11b4095863d0c86 0x15da030c02113ca 0x27ec010818900aa) (w 0x24007801500c2 0x6bc17683c8802b 0x48408f841480ab 0x108c04a819900aa)) (q (w 0xa8c1a088e280ab 0xa642f140618df2 0x174c2e685df0bca 0xc007837d002a) (w 0x2304010400f8012 0x15442a400f801e 0xfca00ac00506de 0x3c0cb80ef12b6)))) (q (q (q (w 0x20600f8021012a 0xf8c040804f00c1 0x2c2b8404f801e 0x842b88339001e) (w 0x974229400b801e 0x7c04a80c10e9a 0xfc2e985e302b2 0x144f2846d0e1a)) (q (w 0x6240048021001e 0x283a030c00b0bca 0x86c3a982a70046 0x184434838d0726) (w 0x1d3c274846d0266 0x841b9865d13ca 0x17940c4800f0702 0x174c00485e302b2))) (q (q (w 0x13c00a400b8016 0x8400f89fd0016 0x3c07f8009001e 0xdc40a380098042) (w 0x3e1b586908017 0x1a3430082cd0d1d 0x14842ac800f06d6 0x2400583ed085a)) (q (w 0xe2a005c15d0042 0xe84218833106e6 0x5633888a4801f 0xe8400788731189) (w 0x8e01f8332801f 0x84004800f0015 0x3e01d80088017 0x216426587950369)))))) (q (q (q (q (q (w 0x25402a800f06de 0x2c0048021003e 0x3c0ed801e801f 0xc4400580210012) (w 0x3fc01780098012 0xcda004c0210012 0x24005c1f50006 0x3e099874e8013)) (q (w 0x175c2f2844b0bb9 0x2e005800904b6 0x10c005401f865a 0x2414e85d28043) (w 0xf3439a81d8805f 0xee005825b0bca 0xbc005833902e5 0x840fa801f0076))) (q (q (w 0x2451685868017 0x7e12d85e90bba 0x7c39a87650015 0xc005831703ea) (w 0x65c4d289fc803f 0x7c07f801f0016 0xc108401f8016 0x2e005801f0043)) (q (w 0xcec00fc36b0bb9 0xbe12d85ad04b6 0x13a44b080750095 0xe04001865d0a2a) (w 0x17a42ee80b90022 0x175c2e680030ba2 0x96c2f0802f0012 0xbc21c8735019a)))) (q (q (q (w 0x56400787568077 0x1400489ff06e6 0x3c0a0838c801f 0x1bcc156839306e6) (w 0x174c00581fd03f6 0x17a42ee80030ba2 0x7f409d400f84b6 0x2fc0ac89e508da)) (q (w 0x17342e98003001e 0x1cd412d837d0bbe 0xbc21c803b005e 0x5b416685e28007) (w 0x174c216800b07da 0x15642f085df0b9a 0x2415f83710a42 0x24a2007c00304b6))) (q (q (w 0xf9c1d5816b0ea6 0x174c001800b07ee 0x17842eb83430ada 0x3c2af84db0c6e) (w 0x96c409800904b6 0x1f644ab40098006 0x24005800f87ee 0x134001c25b0006)) (q (w 0x10c0fa80028013 0x8400140098012 0x260f080038012 0xa005c15f0005) (w 0x1594001402182c6 0xee0f68002805f 0xa021c00902b5 0x7cc001404b83e2))))) (q (q (q (q (w 0x13e0f58002809b 0xa02ac1b10005 0x244a340618dd2 0x20e3db80028103) (w 0xa043c00903dd 0x1e4c001408b93c6 0x256004845e8123 0xa04cc7370005)) (q (w 0x2410440a79126 0x2b64d680028157 0x69a001c0850005 0x241fe40858012) (w 0x2d600484188167 0x1032004c0090031 0x26c03980750f72 0x28b415783588033))) (q (q (w 0x1ce2f285e10bd2 0x174205cc6c10d4d 0x102a05fc5e90e32 0x32e32e84e90a62) (w 0x62440d82530045 0x279414f83070a4e 0x754038402388de 0x4ac1e68253125a)) (q (w 0x11bc293818913e2 0x55c038c55f0e76 0x104c18340cf876e 0x33e14f80cf01a3) (w 0x5fc153803f0329 0x1d141e981891162 0x11bc293800b02ae 0x33c077855f0e76)))) (q (q (q (w 0x1bfc49f89308017 0xc5c00580d58bca 0x158423380cf0702 0x1d140b787588017) (w 0x3ac1f1400b8016 0x1bfc29e818b053e 0x1ef42af874f0e76 0x81a005c1570016)) (q (w 0x6244f8817f08b6 0xc1c0118412819f 0x1c42094023853e 0x2cc2424071860e) (w 0x37629982f08167 0xa076c06f08a1 0x4ac129802900d2 0x1cec23785270312))) (q (q (w 0x2c14f80d10abe 0x234439a84828017 0x3e407882d300b2 0x133402c4069862e) (w 0x119c03485e10bd2 0xc5c2af85610e76 0x270c07586c680d3 0x34607c80f105a6)) (q (w 0x3442f08a110bd1 0x141c23380d500d2 0xe0418b855f0ac2 0x364205400b8016) (w 0x33c3fd881b10ce 0x3460c4837108b6 0x55c076c0ed0005 0xfc00580d101df)))))))) (q (q (q (q (q (q (w 0x4ac4f28463008a 0x624129855f0e76 0x125a068c46f0a4e 0x27c42488301013a) (w 0x624129855f0e76 0x102c077846f0a4e 0x1fec40d88670c46 0x11406886290c3e)) (q (w 0xdc417b8463007e 0x197423589e50016 0x94c2af873b0256 0x34623785270312) (w 0x4dc040c7210101 0xedc06885e10ba2 0x94c2af873b0256 0x34623785270312))) (q (q (w 0x1d4c37c803300cd 0xc3c20580d90332 0x116c06785a30b02 0x118c01f82d702ae) (w 0x157c39d812b13ca 0xd24293818904a6 0x2c076846f0976 0x2794231804501a2)) (q (w 0x94c2af873b0256 0xce23785270312 0x188c0ab807704e1 0x2403780d30006) (w 0x118c01987b90c56 0x14dc4f2800b085a 0x157c39d812b0a42 0x11bc293818904a6)))) (q (q (q (w 0x5c076400981a2 0x178c22d875102ae 0x34400485e10ba2 0x1cec0c4812b04a6) (w 0x26237855f0a4e 0x2b2005c0910e81 0x37c25140098012 0x72c0cd803b02ae)) (q (w 0x158423383810146 0xce07580c1026e 0xc018807f13f1 0x55c0e8800b0076) (w 0xedc01989f100b2 0x157c39d840506e2 0x65c1f1856108ce 0x3ac060813713fa))) (q (q (w 0xf743614003862e 0x28140018035035a 0x4dc2038a0f05be 0x3ac4fe80c1066a) (w 0x14dc18b8381000a 0x55c01d40038a42 0xc004400b8336 0x261ed87448007)) (q (w 0x12741de40318006 0x12141e980190067 0x1a8c0bc81750e8a 0x24b409b81350e32) (w 0x158429c855f0a2e 0x1c540d08454806b 0x182c355869b0922 0xfbc15285f480b3))))) (q (q (q (q (w 0x6b421d821704ba 0xfc024805906ca 0x1662b084670946 0x28427c837701cd) (w 0x14e424280b30032 0xd72033c1150ac2 0x35c38c86a10172 0x16408a806702ee)) (q (w 0x14e42af850707da 0x11540c140598ac2 0x68424880a101ce 0x1a9c0ea87150392) (w 0xd402c86070d32 0x1584233855f0e76 0x100c1e98744806b 0x5ec0ba833280df))) (q (q (w 0x6400d80e680ff 0x158429c8177090a 0x2794313807f070e 0x18a42af85070f72) (w 0x187c01f89e88173 0x85c05c82f708c6 0x15cc037807f070e 0x18a43dc862b0ad2)) (q (w 0x279401a85eb0c4e 0x71201ac55f0a0e 0x133409b806f0016 0x17842e885e90bc6) (w 0xc42b08467006a 0x734452400b8006 0x24541d686668063 0xd3c2b740358b06)))) (q (q (q (w 0x100c1f783d30bea 0x1240208185006a 0x1be09b84a308b6 0xd944e1837706b9) (w 0x1040bb803501ae 0x1bc08a80670092 0x1cec21683ed026e 0x158429c855f0a0e)) (q (w 0x28c06185a2806b 0xeb433283530c3a 0x1a6449585690b02 0x279403180350c0e) (w 0x18c3574035866e 0x10b401880350ba2 0x2e00183710016 0x2ca018c14d0391))) (q (q (w 0xd62af873b01b6 0x21dc33185f50061 0xc6024856108ce 0x1d42033c13712c5) (w 0x85c065406f83fe 0x87c163881b0546 0x3d4037803f0092 0x158423381c9000a)) (q (w 0xc5c09b83810146 0xb4a059c0030016 0x2cc05cca0101e2 0x7544b140b38016) (w 0x30e1f6878b06ca 0x18c15180070485 0x87c06182c7075a 0x12422a850f01ea)))))) (q (q (q (q (w 0x45c0d0806f007e 0x1409b81c90396 0x141c1c083170146 0x2e42b084670abe) (w 0x1e00580030166 0xdc404c83f70011 0x27c07383ee8013 0x177c2e684cd0392)) (q (w 0x6b4111856108ce 0x6b4123802b026e 0x141c00485e31386 0x177c2f081370abe) (w 0xe0418b80070b9a 0xe00183ed0016 0x1e1db817700e1 0x1c6412984170d15))) (q (q (w 0x45401183070826 0x11bc29380070e9e 0xedc01a8045026e 0x1a943eb86a6800f) (w 0x7443444007800e 0x4dc433840b1262 0x26214856108ce 0x1a941a4876b0b45)) (q (w 0x1c44683e10012 0x1e23784bb0006 0x4dc004c1890101 0x17342ef85e10bca) (w 0xedc2af873b000e 0x91c1124007866e 0x94c1ec89c3035a 0x9844f881f90516)))) (w 0xc1c20984b70256 0x11bc29384bb12f6 0x4dc2af85070e76 0x17)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220454363217926),(1,1035927981934231667),(2,1761313),(3,72544220182520374429114400),(4,11142342385559289511970),(5,39881586526902161552300132814802911263),(6,1040398040214986777),(7,1121528813869842462),(10,1121528814138736847),(11,517972787932028935),(12,916146359717950851494646571027),(14,132506184826913),(15,123155905773598),(16,15771984011),(18,127008760782983),(19,1058472920454586482),(20,4169414539314941124622),(23,98415552807026),(24,74961001694350748468633615),(25,13355929156952162189318),(27,968389382498361479),(29,1458346),(30,8892123343589384585248),(33,19999309867),(35,1121528813870399670),(37,183),(38,159),(39,1466539),(40,9187564043217656021024),(42,12013690994),(43,8671010166567827914886),(44,337600155725597331029268999393696794542111),(45,75264303281175034930118790),(46,93700938584176979836592159),(48,136904365744242),(49,16174653495),(50,596758434229425259151159124000),(51,108816532174566936611143735),(52,614087779435502932328415313953),(53,71637525817834145318568143),(54,9150670557278187028686),(57,614090803521155609596242173982),(61,203417369485362),(62,8892389116448660373618),(63,15975330751437326254111),(65,15168086130),(66,93695957341683567086977039),(67,819234),(68,123159127375904),(69,129207784521867),(71,8080583684741665128470),(72,15772434605),(74,513465336524455954),(75,16174932125),(83,124259243548786),(84,25993897523210070901538822),(85,4206249492763375829023),(86,1966192),(87,8523364149783419871370),(88,128658364440783),(90,130870426294833414276374550),(93,901329760518984575620118863948),(94,119852807495711),(95,9150404802556759113758),(96,1035951070201561121),(99,963870386419859607),(100,1017933926738837618),(106,6288161067935538878933655857324087),(107,3758489632),(109,20267163662),(110,1069616768118053498895798312994),(112,8671010155020405497970),(114,1288047087694561294),(115,54978467217414),(116,218255339962374),(117,15100788769),(123,130869909538289826031460370),(125,222653386473478),(126,8523413693780991590534),(133,8671010166567827783815),(140,9150670557278186905807),(141,9150643533480995995681),(142,7650828294),(147,9150670557278253588595),(148,8855256872091860066327),(149,20268843043),(159,1040430481513177223),(161,132506655055986),(162,126456253825191),(166,450390201588768791),(167,8486470661086244921458),(176,581898014790141573661959913503),(178,8855256894083166822423),(179,74962293200719308109045967),(197,1360149212691685393),(198,1657386792527863825),(199,10201489441),(203,123155906756641),(204,14698537099),(210,8855473083357954768918),(214,517972787932479526),(218,1053962173532463302),(219,114363102060679),(221,132506990280849),(224,247724370401951767),(244,13825163342),(256,175925618933792),(258,8671010164368804855922),(268,224852409729030),(274,23576710133417695477227543),(281,1035951071812124711),(282,1058472916629209118),(286,391843406298734606),(290,86871888519201),(292,202317723697256),(294,14698135585),(297,202317723639856),(298,16175161520),(299,69823546725036851175825522),(304,96723216235223459558146080),(305,1486237360290627659),(306,127008023109647),(314,129207314825355),(315,136904969920626),(316,1053969321498902735),(317,409875399880261654),(320,113813212414094),(322,614091105900292572028834799814),(323,136905372819637),(328,1121525514999611506),(330,34155733464320176826875935),(331,4868347825001033401583770371022880),(335,9150666024536668110878),(340,97020761649607368019206182),(343,1116992773749678110),(349,337600155644457797560260334780218801733746),(350,15101206735),(351,136903627751538),(357,16174948497),(359,1855545175393820704),(365,9150666037732418633760),(370,916177787583101432530488442964),(371,120410953375858),(372,4169216392477416931360),(373,118211661160562),(379,819698566112215071),(380,188022327492630),(381,188022327394326),(382,1540278906820018198),(384,56631560036370),(386,1843415),(387,9150666050928169631776),(389,1121523315238363278),(390,1121528813869736051),(395,12214255649),(396,508963939007725600),(399,136354475909272),(400,132505044304014),(401,74962293205223450578706464),(403,117661905805458),(407,1058464123892392078),(411,1490998),(420,1441214006856777753),(421,11437499269896189689875),(424,10551929453568162258958),(425,43432857034774),(426,571994494771501847447356047391),(427,1751930493898842135),(436,71032472508562203815968790),(437,794656),(438,129208120270962),(439,15705358563),(440,15436898419),(441,15705333875),(447,136905372819570),(448,704545),(452,8892389116447519326322),(455,7895918115859816964126),(461,23575307996200166655909894),(466,132506386243699),(472,10604478497),(486,7583760416),(497,123155906691105),(503,4243233078740993228834),(507,1121528809910419486),(509,1121528814205984944),(514,131951999451169),(517,14362787926),(519,1058470171676106905),(520,124808731189362),(521,74962256185607575356833823),(522,134155586650226),(523,450409992798068742),(529,16712114290),(531,11807033199947459985440),(536,132506923524303),(537,123157516566560),(538,206716307144760),(539,206716307046456),(540,10604445729),(541,58830449360938),(544,127007486189734),(547,9150666051473898553478),(548,72846488431799449416040480),(549,62128917176352),(550,11437233557518913028111),(551,30238918754318),(552,54977863237638),(554,1823976542863245327),(557,1360143716006101034),(561,130869909538289826031460366),(563,3449143),(564,3481969),(565,3514655),(566,3547439),(567,413),(574,3383583),(576,1771058585456223633422),(577,1117015865104793657),(578,17594266599438),(580,13892698183),(583,2066251526631850164238),(584,27112800290),(585,9150666047622251733024),(587,122414291183437625738649622),(590,6643924998),(593,56628540162062),(594,8855364996965891448886),(597,1441218404903288849),(598,3383607),(599,134155452760220),(600,1085496710933176352),(602,3547447),(603,175929444204576),(608,544997683828621337),(610,30790016974870),(611,6936831699963000833059737747865606),(620,127243907139973097386860582),(626,3449175),(628,3514711),(638,86748065148960638278828054),(640,113813010653326),(642,3449191),(643,3481959),(649,127008023109774),(651,3481963),(652,13960339598),(656,416),(660,8523413693780588937350),(661,130869909677909111195566111),(662,544997684231667760),(663,544997684231471136),(668,3449203),(670,1035927979517337616),(677,3449209),(683,98968060395688),(684,3416427),(686,1085494518420791410),(687,424),(688,420),(689,1117015863494377505),(717,1058473471284658290),(733,16175161393),(758,819735405792378934),(761,1945617168411000880),(765,16926990841650492131688462),(769,1008886590141939808),(774,70730683825120790760251596),(780,1121528813870309583),(808,16711868530),(814,428),(823,1058466323385409650),(829,963870386419859479),(847,1080987066475348001),(855,1085462078800461854),(856,16712040562),(860,120410080436338),(861,209),(863,8043748801118460821618),(867,9150621011627119288416),(868,1697887849535553558),(869,136349978919002),(871,1058459725644046478),(872,1121528812326559913),(873,2941215),(875,118211594018951),(877,1085496718316462287),(878,14430077081),(879,3383599),(885,4464580496828504932390),(890,129207784546474),(891,113260302041103),(893,3547423),(894,114363101986887),(898,13893157006),(900,1540278906819895327),(903,7711662360793385787407),(904,136904365719666),(905,1099002568590942322),(906,1396182408629731366),(907,10551974489564368805902),(908,66524144861216),(909,927841589400092687),(917,8633787858466026315806),(918,124256962101362),(920,1040449725382910154),(922,1843353),(925,3481903),(927,66526963695648),(929,29319661111355401872654367),(931,1292563332980850710),(932,23878351220444054044270614),(935,3221569574),(936,56628540211214),(937,1794248),(945,1771058585456223633425),(951,1974448),(965,1117021357562339383),(966,120410952876146),(970,16174948559),(971,30788406132753),(972,1612345298024710199),(975,1445686270402904086),(976,96723216208173269390852128),(978,132506923581610),(982,5839044630),(983,136351656935481),(988,8634112154473641828406),(994,36574286156372784414244886),(996,15101255884),(1003,66528037232672),(1010,819734300642762767),(1011,14698561741),(1012,14698332214),(1013,118211392708743),(1015,13423067166),(1019,1040449725517127830),(1020,129207784661197),(1025,13208413754460270772294),(1027,1121525515335155826),(1035,504460889471647778),(1045,132506990485703),(1047,3579060206902842753046),(1048,6509813785),(1051,1085496717980950733),(1053,16376537323),(1059,127008761258150),(1060,981902925864427635),(1063,1117025214511497424),(1068,136904365981810),(1069,63228026216470),(1072,1040455773166624950),(1074,64684246675877802044678174),(1075,16711868620),(1076,1121523315976560841),(1077,16711778457),(1080,97318256050320),(1083,1117005969499996217),(1086,16711901399),(1087,931005871429635980159749652510),(1089,513468638348206114),(1091,16711901337),(1094,16712040629),(1096,1288072926284996630),(1103,1121513968651141234),(1119,108203325485551235583762470),(1120,2040033),(1125,9150593985088062685334),(1128,136351656902713),(1133,7637771781922016583734),(1139,1040455773166624934),(1151,1040455772025569414),(1153,98967590600871),(1164,1035941176207327271),(1174,1117019163639873575),(1180,1008919576832638991),(1181,2914801757321091604502),(1185,1035914785915191329),(1189,113813010571345),(1190,1121530463808970936),(1191,129206509478058),(1193,1080977170870697999),(1204,93702893101279751723859999),(1206,16175169712),(1207,916111901088998416896095567906),(1210,1085494517279621265),(1211,936862535235256395),(1213,136905305702581),(1220,9187577550176100221080),(1224,129207784562888),(1227,8855473096552094556231),(1234,16711393433),(1242,1693419987324903479),(1248,9150620967646654177296),(1249,13208386729564038815799),(1264,9150666051479267893455),(1266,432),(1267,23623114784),(1272,166033839439910),(1285,1085496712611577990),(1303,1117025214511497416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567062 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x12dc0ea897b0d4d 0x11bc25d800b0d4a 0x72c03a840c8017 0x1d4400b80e70342) (w 0x1cac09b818913e2 0x177c2f085e50bc6 0x119c2af873b0016 0x10ea005c5610a72)) (q (w 0x5ec10b82a712ee 0x141c45f88030a5a 0x18c200bc03f0abe 0x62438d801712f6) (w 0x18b43dc862b0052 0x17ac31386290ba2 0x1e00180070016 0xa005c1370e9d))) (q (q (w 0x112200bc007050e 0x28bc438841b05a2 0x1e941ed82551076 0xdc400b86a703aa) (w 0x5e0038003025a 0x2a011c09b0695 0x1e9412a8157030a 0x5e0038371002e)) (q (w 0xfc38d882b0641 0x22340c2817f145e 0x1e941ed825502ae 0xdc400b855f0e76) (w 0x121200bc0070006 0xb1c28c402b829a 0x12402086650b02 0x1a64303802b007e)))) (q (q (q (w 0x10a01ac0070bc2 0x1264288806706ca 0x8c02280e90432 0x454216813707da) (w 0xaba020c12f07ee 0x66c0e2804100b2 0x2c3a881570076 0x1584233855f0a0e)) (q (w 0x6143b74041826e 0x1c00180350082 0x641804035802e 0x157c39d8181090a) (w 0x6b2020c5610a72 0x97410b83c100fe 0x1f9416382a10546 0x2794020803f0e36))) (q (q (w 0x18a4313855f0a2e 0x10631587b90ba2 0x3ec180801b070d 0x157c28384850032) (w 0xfba00cc5610a72 0x124400c817902ee 0x17443dc862b0082 0xd42f586270c52)) (q (w 0x912003c007002e 0x5e003801d0676 0x6606087351285 0x1bd40c7886b00d1) (w 0xedc00b8371080a 0x624202401b800e 0xc5c00d81570016 0x2e0038019002e))))) (q (q (q (q (w 0x88c2f4802301f5 0x22fc09583770922 0x35403489c3035a 0x119c00c897b026e) (w 0x157c2b0873b0a0e 0xe0418b80170016 0x1142001c003000e 0x11bc293818904a6)) (q (w 0x2e18589e0800f 0x12d40228023000d 0x5e4f2846d0256 0xa94131821704f5) (w 0x10ec1de825d04fa 0x135424e85210ab2 0x124022803f01d2 0xbe200cc17b01c6))) (q (q (w 0x13a400b801900f2 0x2794236812b0cba 0x216c343401781c6 0x5c20988690ea6) (w 0xfc1b9800b0816 0x7a200bc00301c6 0x1243318491092e 0x2794236812b0df6)) (q (w 0x105c342401b81c6 0x1a6c13088690ea6 0xc095801b002e 0x11bc25d804506e6) (w 0x124200bc9e508da 0x6e0e481d50d42 0x4cc47380190815 0x279425a84550036)))) (q (q (q (w 0x660718373008e 0x13143d781d50d95 0x38c00c807701a6 0x25a200cc373008e) (w 0x6408a81170226 0x664f284b508da 0x19b401881790e31 0x1e2c226401b8092)) (q (w 0x6c00c80e30f42 0x12ec25a8017008e 0xdcc001846f13ca 0x2c01280fc802f) (w 0x62434e84908017 0x28404d818101f6 0x279423680db090a 0x11b406d802a8033))) (q (q (w 0x158429c807b13ca 0x6624280190386 0xca011c1c10301 0x6140ba896d07a6) (w 0x137c05d82e4804b 0x83410786630a3a 0xd5c000849d06f6 0x8c012818301ce)) (q (w 0x158429c801907da 0x28404d85210ab2 0x28c4f2846d01b6 0xf43484001890a) (w 0x1e2c35581850e6a 0x11bc25d85a50f42 0x944308000804b 0x121404980a30816)))))) (q (q (q (q (q (w 0x5c00c8373008e 0xb3c2ee40018006 0x12ec1a4858d0e6a 0x5e00085e508de) (w 0x1d4c011885b0bb5 0x176414f818910d2 0x179400b85d70016 0x279423683730006)) (q (w 0x25d43f740178002 0xdcc02380bf030a 0x18c35784ab0ada 0xc000846f0976) (w 0x24e200bc0170033 0xd242c687350896 0x175c2f2846f0976 0x960008019002e))) (q (q (w 0xbf4009809f000d 0x21ac16f8281042e 0x21a43a9858d0bb6 0x2c2ec829f0692) (w 0xfc00c85e5004a 0x197425d84e9002e 0xc00085cd08de 0x1aba000c33706e6)) (q (w 0x1e00080630962 0x14e400481bf12dd 0x35c4f2856108da 0xedc1be81890e32) (w 0xc00085df0b9a 0x15a003c0070bca 0x16ec17b400b8216 0x4c09385b88027)))) (q (q (q (w 0x4e00080070006 0xfec18683a50325 0x18c1ed8013008e 0x4a2009c0030002) (w 0x11b4011818906d6 0x4c00389e5090a 0x6611e840a802f 0x6e003801b002d)) (q (w 0x125c43583310cbd 0x38c0e984910b32 0x198c4f283cd0df6 0x5c4a980490bea) (w 0x4e00380130036 0x219c02d83311091 0xb8c38440178616 0x4ac129849108aa))) (q (q (w 0x11bc274846d0a4e 0x6e0c4865d13ca 0x6c34380a310b5 0x5400c803f0016) (w 0xc00080170816 0x8a005c013000e 0x62424289e508da 0x436d82650826)) (q (w 0x2c00980070006 0x5e0038019002b 0x1c00b801b0825 0x54205800b0026) (w 0xc000800b0646 0x92434e4001866e 0x22a001c37706f2 0x12c000400784e6))))) (q (q (q (q (w 0x2f2005c24d0003 0xc5c051800b10b6 0x602580010702 0x21a005c28910d5) (w 0x4009c5df0b9a 0x112c2414001809a 0x14a200ac2db079a 0x187a00bc00106da)) (q (w 0xb6a00cc59903a6 0x6e000823506a6 0x2b2011c001057d 0x1e342ae4025802a) (w 0x8c0128353011a 0x2622011c0890002 0x6405540258846 0x19ec00cc3530c3e))) (q (q (w 0x65c00080230816 0x168c07384a28047 0x26c04980a10b42 0x65c024802306a6) (w 0x2792015c1970866 0x19940498031816a 0x401585990c3e 0xdaa011c023032e)) (q (w 0x8e01185dd032e 0x400c402b860a 0x3ac015867b0816 0x342f440198046) (w 0x21942f0400d9182 0x175c182840b001a 0x8c00c85d10b1a 0x1362006c04d0096)))) (q (q (q (w 0x8cc34786970d8e 0x35a00cc0010c4a 0x692002c189000a 0x1942011c3cd02ca) (w 0x106c257402b8002 0x433785cb086a 0x5fc01f86be8067 0xcc01d8157078e)) (q (w 0x18c2019c0010cde 0x10d401f85ab0e2e 0x8ac20d870510fe 0x12c1028991082a) (w 0xac05680330002 0x31435d81b68067 0x15402584111196 0x270412440358002))) (q (q (w 0xbc1e987eb031a 0x13c01a80070796 0x12ec36f847d0066 0x81425e80190a96) (w 0xac21384bf08d2 0x405681890096 0x34025802b11a2 0x55c4a787c88033)) (q (w 0xaf4197803f02fe 0x62425b84bb0dbe 0x2b401588d10032 0x1aa00cc00d0096) (w 0x201c14886b10d76 0x6400680010096 0x211c09f88fe8067 0x1cb40488991045a))))))) (q (q (q (q (q (q (w 0xd6000804b06da 0x38201dc0230815 0x24401785570476 0xdb401a8083000e) (w 0x234401d40078002 0x34003804b0066 0x234401140198032 0xce000837e8047)) (q (w 0x1c0198119109d 0x177403285e8806b 0x6201dc3db0ba2 0x2b200cc00d006a) (w 0xac02588d1000a 0xd5412b8696800b 0x7c00086190096 0x186400c831f0c1a))) (q (q (w 0x9e400680050d76 0xae00680190d76 0x216443e82ff0369 0xba01ec0010f2a) (w 0xb9c06482bb0dae 0x1e5401e81670332 0x14015836f014e 0x1600c800d0002)) (q (w 0x77c0a484410635 0x25ec006804b004a 0x6400288c10002 0x189426086308057) (w 0x179201ec5930c5a 0x102c01e80ab079a 0x12c002802b11a2 0x6400680b10002)))) (q (q (q (w 0x14c04782968057 0x5140ef8153005a 0x8bc196889f064e 0x66401783310ea6) (w 0x1c4442c805505de 0x31c33d840b12f6 0x12c015801906de 0x8c0028001001a)) (q (w 0x12c002840b0056 0xbec01f84888047 0x12cc23584e901ca 0x17402886248057) (w 0x25340e8804b0056 0x12c460840b0846 0x19ec0078001001a 0x3e011804b000a))) (q (q (w 0x1892015c0010155 0x12c01585931062 0x17441c785e88057 0x2344015c40b0056) (w 0x2c40258005001e 0x1b42007c00d0032 0x18401281df0f2a 0x4006804b1182)) (q (w 0x3c1b78023000a 0x1401540258032 0xae025802511a2 0x85c3d6402d865a) (w 0xac15e802d050a 0x19ec011800f004a 0x12c00c80050816 0x160268439001a))))) (q (q (q (q (w 0x27941a980b50cc9 0xda4119400d8002 0x660008030801f 0x8e000804b100d) (w 0x3240138275005d 0x96000836d05ce 0x189431682950c3d 0x166c10b801b0146)) (q (w 0x85442389030296 0x1c04887f90106 0x102c000836d046a 0xe2410a4025804a) (w 0x94000836d106e 0x12011c04b0046 0x6242404025910e 0x177411989390d26))) (q (q (w 0x123c02489188057 0x1b4c3cc402d8e86 0x254c4cb86a506a2 0x183c34e88830bca) (w 0x1f9c36e40318002 0xf6002800105ce 0x21dc0ea892d1275 0x28c0158189005a)) (q (w 0x1cc2ee402b8816 0xf420580310056 0x1fa40128023076e 0xc6000866e8057) (w 0x180c17480110239 0x3c0b084830d26 0x9bc35c81990146 0x3e018840b0002)))) (q (q (q (w 0x17842f2852f0bd1 0x252c18c4011855e 0x18b431485ed072a 0x4400786250c62) (w 0xac13781990d72 0x3e01280230002 0x9d450580b70f19 0x1400082e7029e)) (q (w 0x1a9c40b89b48023 0x152c024844f105e 0xae051889108fe 0x1394015821d05f5) (w 0x102c051889108fe 0x21dc2dd802c8057 0x102c05183ed0056 0x8c012800f0022))) (q (q (w 0x8cc3a486608057 0x102c051802b0906 0x8c012800f0022 0x44157803a8023) (w 0x15ca008c025001e 0xbdc0c281870376 0x442e8861f07b6 0x12c0078431001e)) (q (w 0x413b886a801f 0x125c2484011800a 0x128423380848047 0x1bd2012c0a30002) (w 0x5c22382150042 0x41b68027014e 0x8d4051801a802f 0x5c20580070002)))))) (q (q (q (q (q (w 0x19b200bc011066e 0x72200dc92d1276 0x12ec02484ad1232 0x6c0ea84b7091e) (w 0x1b3c36e401b8312 0x12042c4803f0043 0x9e002892d0ec6 0x12b40e480210a79)) (q (w 0x1e5c24784bb007e 0x6c01381d5096e 0x89200dc189000a 0x14141c38383072e) (w 0x185c496845b0942 0x14f2010c28b0d4e 0x5fc0c5803f0a02 0x12dc25d86df13e2))) (q (q (w 0x9a40ab802103aa 0x103c36e8363129e 0x44002801b002a 0x2200ac189002e) (w 0x185c4968481004a 0x28c0c486a10d4e 0xedc00a840b0fae 0x17ca004c011002e)) (q (w 0x62430f84a50a56 0x123a00ac6270bd6 0x6e0c4846301ba 0x8a010c6dd0009) (w 0x1b3c010840b09fa 0xedc00d803f0fca 0x18c431286270bd6 0xe0c09c80a88037)))) (q (q (q (w 0x334231850b01a6 0x1c3c1974021800a 0x1b741b18021007e 0x17ac00282f5081e) (w 0x279a010c6290c4e 0x102c04e80f709f6 0xe5400a801b0042 0x189431186290c62)) (q (w 0x62400485eb0c4e 0x260088017001e 0x12dc09b83950551 0x174415785e10bd2) (w 0x5c00880010012 0x1f2004c04b015a 0x1b2003c001000e 0x3c01a80070066))) (q (q (w 0x1cd400240078012 0x24b2003c0070013 0x2694002400f83aa 0x5636484368023) (w 0x1c1d880110235 0x1b1c00a40178002 0x3e40ea80170466 0x158c1c083170146)) (q (w 0xec400e869f0022 0xe6c0c04017800e 0x29404f821d08da 0x26d400a86eb0aa6) (w 0xabc0c48137072a 0x173411a85dd0bc2 0x158c00e869f002e 0x17c00083b10022))))) (q (q (q (q (w 0x1c1c0831707c6 0x1c1d8804b0676 0x28c3c6840a800f 0x1e7c1004011811a) (w 0x1400586b0802b 0xdac249400b8002 0x6e3f480178016 0x236c05782eb0fed)) (q (w 0x439885130072 0x1bf4263401d800a 0xa4272803f008a 0x15cc00e840b0ac2) (w 0x129415b82b50566 0x6c311873f054e 0x189c31286310c5a 0x5e00580170bd6))) (q (q (w 0xc8200dc0010285 0xfc0448753045a 0x102c0518353090a 0x1c6200dc0170036) (w 0x12143368877089a 0x762b0846706a6 0x400b801b0ab9 0x75404b85ca8037)) (q (w 0x28c00e80010156 0x5c005801b0816 0x1d1c44840178866 0x6c00785fa8037) (w 0x10f4200400f8092 0x1bdc0c283930596 0x19b42fd80150f8a 0x106c00788771232)))) (q (q (q (w 0x4064819b0e26 0x4008800706de 0x3e00b800b060e 0x3c0cc8037005d) (w 0x1400082e70192 0x16003801706de 0x28c1b580190d1d 0x1fa400b80050816)) (q (w 0x3e0ea86a6800b 0x8cc34b80950e29 0x26c1b5868d0c02 0x42b08467001a) (w 0x1a9c0a68018801b 0x2b4001812b0fae 0x11bc293800d02ce 0x3a001c55f0e76))) (q (q (w 0x102c05180ab016a 0x1c00089e50006 0x10cc002800b002e 0x21a000c04b003e) (w 0x407c86010d1a 0x2680090026 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h23 h26 h30 h32 h55 h59 h61 h62 h95 h96 h97 h108 h110 h114 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u87 := (R u23 Z1129 23)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u106 := (R u110 (R u108 (R u98 Z2154 98) 108) 110)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2567062 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u32 (R Z1631 u31 31) 32),(R Z2911 u128 128),Z3999⟩,⟨(R u65 Z447 65),(R u98 Z1932 98),Z3464,Z4125⟩,⟨(R u32 Z797 32),(R u108 Z2205 108),Z3784,(R u32 Z797 32)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),(R (R Z2615 u55 55) u59 59),Z3912,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z125 65),Z1765,(R (R Z2991 u26 26) u62 62),Z4039⟩,⟨Z529,(R (R Z2008 u111 111) u119 119),Z3539,Z4149⟩,⟨(R u82 (R u65 Z866 65) 82),Z2276,Z3816,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1251,Z2678,Z3932,Z1251⟩⟩,⟨⟨(R u23 Z308 23),(R Z1795 u97 97),(R u63 Z3235 63),Z4060⟩,⟨Z556,Z2044,Z3618,Z556⟩,⟨Z963,(R u63 Z2385 63),Z3847,Z963⟩,⟨Z1349,(R (R Z2726 u55 55) u61 61),(R Z3953 u14 14),Z1349⟩⟩,⟨⟨Z362,Z1866,Z3325,Z4105⟩,⟨Z729,Z2077,Z3716,Z729⟩,⟨Z1059,(R u110 (R u108 Z2472 108) 110),Z3883,Z1059⟩,⟨Z1447,(R u126 Z2787 126),Z3975,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2934 u59 59) u61 61),Z4006⟩,⟨Z491,(R u110 (R u98 Z1948 98) 110),Z3488,Z4130⟩,⟨Z808,(R u108 Z2256 108),Z3791,Z808⟩,⟨(R u32 (R u23 Z1191 23) 32),Z2623,Z3916,(R u32 (R u23 Z1191 23) 32)⟩⟩,⟨⟨(R u65 Z129 65),Z1770,(R u126 Z3004 126),Z4044⟩,⟨Z536,Z2013,Z3559,Z4158⟩,⟨(R u82 Z903 82),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3827,(R u82 Z903 82)⟩,⟨Z1265,Z2682,Z3937,Z1265⟩⟩,⟨⟨(R u23 Z320 23),(R u34 Z1811 34),(R u63 (R u32 Z3271 32) 63),Z4079⟩,⟨Z562,Z2052,Z3633,Z562⟩,⟨(R u82 Z998 82),(R u63 Z2394 63),Z3858,(R u82 Z998 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2747 u119 119) u125 125),(R Z3958 u14 14),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R Z403 u70 70),Z1881,Z3335,Z4110⟩,⟨(R u95 Z758 95),Z2103,Z3722,(R u95 Z758 95)⟩,⟨(R Z1072 u87 87),Z2512,Z3895,(R Z1072 u87 87)⟩,⟨(R u13 Z1464 13),Z2795,Z3979,(R u13 Z1464 13)⟩⟩⟩,⟨⟨⟨Z88,(R u34 (R Z1729 u2 2) 34),Z2958,Z4010⟩,⟨Z517,(R Z1979 u55 55),Z3495,Z4136⟩,⟨Z830,(R u108 Z2266 108),Z3800,Z830⟩,⟨Z1227,(R (R Z2646 u119 119) u123 123),Z3921,Z1227⟩⟩,⟨⟨Z184,Z1780,(R (R Z3092 u44 44) u59 59),Z4048⟩,⟨Z543,Z2021,Z3575,Z543⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u126 (R u110 Z2363 110) 126),Z3831,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1280,Z2693,(R Z3942 u14 14),Z1280⟩⟩,⟨⟨Z331,(R u98 Z1829 98),Z3317,Z4087⟩,⟨(R u13 Z630 13),Z2056,Z3644,(R u13 Z630 13)⟩,⟨(R u82 Z1009 82),(R u63 Z2401 63),Z3863,(R u82 Z1009 82)⟩,⟨Z1394,(R (R Z2752 u119 119) u125 125),Z3964,Z1394⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z1893,Z3382,Z4115⟩,⟨(R u32 Z783 32),(R (R Z2115 u97 97) u106 106),Z3756,(R u32 Z783 32)⟩,⟨(R u82 Z1115 82),(R (R Z2538 u97 97) u114 114),Z3899,(R u82 Z1115 82)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z2881 u55 55),Z3986,(R u127 (R u95 Z1592 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1751,(R (R Z2964 u123 123) u125 125),Z4014⟩,⟨Z522,Z1985,Z3521,Z4141⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R Z2270 u106 106) 108),Z3808,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1233 u87 87) u96 96),Z2664,Z3928,(R (R Z1233 u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1790,(R u108 Z3111 108),Z4055⟩,⟨Z548,Z2040,Z3613,Z548⟩,⟨(R u23 Z936 23),(R u110 Z2370 110),Z3837,(R u23 Z936 23)⟩,⟨(R u82 Z1316 82),Z2710,(R Z3949 u14 14),(R u82 Z1316 82)⟩⟩,⟨⟨Z344,(R u108 (R u98 Z1840 98) 108),Z3321,Z4097⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),Z2064,Z3680,(R (R u13 (R Z639 u5 5) 13) u14 14)⟩,⟨(R u23 Z1038 23),(R (R Z2456 u44 44) u46 46),Z3875,(R u23 Z1038 23)⟩,⟨(R u32 Z1413 32),(R (R Z2779 u22 22) u62 62),Z3970,(R u32 Z1413 32)⟩⟩,⟨⟨(R u13 (R u1 Z424 1) 13),(R Z1903 u97 97),Z3427,Z4120⟩,⟨(R u32 Z787 32),(R (R Z2193 u44 44) u59 59),Z3763,(R u32 Z787 32)⟩,⟨(R u23 Z1135 23),(R u34 (R u18 Z2560 18) 34),Z3906,(R u23 Z1135 23)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R (R Z2906 u119 119) u128 128),Z3995,(R u32 (R u30 Z1617 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u34 (R u1 Z1663 1) 34),Z2912,Z4000⟩,⟨(R u65 Z452 65),(R u110 (R u98 Z1936 98) 110),Z3465,Z4127⟩,⟨(R Z799 u14 14),(R (R Z2222 u111 111) u123 123),Z3786,(R Z799 u14 14)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R (R Z2616 u55 55) u59 59),Z3913,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z126 65),Z1766,(R u126 Z2992 126),Z4040⟩,⟨Z531,(R (R Z2009 u111 111) u119 119),Z3540,Z4153⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u13 Z2294 13),Z3817,(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨Z1254,Z2679,Z3934,Z1254⟩⟩,⟨⟨(R u23 Z310 23),(R Z1796 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4061⟩,⟨Z557,Z2045,Z3619,Z557⟩,⟨(R Z964 u87 87),(R u63 Z2388 63),Z3848,(R Z964 u87 87)⟩,⟨Z1355,Z2732,(R Z3955 u14 14),Z1355⟩⟩,⟨⟨(R Z400 u70 70),(R Z1874 u5 5),Z3327,Z4106⟩,⟨(R u13 Z735 13),Z2080,Z3718,(R u13 Z735 13)⟩,⟨Z1069,Z2488,Z3884,Z1069⟩,⟨(R u30 Z1452 30),(R u126 Z2788 126),Z3976,(R u30 Z1452 30)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u34 Z1715 34),(R (R Z2935 u59 59) u61 61),Z4007⟩,⟨Z497,Z1958,Z3489,Z4131⟩,⟨Z810,(R u108 Z2257 108),Z3792,Z810⟩,⟨(R u23 Z1192 23),(R (R Z2641 u119 119) u123 123),(R Z3918 u14 14),(R u23 Z1192 23)⟩⟩,⟨⟨(R u65 Z130 65),Z1777,(R (R Z3015 u106 106) u114 114),Z4045⟩,⟨Z539,Z2016,Z3560,Z4160⟩,⟨(R u82 Z906 82),(R u110 Z2357 110),Z3828,(R u82 Z906 82)⟩,⟨Z1267,Z2690,Z3938,Z1267⟩⟩,⟨⟨(R Z322 u5 5),(R u98 Z1826 98),(R u63 Z3272 63),Z4081⟩,⟨Z563,Z2053,Z3639,Z563⟩,⟨(R u82 Z1000 82),(R u63 Z2396 63),Z3860,(R u82 Z1000 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2748 u119 119) u125 125),(R Z3959 u14 14),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z404,Z1882,Z3337,Z4111⟩,⟨(R u95 Z767 95),Z2106,Z3724,(R u95 Z767 95)⟩,⟨(R Z1075 u87 87),Z2513,(R Z3896 u14 14),(R Z1075 u87 87)⟩,⟨(R u95 Z1484 95),(R Z2802 u114 114),Z3983,(R u95 Z1484 95)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),Z4011⟩,⟨Z518,(R Z1982 u55 55),Z3496,Z4137⟩,⟨(R u18 (R u1 Z833 1) 18),(R u108 Z2267 108),Z3803,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2647,Z3923,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z185,Z1781,(R Z3093 u59 59),Z4051⟩,⟨Z545,Z2025,Z3578,Z545⟩,⟨Z917,(R u110 Z2364 110),Z3832,Z917⟩,⟨Z1282,(R Z2697 u114 114),(R Z3944 u14 14),Z1282⟩⟩,⟨⟨Z333,(R u108 (R u98 Z1836 98) 108),Z3318,Z4091⟩,⟨(R u13 Z631 13),Z2057,Z3651,(R u13 Z631 13)⟩,⟨(R u82 Z1010 82),(R u63 Z2402 63),Z3864,(R u82 Z1010 82)⟩,⟨(R u32 Z1400 32),Z2753,Z3965,(R u32 Z1400 32)⟩⟩,⟨⟨(R u1 Z420 1),Z1894,Z3384,Z4116⟩,⟨Z784,(R u34 Z2125 34),Z3758,Z784⟩,⟨(R (R Z1126 u70 70) u94 94),(R (R Z2539 u97 97) u114 114),Z3901,(R (R Z1126 u70 70) u94 94)⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z2883 u55 55),Z3989,(R u127 (R u95 Z1595 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1752,Z2965,Z4034⟩,⟨Z524,Z1997,Z3524,Z4143⟩,⟨(R u82 (R u65 Z859 65) 82),(R u108 (R Z2271 u106 106) 108),Z3809,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1235,(R Z2670 u20 20),Z3929,Z1235⟩⟩,⟨⟨(R u65 Z239 65),Z1791,(R (R Z3119 u123 123) u128 128),Z4056⟩,⟨Z550,Z2041,Z3614,Z550⟩,⟨(R Z941 u20 20),(R u126 (R u110 Z2371 110) 126),Z3839,(R Z941 u20 20)⟩,⟨(R u82 Z1323 82),(R (R Z2721 u55 55) u61 61),(R Z3950 u14 14),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z347 u87 87),(R u98 Z1841 98),Z3322,Z4099⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z2065,Z3684,(R (R (R Z718 u70 70) u77 77) u94 94)⟩,⟨(R (R Z1048 u5 5) u22 22),(R (R Z2458 u44 44) u46 46),Z3880,(R (R Z1048 u5 5) u22 22)⟩,⟨Z1424,(R u126 Z2781 126),Z3971,Z1424⟩⟩,⟨⟨(R u1 Z426 1),Z1905,Z3446,Z4121⟩,⟨(R u32 Z794 32),(R (R Z2195 u44 44) u59 59),Z3764,(R u32 Z794 32)⟩,⟨(R u23 Z1141 23),(R u34 (R u18 Z2561 18) 34),Z3908,(R u23 Z1141 23)⟩,⟨(R u32 (R u30 Z1618 30) 32),(R (R Z2907 u119 119) u128 128),Z3996,(R u32 (R u30 Z1618 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u34 (R u1 Z1666 1) 34),Z2922,Z4003⟩,⟨(R Z455 u77 77),(R u98 Z1937 98),Z3467,Z4128⟩,⟨Z804,(R u108 Z2254 108),Z3787,Z804⟩,⟨Z1182,(R (R Z2619 u55 55) u59 59),Z3914,Z1182⟩⟩,⟨⟨(R u65 Z127 65),Z1768,Z2995,Z4041⟩,⟨Z532,(R (R Z2010 u111 111) u119 119),Z3542,Z4154⟩,⟨(R u82 Z901 82),(R (R Z2297 u46 46) u61 61),Z3823,(R u82 Z901 82)⟩,⟨(R Z1256 u26 26),Z2680,Z3935,(R Z1256 u26 26)⟩⟩,⟨⟨(R u23 Z317 23),Z1799,(R u63 Z3269 63),Z4062⟩,⟨Z559,Z2046,Z3620,Z559⟩,⟨(R Z965 u87 87),(R u63 Z2390 63),Z3849,(R Z965 u87 87)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2736,(R Z3956 u14 14),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z401 u70 70),(R Z1877 u5 5),Z3328,Z4108⟩,⟨(R Z749 u31 31),Z2086,Z3719,(R Z749 u31 31)⟩,⟨(R Z1070 u87 87),Z2499,Z3885,(R Z1070 u87 87)⟩,⟨(R u30 (R u13 Z1453 13) 30),(R u126 Z2793 126),Z3977,(R u30 (R u13 Z1453 13) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u34 Z1724 34),(R (R Z2938 u59 59) u61 61),Z4008⟩,⟨Z512,Z1959,Z3491,Z4133⟩,⟨Z812,(R u108 Z2258 108),Z3794,Z812⟩,⟨(R u32 Z1202 32),(R (R Z2642 u119 119) u123 123),Z3919,(R u32 Z1202 32)⟩⟩,⟨⟨Z139,Z1778,Z3071,Z4046⟩,⟨Z541,Z2019,Z3572,Z4163⟩,⟨(R u82 Z907 82),(R u126 (R u110 Z2358 110) 126),Z3829,(R u82 Z907 82)⟩,⟨Z1268,Z2691,(R Z3940 u14 14),Z1268⟩⟩,⟨⟨Z328,(R u108 (R u98 Z1827 98) 108),(R u63 (R u32 Z3273 32) 63),Z4083⟩,⟨Z565,Z2054,Z3641,Z565⟩,⟨(R u82 Z1007 82),(R u63 Z2398 63),Z3861,(R u82 Z1007 82)⟩,⟨(R u95 Z1384 95),(R (R Z2750 u119 119) u125 125),Z3961,(R u95 Z1384 95)⟩⟩,⟨⟨(R Z405 u70 70),Z1886,Z3339,Z4112⟩,⟨(R (R Z772 u77 77) u111 111),Z2109,Z3735,(R (R Z772 u77 77) u111 111)⟩,⟨(R u82 Z1103 82),Z2525,Z3897,(R u82 Z1103 82)⟩,⟨(R (R (R Z1498 u77 77) u94 94) u125 125),Z2859,Z3984,(R (R (R Z1498 u77 77) u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u106 106) u114 114),(R (R Z2960 u123 123) u125 125),Z4012⟩,⟨Z519,(R Z1983 u55 55),Z3498,Z4138⟩,⟨(R u18 (R u1 Z836 1) 18),(R u108 Z2268 108),Z3805,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1230 u87 87) u96 96),Z2652,Z3924,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨(R Z191 u66 66),Z1782,(R (R Z3094 u44 44) u59 59),Z4053⟩,⟨Z546,Z2028,Z3579,Z546⟩,⟨(R u23 Z934 23),(R u126 (R u110 Z2365 110) 126),Z3833,(R u23 Z934 23)⟩,⟨Z1285,(R Z2699 u114 114),(R Z3945 u14 14),Z1285⟩⟩,⟨⟨Z335,(R u98 Z1837 98),Z3319,Z4093⟩,⟨(R u13 Z634 13),Z2059,Z3665,(R u13 Z634 13)⟩,⟨(R u82 Z1012 82),Z2435,Z3866,(R u82 Z1012 82)⟩,⟨(R u32 Z1401 32),Z2756,Z3967,(R u32 Z1401 32)⟩⟩,⟨⟨(R u1 Z421 1),Z1898,Z3388,Z4118⟩,⟨(R u32 Z785 32),Z2170,Z3760,(R u32 Z785 32)⟩,⟨(R u23 Z1130 23),(R u34 (R u18 Z2551 18) 34),Z3902,(R u23 Z1130 23)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z2884 u55 55),Z3993,(R u127 (R u95 Z1598 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1763,Z2968,Z4036⟩,⟨Z525,(R (R Z2005 u111 111) u119 119),Z3536,Z4145⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 (R Z2273 u106 106) 108),Z3810,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1247,(R Z2671 u20 20),Z3930,Z1247⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z1792,(R u126 (R u110 Z3220 110) 126),Z4057⟩,⟨Z551,Z2042,Z3616,Z551⟩,⟨Z952,(R u126 (R u110 Z2375 110) 126),Z3841,Z952⟩,⟨Z1341,(R (R Z2722 u55 55) u61 61),(R Z3951 u14 14),Z1341⟩⟩,⟨⟨(R Z349 u87 87),Z1852,Z3323,Z4103⟩,⟨Z724,Z2070,Z3686,Z724⟩,⟨Z1057,(R Z2459 u46 46),Z3881,Z1057⟩,⟨Z1429,Z2782,Z3972,Z1429⟩⟩,⟨⟨(R u65 Z441 65),(R u34 Z1911 34),Z3460,Z4122⟩,⟨Z795,(R Z2196 u59 59),Z3765,Z795⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2594,Z3909,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨(R u32 (R u30 Z1620 30) 32),(R (R Z2909 u119 119) u128 128),Z3997,(R u32 (R u30 Z1620 30) 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2933 u59 59) u61 61),Z4005⟩,⟨Z486,(R u110 (R u98 Z1942 98) 110),Z3473,Z4129⟩,⟨Z805,(R u108 Z2255 108),Z3789,Z805⟩,⟨(R u32 (R u23 Z1190 23) 32),(R (R Z2620 u55 55) u59 59),Z3915,(R u32 (R u23 Z1190 23) 32)⟩⟩,⟨⟨(R u65 Z128 65),Z1769,(R u126 Z2998 126),Z4042⟩,⟨Z533,Z2011,Z3543,Z4156⟩,⟨(R u82 Z902 82),(R u110 Z2307 110),Z3826,(R u82 Z902 82)⟩,⟨(R Z1260 u26 26),Z2681,Z3936,(R Z1260 u26 26)⟩⟩,⟨⟨(R u23 Z319 23),(R u34 Z1802 34),(R u63 Z3270 63),Z4063⟩,⟨Z561,Z2047,Z3632,Z561⟩,⟨(R u82 Z997 82),(R u63 Z2392 63),Z3854,(R u82 Z997 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2745,(R Z3957 u14 14),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R Z402 u70 70),Z1880,Z3333,Z4109⟩,⟨(R u95 Z756 95),Z2102,Z3721,(R u95 Z756 95)⟩,⟨(R Z1071 u87 87),Z2511,Z3886,(R Z1071 u87 87)⟩,⟨(R u30 (R u13 Z1455 13) 30),(R u126 Z2794 126),Z3978,(R u30 (R u13 Z1455 13) 30)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u34 Z1726 34),Z2947,Z4009⟩,⟨Z515,Z1962,Z3493,Z4135⟩,⟨Z814,(R u108 Z2259 108),Z3799,Z814⟩,⟨Z1224,(R (R Z2645 u119 119) u123 123),Z3920,Z1224⟩⟩,⟨⟨Z172,Z1779,Z3086,Z4047⟩,⟨Z542,Z2020,Z3574,Z4165⟩,⟨(R u82 Z910 82),(R u110 Z2359 110),Z3830,(R u82 Z910 82)⟩,⟨Z1277,Z2692,(R Z3941 u14 14),Z1277⟩⟩,⟨⟨Z330,(R u98 Z1828 98),(R u63 (R u32 Z3274 32) 63),Z4085⟩,⟨Z612,Z2055,Z3642,Z612⟩,⟨(R u82 Z1008 82),(R u63 Z2399 63),Z3862,(R u82 Z1008 82)⟩,⟨(R Z1391 u123 123),(R Z2751 u125 125),Z3962,(R Z1391 u123 123)⟩⟩,⟨⟨Z406,Z1892,Z3341,Z4114⟩,⟨Z777,(R (R Z2112 u97 97) u106 106),Z3739,Z777⟩,⟨(R u82 Z1109 82),(R (R Z2537 u97 97) u114 114),Z3898,(R u82 Z1109 82)⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2872,Z3985,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1746,(R (R Z2961 u123 123) u125 125),Z4013⟩,⟨Z520,(R Z1984 u55 55),Z3517,Z4139⟩,⟨(R u18 (R u1 Z838 1) 18),(R u108 Z2269 108),Z3806,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1232 u87 87) u96 96),Z2653,Z3926,(R (R Z1232 u87 87) u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1789,(R (R Z3096 u44 44) u59 59),Z4054⟩,⟨Z547,Z2031,Z3601,Z547⟩,⟨(R u23 Z935 23),(R u126 (R u110 Z2369 110) 126),Z3835,(R u23 Z935 23)⟩,⟨Z1286,Z2700,(R Z3947 u14 14),Z1286⟩⟩,⟨⟨Z341,(R u108 (R u98 Z1839 98) 108),Z3320,Z4095⟩,⟨(R u13 Z637 13),Z2063,Z3668,(R u13 Z637 13)⟩,⟨Z1023,Z2444,Z3868,Z1023⟩,⟨Z1404,(R (R Z2778 u22 22) u62 62),Z3969,Z1404⟩⟩,⟨⟨(R u13 (R u1 Z423 1) 13),(R Z1900 u97 97),Z3424,Z4119⟩,⟨Z786,(R (R Z2191 u44 44) u59 59),Z3762,Z786⟩,⟨(R u23 Z1132 23),(R u34 (R u18 Z2557 18) 34),Z3904,(R u23 Z1132 23)⟩,⟨(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2898,Z3994,(R (R u95 (R Z1600 u87 87) 95) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1764,(R (R Z2990 u26 26) u62 62),Z4038⟩,⟨Z528,(R Z2006 u111 111),Z3538,Z4147⟩,⟨(R u82 (R u65 Z864 65) 82),(R u108 (R Z2275 u106 106) 108),Z3813,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1248,(R Z2673 u20 20),Z3931,Z1248⟩⟩,⟨⟨Z300,(R Z1794 u97 97),(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128),Z4059⟩,⟨Z555,Z2043,Z3617,Z555⟩,⟨Z953,(R u110 (R Z2377 u106 106) 110),Z3845,Z953⟩,⟨Z1343,(R (R Z2724 u55 55) u61 61),(R Z3952 u14 14),Z1343⟩⟩,⟨⟨Z353,Z1854,Z3324,Z4104⟩,⟨(R u13 Z726 13),Z2076,Z3703,(R u13 Z726 13)⟩,⟨Z1058,(R Z2460 u44 44),Z3882,Z1058⟩,⟨(R Z1441 u96 96),Z2783,Z3973,(R Z1441 u96 96)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1917 34),Z3463,Z4124⟩,⟨(R u32 Z796 32),(R u108 Z2198 108),Z3774,(R u32 Z796 32)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2604,Z3910,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨(R u32 Z1623 32),(R (R Z2910 u119 119) u128 128),Z3998,(R u32 Z1623 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
