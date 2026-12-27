import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2457617 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449571) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 811043) (lf 14564368533) (lf 1121531562716496056)) (node (node (lf 10671480967) (lf 14630559834) (lf 10671480967) (lf 10671480967)) (lf 12416622741) (lf 1558296054712647754) (lf 3309861)) (node (lf 118208171532435) (lf 68723839311901) (lf 1585320401323032608) (lf 3539297)) (node (lf 103914654638235) (lf 119860459298954) (lf 138004616011947) (lf 10201186328))) (node (node (node (lf 9597689991) (lf 12482797626) (lf 9597689991) (lf 9597689991)) (lf 15503515783) (lf 135804250415303) (lf 139104127525053)) (node (node (lf 12013707411) (lf 16643981413) (lf 12013707411) (lf 12013707411)) (lf 1107986675685277846) (lf 1810525) (lf 3359035)) (node (lf 119309428072601) (lf 811075) (lf 1859683) (lf 3391859)) (node (lf 1288046537603203086) (lf 14832771277) (lf 876647) (lf 10469621788))) (node (node (node (lf 13422895238) (lf 827456) (lf 13422895238) (lf 13422895238)) (lf 7315234859) (lf 66526426882121) (lf 3326211)) (node (lf 117110136316053) (lf 136901614297241) (lf 105181121517887267174711324) (lf 3260741)) (node (lf 32437673615379) (lf 98531217785703672605851654) (lf 7047274567) (lf 3391869)) (node (lf 18144022470681) (lf 53331750395921) (lf 8121131093) (lf 10603839518))) (node (node (node (lf 13624270987) (lf 15033172046) (lf 13624270987) (lf 13624270987)) (lf 102816485367955) (lf 119311441666201) (lf 3277079)) (node (lf 30238650327047) (lf 102816351084699) (lf 139103053717661) (lf 3490135)) (node (lf 102815008776339) (lf 15638012103) (lf 66527500755017) (lf 14630469648)) (node (lf 35736342700049) (lf 117661972979858) (lf 16577781943) (lf 1335363)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 1859747) (lf 9003002018649834406036) (lf 16980598971)) (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 16443154581) (lf 122610379350171) (lf 3309863)) (node (lf 118209782210711) (lf 139100905971869) (lf 123710025212113) (lf 3342691)) (node (lf 121508719763613) (lf 6241755211) (lf 1126029664987136202) (lf 15369175064))) (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (lf 2751782921) (lf 9076798002144061571270) (lf 1139548160517701820)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 35737953558581) (lf 53332555816989) (lf 3522875)) (node (lf 7969822186296669536392) (lf 1745097) (lf 128658163130530) (lf 3309941)) (node (lf 122606352326807) (lf 15906480269) (lf 15906709713) (lf 10469810204))) (node (node (node (lf 2885787659) (lf 16643981376) (lf 2885787659) (lf 2885787659)) (lf 1400975) (lf 66526426865689) (lf 3514795)) (node (lf 1237015) (lf 136351858475160) (lf 139103322218715) (lf 3342663)) (node (lf 50031738707987) (lf 127008023044231) (lf 128108608643271) (lf 3383707)) (node (lf 18144022437905) (lf 123159329734856) (lf 139104933028053) (lf 10604027934))) (node (node (node (lf 7453250302387237781643) (lf 15704342606) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 837768498751226002) (lf 136903762026649) (lf 3244315)) (node (lf 84022336846697872777953286) (lf 1126003273486450858) (lf 9298154428528259072156) (lf 3391835)) (node (lf 120409073901723) (lf 14027399305) (lf 15638257865) (lf 15435874320)) (node (lf 88521357631641) (lf 6241820755) (lf 66528305946681) (lf 14362632278)))) (node (node (node (node (lf 1105927) (lf 123157516910646) (lf 1105927) (lf 1105927)) (lf 1482915) (lf 1540279456911474710) (lf 1135045110511911098)) (node (node (lf 1812127763) (lf 126458870415456) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828630) (lf 122610245001371) (lf 3162419)) (node (lf 7896026205551422750854) (lf 175926223011896) (lf 123710025113761) (lf 3244397)) (node (lf 8117414157133615939724) (lf 7315529805) (lf 1126029114627145898) (lf 138548666662936))) (node (node (node (lf 13355901063) (lf 128655343566906) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 9076798002144061472918) (lf 2023647)) (node (node (lf 29139004497941) (lf 138554169589866) (lf 29139004497941) (lf 29139004497941)) (lf 66524816023607) (lf 68725987057749) (lf 3440961)) (node (lf 17044376608779) (lf 1876181) (lf 958565) (lf 3408249)) (node (lf 122606218076303) (lf 5302214727) (lf 15839592656) (lf 136349911810076))) (node (node (node (lf 5033287691) (lf 14630469699) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 103972048106303450790821912) (lf 3178765)) (node (lf 30238650343447) (lf 1414163272303001642) (lf 139103053766861) (lf 3457359)) (node (lf 87421711769739) (lf 1646665) (lf 135805190037703) (lf 286736)) (node (lf 53328528793617) (lf 5839151123) (lf 1135043461982748884) (lf 136350046027806))) (node (node (node (lf 13691363466) (lf 123159664394326) (lf 13691363466) (lf 13691363466)) (lf 3825639445) (lf 136903761928345) (lf 3359007)) (node (lf 118207768879251) (lf 1548349) (lf 14967070935) (lf 3178845)) (node (lf 8043618172539944263826) (lf 1663051) (lf 7315742819) (lf 85772107743256)) (node (lf 88521290514584) (lf 6241820693) (lf 1693419987324829752) (lf 15033720928)))) (node (node (node (node (lf 1543626759) (lf 128655075131446) (lf 1543626759) (lf 1543626759)) (lf 10847144912192706764834) (lf 135804250415315) (lf 1711436585662906428)) (node (node (lf 5570256915) (lf 15435874405) (lf 5570256915) (lf 5570256915)) (lf 100617327796375) (lf 9224371956933029675162) (lf 3408183)) (node (lf 84628054252200188107210772) (lf 1441187618913452064) (lf 1013431976714764448) (lf 3285391)) (node (lf 17044242358287) (lf 7315496973) (lf 15906726093) (lf 100066027552796))) (node (node (node (lf 40133852274697) (lf 639040) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022219) (lf 66526426882133) (lf 3195139)) (node (lf 99516071190675) (lf 66524816023577) (lf 68725987057693) (lf 3547567)) (node (lf 50029725442067) (lf 43435608825863) (lf 2007269) (lf 3539321)) (node (lf 999887088878043278) (lf 1712209) (lf 203417436438578) (lf 100066161770526))) (node (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (lf 3691405331) (lf 123709622509769) (lf 3195157)) (node (lf 47832447000599) (lf 103916399648939) (lf 123709890928797) (lf 3342675)) (node (lf 120407060603027) (lf 7047159881) (lf 1044962122311188646) (lf 524304)) (node (lf 53328528777241) (lf 118211795902611) (lf 16712130775) (lf 12482723875))) (node (node (node (lf 43432789811215) (lf 128657222615126) (lf 43432789811215) (lf 43432789811215)) (lf 12685058227) (lf 9150593986187708924056) (lf 3490079)) (node (lf 100615582834823) (lf 68723839311931) (lf 1843297) (lf 3408225)) (node (lf 1286173) (lf 99740291179273090748661770) (lf 7181262891) (lf 100065759117336)) (node (lf 1335331) (lf 16443416787) (lf 136905641107641) (lf 15704342563))))) (node (node (node (node (node (lf 1138823) (lf 16912769148) (lf 1138823) (lf 1138823)) (lf 1368227) (lf 16443482325) (lf 1121530463204868280)) (node (node (lf 86871016292486) (lf 15369715802) (lf 86871016292486) (lf 86871016292486)) (lf 16443187381) (lf 1558296054712647706) (lf 3326245)) (node (lf 118209782145171) (lf 103916399665309) (lf 1585320401054597152) (lf 3162467)) (node (lf 121506840682651) (lf 128656552321162) (lf 130307900137643) (lf 117657945423896))) (node (node (node (lf 10134560903) (lf 12482887738) (lf 10134560903) (lf 10134560903)) (lf 127005875298439) (lf 119311441649815) (lf 1139548161054703836)) (node (node (lf 10403111059) (lf 16644874360) (lf 10403111059) (lf 10403111059)) (lf 1107986675685179542) (lf 53332555817045) (lf 3391803)) (node (lf 6789122479188201341064) (lf 630857) (lf 7181492323) (lf 3424627)) (node (lf 88521357615255) (lf 15906513101) (lf 876623) (lf 117658213859356))) (node (node (node (lf 13423018121) (lf 1876032) (lf 13423018121) (lf 13423018121)) (lf 7315365933) (lf 66526426882073) (lf 3350935)) (node (lf 117110136348821) (lf 136901614280857) (lf 105181121531399715324264476) (lf 3293509)) (node (lf 32437673615371) (lf 127008023060679) (lf 7047274535) (lf 3416479)) (node (lf 18144022470673) (lf 53331750363153) (lf 68727597867093) (lf 117658348077086))) (node (node (node (lf 11476885643) (lf 827470) (lf 11476885643) (lf 11476885643)) (lf 102816619585683) (lf 136903762043033) (lf 3424537)) (node (lf 47830836371463) (lf 138001260109995) (lf 139103053652125) (lf 3539287)) (node (lf 120407194820755) (lf 13490512009) (lf 66527500754985) (lf 15033171984)) (node (lf 53328528744465) (lf 119860996235410) (lf 16577650871) (lf 639011)))) (node (node (node (node (lf 1335435) (lf 12214452278) (lf 1335435) (lf 1335435)) (lf 368675) (lf 1761367) (lf 16846250203)) (node (node (lf 1543675923) (lf 138553095848026) (lf 1543675923) (lf 1543675923)) (lf 9002857885867424759956) (lf 121510733439179) (lf 3244331)) (node (lf 118209782145159) (lf 103916332548252) (lf 123710025212065) (lf 3211625)) (node (lf 6936696433977169445004) (lf 7315497035) (lf 1126029664987136170) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 12483076154) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 8191327264458147414166) (lf 1139544861982818492)) (node (node (lf 14161240211) (lf 136354877866086) (lf 14161240211) (lf 14161240211)) (lf 31339772813337) (lf 68725718605909) (lf 3350935)) (node (lf 7969822190145161576584) (lf 1876169) (lf 827491) (lf 3342709)) (node (lf 122606352326799) (lf 5436465227) (lf 1941737) (lf 15369207836))) (node (node (node (lf 5033271307) (lf 16912449600) (lf 5033271307) (lf 5033271307)) (lf 1368207) (lf 66526963769417) (lf 3547567)) (node (lf 17044108140563) (lf 136351858458776) (lf 123709890977949) (lf 3162443)) (node (lf 50031738707979) (lf 126458200129735) (lf 128108608643239) (lf 10200743952)) (node (lf 35736342749209) (lf 1728595) (lf 139104933028021) (lf 15369224222))) (node (node (node (lf 42333143965709) (lf 16643981390) (lf 42333143965709) (lf 42333143965709)) (lf 837769598262853778) (lf 136904298930377) (lf 3391773)) (node (lf 84023517546404981246148614) (lf 1126003273486450842) (lf 15101321435) (lf 3440987)) (node (lf 120409073868947) (lf 15638143177) (lf 16712016073) (lf 15704342544)) (node (lf 123705863954589) (lf 7852433491) (lf 1693419988130267224) (lf 14630469667)))) (node (node (node (node (lf 1006706695) (lf 12214640694) (lf 1006706695) (lf 1006706695)) (lf 1876149) (lf 1540279456911376406) (lf 2072701)) (node (node (lf 3422740499) (lf 128657893703776) (lf 3422740499) (lf 3422740499)) (lf 1396146674501730326) (lf 120410684874907) (lf 3277107)) (node (lf 1253401) (lf 1441187618913452064) (lf 123709890896033) (lf 3309933)) (node (lf 8117414155484147122316) (lf 5436448781) (lf 1941613) (lf 86871887822876))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 12550758539) (lf 9076798001593970114710) (lf 16779231454)) (node (node (lf 10182981059645284720658) (lf 138555109113976) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 66524279136281) (lf 53332555767837) (lf 3473729)) (node (lf 32437673631771) (lf 125358554317000) (lf 1876195) (lf 3424633)) (node (lf 122606218043535) (lf 5302214671) (lf 7852417075) (lf 138548935098396))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 123709622509781) (lf 3457297)) (node (lf 47830836387863) (lf 1414163272303001626) (lf 121510733389981) (lf 3539279)) (node (lf 102815008792731) (lf 5973352521) (lf 135805190037671) (lf 1335312)) (node (lf 53330676293663) (lf 6107586579) (lf 1117027413064843444) (lf 138549069316126))) (node (node (node (lf 1171471) (lf 14362124374) (lf 1171471) (lf 1171471)) (lf 7852204085) (lf 9150593986187843240136) (lf 3408159)) (node (lf 87421443301511) (lf 35738222026805) (lf 14967070879) (lf 3244381)) (node (lf 8043618172539944263818) (lf 50033081294923) (lf 7315742763) (lf 86871619387416)) (node (lf 123156108132508) (lf 7852433429) (lf 136905775456473) (lf 1876131)))) (node (node (node (node (lf 2617368583) (lf 136351656640566) (lf 2617368583) (lf 2617368583)) (lf 10847144904496058220550) (lf 119311441748119) (lf 1711436585126035516)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 135801968418983) (lf 9224371956933029609626) (lf 3424567)) (node (lf 84628054252196339615170568) (lf 581699) (lf 1013431976714698912) (lf 3309935)) (node (lf 1288047087694594070) (lf 14027432139) (lf 139104127639757) (lf 102265050841116))) (node (node (node (lf 40134926082057) (lf 14362001472) (lf 40134926082057) (lf 40134926082057)) (lf 1053944578863022218) (lf 53332287348809) (lf 3227907)) (node (lf 99516339626131) (lf 66524279021593) (lf 68725718556701) (lf 3178821)) (node (lf 32437539397643) (lf 56630687899719) (lf 1892455) (lf 3187075)) (node (lf 999887088878010510) (lf 53331750412365) (lf 203416228479026) (lf 102265185058846))) (node (node (node (lf 10403029131) (lf 16912449603) (lf 10403029131) (lf 10403029131)) (lf 92484965266054652776169490) (lf 136904298930391) (lf 3227925)) (node (lf 30238650327059) (lf 103916399648923) (lf 139103322218701) (lf 3359063)) (node (lf 102814874558603) (lf 5973286921) (lf 1108013067185733798) (lf 548880)) (node (lf 35736342732817) (lf 120410819158163) (lf 16712130743) (lf 12483584058))) (node (node (node (lf 43432789794827) (lf 136353804124246) (lf 43432789794827) (lf 43432789794827)) (lf 12148170901) (lf 1794139) (lf 3522847)) (node (lf 118207768879239) (lf 33539064504349) (lf 53332555800657) (lf 3440993)) (node (lf 33537051025421) (lf 129207314784459) (lf 138004616012003) (lf 102264782405656)) (node (lf 319523) (lf 14295916693) (lf 1121531563521933528) (lf 15704809578))))) (node (node (node (node (node (lf 1204359) (lf 102266795671606) (lf 1204359) (lf 1204359)) (lf 1400995) (lf 14832803989) (lf 16980599019)) (node (node (lf 10035389081661512728588) (lf 126458467762266) (lf 10035389081661512728588) (lf 10035389081661512728588)) (lf 12685058197) (lf 1558296054712582170) (lf 3162407)) (node (lf 100615985488007) (lf 139100906021045) (lf 12986944727638820388896) (lf 3260771)) (node (lf 121506572230805) (lf 1679437) (lf 138004481728683) (lf 119856968712216))) (node (node (node (lf 11208302727) (lf 117660227125306) (lf 11208302727) (lf 11208302727)) (lf 1035927981061849222) (lf 118211661586583) (lf 1139548161054703804)) (node (node (lf 12013723795) (lf 16912449637) (lf 12013723795) (lf 12013723795)) (lf 1107986125593821334) (lf 53332555817037) (lf 3440955)) (node (lf 7969714099905612644488) (lf 11953940565911115726914) (lf 106993846205060452603936802) (lf 3506547)) (node (lf 88521357615247) (lf 14027432077) (lf 843855) (lf 119857237147676))) (node (node (node (lf 1138699) (lf 15435874368) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 66526963769429) (lf 3416479)) (node (lf 954862087250813074) (lf 101717040857240) (lf 123709890978005) (lf 3342661)) (node (lf 50029859659787) (lf 118210990497927) (lf 6913024071) (lf 3441021)) (node (lf 35736342749213) (lf 15101206733) (lf 68727597867061) (lf 119857371365406))) (node (node (node (lf 13624369291) (lf 1876046) (lf 13624369291) (lf 13624369291)) (lf 837769598330101922) (lf 136904298930389) (lf 3490073)) (node (lf 47832447049751) (lf 138001260044443) (lf 9298167940976811344076) (lf 3293529)) (node (lf 102815008776331) (lf 14564335817) (lf 13282128667113555558440) (lf 827408)) (node (lf 53330676293657) (lf 119861130453138) (lf 1117028512710705334) (lf 1335374)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 368681) (lf 48934106587159) (lf 16846250171)) (node (node (lf 1812111379) (lf 15033213024) (lf 1812111379) (lf 1812111379)) (lf 1499191) (lf 121510733439131) (lf 3309867)) (node (lf 7895918115861830975622) (lf 138551150198964) (lf 123710025179345) (lf 3309929)) (node (lf 8117288054694580748428) (lf 5167996941) (lf 1062978719843958954) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 15369453626) (lf 13355835527) (lf 13355835527)) (lf 7046897705) (lf 9076798002144061571222) (lf 2056439)) (node (node (lf 14161436819) (lf 138553901154406) (lf 14161436819) (lf 14161436819)) (lf 35737953558569) (lf 68725718605901) (lf 3375425)) (node (lf 7969822190145161560200) (lf 1745101) (lf 860261) (lf 3252619)) (node (lf 87421577519247) (lf 5436465223) (lf 1941713) (lf 126454307012636))) (node (node (node (lf 1812062219) (lf 639043) (lf 1812062219) (lf 1812062219)) (lf 11476983951) (lf 66526963769369) (lf 3383707)) (node (lf 30238247673875) (lf 1531963) (lf 139103053766869) (lf 3342667)) (node (lf 85232590957988797898440714) (lf 117661167575174) (lf 135805324288199) (lf 10469212176)) (node (lf 53328528793625) (lf 6107603027) (lf 136905641074869) (lf 126454441230366))) (node (node (node (lf 9887797121271134789642) (lf 16912449614) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1482805) (lf 123709622395033) (lf 3490077)) (node (lf 87421443301523) (lf 1126003273486385306) (lf 15101321431) (lf 3490139)) (node (lf 120409073868939) (lf 14564270217) (lf 1117020816129425608) (lf 16643981328)) (node (lf 123705863954585) (lf 6241853525) (lf 1693419988130267192) (lf 14631067738)))) (node (node (node (node (lf 2617319431) (lf 15369420854) (lf 2617319431) (lf 2617319431)) (lf 15302295714) (lf 1540278906820018198) (lf 1711436585663037532)) (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 1396146124410372118) (lf 9224371956933029675210) (lf 3391797)) (node (lf 31338296188951) (lf 175926223011872) (lf 123709622460577) (lf 3342701)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 13429720636300764741676) (lf 10469269532))) (node (node (node (lf 7305658333200028598407) (lf 138550948364346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15772115115) (lf 1777753) (lf 3162371)) (node (lf 10182981059645553156114) (lf 66524816023605) (lf 68725987057741) (lf 3506497)) (node (lf 50029859676187) (lf 1630279) (lf 1908965) (lf 3449251)) (node (lf 720663361889681550) (lf 5302181903) (lf 203417436569682) (lf 10603487262))) (node (node (node (lf 5033385995) (lf 15435874371) (lf 5033385995) (lf 5033385995)) (lf 3959857203) (lf 136903762043093) (lf 3522833)) (node (lf 30238247673863) (lf 1414163272302936090) (lf 139103053766813) (lf 3162451)) (node (lf 120407194837147) (lf 7047094345) (lf 1108013067185963206) (lf 12214255632)) (node (lf 18143888220177) (lf 102157552558725185994768402) (lf 1135041811574325428) (lf 12214255651))) (node (node (node (lf 17043571204107) (lf 15369683030) (lf 17043571204107) (lf 17043571204107)) (lf 93091568025198314593337364) (lf 8265118743802991411352) (lf 3440927)) (node (lf 100615985504407) (lf 35738222026797) (lf 14967038111) (lf 3318163)) (node (lf 8043618171440365453450) (lf 58829979639883) (lf 59930565173323) (lf 10200834072)) (node (lf 123156108132504) (lf 14564368595) (lf 136905775456441) (lf 15435874339)))) (node (node (node (node (lf 2617434119) (lf 138550679928886) (lf 2617434119) (lf 2617434119)) (lf 12282290311) (lf 122610110881991) (lf 139104664527037)) (node (node (lf 10134659219) (lf 15704342629) (lf 10134659219) (lf 10134659219)) (lf 828762948696850582) (lf 9224362949183415074970) (lf 3506487)) (node (lf 84628054252200188107210760) (lf 614467) (lf 1013431976446263456) (lf 3482023)) (node (lf 1288047087694594062) (lf 14832738507) (lf 16980484301) (lf 10469507100))) (node (node (node (lf 9740205152083657170950) (lf 14630469696) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094009387) (lf 66526963769431) (lf 3260675)) (node (lf 99516339658901) (lf 101717107974297) (lf 68725718491165) (lf 3195205)) (node (lf 50029725442059) (lf 56630687948871) (lf 7047274595) (lf 3219847)) (node (lf 999886538786652302) (lf 53331750412361) (lf 2007157) (lf 10603724830))) (node (node (node (lf 10403045515) (lf 14362001486) (lf 10403045515) (lf 10403045515)) (lf 102816619602099) (lf 123709622509721) (lf 3293461)) (node (lf 47830836371475) (lf 103916399583387) (lf 123709890863261) (lf 3408215)) (node (lf 120407060603019) (lf 14027399367) (lf 1108012517094375590) (lf 638992)) (node (lf 53328528777233) (lf 120410953375891) (lf 136905775440087) (lf 524323))) (node (node (node (lf 43432789794823) (lf 138552827412566) (lf 43432789794823) (lf 43432789794823)) (lf 16443154611) (lf 51133398278219) (lf 3178789)) (node (lf 118209782161559) (lf 68723570860061) (lf 1585320401323098192) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 120410282221707) (lf 130307900334283) (lf 10201071640)) (node (lf 352291) (lf 14832836821) (lf 1121531563521933496) (lf 16643981347))))) (node (node (node (node (node (lf 1335431) (lf 12214337590) (lf 1335431) (lf 1335431)) (lf 1466531) (lf 16443416725) (lf 16980599003)) (node (node (lf 10035389081661512728584) (lf 128657491050586) (lf 10035389081661512728584) (lf 10035389081661512728584)) (lf 16443220149) (lf 1558295504352788506) (lf 3227943)) (node (lf 118208171532423) (lf 139100906021021) (lf 123710025212121) (lf 3309923)) (node (lf 121506840682637) (lf 5436448843) (lf 129207851638955) (lf 123155503644696))) (node (node (node (lf 13355786375) (lf 119859250413626) (lf 13355786375) (lf 13355786375)) (lf 3825541159) (lf 122609976533143) (lf 1139548161054572732)) (node (node (lf 14161207443) (lf 16913309820) (lf 14161207443) (lf 14161207443)) (lf 1515577) (lf 68725987057755) (lf 3506491)) (node (lf 7969822190145161576596) (lf 1679561) (lf 126459139874978) (lf 3539315)) (node (lf 122606352326811) (lf 15906611405) (lf 201217742258254) (lf 123155772080156))) (node (node (node (lf 1006739467) (lf 15704342592) (lf 1006739467) (lf 1006739467)) (lf 1400999) (lf 53332287332377) (lf 3449251)) (node (lf 954862087519248530) (lf 136351858475188) (lf 123709890977997) (lf 3211591)) (node (lf 50031738740763) (lf 127007083520135) (lf 135805324288227) (lf 3539325)) (node (lf 53328528793629) (lf 15101206729) (lf 112434676557187076642734132) (lf 123155906297886))) (node (node (node (lf 13624500363) (lf 15435874382) (lf 13624500363) (lf 13624500363)) (lf 819754100241744018) (lf 123709622493337) (lf 3522841)) (node (lf 47832446984199) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3359067)) (node (lf 120407194820747) (lf 15638077641) (lf 16712016103) (lf 1875984)) (node (lf 53330676293649) (lf 5973385299) (lf 2039929) (lf 14362001443)))) (node (node (node (node (lf 89070240874630) (lf 119858981978166) (lf 89070240874630) (lf 89070240874630)) (lf 10773348927599370633250) (lf 1540279456911474758) (lf 16846119099)) (node (node (lf 5570207763) (lf 15369764960) (lf 5570207763) (lf 5570207763)) (lf 1396146674501828646) (lf 121510733373595) (lf 3326251)) (node (lf 7896026202252887867526) (lf 138551150149788) (lf 123710025179297) (lf 3178861)) (node (lf 8117414157133615939732) (lf 6241787981) (lf 1126029664986939562) (lf 136349643374616))) (node (node (node (lf 11208417415) (lf 126456320278586) (lf 11208417415) (lf 11208417415)) (lf 1400875) (lf 9076770979996205891734) (lf 2056415)) (node (node (lf 7748434236364146507923) (lf 136355146301546) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737953558553) (lf 68725718605853) (lf 3408193)) (node (lf 1269787) (lf 1876173) (lf 893029) (lf 3375481)) (node (lf 122606218076311) (lf 5436465167) (lf 1908945) (lf 128653330300956))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (lf 11409866894) (lf 66526426767385) (lf 3178761)) (node (lf 47830433718291) (lf 33539064487963) (lf 121510733455517) (lf 3359055)) (node (lf 87421711769747) (lf 126457260597382) (lf 128108608413863) (lf 10603446288)) (node (lf 35736342749201) (lf 6107619411) (lf 139104664330421) (lf 128653464518686))) (node (node (node (lf 112710479093899) (lf 119861129461846) (lf 112710479093899) (lf 112710479093899)) (lf 4094074931) (lf 136904298930329) (lf 3522845)) (node (lf 100615582834835) (lf 1126002723126591642) (lf 15101321375) (lf 3539291)) (node (lf 8043492070650799079562) (lf 15638012041) (lf 1925227) (lf 16912449552)) (node (lf 123705863938201) (lf 7852466261) (lf 1693419988130136120) (lf 15033172003)))) (node (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 1368103) (lf 119311441748167) (lf 1711436585663037500)) (node (node (lf 3422773267) (lf 138553498501216) (lf 3422773267) (lf 3422773267)) (lf 101717107957911) (lf 8191345281055680184474) (lf 3359031)) (node (lf 48929945346057) (lf 175926222979104) (lf 1013431976714764496) (lf 3162479)) (node (lf 1302559) (lf 6241755149) (lf 16980484331) (lf 10940022812))) (node (node (node (lf 13745036271623) (lf 548928) (lf 13745036271623) (lf 13745036271623)) (lf 15771984011) (lf 53332287348821) (lf 3187075)) (node (lf 86321931657363) (lf 66524816023593) (lf 53332555702301) (lf 3522881)) (node (lf 32437539397651) (lf 47834058006599) (lf 1941733) (lf 3506553)) (node (lf 999887088878043286) (lf 12322785372643846045710) (lf 203417436569650) (lf 10940039198))) (node (node (node (lf 5033517067) (lf 15704342595) (lf 5033517067) (lf 5033517067)) (lf 3959873587) (lf 119311441764505) (lf 3178773)) (node (lf 47830433718279) (lf 1414162721943142426) (lf 139103322218709) (lf 3277139)) (node (lf 102814874558611) (lf 5436416009) (lf 1108013067185963174) (lf 12482723856)) (node (lf 35736342732825) (lf 120410953392339) (lf 16712130791) (lf 12215148598))) (node (node (node (lf 43431850270727) (lf 126458199326806) (lf 43431850270727) (lf 43431850270727)) (lf 12416622771) (lf 9150562459341049888920) (lf 3473695)) (node (lf 118208171548823) (lf 35738222026781) (lf 1008928926708973726) (lf 3375457)) (node (lf 8043618172539877081226) (lf 50033081278475) (lf 7181459531) (lf 10939990040)) (node (lf 123156108116120) (lf 14832804051) (lf 136905641238745) (lf 15436374118)))) (node (node (node (node (lf 4764917767) (lf 12482773050) (lf 4764917767) (lf 4764917767)) (lf 15503646887) (lf 122610110881943) (lf 139104664395965)) (node (node (lf 10403094675) (lf 15705350250) (lf 10403094675) (lf 10403094675)) (lf 1107986675685277862) (lf 9224371956382669815962) (lf 3522871)) (node (lf 119307817394313) (lf 680003) (lf 1013430876934635680) (lf 3359091)) (node (lf 1288047087694561294) (lf 15906480331) (lf 1135037413930598604) (lf 10469531676))) (node (node (node (lf 110511187370119) (lf 15033172032) (lf 110511187370119) (lf 110511187370119)) (lf 3020251149) (lf 53332287348761) (lf 3293443)) (node (lf 117108525703317) (lf 136901614297269) (lf 105180088500219139439820828) (lf 3227973)) (node (lf 50031738724379) (lf 47834057990151) (lf 57731273482279) (lf 3375485)) (node (lf 1318945) (lf 53331750412305) (lf 8389599349) (lf 10603749406))) (node (node (node (lf 11476787339) (lf 14630469710) (lf 11476787339) (lf 11476787339)) (lf 100617462112403) (lf 136903762043081) (lf 3211543)) (node (lf 47832446984211) (lf 138001394393259) (lf 139103322218653) (lf 3424599)) (node (lf 120409073885339) (lf 14564270279) (lf 1908841) (lf 14362001424)) (node (lf 53330676293661) (lf 119861130461395) (lf 16577781975) (lf 1335360))) (node (node (node (lf 10671480971) (lf 123159932829786) (lf 10671480971) (lf 10671480971)) (lf 12685090997) (lf 51133398278171) (lf 3227941)) (node (lf 100615985488019) (lf 68723839311925) (lf 1585320401323098144) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 129207314768011) (lf 130307900334251) (lf 10201096216)) (node (lf 417827) (lf 16443449557) (lf 1121531563521802424) (lf 16644333688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19c245ac3650665 0x22de35686718e92 0x11343c548b98336 0x22f63a486ac9177) (w 0x66a45fc8b70629 0x20cc0e988c1828e 0x1ada461c8890fa2 0x231618b86b78c96)) (q (w 0x22ee45588bb1121 0x19e418b86490d69 0x232639a8732918f 0xc5c2f688cb8d62) (w 0x233e2308332919b 0x1ccc468c7350df5 0x17bc46ac50311a7 0x23660e9850291af))) (q (q (w 0x67c46dc6710ded 0x237e3a4872e91bb 0x1bdc350c7490d41 0x238e465831691c3) (w 0x237c34b48e58bde 0x239e15382a091bf 0x19ea474c39b1169 0x8d4127467b8c96)) (q (w 0x3e410e82a291d7 0x23be07288c091db 0x23c618982f70f49 0xa82479c2350f75) (w 0x3ec21848f58192 0x23e60a3819c91ef 0x73c3b148fb83a6 0x7a43d148fd83a6)))) (q (q (q (w 0x113443787830952 0x6fc2818501087a 0x1a4639d869091ff 0xa3a480c1090379) (w 0xbe418849038562 0x734068819e920b 0x242635086ac920f 0xbe4189890b85a2)) (q (w 0x1324425490d83a6 0x16c2487c83d107e 0x1cb432d49118b2e 0x146c1fa88e88cb7) (w 0x13ac24d84990a32 0x1bcc39686be9227 0x155a25fc4bf064a 0x118c3004915843e))) (q (q (w 0x17762b385dd122f 0x162248cc5e30c65 0x22dc0cf491b8b2e 0x1d0c37c491d862a) (w 0x1824175491f8e82 0x177c3194921860e 0x249607b81b69247 0x3a493c0f70375)) (q (w 0x24ae03f89298fd2 0x24b622e80f70249 0x3a492c4f51249 0x24c63eb892f80fe) (w 0x1cfa497c803125d 0x1bfc37e49338c9a 0x140449bc6b5126b 0x1b4638e86d09273))))) (q (q (q (q (w 0x1a6a49dc3c70a39 0x236c280469b8c8e 0x1d043a186ae927b 0x3a4a0c315127f) (w 0x1b9a4a1c15902ba 0x251637b86e78e92 0x1a8a4a3c6490d4d 0x252633986a38e86)) (q (w 0x209a4a3c9470dd9 0x3a4a1c7db1286 0x55c0ad87ed8fda 0x1cfa4a1c94302be) (w 0x24e418a494b8dce 0x253e401800e929b 0x3a3efc7df001d 0x1f6c00747f18fe2))) (q (q (w 0x25460a781510fb7 0x1a0c19286430d89 0x136c26b833292a7 0x115e22b88ce92ab) (w 0x24b2467c9370629 0x240b8492d83da 0x1fcc007417182e6 0x1fce3a4869682e7)) (q (w 0x17ba4abc8df0525 0x1adc18a49599196 0x25763f986ac92b7 0x178c150495f8526) (w 0x258e324869c92c3 0x188a4b2c6790526 0x1b7a4b3c5370a72 0x25ae33a89698e6a)))) (q (q (q (w 0x1d2436d496d8826 0x19d24b8c72f12df 0x1f5c00749738d36 0x2034158887a92eb) (w 0x87c15249779076 0x25ee268833292f3 0x2044406843d1035 0x25fe4b786f692fb)) (q (w 0x19e24c0c7430e81 0x118c2ff46798c92 0x1b6e45e86da9307 0x204441f82b11129) (w 0x192437e8500917b 0x21d43f482148c93 0x1fa635d83248dfb 0x261629b85390c49))) (q (q (w 0x200e45388030429 0x190e10786430d05 0x18ca341c05d049d 0x29c24c49878c12) (w 0x262e03f81b89313 0x5844c6c0ed036d 0xbac03182e8931f 0x1f5c4c7800e9323)) (q (w 0x5a40de47d7900a 0x264e11987f0931f 0xa924cac3dd0859 0x1fb24cbc203040e) (w 0x26660b4816502c2 0x5944cdc07f0379 0x183411a858e933b 0x26863518698933f)))))) (q (q (q (q (q (w 0xb4a4d1c29505a6 0x181c31949a584ae 0x26a60b181b6934f 0x1d2436749ab81fe) (w 0x26b61e389548d9f 0x1b744d7c7430dd1 0x22b24d9c4831363 0x1cf432c49b58ace)) (q (w 0x26de1e784828cb3 0x26b640a89ad1039 0x67a4dcc56710ed 0x87c2ad49bb92da) (w 0x26fe10f824e937b 0x27063e685a50f81 0x1f3a4e1c3cf1109 0x1eca4e2c7c10b46))) (q (q (w 0x1eb24e3c2f905ee 0x20f24e4c82f05ee 0x22c24e5c60f079e 0x67a4e6c7af0602) (w 0x159c4e049cf918e 0x8cc34182ec93a3 0x265c00746838c5e 0x61406349978bc6)) (q (w 0x21120c2c09f080a 0x21da4e9c8390b4a 0x3a4eac85d0b4a 0x148c3e747e58fca) (w 0x275e13d80c68a47 0x27663d3813510fd 0x1eb24edc27d04d1 0x277641787cd0266)))) (q (q (q (w 0x277e29a85390bf9 0x278607782630541 0x1e9c44b84af10fd 0x27962df85ee93c7) (w 0x2792323c6470e66 0x1cd439147338e5e 0x1c7a4f2c6a50e47 0x279e35687498e92)) (q (w 0x3dc4f4c1e9036d 0x127c1ce838293d7 0x16fc30c49ed8932 0x1916322874113df) (w 0x27c618987418d5e 0x18644f9c93f0625 0x27de49f861893eb 0x27e639087430d31))) (q (q (w 0x1864499c9330e3d 0x1416469850493f7 0xbaa2cfc5370b3d 0xb4a4fec27704fe) (w 0x280618989ff9212 0x1cec31a4a0384ae 0x281e2af85ec940b 0x17ba2e0c5c10bdd)) (q (w 0x16fc3e84a09889a 0x1c863a187209417 0x21ea506c7490e5d 0x21f443b85bf0bae) (w 0x193438f85b6941f 0x10238fc6ad04a2 0x177c43d4a1186da 0x176443b4a139156))))) (q (q (q (q (w 0x211a509ca130bae 0x1f4a50ac8af0562 0x94414e4a0b9416 0x18dc31a8000942f) (w 0x58c4c481bc8c6b 0x16e231bc6310c5a 0x95c16849898b7e 0xa4c46f85f09433)) (q (w 0x287611d824e9437 0x1a5c50fc2570521 0xc4c326c6ad0c9a 0x814127469785f2) (w 0x1e3a50eca1d0406 0xb52510c2af0562 0xabc4024a239212 0x192e32586a8944b))) (q (q (w 0x1aa642e85d910d5 0x113428282b31411 0x82429985268a0b 0x289e350873e9413) (w 0x28a603180650b21 0x164c2c54a2b8c5a 0x28be18b883e945b 0x17e02f80610b21)) (q (w 0x162a518c2b1062d 0x8bc1274a338b2e 0xbc43134a35842e 0x26841474a378b7a) (w 0x28e62cb86229343 0x203251dc2b10f79 0x16ea51ec5db0bb2 0x175c2934a3f84ae)))) (q (q (q (w 0x290e2f085269483 0x6da4bdc4cd12f5 0xffc2e94a45814e 0x29260b58498948f) (w 0x292e31482870c45 0x293650e8063049d 0x16c2527c3f907c1 0x164c2d84a518ad2)) (q (w 0x1aec39d86d494a7 0x295619283d50dab 0x1b2a52bc5bd0bdd 0x16fc43646cb8e76) (w 0x296e2af855894b3 0xd3a52ec2b31091 0x297e219842d06be 0x1e72530c4c70665))) (q (q (w 0x255c2f64a6385fa 0xbc019843292af 0x299e1fe833294cb 0xcca2b6c56d0b61) (w 0x201a534c45308b2 0x29ae15382b30546 0xcca536c1eb0a35 0xa0c2ea4a6f88d6)) (q (w 0x2982538c5fb0c02 0x110c2f74a61898a 0x16e253ac5bf14e7 0xfdc1f149fb93f6) (w 0x29e611b824e94ef 0x1aea3bbc777001d 0x1aee1928001140a 0x29c2502c3c70665))))))) (q (q (q (q (q (q (w 0x146253dc5fb0a72 0x83a53ec51d0742 0x95c405495392a6 0x146c1b2851894ff) (w 0x2a0e1ff86229503 0x2a16437813f0f45 0x13fa543c35f0699 0x115c47b4a89919e)) (q (w 0x2a2e264862691ef 0x13fa546c95d062d 0xe7424c4a8f91b6 0x34c0cd4a91893e) (w 0x2a5612f82a09527 0x67254bc7430ce5 0xbe40e782d31292 0x149e2ef85269533))) (q (q (w 0x2a6e1b983770d75 0x2a761b3835d0ab5 0x2a4c54fc94905a9 0x116c2164aa18266) (w 0x125403283829547 0x25cc0cf4aa58932 0xc041894aa78522 0x25664ac83129553)) (q (w 0xbaa555c1e10ea9 0xf3c4064aad82d2 0x2abe27984f5101e 0x2ac6209897f0a05) (w 0x2304374ca970dd1 0x17f254bc147090a 0x119c1994ab38bae 0xae418b4ab588da)))) (q (q (q (w 0x29be2328a6e956f 0x1212502c3c51409 0xba255cc375026a 0x140a55dc27d050e) (w 0x2afe0ce8abd91b6 0x66a560c079077e 0xf5c1c04ac38266 0x251427f4ac58666)) (q (w 0x1bfc3924ac78906 0x1b32564c6ed0b6a 0x41bc86410d56 0x2b360aa81b89597) (w 0x1b82567c1bf0625 0x2b46148896392c6 0xa42569c2f105d9 0x2b560cd897392e6))) (q (q (w 0x1b7e36f88d109fd 0x2346208896b033d 0x66a56bcabd0335 0x2b66072896d92da) (w 0x4a256dc3bd0a05 0x1b141924add8182 0x2b7e49f861a8d8b 0x2b8617c81e50626)) (q (w 0x1852571c5a90bf5 0x1bfc3704ae5923e 0x6f40f6810e8dc3 0x1adc5544ae78372) (w 0x1ae434f4ae98e02 0x10a4018842c8d3f 0x2bb617e82d295d7 0x2bbe575834f0851))))) (q (q (q (q (w 0x236e28088db0339 0x145a578c43509fd 0x25142804af388b6 0x2bde072819a95eb) (w 0x1042571cae30a2d 0x2bee37d8af992d2 0xc9257ec3710b21 0xcc1a646bf8d7e)) (q (w 0x17ea57fc5550aae 0x131c24a4b018ace 0x16f430c4b0386f6 0x2c1e0a38484960b) (w 0x2bba361c6c30649 0x1b541924b0988b6 0x1bb637f86ec8dab 0xa42585c16d093d))) (q (q (w 0x2ba427f4b0d81ca 0x1624033838095d3 0x232c1894b0f8b16 0x2c4e1b885889623) (w 0x2c5628d83fd0a39 0x157c2f54b178c62 0x2c6e2b385b09633 0x67258ec2b912b1)) (q (w 0xbc14f4b1f80f2 0x2844eb4b218542 0x9a610382688143 0x174a2e8c5390ba1) (w 0x14e42ea45d38a72 0x14a610485288bab 0x8ea133c20704cd 0x80c112423b840a)))) (q (q (q (w 0x9ae103826a844b 0x276a132c20704c9 0x17844de49d7840e 0x276e29c8a46937b) (w 0x290a520c2091481 0x8242934a438412 0x291e2eb8b008a4f 0x8c2579c4ed15e5)) (q (w 0x14b42b2423183fa 0xde618e83788acb 0x96a2e3c5310b8d 0x14bc2ca425b83fe) (w 0xf5618f83d48b2b 0x86210dc1fb0435 0xc6c1a0421983f6 0x149610085248683))) (q (q (w 0x29e2545c6071515 0xae45354a7980fe 0x2b2e18e8aca94d7 0x254dc31d1535) (w 0x1904000463f8c7e 0x18e631c80008c83 0x231dc63b0001 0x19f410740018c7a)) (q (w 0x19f633f820e8c7b 0x9d2107c681041d 0x1af419242758d2a 0xc9636083248cff) (w 0x169a340c71b0b4d 0x1d0c33545a78e2e 0x9d63a182748cd7 0x194a331c7350cc5)))))) (q (q (q (q (q (w 0x1bfc33246538e3a 0x19b637f866c8ccb 0x199a32ac6b90ca9 0x1ae433746678d72) (w 0x1a5639d87028cdf 0x169a342c73b0d09 0x1cf431c45a78e76 0x19fe39e867e8c73)) (q (w 0x18ea343c72d0d0d 0x1cb433e463b8e5a 0x1ae639686be8cfb 0x235ec7190e09) (w 0x1c6419240018e32 0x197637a865c864b 0x18fa35fc6f50dc9 0x1bd4361463f8dea))) (q (q (w 0x1a3e355868e8d83 0x3a320c6ab0c81 0x84400742038406 0x826104800e8423) (w 0x3a0fcc1f9001d 0x81c0074205840a 0x1aae3f0800e840f 0x3a361c7b7001d)) (q (w 0x1e5c00746e58fee 0x1bfe3ff800e8deb 0x3a381c7fb001d 0x1c10a400f8ea6) (w 0x2e0058214800f 0x1492006c00d0429 0x14a210ac52b0642 0x70455045258a66)))) (q (q (q (w 0x1c160e88ac08a53 0x10e622084390d81 0x2bb238bc6a305a5 0x1c1034719827e) (w 0xbdc189471b8016 0x15842b189528e3b 0x158e374819c8ac3 0x1cb62f789710821)) (q (w 0xa4238bc7170ce5 0x4d457b47358d3e 0x167e2cf85b08e77 0x190239ec15305d5) (w 0x1d0e0cf80e301ba 0x1d4e30d894b0909 0x1e5e19f83370d75 0x1ede08280ff0411))) (q (q (w 0x3123f0cadf0629 0x6340c8809d050a 0x190438440c5836e 0xc5c46585f08323) (w 0x5d23fbc5b10abe 0x94447347fb800a 0x16c42c987e08fff 0x110c57c47e18ace)) (q (w 0xf4c54d48e78cea 0x2b062c986149543 0x1042576c94b0905 0x110c06984831362) (w 0x3643964af9879e 0x2c062eb86328e5b 0x1862591c6e90905 0x2bb617e813f15da))))) (q (q (q (q (w 0x12042da85750c29 0x1adc18c45759302 0x1c642d984828633 0x1b6c18b4b258c32) (w 0x2c9e19a84148db7 0x2ca629085930b11 0x1862595c3f90c4d 0x16fc25783011282)) (q (w 0x2cb618386269283 0x239a597c1db1281 0x36420848e781a6 0x23d612888f49663) (w 0x2342396c2b30e59 0x2cce22180d30392 0x2c3a59ac7210b69 0x34c2084b378b2e))) (q (q (w 0xc4c51b85ee9673 0x1b8c4b786b70e5e 0x2cf62f086329677 0x2cfe2ca86c10e25) (w 0x64410a4b418486 0x2aa425789f68323 0x103c2a285b493ef 0xa442d985ee9687)) (q (w 0x2d1e0e48a92968b 0x19c45a4c6ad156d 0x2d360f689269697 0x2562576c4af15d9) (w 0x2d4615c8b4f85f2 0x2bfa5a9c5c90c45 0x16f42ff4b558ace 0x2c925abc619054e)))) (q (q (q (w 0x10b2592c4af027e 0x12bc2414b5987ae 0xa1c3144b5b826a 0x2d7e14385d296bb) (w 0x1baa5b0c25105d5 0x2b242404b638e46 0x2d962af85b09593 0x2d9e37588c90bd6)) (q (w 0x120438384ab0d81 0x16d41d88337042a 0x1cbc4b78749081e 0x15b42af853b0bd6) (w 0x15bc2cc8b670b62 0x2d9e1e785bf070a 0x2d7e3118b5f0c51 0x2a225b4c39d0b11))) (q (q (w 0xeb427e4b6b83be 0x25a437c840f16db 0x103a5b7c6eb135e 0xeac1d884fd12fe) (w 0x18ca5b7cb6f0902 0x8b42b24b7189ea 0x2dce1e78b6e845b 0x2dd627a80f70859)) (q (w 0x138627084e30665 0x2a0a5bbc5210b75 0x2de65af8a8387fa 0xae45bdc1e50625) (w 0x10a405383e296fb 0x90c2ca4b7f8862 0x16525c0c6150c32 0x15a42aa4b838e22)))))))) (q (q (q (q (q (q (q (w 0x2e1e1a185df170b 0x294a5c4c5df0ad9 0x2e2e2f586150abe 0x18ca5c6c27d05d5) (w 0xd742d84b8f8c1a 0xd0c2ad4b9186c2 0x17ac11685ee9727 0x2e5633f870b045b)) (q (w 0x13025cbc59716bd 0xf52260c6b90de6 0x1ae62db85b50136 0x1bce2cc837b0b11) (w 0x182c5ccc4f10c65 0x18525cec5df1737 0x1d244c085b51652 0x18ca594c72f0e62))) (q (q (w 0x2e862ef8b9f8c16 0x18645d1c91f09fd 0xc4c49b84fe974b 0x1b043898b80974f) (w 0x1b5636a86b89753 0x2eae2ae83610aad 0x2daa57dcafb09fd 0xd242184b6b85ee)) (q (w 0x9e41334bad8bbe 0x2ec617782ed175f 0x2ece1b2836b1221 0xbb25dac6ad062d) (w 0x2ac1f04bb782b6 0xdec5818bb98936 0x2c0e275832d098e 0x146a5ddc0a90541)))) (q (q (q (w 0xcf42074bbd940a 0x2ef42298518977f 0xd745bf4bc189da 0xd0c5bf4bc38652) (w 0x167a5e2c3290bbe 0x2e2a5e3c3270ad2 0x126a5c5c9811192 0x240558bc98706)) (q (w 0x28225e5caa507c2 0x165c4888b0f0ad2 0x2740634bcd8c0a 0x18ca5e7c12b025a) (w 0x133c1994bd189e6 0x16f455944cf89a6 0x26041898619054e 0x140438086f90d6e))) (q (q (w 0x8c2269c7e10772 0x2eb23f0c67d0d16 0x159c2694bd3820e 0x140448f861a89a7) (w 0x9a25eac4b905fa 0x2f5e15282a304ee 0x2f6e0828bd98446 0x17f25eec2a7062d)) (q (w 0x37420a4bdf854e 0x182c37943d187a2 0x117c22a83328de7 0x15541af8afe97c3) (w 0x11c4234833297c7 0x291c2018a7097cb 0x22d25f3c5670bae 0x29c245ac3fd0742))))) (q (q (q (q (w 0x16c25f4c3290ad6 0x2ee424a4beb8b32 0x2fb62cd83329773 0xc525f7c2f90625) (w 0xafc2fe4bf185f2 0xc143134bf38b96 0x99a5fbc5cb17eb 0x2fe617482ed0152)) (q (w 0x29c6194836714e1 0x1552581c60b1605 0x98c1524bfb8abe 0x173415f85fe97fb) (w 0x9741754bff8c62 0xa1c2ea4c018606 0x30163028b009807 0x2442603c55f1221))) (q (q (w 0xf345504c09940a 0x302e17c8a889543 0x2a1a606c6050c65 0xf3c5df4a878062) (w 0x303e5028bea977f 0x134a608c6e70901 0x3440cd4c1385f2 0x305e49a8502982b)) (q (w 0x294a60cc2c10bfd 0x1cfc27e86150772 0x2c92529c4a70dee 0xfd45dc4b2585fa) (w 0x1b2419183409837 0x15404886411596 0x103c2408483003e 0xfe419943238822)))) (q (q (q (w 0x1fa436583788d93 0x2cc621f8b30983b 0x181c4bd8b530665 0x307e05282ea96a7) (w 0x4c60ce81310e85 0xd02610c5bd0c05 0xd06208840f003e 0x1814199859b16bd)) (q (w 0xc8e1e783229847 0x294a612c6051471 0x2e2c37d4a539632 0x2e2e27f8b198df2) (w 0x165c5d98a8308e5 0x294e3978a52984f 0x294c4b787491685 0x25825a1c3cf0b7e))) (q (q (w 0x13fa614c5b704a2 0x19fc36348d391a6 0x30ae19484e68d8f 0x67a616c5b30521) (w 0xe745334c2f81ca 0x30ce1cf85b09863 0x165c5d98a830665 0x30de4628700986b)) (q (w 0x30e6193832d08e5 0xc8a2cfcc330b3d 0x13fc37b896f0dce 0x158e2b184829867) (w 0x16ea61dc69304b5 0x10f42814c3d84a2 0x31061fa83e2987f 0x2d7a621c6e10e49)))))) (q (q (q (q (q (w 0x185a622c32d0b3a 0xf3c2084c478ae2 0x312e1e7840e9893 0x2342626c5bf12b1) (w 0x6da627c0d3079e 0x26c420a4c5181fe 0xae44724c538902 0x25546114c5583c2)) (q (w 0x315e2e585fe9847 0xcca62cc5cb0c4d 0x3445534c5b8806 0xccc1d385b098bb) (w 0x31862b3855498bf 0x16c2631c0ad07c1 0x31962ce86230bee 0x191627f86450df1))) (q (q (w 0x2e92633c5db0c65 0x2e8c30a4ba58972 0x31ae07a81ba98d3 0x191e27f86470df5) (w 0x1802636c13f0905 0x29c1014c6f8bb6 0x168c4054c71805e 0x31d61bf8c739032)) (q (w 0x30ca605c4a71815 0x30dc2814c77894e 0xbb263dc2b918f3 0xbdc4674c7d8466) (w 0x32060a7897498ff 0x2ba2641c45d0861 0x12e45444ae98972 0xf3c5634c858602)))) (q (q (q (w 0x322615c881a990f 0x2fc2645c23505dd 0x186a646c4a71272 0x5446404c8f85fa) (w 0x2b7e56f8bf09903 0x206a648c23905dd 0xae45d34c938b7e 0x50c3204c95889a)) (q (w 0x9cc30c4c978282 0x2fc2139c2ff0626 0xcca17fc2f91446 0x2daa64cc4dd09b2) (w 0x18c44c74c9b8952 0x32760e28314931f 0x327e176827905dd 0x328640b85a51015))) (q (q (w 0x2c4ba4ca38bbe 0x31ca652c815001a 0x329e31685ad0b16 0xbb425389430f31) (w 0x201458c82f10602 0x1adc5f885bf062a 0x140c4888701103a 0x202c2d183bf1032)) (q (w 0x1d5440381e7194e 0x1b1a653c8110c5a 0xc8c1a084ad0956 0xc8e1e786e712de) (w 0xd062d8857b0c65 0x1b1e3dc81cd1715 0x169440b85df0681 0x1b1a1a0c5a31032))))) (q (q (q (q (w 0x16fc253834109ea 0x2e1c3bc881b1022 0x205422b8be108b2 0x169440b8327086a) (w 0x168c40c8911103a 0x16d21a0c36b06ca 0x206c10a86c78b7e 0x20443608a6f0e0e)) (q (w 0x120425384ad0956 0x20341e78c4b0762 0x25bc37387490682 0x10d44098809102a) (w 0x20742d28351064e 0xd942d188191222 0x16fc116434186d6 0x1b04537870d1036))) (q (q (w 0x129c25684ab1022 0x10d44098809102a 0x20742d28351064e 0xd942d188191222) (w 0x32a61a0872f06d6 0x206c2d885bf1581 0x32a45b9881114de 0x10d440a83410e7e)) (q (w 0x2064488881d064e 0xd061b583650b46 0xae40f088c50e8d 0x164c40387550c2a) (w 0x206c3bc85b10b7e 0xc9c40a8a6f08da 0x168c40c8911103a 0x1d52655c36b06ca)))) (q (q (q (w 0x2c6427e8cad877e 0x16fc6558811086a 0x20641b28911103a 0xbb2657c36b0b46) (w 0xc04402879902be 0x7942698c1305e2 0xd04123880f100e 0x1de440685b10af6)) (q (w 0x2f9422f85550ab6 0x2044657881b0bae 0xd7c19388151956 0x244440e85a5102e) (w 0xdac1b285a31032 0x34c03c88dc8683 0x7941df87b90a06 0x18cc403875509e6))) (q (q (w 0x117c3bc8811101a 0x20542eb8be508d6 0x169440b8327086a 0xd04654880f0c16) (w 0x2e52654c5a31032 0x12c40f383bf11aa 0x1de246ac5a5096a 0x2354408846d18aa)) (q (w 0x204c40488070eaa 0x16fc1a08351086a 0x244440e8ca91036 0xdac2d1881906ca) (w 0x129c5c543419016 0x12a4563446d8b7e 0x2e2e0038ca491ab 0x20325cac1d10ea9))))))) (q (q (q (q (q (q (w 0x13d4557880b16de 0x129c2368b950f72 0x17ac2908bfa955f 0x25bc390872f0b6a) (w 0x1de406984110dba 0x16945b38817156a 0x203440587b9079e 0x2abc40884ed09de)) (q (w 0x202440a881b0b7e 0x31cc1a084351026 0x159c40b4aaf8c62 0x202c60785a517f7) (w 0x2054652c46514de 0x159c5f58be09953 0x16945b98817101a 0x129c4058435102a))) (q (q (w 0x2abc6548beb9022 0xfd424e4aaf98e6 0x1c14199812f07fa 0x15543aa85990afa) (w 0x10d440a85670b62 0x18c43178c730682 0x13cc3dc84eb1022 0x32a640585a5102e)) (q (w 0x1d5424e812f0e09 0x18bc2d885550afa 0x1ee427588110c62 0x202c2d2881709e6) (w 0x32b665685029957 0x157c2f58737126a 0x16fc1fe83f51956 0x2e54654881b08e6)))) (q (q (q (w 0x13cc40588110f72 0x2abc40784eb09e2 0x2abe6398341086a 0x13ac2788ca9184d) (w 0x1d525cac62f18e6 0x1ee409a8ca98e0a 0x309c3cc84f51016 0x311461184e31022)) (q (w 0x205461a8341086a 0x32ae31785971506 0x17dc5048b691471 0x203c6558caf8ace) (w 0x24442cb8c35172a 0x20543178aaf103a 0x32bc61a4aaf98e6 0x18ca5cac9110b2e))) (q (q (w 0x202a2f9c5b10be6 0x2034655c4a716e6 0x16645378be11022 0x20545ca881d0be6) (w 0x17ce5578c73086a 0x129c5a18b730645 0x1d52191c5bf14a6 0x203422b877903c6)) (q (w 0x23242f583550646 0x2c6430a84fd0e8a 0x202440a84a708da 0x16fc21a88130faa) (w 0x12041d8880a8647 0x1cfc4b786e71896 0x202a236c3cf0c2a 0x1ee4627874580f2))))) (q (q (q (q (w 0x12bc3cc81eb0eaa 0x1de440681bf08da 0x204455a8a690a36 0x20741fe85bf0646) (w 0x164c2cc85970666 0x15bc1a08435102a 0x1ee2191caaf18e6 0x514408879914da)) (q (w 0x121c25084a7095e 0x1c1c1b8863f0902 0x148410a80930b12 0x10442da85b9003e) (w 0x1f5440483cf1896 0x2adc403446d8ade 0x146c22e81bf0ef2 0x294e25084a71022))) (q (q (w 0xaec01d80b50235 0x96c33e80c9164a 0xf3413784331752 0x16d42db83cb07a6) (w 0x1a54348865b042a 0x1de45c0870f0e22 0x2054534845d070a 0x10d440987d51012)) (q (w 0x16fc30c86150486 0x2ea41e187548077 0x1a5410a85b5079a 0x13f41c88b810e1e) (w 0x294c30a803b1022 0x24d4236880d1712 0x25bc37387491302 0x1cdc35b86670c96)))) (q (q (q (w 0x17ac39c872f0e62 0x10d440988090b7e 0x157c5578c730ade 0xc8c2b6853b0b62) (w 0xd0440a85f31036 0x309c5c486328077 0x207461a8c4512aa 0x17cc40d83230076)) (q (w 0x2abc6398341102a 0x46e17c88068077 0x1adc4c08a530c32 0x157c2f587390e62) (w 0x10d419185bf0b62 0x2014302881d155e 0x9be639803b0c1a 0x9bc40d845b17d5))) (q (q (w 0x31cc01d8605103a 0x1814655881c84df 0xaec65288108577 0xec6398435102a) (w 0x121a15dc26f101a 0x18fc0a5880b0762 0x7c10a80930e0e 0x312c20885b50b72)) (q (w 0x1cbc4b786e70e92 0x15b42af853b0bd6 0x206c19185bf0b62 0x9bc40683cf0576) (w 0x1814306881d100a 0x1f5440488150076 0x31cc2b78341086a 0x126409782d48077)))))) (q (q (q (q (q (w 0x20141fe83f505f2 0x1bcc11782350666 0x201c31985470b16 0x205c3058341102a) (w 0x1ce432585ab0b4a 0x157c21a85bf0bd6 0x30d44bd8c448127 0x2ad40f8426f8c16)) (q (w 0x329c31b8159162e 0x1564125822112ea 0x31d42be858317c6 0xff41fa84950932) (w 0x24c2d885990666 0x2abc21a85a5102e 0x179c137881d0c16 0xd04639803b101e))) (q (q (w 0x2c0440d8923102a 0x182c40585a5102e 0x31cc557803b101e 0x24e124858e8077) (w 0x2ad44068c4f0ef1 0x9be21a881514d2 0x12545dc84190c65 0x304c40342bb8c16)) (q (w 0x2c943cc81e908f2 0x18cc0df860d100a 0x120c0978341036e 0x106c2d288170bbe) (w 0x129c1e58b6f101a 0x1c12191c4351022 0x8dc0344385828e 0x404640893112ea)))) (q (q (q (w 0x1e642ef8433020e 0xc8c5b98b25101a 0x1be432586e71302 0x129c27e87010dee) (w 0xe143dc83a50772 0x22d419682bb101e 0xe6c4cf8805102a 0x1d541e288110746)) (q (w 0x169440b84350076 0x18145808c448577 0x205445a82bb103a 0xaee01d85a5102e) (w 0x1ee2191c2470ab5 0x13c427a880f070a 0x163c191856708e6 0x201415d862f0c62))) (q (q (w 0xf143aa8811133e 0x10d419683a30736 0x169440b803b0682 0xc8e28683c88577) (w 0x10661a082bb0076 0x27ba20dcb731019 0x177c20d446d85f2 0x205c21a84a70c66)) (q (w 0xffc51c881d0b4a 0x22d41a082bb0666 0x201a20dc8150076 0x2ca423cc5ef0572) (w 0x1ee22a3c5bf079e 0x19ec0978153163e 0xbe439c818f100a 0xae44ac85ef05e2))))) (q (q (q (q (w 0x12bc3cc88071556 0x1de43aa85470b7e 0x2ad428a881b101a 0x106c408846514d2) (w 0x28e424a881d101e 0x100401d88b5086a 0xaec19983f507fe 0x106620c88150682)) (q (w 0x203420dc4a716e5 0x205455a84571022 0x2aac5a84547886a 0x10d440d85bf100e) (w 0x11941e4457d8ef2 0x201440785470afa 0x1814306860b103a 0xaec199803b0832))) (q (q (w 0xf2220cc8150682 0x151e01d83410576 0x161c2f9c5af0ab1 0x25d41108081049e) (w 0x232423c465b82c6 0x196c3dc8b470cea 0x1de43aa812f0b7e 0x2ad424c881b101a)) (q (w 0x151c275846514d2 0x182c63a8a39103a 0x205c01d88b5086a 0xccc1fa83ff0b4a) (w 0x106440a83410576 0x72403c826e88f3 0x205455a87790eaa 0x203c01d83410792)))) (q (q (q (w 0xf22137c2bb08f2 0x9bc3dc81b90a2a 0xe0403280610646 0xd0415d841908f2) (w 0x8d4176403b8076 0x202a15dc60d04df 0x3b40de403b8076 0xec639441982c6)) (q (w 0x1bdc4b78c4a8077 0x151e25384fd08f3 0x8dc32dc225049d 0x1c3e3708c4a8d23) (w 0x26ca388c2790c4d 0x17ba4d9cc4b079e 0x15cc30b4a538572 0x29263078a48955f))) (q (q (w 0x2ade24d80ab0929 0x26ea58bc6090c51 0x303c53749bb81a6 0x18143144b1988ca) (w 0xc545f882f1103a 0x79c28187010d6e 0x267c3aa8807100a 0x2c6c1dc88b50736)) (q (w 0x2c6440884350b32 0x20642d288170ace 0x2ca640a880b0b46 0xf2458d857f049d) (w 0xd3457f802d0066 0x159c58c8b2917c2 0xec1a088150bae 0x169440b85a31032))))))))) (q (q (q (q (q (q (q (q (w 0x1c143dc4b299016 0x8d4176812f02a6 0xc0440287990c1a 0x1adc18a8bf105e2) (w 0xefc0f385030e02 0x20745a1c8070eaa 0x2d4617c8c4c968f 0xff41ff8c25168d)) (q (w 0xd0421a88150666 0x2d1e40585a31032 0x20645a18c0d1039 0x30e4210841d0b46) (w 0x2ca45a3803b09f2 0x18ca210c4351016 0xbfa5a1c5890aa2 0x12643dc81cf025e))) (q (q (w 0xfd40dd8755100e 0x23a428a8381100a 0xb411782350736 0x16c440e80030062) (w 0x15345bc834d0b16 0x205431985df0aa2 0x20445a18b290682 0x20642d288170842)) (q (w 0x30c401d880b0b46 0xec1a088151686 0x169440b85a31032 0x308c40e454d9016) (w 0x73c402814705fe 0x1d541178235065a 0x15241278b0f100e 0x203c3dc802d0066)))) (q (q (q (w 0x13ac277834d0b62 0x20542a6841d0a1a 0x168c40c803b0682 0x204459485a5102e) (w 0x31322a4c80b0842 0xbe43bc8a6b03c2 0x201c3aa845d0846 0x2d9c607880d0a9e)) (q (w 0x202440a832d078a 0xec1a084351026 0x2ca440d85a5102e 0x207431684211022) (w 0x203c30688050c0a 0x202c2d188190c16 0xec55a857c8077 0x1814306881d100a))) (q (q (w 0x2ca42d18819102a 0xee40584211022 0x16fc4038c550ea9 0x165c55a881d0ef2) (w 0x204401d85490b32 0x2064594881b0842 0x10d440a880b0b46 0x54c0f581b88077)) (q (w 0x2514240434189de 0x5844ba442189fe 0xe7c1c0454982ca 0x18b42a6c5910b16) (w 0x154640a8b8a8a9f 0x15f62eb85df12f9 0x113421f8a3d1035 0xbb405482e891d3))))) (q (q (q (q (w 0x29ae038818c947b 0x2ca637b896f1891 0x174a5a1c1350339 0x14942ae4b4787f2) (w 0x2dce0ee879296cf 0x2e06303897b0931 0x99a5c5c2570b6d 0x85c50d4b9584fa)) (q (w 0x286e2aa855d0abe 0x16d2585c60f1615 0xe6c1e44a0d941a 0xff430584989753) (w 0xc525dcc3330706 0x9e41874beb9446 0x257e4af83169863 0x81a62acc410861))) (q (q (w 0x4044d44c75814a 0x32961ee8a5e9353 0x2ee2653c2331761 0xa8a548c49f1522) (w 0x80c1274bb9843e 0xabc4af4cab840a 0x32c612b828e995f 0x6ea659c1e50f09)) (q (w 0x76c18a4cb5820e 0x26841694cb785ee 0x32e608081b69343 0x1dda65dc36b0ab5) (w 0x6e265ec7830202 0x31542194cbf82ce 0x18941d384e69983 0x27942dc4cc38c4e)))) (q (q (q (w 0x331e12b85b8998b 0x10c2034c18700d1 0x300a0c3c36b06c2 0xb42ae461f8c3e) (w 0x183c1764cc98056 0x10b41a18a909997 0x1c842dd4a918866 0x58c05381bc999b)) (q (w 0x41407f8928999f 0x126c1fb83e099a3 0x43a585cb0b19a7 0x294a66ac0030012) (w 0x334c24f4a538886 0xa7c0828c7499a7 0x2cac5c04cd78546 0x155a266c329099a))) (q (q (w 0x16fc4454b2b8ace 0x336e13c826899b3 0x164266ec1510371 0xd21cfc58b073e) (w 0x3942084cdf8696 0x1ef40e8875899c3 0x2b445984ce3907e 0x1f0409987a095a3)) (q (w 0x12e427f4ce59046 0x33a60728aa699cf 0x20b400580070fb5 0x5a430782ee99d7) (w 0x33be04081ba99db 0x58c4c64cf181e6 0x33d649a872499e7 0x33aa67bc43d158d)))))) (q (q (q (q (q (w 0x99c1734ceb801a 0x33ee119820499f3 0x29da67ec16505d9 0x2c361448d891a) (w 0x1f2c00687cb000e 0x189420185d294ef 0x343ef4cff8c52 0x340642180070016)) (q (w 0x842681c0810fbd 0x2bb2682c07f0102 0x1fc6814d078b7e 0x34261df85009a07) (w 0x1f7a469c8d30bdd 0x127a685c16102ca 0x2eac1a64d0d815a 0x211419e883a869b))) (q (q (w 0x3446521854e9a1f 0xba2576c3cf15d9 0xcd42ae4d1384fe 0x33de1e78cf69a2b) (w 0x344a68bc0a90549 0x12a43d94d1384ee 0x7b40dd4d19894e 0x26bc4db4d1b89de)) (q (w 0xd3c19483e29a3b 0x1dc268fcc410862 0x1e12690c7b1089a 0x9a2691c889089a) (w 0x9dc1524d25815a 0x34a610e8bd69a4f 0x1e6a695c5250aad 0x32e2696c8290952)))) (q (q (q (w 0x58465c4d2f829e 0x1fc0074cb989ea 0xcc62a4d318102 0x2040de4a6594ca) (w 0x13d4699c10718ab 0x14162df85049a6b 0xa9269bc109132d 0x140a69cc5e3043a)) (q (w 0x18342a64d3b877e 0x34fe2538ac69a7b 0x3302665c1691995 0x12e44454d41805a) (w 0x1db26a1cd190f4a 0x1dba6a2c86b077e 0x18b46604d478b7e 0x1b7e36f8c489983))) (q (q (w 0x352631982e5049d 0x34f26a5c0f31955 0x8d42c84d3d846a 0xcac29a8afe9a9b) (w 0x27b26a8c5331a9f 0x291600484f3148a 0x354e193832909d1 0x2a024f1cd4313c5)) (q (w 0x25bc3994d539aa6 0x128421a85188e67 0x18346954d558bde 0x25ec2734d2b8c5a) (w 0x100c27083a112aa 0xdfc0ae849a9aaf 0xd6c00a803c9ab3 0xca45028bc6802b))))) (q (q (q (q (w 0xd6e2768c82807b 0x28e62cb8b5d1471 0x2d763128d570c51 0x18925e3c4eb1549) (w 0x320e30485cb060a 0x175c6abc5a10f99 0x79461b84fe9ab7 0x2f9415387730f7a)) (q (w 0x356c2fd85fd086a 0x30de25085cb0f96 0x18c416181f11275 0x11ac26f85fb0c06) (w 0x16ac61b87c712aa 0x320c1d385970f9e 0x18243e585cb17ee 0x320e2d087ce88d7))) (q (q (w 0x29da6aeca050a2d 0x356c3e7446b88d6 0x18b413f86250b2e 0x356e2e585fb0c06) (w 0x189c315862f15c5 0x30946414ae392aa 0xbdc09f8a029907 0x13843e287931407)) (q (w 0x1f1c0f28c8312f6 0x1ef43b987b915c6 0x9fc2fa82c3057e 0x291c3e687cb054e) (w 0x18922fac56b0b96 0xbc42918ae38b2e 0x192c39182d30b76 0x4fc63686ef0dd6)))) (q (q (q (w 0x13843e28793079e 0x320c3e584a112f6 0x17643dc87c304ae 0x17d42ff862d0bb6) (w 0x291c3e68d5b0ad6 0x11ac3dd8a770b96 0x1f2c4aa8c828a47 0x1f342fb8c828beb)) (q (w 0x326c3de4c838ace 0x25ec27087c50f26 0x1f342fa87c71906 0x1f2c2b585670bee) (w 0x148c21a846b0f76 0x29bc61b87c68beb 0x22d448887cf0b3a 0x1f2c45a85b10f96))) (q (q (w 0x17de2fa852314ee 0x17f261bcab31aad 0x188c315862d04fe 0x95c56846238b96) (w 0x1ee415383cf01b2 0x181c5f985fd0f8a 0x2b462e587bb0c5a 0x2b44313827f186d)) (q (w 0x29bc3e187730f8e 0x188c2ce8be117ca 0x29dc2e58c250f9e 0x11ac29185f50bee) (w 0xdd4242446b8f96 0x17d62768b088a47 0x17de0af860f0931 0xf8c5bf8005069d))))))) (q (q (q (q (q (q (w 0x2c2625387c495a3 0xcca396c4430e59 0x1dea61bc5990ad2 0x1de2641c8330886) (w 0x31b264dc81b0886 0x110c3c34d57879e 0x10fc44a4d5b887a 0x1e0a6afcd5b0f1e)) (q (w 0x1dca6b0c871089a 0x345c6284d63889a 0xd9c62d4d1781fe 0x13bc28e8a7d0a32) (w 0x316e13e8d2486cf 0x34960b181670405 0x21ea6b2c3cf090d 0x21726afcd5f1ac2))) (q (q (w 0xa7a6b3c781087e 0x265c4944d6984fa 0x35b649986169ad7 0xdf6263837d092d) (w 0xd86214836115dd 0x9a26b7c3f907c5 0x35c6151829f014a 0x1c26b9c3690081)) (q (w 0x654314805b0752 0x2ad449d43a9831e 0x310c2dd4d75864e 0x30526bbc3cf1892) (w 0x16944544c158382 0x6f412682ee9af3 0x98c15086310c5a 0xcf44e14d7b81fe)))) (q (q (q (w 0x80a6bec4110826 0x8cc63a4d7f82c2 0x1b326c0c2eb05da 0x79c3e346cd8d1e) (w 0x244a47ec8fd0e9e 0x29a428e4d838996 0x8e01180409b0b 0xcca6c3c0bd0259)) (q (w 0x77c4a64d898b9e 0x3cc4ba494d85ee 0xc2c3144d8b81da 0x29062998a409b1b) (w 0x149a521c5331485 0x100c30f45278a66 0x1236055848c8c3f 0x2fda5f9c5db17e5))) (q (q (w 0x4246684bf78c12 0x240627a890099a3 0x15f247ec8fd19c5 0x356c6b0457d8bc2) (w 0x56114801499c7 0x2d32114c0f51b15 0x13cc20c4b4d89ea 0x2b362798acc8833)) (q (w 0x1c6a4d4c4f51351 0x13cc667471b801a 0x33ce2798cf2999f 0xdf251cc6051471) (w 0x42c69c437d89d6 0x2f0e1b28bc29a73 0x33025f4c32b17d1 0x14dc61b4cc18c5e))))) (q (q (q (q (w 0x17d62ec85f4986f 0x309a5c4c5d91711 0x181461a4c278c0a 0x2f6e0028bda986b) (w 0x133260ec31d1839 0x14d41b344cd8662 0x32160ef8c8486cf 0x1582522c1631489)) (q (w 0x183c66045618a5a 0x2f6e2f08bda9983 0x1332653c009194d 0xc9c5e644cd8c0e) (w 0x32560f28c94979b 0x33aa548c4f11521 0xc044fa4ceb905a 0x1cce3998c4a9ab7))) (q (q (w 0x1fea6b0c4a10931 0xefc3b747fb8006 0xefc3d04d8b90da 0x3fc54a4d8f8e9a) (w 0x364e1cd83809b23 0x36561978537161d 0x2b452f4d978a66 0x366e28187c69b33)) (q (w 0x140148cdb0539 0x36760a78c5099b7 0x322c2c5850a49 0x2eec6284d919b22) (w 0x1fc66e4bbb81fe 0x33764a589ee98a3 0x21a6cfc0f5036d 0x874101407780ee)))) (q (q (q (w 0xa1c2fe4da199ae 0x3696134829c9b47 0xa826d3c0bd0329 0x36a62ed85fd04fa) (w 0x27ba5dcc5e11771 0x346554dab85fa 0x2c00686fe9b5b 0x15726d7c8a3000e)) (q (w 0x36c6292834d869a 0x36ce43f8c4910e1 0x21f26dac375090d 0x28e44254db78b7e) (w 0x36ee1fc842c9b73 0x252e5ad894b0c31 0x25826dec05d0105 0x13b45c74dbf81fa))) (q (q (w 0x33fe3048cfe9b83 0x370e2f184f1171d 0x2be26e2c4dd14d1 0x229a6e3c135095e) (w 0x253a6e4c8a30b7e 0x2c00686ff0b7e 0x8226e4cdc9000e 0x14cc003800b001a)) (q (w 0x373612e871a9b97 0x17526e7c00d0405 0x12bc44445d587f2 0x34c6244dd18f62) (w 0x326e64d880c9ba7 0x34360b58d0d05d5 0xbba1ffc3ff0ba1 0x9741734dd59b9a)))))) (q (q (q (q (q (w 0x37341504dd78606 0x18926edc02f1bb3 0x1743614ddd8c12 0x3786306858a9bbf) (w 0x31226f1c2f105d1 0x9fc53b4de58886 0x37a66898bf89bcf 0x93a52dc33514b5)) (q (w 0x56c6eb4deb843a 0x37b605182a09baf 0x1dca6efc0291bbd 0x40c4b04def81fa) (w 0x37c610f829e92c3 0x17846ec4df38bc2 0x24ce49989ee9bb3 0x1f026fac3d71ab9))) (q (q (w 0x4245dc4df7867a 0x37ee10f834c9bf3 0x14943168dfd97b6 0x31863168c609bff) (w 0x372a6b6cd6d0b6d 0xafc6e54e019a26 0x182418282ea9c07 0x381e3a083149c0b)) (q (w 0x32f620581071979 0x1e24005800d0eed 0x189a704c789000e 0x331416b4e0b8c0e) (w 0x126c24a812f0796 0x2c0038702998b 0x812706c89f001a 0x1f92707c00d000e)))) (q (q (q (w 0x2194006800b000e 0x384e12f829e9c23 0x23e470ac1330f49 0x16844174e17833a) (w 0x18145194e199062 0x386e2d08e0c9467 0x16dc70ec7230ce9 0x38862d188669c3f)) (q (w 0x51c70a4e238b42 0xdd61ba8a969c2b 0x389607280d10f05 0x2c00680070fe1) (w 0x63c02d80709c4f 0x168c4114e29832a 0x168c3c04e2b9062 0x168c4354e2d8f1a))) (q (q (w 0x168c4304e2f915e 0x51c3c94e319126 0x168c42f4e33827e 0x38de09a879a9c6b) (w 0x1dec3dd80d31049 0x1de4069880c9c73 0x7343b14e3b9c4a 0x2c0074e3d8392)) (q (w 0x389e4478e269c7f 0x2c00680070dc9 0x3941494e419136 0x39160998c149c87) (w 0x391e15781cb0625 0xb4416980530461 0x3c407d82049c93 0x37c63188df09c97))))) (q (q (q (q (w 0x331a726c6e916b5 0x11fc30c4cc7879e 0x1c844c082d30b72 0xaa410c447f8d46) (w 0x1a1c18882270cfa 0x14c12082310d16 0x1adc32582d305a2 0x16dc6b687270a5e)) (q (w 0x180210cc1fb05f2 0x7b423785ff06ce 0x14d42fd42278c5a 0x12bc4a543678a72) (w 0xb0c70846878602 0x21ec6af8c7a8d17 0x16524a5c78310e2 0x12c436047138e26))) (q (q (w 0x393e0a8892898f7 0x393c0dc4e5199e2 0x12d425886c49c9f 0x39561bf85909ca7) (w 0x31ea56dc44b15b5 0x3e41514c7b896a 0x9841754e578446 0x3924106821a9cb3)) (q (w 0x287c12b8cb1003a 0x86a72dc6a10fe6 0x55c494421b803a 0x26360a7898c9cbb) (w 0xc425c5cdb71715 0x384c6b8493f927e 0x3326664834c9cbf 0x1f0a730c4b90f45)))) (q (q (q (w 0xb42731c86f028e 0x1d2436a4e6593ca 0x111422584a7096a 0xc4c62689f50d5a) (w 0x2ace2b38ab28dab 0x1a8435681d30629 0x399e41d82f905a2 0x275455989771209)) (q (w 0x95c16886a10d5a 0x39a641d82f9101a 0x25dc6db8d5513dd 0x17fa6aac61310f6) (w 0x2c044ea4e6b88de 0x18c441d890d12ee 0x19f633e8b829cdb 0x8bc40682571ccd))) (q (q (w 0x14842af85569707 0x85c5c58db70bda 0xa9c1618cb110f6 0x1a6c46486131cd2) (w 0x391c3c186a50e46 0x95c16886a10d5a 0x391e406883b05f2 0x20ec4bb8acf1aa9)) (q (w 0x355672386fc959f 0x2c3c19689b90ba1 0x14ec31984eb15fe 0xe5438386c106a2) (w 0x148410a83e90b26 0x16dc2dc86170c32 0x275429d8d550b7a 0x1a9435087230e7e)))))))) (q (q (q (q (q (q (q (w 0x2e0c438825705a2 0x184c4068873109e 0x8bc3e1883b05f2 0x175c5674b8390f2) (w 0x18c441d82f913aa 0x2b3c7368870959f 0x1a8446486ad0e7e 0x2e0c12b82d10d4a)) (q (w 0x1f0c41d82f9101a 0x36dc6234acf845e 0xbe4309887b1716 0x155a5c1c80d1076) (w 0x21dc4dc8c47848e 0x284a723c5a11aab 0x2e0c2f38e470b42 0x1a9435087230e7e))) (q (q (w 0x15bc292825705a2 0xbe4406822f159e 0x1c22567c8251076 0x2e2c00e8215192e) (w 0x1d244818a1f05a6 0x1f9c42787f30d42 0x2e0e12b82f90c26 0x25dc5c186ad1209)) (q (w 0x2e0e406883b10f6 0x148436c83d50b75 0x7406d8557192e 0xa3c50f82d3042e) (w 0x1ab43f986a10e92 0x134c18984b1094e 0x159c12b82f903a6 0x1c9c34f8cb087ab)))) (q (q (q (w 0x2bfc29085b70432 0x2c645238be90b7a 0x213c2b383d510e2 0x21e430987e710ea) (w 0x396a10cc53b04ae 0x14c31f86890d1a 0x86610c89d487ab 0x1b662cc837b0b1d)) (q (w 0x18042538be510de 0x74c43a856709a6 0x26e43004e4785f2 0x1e0c723887108de) (w 0x2e0c10c82a7055e 0x21e441d89d50a76 0x2e0a10cc7c3101a 0x8644ea853b0bae))) (q (q (w 0x168443b42198f86 0x391e2d1885c9707 0x8664128acf0432 0xc52567c1cf0ebd) (w 0xb4c3508e5b8d5a 0xbe4305886f028e 0x391c43c4e67959e 0x95c3e18e671cd3)) (q (w 0x864406883b104a 0x24400e83d48433 0x287c65882d305a2 0xc4c35687f30d42) (w 0x129c26943d584ae 0x13cc277886f10e2 0x213c1ea89771602 0x20ec17c880d0fce))))) (q (q (q (q (w 0x1abc4824e678a76 0x8bc2908a2c9cdb 0x26041688b8b0c2e 0x283c73686a30e42) (w 0xbe430986331426 0x1d7a507c53b04ae 0x13bc4388a2d83ce 0x2c02507ca0f1717)) (q (w 0x399c50789771716 0x20ec406887913aa 0x26343d14a0f9c8e 0x24a40f081db0f06) (w 0x6fc040807f0ebe 0x2e2e6788782931b 0x391e076814f0369 0x283e10c8a0f1049))) (q (q (w 0x76c3c18e510f45 0x6ec0dc80a303c2 0xf52728c98d037e 0x213c42e85a30b4a) (w 0x27521eac2f90fce 0xbe443784a709a6 0x399c3058e689ccf 0xabc3c1822710e2)) (q (w 0x20ec1ea82a712ee 0x2e2c49443d5901a 0x93c50f8063055e 0x268c35282170d36) (w 0x32409780a305a6 0x6fc4c681bb0372 0x283c317825707aa 0x203441d82f90432)))) (q (q (q (w 0x25240d04219904a 0x283e277887087ab 0x1aea5c5c0e10c69 0xfcc045801906a6) (w 0x140430c8393008e 0x5f40ce819b09fe 0x19e449a873f02fe 0xb4c35386a10cda)) (q (w 0x11e17e81330972 0xc5a045c2770df9 0x1ba455c43939272 0x2ae62548c6c87e7) (w 0x1bf21f5c3eb0b8d 0x21742d188791472 0x165c73445c790fa 0x39b625285009ccf))) (q (q (w 0x20ea2e3c2190b8d 0x95c4124e6f862a 0x13ac24c4e71901a 0xf9c1c386ba9ce7) (w 0x36c0708051070f 0x2c1c24184ff0a02 0x1bb449a88c111f2 0x51c16986a70cf2)) (q (w 0x137c437835110e2 0x21cc42784d509c2 0x12843e187e710ea 0x39bc09989fe87cf) (w 0x1f0c40683e70f46 0x384027838687cf 0x120c27f850101b6 0x66c0ce82d7160e)))))) (q (q (q (q (q (w 0x19c435086e7126a 0xe1e0a386ad0d6a 0x14416b8947160d 0x36c0708635009e) (w 0x27fe0a3819b033a 0x120c27f83cd08a1 0x19cc33889af0dee 0x18f410786bf13fe)) (q (w 0x21cc42782b1055a 0xd44089880d0fce 0xe1c18b883b028e 0x137c437835110e2) (w 0xbcc3d184d509c2 0x213c1f382f505ee 0x20343f3887510e6 0xbce25087c31076))) (q (q (w 0xd444388387062d 0x135427084df10de 0x1f9c43a8873109e 0x39121c3c2af0942) (w 0x1e8c17b81330e2e 0x171c1798783070e 0x21f440688251ce2 0x2b3c3e1883b0432)) (q (w 0x24aa179c83b0f86 0xe1e0db81b901da 0xf9e5de84650a31 0x11460f38a0f1ca1) (w 0x11967238cf11c9d 0xe1c03f814f1251 0xe1e0f48cf108ca 0x2532232c5bd1849)))) (q (q (q (w 0x11443af46bf8952 0x21e45238b828e2f 0x15ac37e89110b96 0x140421a8d5f0772) (w 0xc5c35a893509fe 0x79443a84e10942 0xe1c3c184df10e2 0x20341c38783055e)) (q (w 0x21f441d82f30b8e 0xefc42e47e78432 0x171c250894d0ebe 0x20943f387a310e2) (w 0x1a844d2492b9076 0x283e65b89ff8d5a 0x24ac2648a850ebe 0x171c10c887d101a))) (q (q (w 0x20943f387a305ee 0x27fc18a47e79076 0x11441df83929257 0x20ec4bb875f08a3) (w 0x21c442e85c70942 0x2a1617987e709de 0x1d7c2e58bdf08a1 0x21d4270856b0dfa)) (q (w 0xefc3af44518942 0x128422887a3129a 0x13bc42e8871150a 0xbcc2e387e70c62) (w 0x86443e88251076 0xbce35189a48433 0x23642c983b91635 0x18042de84350c2e))))) (q (q (q (q (w 0x114643b89b91566 0x241435686a11431 0x36c5c545c785f2 0x26e622584fc8fcf) (w 0x186246fc8df143d 0x29bc49d4a19894e 0x147426e8a6e950b 0x242c1884b078a36)) (q (w 0x16dc1f585ba9717 0x1cae395821507d7 0x18f631e86430d2a 0x164254eca9d14a1) (w 0x1c2439544938926 0x1cae71d87c28e13 0x14625efc4350a2d 0x8bc17f4e4592aa))) (q (q (w 0x6fc4c68c6a9c9f 0x14f410a498d8f06 0x185c2f687070ae2 0x112c4c088c918f6) (w 0x313436a86af0d62 0x1b560e9831313ea 0x21c464a898d13e9 0x263610c882505f2)) (q (w 0x1e0c6af81e51899 0x3982728c87b10e2 0xe1e438898d070e 0x21bc253871713e9) (w 0x1b543e1838709e6 0x21cc412887105f2 0xbe46db8e51109e 0xe1e43d882510fa)))) (q (q (q (w 0x74c17c84a71c0d 0x3e43058db08dab 0x178410f8bb90c66 0x209436a886f13aa) (w 0x263610c887110f6 0x14842c785931ad9 0x31d41bf834d046e 0x37c443c80f904a2)) (q (w 0x27542d1821f1772 0x18bc318886f10ba 0x21c410c898d0daa 0x1b5643d882505f2) (w 0x86407a8bb913a9 0x1e0c6db86d50f86 0x21ec1c382a70572 0xafc37e438790fa))) (q (q (w 0x114429d89d48dab 0x1abc35a8981126a 0xbe443883150daa 0xe1c2ed882510fa) (w 0x31ec38644518432 0x29e410f89d4931b 0x21d436a8d911b42 0x394610c83870bb6)) (q (w 0x176c43b8d55137d 0x1bf46c88d050b42 0xe1c2ed88750daa 0x394429288790432) (w 0x26fa1c3c4510f86 0x20ea228c073045e 0x21c441d8a2d070e 0x23e422882d4870f))))))) (q (q (q (q (q (q (w 0xaf437e4451828e 0x1fdc1dc894a9aab 0x8642cb8d551abe 0x252e73482a710f6) (w 0x1a8446088f505a5 0x51c18a86ad0ce2 0x24d4684885c91eb 0x355643883150d6a)) (q (w 0xa7c50482471465 0xbc4312827d1be2 0x1d7c51c84a11aaa 0x181460685970dfa) (w 0x252e4a58e690432 0x252c6aac5e113a9 0x9fc312494b8432 0x17845c14e518506))) (q (q (w 0xe1c4a5883a9cc3 0x39be36a82189297 0x138421a8b6b0f45 0x28e42b585ff0942) (w 0x21d437e8bf30b96 0x2fce10c85db104a 0x21c25a9c6f316a5 0x252c7378e6917e6)) (q (w 0x24a21c3c3871076 0x1284612494b81de 0x21c4516838697e7 0x9fc14f43879076) (w 0x29e46684a2d84f2 0x114412887c3054a 0x87c2f0882508fe 0x1a8433886af0432)))) (q (q (q (w 0x182c59e44518d5a 0x21ba737c4eb08ff 0x21f47378db708a2 0x2fc4734821910f6) (w 0x21f417c838713aa 0x398a228c83b104a 0x31ba731c4ef09d6 0x27542b38b190daa)) (q (w 0x864228838710ea 0x355431944519cd2 0x1b5610c84510c0a 0x87c5dc808b0549) (w 0x23040648b830bc2 0x21e410c88250ce2 0x16ac13e862a8117 0xbc4153829f1ae2))) (q (q (w 0x245410f8315062e 0x87c5d589550bc2 0x1ab45c185250bc2 0x21d436a88790116) (w 0x21bc22883870432 0x17846fe408b9076 0x22c3e185a110ee 0x86436a852510f2)) (q (w 0x181c73086328117 0x86436a88790116 0x176c606408b88a2 0x19c458f875e8dab) (w 0x1f0c41d8e5b10ba 0xe1c4128e6309de 0x399c3144d558116 0x209417b87a309be))))) (q (q (q (q (w 0xbc422883871076 0x22e045862f1aaa 0xe1e4aa85091799 0x22c56787170f85) (w 0x2814583408b9076 0x16fc3d9445189b2 0x2b3e15883128e2f 0x2c1e41c85a3108d)) (q (w 0x26226aac2b10f31 0x129c4444dfd879e 0x168c40c4e619166 0x399e03c8c2e9cc7) (w 0x21aa737c3030aa1 0xf3c2dc4e71877e 0x39de03c886a9ceb 0x39e637285a10e05))) (q (q (w 0x2eda73dcd8b0a05 0x18c44764bb78466 0x39f6039891c91db 0x1c00582030549) (w 0x39fe3188dcd001a 0x13fc280843d1ce1 0x18ec334814c9ce3 0x18ee45b819c829b)) (q (w 0x19a618d831f0829 0x2bda740c2ad062d 0x19ca4b9c0e512e6 0xc043d04d1d9a3a) (w 0x168c11a88b09d07 0x1e4c27987a49d0b 0x346668c84b91d0f 0xc3a744c21711d5)))) (q (q (q (w 0x8d44234e8b84ba 0x2d6a746c8390b46 0x10f427f4e8f879e 0x13fc21e876c9d23) (w 0x363c61f4e719ce2 0x362c61f4e938f62 0x39c474984b91166 0x3a4e09a89b69ce3)) (q (w 0x219457f85a51135 0x3a56299832b0a6a 0xbaa4c8c62f1321 0x60e31781890306) (w 0x140c25383bf10bd 0xdac23a4e9789fe 0x3a662ff85fd07fa 0x32265108c890ef1))) (q (q (w 0x29765108a5d0ef9 0x1dca74dc5a30f19 0x3a762058e3b01b2 0x3a7e20883cf1111) (w 0x383a590c6311641 0x14dc6ee4e0f8016 0xb0c2ff4ea18a72 0xd9a751c6310b96)) (q (w 0x12a45474ea58c62 0x2c0b7473b8e76 0x165c4574ea7801a 0xa8415e8e7e9d53) (w 0x25ac6174eab8c62 0x372c707858a9d5b 0xac43aa4eaf8c5e 0xdfc2c74eb18eda)))))) (q (q (q (q (q (w 0x3ad6101829e9d67 0x259a75bc0070016 0x18bc197833109ce 0x1dbc25387609d73) (w 0x3af61d083c89d77 0x2e32584cb090fa5 0xbba5c6c62f0606 0x2d0a75fc71b1c1e)) (q (w 0x3a9c17743f387e6 0x1b12760c62f1c1e 0x3aaa761c4b70966 0x27946634eab9b9a) (w 0xee43fb49e5934a 0x10f41588ba69d8b 0x3b1e2b38884974f 0x3b2642f813f0f41))) (q (q (w 0x3b2e298852d0bd5 0x2bc247dc8b711f5 0x159c3004af1894e 0x21bc072880e9d9b) (w 0x18641c88b409d9f 0x25747214b418c2a 0x30063178c009c87 0x5ba72ec15b1cb9)) (q (w 0x3b02768c003000a 0x3471f4ec18e36 0x9f438d4e3f800e 0xc00281769da7) (w 0x3b5e020812c9dab 0x3ade318871b1d6d 0x3b6605e8309031d 0x3aa75ac2071d69)))) (q (q (q (w 0x148468a40eb8cbe 0x1f04279885e8cbf 0x33263188cc89db7 0x203a2a6c62f0a99) (w 0x1d3276ec7b909e6 0x84276fc1df03ce 0x3bc3614ee181e6 0x26e61de89b89dc7)) (q (w 0x1532772c30314ed 0xc0c7084ee79b96 0x2c7734ee98f42 0x1ec2773c4f31c1e) (w 0xac44354d559aaa 0xac46d74eeb9016 0x3437a4eed8aa2 0x33aa777c00b000e))) (q (q (w 0x2fc0934ef18612 0x77c3d0446988d2 0x95c1e785ba9de7 0x221a77bc5211deb) (w 0x186277cc8b1094e 0x95c4d04efb8e8e 0x5240a5863e9dfb 0x345610b8d149dff)) (q (w 0x3c06393867b0341 0xf42781ca0900bd 0x129460e8acb0676 0xf3c24184870946) (w 0xf462ce8b1a8677 0x2d0a60ec1330339 0x1d32782c4a9127a 0x1bf2783c1c703a2))))) (q (q (q (q (w 0x3ada784cec109e2 0x2dcc3a74eb7801a 0x71c5614b739e0e 0x15346ca8e0e9e0f) (w 0x1e9a6cacdcb0c5e 0x71c39d4f0b8386 0xbac4c8816e8e77 0x3c3674c862682df)) (q (w 0x3c3e0e981cd0ef9 0x3c460e981e50ee5 0x3400580070fd9 0x1e04226886a9e27) (w 0x3c4e4418f129e2b 0x1d2a78bc44d1065 0x3c541df876d089a 0x315a78cc4ff0a02))) (q (q (w 0x1d9c71f4f1b857e 0x3c762de8e749c7f 0x22ca78fc4a710d9 0x1dea790c791089a) (w 0x33945494f179e2e 0x12e43d84f238f02 0x1e8425c886c9e4b 0x13fc2538d8a9e4f)) (q (w 0x10fc69d4f298a06 0x3c642538f209e57 0x3c9679288b29e5b 0x1e2a796cf2d1e51) (w 0x36dc30c4f2f887e 0x148a798c87d10f6 0x2302291c19d0dd2 0x208c42f84a7151e)))) (q (q (q (w 0x31244b588c0951f 0x3cd65218b8e9e67 0x22b43fa885518ed 0x17845c74c77910a) (w 0xbac2668c629e6f 0x18240af84d50bee 0x222c6918e96899b 0x17de78c8f2d1d76)) (q (w 0x2a3e4368f15151d 0x318e41a81471115 0x373e00580071b9d 0x174a696cd2d104d) (w 0x18aa2e9c9db1b76 0x4d441349db8b7a 0x67470b879b1b77 0x2a560778a949c2f))) (q (q (w 0x10b409383fb0141 0x1e9274bc0fd1b7e 0x3bba796cac31182 0x12e46c74eef8f56) (w 0x2c944444f399b16 0x3cf637b85f69e77 0x35ca79fc151036d 0x6b46ef4f418042)) (q (w 0x32f607b8cbc835b 0x3bc26efc28d1d39 0xcac01e4e9d860e 0x245e2ec8916807b) (w 0x3462723c1e91c8d 0xcbc6074d198c26 0x36a615f8da8981f 0x343266dc02b19b5)))))))))) (q (q (q (q (q (w 0xcac5384d0d8c1e 0x35ee0b08d7a94e3 0x19f259fc52f167d 0x177c548467d8a5e) (w 0x11e0e380469523 0x3a5a266c3070999 0x13d44934e978bc6 0x6b605181ac924f)) (q (w 0x35d248ac5e11229 0xd945384d758656 0x2ba60ef8ae894e3 0x812778c1c71e09) (w 0x2f22782c10501fe 0x27b41f083f7065a 0xc6c625884e9793 0x3d1610382ee9e87))) (q (q (w 0x15b27a3c13f11a9 0x100c27383270742 0x100e10986290c4a 0x269a273c5e11819) (w 0x16944304f498bc2 0x3d3612082d09e97 0x15d64d787210ae9 0x2e3a6fbcdf70f99)) (q (w 0x2c5423b4f4f8bb6 0x320c4124b158a3a 0x209c257879a9ea3 0x3d562628a049ea7) (w 0x3d5e28c84671779 0xd327acc669109d 0x1c005800d0406 0x1e327aecdcb1eb7)))) (q (q (q (w 0x22127afc8790886 0x146a7b0c7ad027e 0x3d2c4484f638992 0x3d9613182069e97) (w 0x2096412843d1051 0x1e2a61dc0011875 0x4327b3c8770886 0x16844564f69814a)) (q (w 0x2e0c43c4f6b9162 0x3db62d2886c9707 0x186c30b84b90e2d 0x3dbe2d287688e2f) (w 0x3c2c3e34f7180f2 0x162a5b9cb730ec6 0x10f443e4f0b8c16 0x16843d74f73912e))) (q (q (w 0x16844434f758f5a 0x67c6cd4f77910a 0x1ce439b867b126a 0x3de625388849b37) (w 0xb4a690cd210f4d 0x3df617e8f7b8266 0xcca6d5c4af1b55 0x182c26284c7007a)) (q (w 0x388c6bc8868898b 0x388e2f18b8f1af3 0x389a7b6cf6d1159 0x3dfe37e8daf087a) (w 0x1d676180750c81 0x20ca761cf230f81 0x38543e24825904a 0x98c4b04f239c66))))) (q (q (q (q (w 0x4340518d809f03 0x34940dc4d818542 0x265608189949f07 0x3c467878f110f79) (w 0xa727c2c1e30eb1 0x35ee13180ff1af6 0x3e1e68181e71a61 0x6ea7c4c1e50eed)) (q (w 0x3e2e0df80f51f0e 0x28626b5c0fd1ad5 0x2f5a5d1c4a71746 0x1b7a7c6c2a5015a) (w 0x98c1024f8f8952 0x252a7c8c2ed05d6 0x3d4771494b81fa 0x5840a986f49dc7))) (q (q (w 0xf2c2508afa9f27 0x1df257dc49f0936 0x6fc6cf8f959f0a 0x3d40ec877c9f2f) (w 0x6fc0a881bb0f3a 0x178c21641d980ba 0x10d421e808b1f33 0x58c66889969f37)) (q (w 0x28c4a58776932f 0x54407a877099a3 0x3c5c4608d229f3b 0x3e7e06480fd0ee6) (w 0x1dda7d0c2371ca9 0x98c1774d6b9ad6 0x44c1654fa3846a 0x178c6b58eb50422)))) (q (q (q (w 0x74c3e04fa58816 0x135424c4fa79072 0x21140e987cc9f53 0x18241838f909f57) (w 0x3ebe30285909f5b 0x28460938a110245 0x3e263ef8f8b1f11 0x2402321c2f50c85)) (q (w 0x13543d84f8b80fe 0x5840b286fe9f63 0x3ed62d088469f67 0x26744c580f503ed) (w 0x3ee62548f749f6f 0x367a7dbc4f91f6d 0xf242d84fbb83d2 0xcac19785350a6e))) (q (q (w 0x8cc6eb800b1f7b 0x3ede4e084f91f6e 0x28cc1778e8b05d9 0x2112745c60d0472) (w 0x33dc5c14fb59f6a 0x3a2c7ba84a9026a 0x16844334cf79412 0x312c24083b110d2)) (w 0x13fc37b896f0dce 0xc1c5db4e8b879e 0x3a2c2538f6b0c12 0x7dfcb83087a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302295687),(5,15302295691),(6,15302295699),(7,80273610948624),(10,1188999232510689289),(17,13423009929),(29,14564114486),(30,1135035764461805769),(35,2535548817783202240660741470543901),(47,1126029114626662539),(52,547230554390646771201988477067),(58,1115169304938632429110081844723050369817632774),(59,82209907568648541297508359),(69,14362820694),(73,1126029664986939535),(80,116560246309013),(98,4503239689706928515274841466798220),(117,118477903405421912725274630),(141,819723855752290358),(152,8296213655892576140887563882962958),(166,1825580289944514897476308764278790),(183,5071154588063832872629420101435538),(184,981886983952629915),(185,125903880405126),(193,8228243255208392794269),(194,121508115734677),(195,9076847545038497456278),(200,262474119589653374185372729350),(214,85222285762590),(236,549700691665718961144402018337),(252,80273610948643),(257,91819019944070),(258,94018043199622),(259,98416089710726),(260,124804368777350),(263,14905419600110310195234),(264,99515601338502),(266,194620672491619),(268,117660227911766),(269,1324114368224616471),(274,126456052375686),(275,9261387045016817623193),(276,716156463526002742),(278,113652309244507546731610184),(280,1342130966025822218),(285,128655344099466),(301,11289668611578937106450),(306,102266796671155),(307,100067639189650),(308,102266662445202),(309,102266796662930),(311,1126029112076886170),(313,114859759342597481028821024),(314,126034796609696959604080660),(349,129205234262170),(377,1878034033922203674),(383,4611978784841578840090),(396,1950094376806318112),(401,1004422027942658248),(402,14794739153262386675778),(413,258939178836021770290107798771381046526012238996783110),(416,1013412731167154318),(422,9076838540038198575238),(429,9076811512392046551190),(432,74357535124988017478656210),(435,136905708314840),(442,264946977058585753522872246294),(444,12175328513094859710474),(446,8302021236950171861131),(450,29319808829436374502596625),(451,76473229087284363855110362),(457,3579082725450198745120),(463,1126029114627170474),(468,76473782453557432929198228),(488,1139547610426245325),(490,1418650926796947470),(499,9187505493132355272864),(501,112443752373287389384572978),(505,264946977058585738679398146062),(511,138555110105305),(513,42041906583188471993605964647770792092),(524,986375739837407374),(525,4612122917624928198735),(528,29319845736440270149992480),(540,122408203798455938494070850),(552,75264044999740254462410909),(555,1026940026482163865),(562,139103993299061),(564,75263491412736369298186390),(565,139104932315166),(566,14020088512499308568635),(572,1589820702147141702),(575,1058472920925036727),(582,14832787611),(585,75566534713562893378732187),(607,2028478672963555933725056765018140),(608,2515266406971510306941989988876316),(610,76171587941703513550856411),(614,9335052420825195438237),(615,1026942225773822109),(617,616563959642325039907743432736),(624,1139536064882999453),(627,1139539913844965559),(642,309521583406471136706843377689),(657,264946977058585738679398121486),(658,1917155),(659,16577749207),(660,26296350451642499535708185),(675,37782510941183411804045382),(676,6899902026121131114550),(678,8670987650769452613770),(679,9113750042584395628682),(680,12215287862),(688,2454431560583041301546289728946210),(689,27808651527870649867649038),(690,1621353597059530792),(694,9150648036531136757960),(698,126035128903319905672847442),(702,1112516116586635318),(706,16846184619),(714,1639370194860736556),(719,1135035764528775371),(723,213862125977678),(736,1693419986251063352),(739,4611978784842518552618),(744,138555110105300),(745,74962477717695242857513110),(746,138554908500148),(750,1121523315238174873),(761,1040455772763898022),(762,9187514500331140169928),(763,106394770402113081544810528),(783,16443482301),(785,9335174027362191507637),(794,14351864145614343323654),(795,9113682484737734762638),(796,14499438098204019736582),(797,1445673074652561422),(798,503638508511075218679651362702857299361826),(799,14942159955973048975366),(800,15089733908562725388294),(801,1012665177679282912195445588002),(802,37783396411922746716946464),(803,37783396411922746716913696),(804,1932097572630560800),(805,3547451),(806,1445687919737495574),(809,3481873),(810,3547409),(812,3219733),(813,1035927981263011974),(814,3318037),(815,1108012513067032647),(817,3449113),(818,3514649),(819,3547417),(820,188022327369750),(821,3416349),(822,3514653),(823,3547421),(824,3383583),(828,3514655),(829,3547423),(830,32947139636544433371283490),(831,14499591248083033849922),(832,222108463185998),(833,1004406083547349131),(834,3186983),(835,37783211917454912755327005),(837,136901614051406),(839,3350827),(840,8671005642622873198726),(842,3187043),(843,37781330205429911982964758),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(852,135797739798606),(853,80273610948675),(859,3547457),(860,111838108835818465202454612),(861,2028448957264014187361744988487686),(862,3285347),(863,3579078221850571399197),(864,14942313105852063088706),(865,711649014735487006),(866,15052993570294320398402),(867,1666400589724794962),(868,1103507267192979656),(869,3187019),(870,2711851),(871,3383631),(872,3481935),(874,1139547610694795447),(876,1126029114157408426),(877,188570606698528),(879,29319845736440270485192726),(880,3514711),(882,1035908187906162790),(883,3383643),(884,2842911),(886,3514715),(889,129207784661197),(890,702641815480746012),(894,14362771542),(895,1116972981198831736),(897,1053922586415644778),(898,3579064710499651502097),(900,1010270902270517678032560750642),(903,1932094273827299398),(904,9335178535359059763379),(905,1819514179955556396),(907,940910597939471898039844347964),(908,11585118278274758623261),(909,15302295731),(910,11806208973589243494429),(911,176483629695074),(912,3416435),(913,3449203),(917,7896026205551489368087),(918,4464634531228745654297),(921,37783396384898949862441016),(922,1950089428668399638),(925,29319808829440772280672285),(926,9224218816401005338781),(928,1445724207983591484),(929,8296213655892576140887563882840074),(930,819684821075894287),(932,3383667),(937,37782916774058281436413978),(955,684627416971264024),(971,16617114724944771795730637837180223498),(987,1022417731398590602),(1003,4503145590547870250863577975439414),(1005,837749804301860922),(1007,80273610948672),(1008,262473513392650549699564290058),(1010,80273610948686),(1011,117570471175457090184601610),(1012,14315123807345938333762),(1014,981864992377716826),(1016,1008886590141939808),(1017,3383607),(1019,71334297747781722267123744),(1021,981886983818403975),(1023,1107986123713880115),(1025,16912908412),(1042,9150593984536695742522),(1114,125359158403281),(1115,2629919),(1116,1445673074652561430),(1117,9150621011629736509529),(1118,1117015865104793657),(1119,157784281153568),(1120,10551947470165694996502),(1121,5801383230797183359292692140400662),(1122,238048629948448),(1123,157784281120800),(1124,3449209),(1125,3088705),(1126,4464634540573453647904),(1127,194068164870176),(1128,26599578134303431016497166),(1129,36574286124867380446691360),(1130,29319808829438021958082586),(1131,36574286124865180886564896),(1132,12986944725439260139551),(1133,29319845686869884500393998),(1134,1589788262728384526),(1135,1697889498870243350),(1136,2892091),(1137,207262304370720),(1138,4464634531777360625696),(1139,10588976081698453446681),(1140,9113511280876987007001),(1141,129205166981262),(1142,1004403884255551623),(1143,86441553801713007995387935),(1144,792347517355601883927392223264),(1145,1058439931279917086),(1146,4989928379744481791789851662876703),(1147,609135416291447883923727786119),(1148,10551947470165694996494),(1149,97019876102287595101478926),(1150,15033679905),(1151,871575682010008341325995057232),(1152,968374535870169230),(1153,11437526296992653131814),(1154,1441220604597854264),(1155,10551974489564368805902),(1156,2629947),(1157,1445688469694595114),(1158,309514328670813196232205615135),(1159,995363693812990016),(1160,139103993397456),(1161,75566276454642812110241946),(1162,127558852821175),(1163,1121523864993988761),(1164,137453853401271),(1165,1139548160450642122),(1166,2398346963154150539278),(1167,3121505),(1168,1139513522008596634),(1169,137454457438423),(1170,968361891486449817),(1171,968361891486441614),(1172,963850593868234838),(1173,2398346977999168208922),(1174,8302003194510626160776),(1175,9297875165764312416380),(1176,6715330995444975190070),(1177,1670904189352116284),(1178,3514721),(1179,2892097),(1180,1445708812874547232),(1181,1013431976446206112),(1182,1292586425543950368),(1183,209461327659064),(1184,4612231004014441136157),(1185,707150362641645626),(1186,2892123),(1187,2842939),(1188,2580767),(1189,6752197464743073595478),(1190,3579082725450198769693),(1191,1134987379708313724),(1192,6862904954082770862138),(1193,2028448957264014187371642338213922),(1194,1139536065151606984),(1195,36574286156372784414244886),(1196,36574286084320138514333728),(1197,238048629981216),(1198,2629943),(1199,2398328961400494620694),(1200,968375087236792467),(1201,2810167),(1202,1292563883072208918),(1203,139105000005852),(1204,3449175),(1205,2810143),(1206,26599578080260235488083990),(1207,3383639),(1208,3088727),(1209,26296202859679909463449626),(1210,819735405792378934),(1211,1117010367546572857),(1212,1108012514208530582),(1213,1139536064883155144),(1214,9150593984536427307062),(1215,2892119),(1216,3416445),(1217,9187586568370538348697),(1218,139105000005820),(1219,139104731513019),(1220,1666400589724663858),(1221,999887088878043275),(1222,109110167356652005697847362),(1223,9113677963545921372302),(1224,1004406083547447435),(1225,8264983612170240573536),(1226,74357129247075501365190803),(1227,542282723722025335263817941078),(1228,842260551895662682),(1229,999886538786652299),(1230,999901932284985483),(1231,129758144315579),(1232,18136064262251954405949466),(1233,18136064257745605194104854),(1234,1414163272303042586),(1235,139104731513051),(1236,986406526632845459),(1237,8191340757661487718547),(1238,8302030243598127038518),(1239,3416411),(1240,2842967),(1241,3394610785512998879258),(1242,1135044010932404326),(1243,1558296054712688666),(1244,12987052816778924777545),(1245,26599578080260235488075790),(1246,127558852591799),(1247,127005875323022),(1248,15436333086),(1249,1035947767908458579),(1250,15704768542),(1251,1134992872366907451),(1252,8486340029205837258813),(1253,1130506316646342720),(1254,9298212941231439749181),(1255,2398328948755641057294),(1256,136904835317790),(1257,1884224),(1258,15436791894),(1259,134702658117778),(1260,8265123215508995563547),(1261,1139540462862303349),(1262,8486340030308973068315),(1263,136905708314808),(1264,9076640358562769608851),(1265,1135030266030686301),(1266,35062206468091818094813210),(1267,3039553),(1268,8191070527389791625366),(1269,8191322730068637335705),(1270,75566497802060347382907018),(1271,1711436585998450748),(1272,37783396389389903294038048),(1273,1715907196183052320),(1274,37783211921949166198521888),(1275,309520072027714081350872203293),(1276,3039543),(1277,4612208486567201177650),(1278,1126002723596443802),(1279,1445688469694636058),(1280,19647258443769736931311642),(1281,27505460738705563997962269),(1282,125359426797777),(1283,1693481561117065272),(1284,1884387),(1285,1135043456143368222),(1286,207265727266898),(1287,19647258443769185766162449),(1288,6789122479188201341062),(1289,135797739929686),(1290,1117021357562339383),(1291,828762947891413043),(1292,14020088509750865256508),(1293,4990044759108075033841701747089430),(1294,1053944578527314058),(1295,1396148323836420118),(1296,1116976274834137143),(1297,1445688469694529562),(1298,6863008486290155315225),(1299,3121467),(1300,1126029114626760843),(1301,1112518315744649355),(1302,1107989424464371878),(1303,1441275032503779360),(1304,1441218405574565920),(1305,139103993348266),(1306,9529810983),(1307,1139548159443116093),(1308,139103993299125),(1309,711635265403674654),(1310,1126003273486385299),(1311,1666385743700254775),(1312,16712130787),(1313,16577749175),(1314,9224425999574842466451),(1315,136905574113496),(1316,8191345281055680061587),(1317,1139548160517701813),(1318,1053944578527420558),(1319,134704537428114),(1320,129757875929289),(1321,13872496542762008059929),(1322,2028463815567242959403672777801746),(1323,1693488158186602552),(1324,138546586230862),(1325,1040455769877454919),(1326,136349642858551),(1327,74357424408490929508499590),(1328,1026944424931451080),(1329,702630265642000443),(1330,609133602755144489046102917255),(1331,1026942225639637192),(1332,1026944424662982860),(1333,66498447071048940483936394),(1334,8302034753246813479069),(1335,1121521666642092236),(1336,1135044011805515977),(1337,13872496542762007986201),(1338,13872514559909296537625),(1339,12080889886),(1340,129203757637771),(1341,9298280544712330510548),(1342,1013431976446238880),(1343,100060793102387),(1344,1013431976714641568),(1345,1139548160517677269),(1346,75264044999740253321896096),(1347,119311374540951),(1348,3579082729848245288992),(1349,1139544861244612796),(1350,170978420654112),(1351,41875712444604633398020031884451635222),(1352,5071174398127919812001342900322442),(1353,10551929440923711389721),(1354,9076626847213997465747),(1355,27808651491856696322809878),(1356,309504657042854804172140847118),(1357,2028466290842674116885172300431366),(1358,1108015266209013926),(1359,1292566082363932698),(1360,247615513981987629636415406086),(1361,75264709082526907604025494),(1362,75566497802060897743159500),(1363,16926990841650492131688462),(1364,11806479192865420607517),(1365,819690869933482009),(1366,9224358428539813773471),(1367,14020088509751536091179),(1368,29319698144468883111936022),(1369,136905574113464),(1370,1026944424662892697),(1371,9224371956933029609619),(1372,12765583798204147130397),(1373,1126034609567867050),(1374,1292586425275514912),(1375,29319698112917294823981070),(1376,1711498158918238300),(1377,10551803340134145040406),(1378,68916704768357243251392650),(1379,29319845736440270149648410),(1380,4280086028447740739658),(1381,262466865186225991416331452422),(1382,986376289995956366),(1383,11806461178467179749408),(1384,4990042282019808941141265215021256),(1385,1126002722589589565),(1386,16926990841650492131721238),(1387,29319698112917294823981078),(1388,26599578080272879938953242),(1389,12987052816778052313120),(1390,65289853400927223210492040),(1391,37782916774043986845720608),(1392,309517654397557380915957006361),(1393,1139548161054695612),(1394,1589839395724034140),(1395,4564091870883315234612690820382854),(1396,4612122915974116999197),(1397,9076798002144061571207),(1398,4612208486017780899869),(1399,74357424408491479600349384),(1400,12987485177736650776608),(1401,1121520017039089872),(1402,1562802403186180128),(1403,10551929453568162258970),(1404,36573400654127492019470361),(1405,41542878105489425341999258353432526870),(1406,1126029114626883659),(1407,9076843046387410714824),(1408,137455665471710),(1409,1058469622188785869),(1410,1711502556964552764),(1411,1916992),(1412,9298140884736309698590),(1413,5071152112486945055023302437912715),(1414,11437373169657520209951),(1415,9224435015574619898060),(1416,1697892797673570336),(1417,1126029664987136075),(1418,614086269754220192650973413528),(1419,1139540462862303419),(1420,9187537022178440257753),(1421,136905037242576),(1422,36574286084320138514137113),(1423,10551893412126692425745),(1424,1004403884255756423),(1425,1292583676697788442),(1426,114860719424487787185266717),(1427,1540340479806816278),(1428,1589820702147141654),(1429,1121531562649469094),(1430,9335178535359059812509),(1431,4612231004014441111569),(1432,12618009843415447429145),(1433,36573216146123571549315086),(1434,229255959822418),(1435,9335178530411660394700),(1436,12617969311018800898073),(1437,6957492967278382196123699555794976),(1438,137454457438391),(1439,32947139672586426409041964),(1440,63140865388218089759925032312006836290),(1441,10551947455322220896270),(1442,931024605758134528723592339478),(1443,136355885244596),(1444,1855549571292463129),(1445,1292599617871151129),(1446,1013428124329910414),(1447,309521584107429388863228280864),(1448,37783396371375504717447200),(1449,626472924218595103827916710088),(1450,9187586561224451211464),(1451,940909694565930950099722534969),(1452,74357129247075501365436566),(1453,12765709898993713274909),(1454,76473782525637020488368316),(1455,9335178537559157080276),(1456,1126003273486254131),(1457,3039579),(1458,15839395945),(1459,1108014166697361574),(1460,9224435015574619922637),(1461,3579082729848245280797),(1462,12986944727638820380743),(1463,29319845736440270485602383),(1464,137455464013983),(1465,123155906789409),(1466,9076770979996205572249),(1467,203424885522482),(1468,9335178537559157080281),(1469,11806353092076122865689),(1470,11806461196059701379097),(1471,74357129242571901738057926),(1472,76472970805842434749694106),(1473,128658297241686),(1474,1108012517094400198),(1475,127008761372873),(1476,9113754547283333611720),(1477,2398346977999235465258),(1478,9039909001651069100186),(1479,135255702618299),(1480,15839338695),(1481,9076843046386672410790),(1482,134702389682322),(1483,9335178537559089971412),(1484,137455464046807),(1485,135255702593751),(1486,129208120205527),(1487,135255702618331),(1488,1058472920925036759),(1489,37783211944481459865616416),(1490,37783211944479808718897181),(1491,299610809352780439751368302624),(1492,123159329726664),(1493,1108012517094400166),(1494,8523395679932774531207),(1495,103916064104594),(1496,9224214310052061986962),(1497,139103993274569),(1498,226503757856800),(1499,1126003273486278795),(1500,127005942538390),(1501,74357129089431368774181011),(1502,8412728729588270268576),(1503,12618036867212637823055),(1504,1026944424864309408),(1505,9076798003243573190857),(1506,8523395681032353800393),(1507,75566497815571696625270988),(1508,619040749994478367959797612682),(1509,619040749994482874312231125196),(1510,1139539912972435657),(1511,534854176828936409132123234440),(1512,137455464046751),(1513,8523395679932774604935),(1514,37782916796570231252451357),(1515,9076635854412245549202),(1516,74357461139831894129655943),(1517,1040433780786192519),(1518,175934276116512),(1519,1013431976714698841),(1520,1121521666105204940),(1521,9076843046387410739414),(1522,1121521666105114777),(1523,9298280536465724907736),(1524,1135044011805573321),(1525,2398346977998295793690),(1526,9335119983616638746824),(1527,11806479192865622130720),(1528,1441220604597854240),(1529,139104597401693),(1530,9335178535359059812533),(1531,1139547609687875765),(1532,9224218816401273946282),(1533,1121524412534538294),(1534,9076640358011872919699),(1535,9187482970185811812533),(1536,8228090130622240235674),(1537,138554908508349),(1538,1139547610694869214),(1539,139103993200745),(1540,9335110974768116670676),(1541,37782510941183410327478304),(1542,139104731619550),(1543,1058473470882119885),(1544,1860037229746470986),(1545,616563959642325039907743424544),(1546,10551785325185745502233),(1547,1932097572362125344),(1548,9187586568370605449369),(1549,619037123143232549430729793738),(1550,10551803340134145040398),(1551,9224218816399394660499),(1552,1121523865061097589),(1553,76473708734157127096631496),(1554,139104597401820),(1555,9335169523212271427798),(1556,111833571243067840584908898),(1557,8265136760399987286172),(1558,11437508292489815449622),(1559,10551929453568162258958),(1560,138551150141596),(1561,144296673199045706213600313230392679481376),(1562,1139539913643598028),(1563,1067482319941329108),(1564,1117015867454570701),(1565,1338782651207984607975840436797446),(1566,203421664428114),(1567,12987052816778589241376),(1568,119861331779730),(1569,3039575),(1570,1139548161323008205),(1571,1108013067185963179),(1572,1540281106246066198),(1573,1540281106246066246),(1574,37783396371375504784556064),(1575,27506309415020548453507086),(1576,999887088878067851),(1577,27808651550416138681237526),(1578,999886538786652295),(1579,9335174032858675609781),(1580,9335178538107838890165),(1581,134704335896755),(1582,16926990841650492131713038),(1583,8560316192426536075464),(1584,1130540411171651782),(1585,9298140900131283918875),(1586,76473782584179418134610125),(1587,137455665397943),(1588,37783211994024354570240032),(1589,8191178615430451503246),(1590,12765561280206010277917),(1591,1121523865061097655),(1592,116009685147786),(1593,15704965174),(1594,98416425255046),(1595,41875347361207587306885706380728713248),(1596,3579064711051689263136),(1597,122408351372412926619615298),(1598,1126003273486254219),(1599,1589806406549372957),(1600,6715331001493094449206),(1601,9150422813659485626426),(1602,563003285641371677),(1603,29319845736440270485192730),(1604,1116992773347090489),(1605,1126029112009703578),(1606,37782510941179012280967200),(1607,14020088505352482938909),(1608,9224430485583491711115),(1609,1116992771535577142),(1610,4464548965583463874585),(1611,123615100291544634567647238),(1612,1026944424931295389),(1613,9150548930945954291766),(1614,1441187618913247261),(1615,1126002723327918234),(1616,15436529718),(1617,135804115927094),(1618,609136020754375711680917299334),(1619,1126002723394896011),(1620,55009703857176128644177946),(1621,80273879416966),(1622,106392187177827745319534624),(1623,2398324448454615703574),(1624,1396148323836420134),(1625,8043465016613079097377),(1626,8191322730618527268999),(1627,1441187618846122001),(1628,968376734960574611),(1629,9076838535089524097190),(1630,968361341193633816),(1631,8191340745017036750987),(1632,9261233907786281304210),(1633,626473226745148367570164220060),(1634,5071152112789360977328657788190762),(1635,13651113082135461191735),(1636,8523413698179507732623),(1637,986391685037899935),(1638,229254751731762),(1639,986404327542382734),(1640,55314075418151553732362264),(1641,75566055066689030155616402),(1642,963870386017198219),(1643,9076626847212990881930),(1644,1135026960985923674),(1645,6973707030560253272199),(1646,1562817798295224380),(1647,569517102982069618609310728327),(1648,12617969311018801094687),(1649,1008923974476701785),(1650,837756402579128347),(1651,12987070831177165439005),(1652,26296202859679909463449614),(1653,12483723322),(1654,986391134678106271),(1655,999887088878010503),(1656,999887088878035079),(1657,986376289995923603),(1658,3039585),(1659,2564877010611522453315050064666245918156390431),(1660,56826413423925238221193362),(1661,102815814008966),(1662,9224218816400468467851),(1663,9335169523759611076788),(1664,1474624),(1665,87420973473856),(1666,99516473819279),(1667,4612231004015582208029),(1668,12986944727638216015889),(1669,842260551895662656),(1670,8191340768108727459987),(1671,1035945567341568064),(1672,74659840357858569117581450),(1673,1126002723596443818),(1674,1108012517093335079),(1675,74357129084918423297974419),(1676,8227950487142316875806),(1677,1013397337601654926),(1678,1292583676697829402),(1679,4990042282019808936635462403113094),(1680,9150593952648576835612),(1681,9150566928848098377817),(1682,986380138286637190),(1683,9076631350813624942742),(1684,9076635854411171774599),(1685,1130531065322496166),(1686,8265123232005697019962),(1687,8191322730618527391891),(1688,87420973473808),(1689,999917325447807111),(1690,118208171556999),(1691,7932924197847889428614),(1692,118209782366343),(1693,12986944725439192760337),(1694,1058470171877269642),(1695,37782510941183411468107802),(1696,609133602755144479699985621127),(1697,1135026963334570077),(1698,136347495702609),(1699,138546586230800),(1700,9076797986197854183566),(1701,5866753749205552054410),(1702,1126029114627145915),(1703,1108012517295931606),(1704,135255434240214),(1705,76170628670473784838586524),(1706,9150404801458388541468),(1707,12765561280206345822237),(1708,75566534695549045161828491),(1709,37783211921949165929889821),(1710,8412728729588270301396),(1711,1117015867252736089),(1712,9224371956382669422685),(1713,5829855740962542395422),(1714,1558295504688332826),(1715,963853889651286094),(1716,9076901567341157327014),(1717,64986514970218716728049688),(1718,4612208495364367941682),(1719,134704805863570),(1720,9076635854963142459558),(1721,14026875014),(1722,1013431975439237273),(1723,3615971714397513334806),(1724,1917158),(1725,842274297670262931),(1726,103371644061157803948630038),(1727,6899834472126720589958),(1728,340323245022710026786766466266583658594438),(1729,75566276454642258394980506),(1730,68917073752784360993030304),(1731,65288783476248604570755208),(1732,9335156008563756302517),(1733,138546787393617),(1734,76473782525632620898189468),(1735,85768417189916),(1736,9076825006147491848339),(1737,119860794843274),(1738,1058468522609770634),(1739,137454725931226),(1740,609136020754357677491198517382),(1741,933474495296642634549762899982),(1742,8191178615430451536019),(1743,8191178615430451511449),(1744,9076626847212521013386),(1745,9187586561771723751605),(1746,56221839838157080735432850),(1747,66497856869815823421874316),(1748,1121523862846480534),(1749,14020088512499241410589),(1750,1026919680617562246),(1751,16644472952),(1752,9076852053585859756166),(1753,103371422700298189270614038),(1754,12765628834200420999194),(1755,1135024761962668118),(1756,1058466870858842176),(1757,8043618117555973234715),(1758,86871821639814),(1759,968375087236792473),(1760,1108014716050661563),(1761,1058466323385245879),(1762,8412728729038313152669),(1763,37783396384898396348194841),(1764,138555109572725),(1765,1859764),(1766,125356876423347),(1767,15302295719),(1768,9150566931049000927325),(1769,12617982822367774367769),(1770,9224398960386435793050),(1771,6899906541816393212043),(1772,8523422685585540046998),(1773,74357350463871603470295175),(1774,1139544861982556347),(1775,711652309847171095),(1776,1062978719843836074),(1777,1126002723126591549),(1778,12618117932005862875158),(1779,103916265259038),(1780,9224218816401475289258),(1781,100616723611783),(1782,9076626847213796155539),(1783,7932924197298468274200),(1784,1040454121818611890),(1785,127005942538418),(1786,564568668182832009301160812755),(1787,1035914781552861214),(1788,1040449723772100767),(1789,9076838540038198714502),(1790,13651153631025050607666),(1791,75868729297493650933473439),(1792,1126024713963249834),(1793,136904432885943),(1794,1139513522210095258),(1795,4612231004564197179424),(1796,12080840728),(1797,1139544860909068476),(1798,15704948842),(1799,15302295723),(1800,1474638),(1801,9076626847213997572243),(1802,981870484633411611),(1803,86446239720617418101612558),(1804,128658297012282),(1805,15704948839),(1806,3039519),(1807,157787704016946),(1808,15435915366),(1809,1035949974515835063),(1810,963853886832238615),(1811,15033860192),(1812,8117486230121018007700),(1813,15704997946),(1814,15704719384),(1815,16644915320),(1816,15705309280),(1817,711654509138894875),(1818,14630608986),(1819,6862891406993494630427),(1820,7896044219949998620695),(1821,963870386016215063),(1822,123147517157401),(1823,1474576),(1824,15436513382),(1825,11843201539279130247199),(1826,76472970819354883301900448),(1827,716158662683549838),(1828,94911671576630870917136428),(1829,968367938397724810),(1830,10588994098295986184221),(1831,6309349458900175552538),(1832,1139548160517415093),(1833,123315045737123898500644930),(1834,9224430507026720047243),(1835,9076838516946373910663),(1836,9224218816401206624403),(1837,226503757889568),(1838,7896048723000072126550),(1839,9076635854963142344851),(1840,9298276025712023183453),(1841,128655074910262),(1842,1670868451063119914),(1843,86441406191729420733243409),(1844,15705227350),(1845,9187586568371209437337),(1846,12986944727088527679520),(1847,851283146125320246),(1848,106394770402078992993280032),(1849,9224385467731911786650),(1850,1666395639909113906),(1851,1116958680366063631),(1852,1053968766440915078),(1853,12987642803173852905504),(1854,5276061572044207415318),(1855,8412719703145078751382),(1856,1441187618577784864),(1857,702630266581557309),(1858,1135009921911193679),(1859,1004388484850630684),(1860,129205166784551),(1861,579425455199268541329392197664),(1862,12550758464),(1863,12765709898994048819229),(1864,12987052816778924843040),(1865,12765561280206345592861),(1866,16510656726),(1867,549710667369896746673241292953),(1868,616568497505045712391198146712),(1869,128653061644312),(1870,139100905775162),(1871,103372308143962049745707030),(1872,139103590383803),(1873,9335174020214291865753),(1874,136904567415000),(1875,8412697181296973283483),(1876,1139547061072363626),(1877,8412719703145078530198),(1878,12654858277971051143182),(1879,1062978719978348724),(1880,1116992767508553744),(1881,9224435015574149742731),(1882,9076626847211648532614),(1883,1026943322936500404),(1884,9335083948771970334876),(1885,1135026959375114256),(1886,123160135082184),(1887,1126025263719022746),(1888,68916999947778272603127964),(1889,708157923351723369901733822496),(1890,71331087865690260811218976),(1891,1121524414950457434),(1892,981870485908709403),(1893,206716307021912),(1894,1121531562649387192),(1895,8043744286519219970071),(1896,981871590655615111),(1897,16443539635),(1898,981886983952621703),(1899,65289373785569761890041990),(1900,76472675473257231524511897),(1901,122601586933790),(1902,1004402778501988382),(1903,85768417058849),(1904,6678437511146383753354),(1905,6752197464743073595422),(1906,851283144514707486),(1907,1058471271724384415),(1908,103916398821404),(1909,1116992768381034553),(1910,1116992775226138681),(1911,12080873500),(1912,3579078221848289452046),(1913,702614873418768417),(1914,13651032017342168522807),(1915,13651612981694099316791),(1916,9298212975316300472413),(1917,1945623766286172220),(1918,2213875032013177929754),(1919,122407096840672632358789126),(1920,1670852505929695246),(1921,1126029114895097995),(1922,824252750724522122),(1923,10551974491763392094230),(1924,68916999808162834387533910),(1925,1062978719844098218),(1926,42041906585667374903234593635350020248),(1927,83569393541151),(1928,86871619936289),(1929,14631207002),(1930,1116976276981882958),(1931,9150422813660022513722),(1932,12987624804168506245152),(1933,9335174032858675601589),(1934,1666466558409105458),(1935,1134960438653182030),(1936,9298275989428407902297),(1937,981871590654828571),(1938,9298275991627162722397),(1939,1134992874514653262),(1940,12987642788330043277344),(1941,106389051186294267465375761),(1942,86446239585456102966550550),(1943,8486186877131357364311),(1944,114857251139413282717876284),(1945,27506309415035391927640086),(1946,1058470721901519031),(1947,1058472920924774583),(1948,1134992874514653265),(1949,7708172398804647650912582131736605),(1950,124528657696332519165403168),(1951,8191075032089131925643),(1952,14026924169),(1953,1540348726412509251),(1954,75564763573894499638788230),(1955,29319808829438023770046493),(1956,1139537714217705655),(1957,15436873824),(1958,11585046203638290464813),(1959,1121525514731217079),(1960,9150548933144977547322),(1961,8043618171438351753274),(1962,1026944424931451089),(1963,8412728729588269842585),(1964,188030850195478),(1965,9076838541138515902644),(1966,1108012517228724404),(1967,8634040080387332194393),(1968,8486484144393913065499),(1969,9335065933273680707744),(1970,842273747645841542),(1971,8486466127797655748697),(1972,7896012694752607789190),(1973,138554170458236),(1974,16913318012),(1975,15435685904),(1976,126449139048463),(1977,9298167937122211668057),(1978,128658296766492),(1979,128658297274458),(1980,8486484127351483146333),(1981,11584825526706189361181),(1982,11585118260681968443421),(1983,1117015867252965465),(1984,968376736571383955),(1985,67103463414705313352368262),(1986,53330609184793),(1987,716152614698098721),(1988,549700691665678428200483168289),(1989,968374535870169227),(1990,9076748446053338235030),(1991,29319808829440770737152022),(1992,75564800543959784178663558),(1993,6899798441129537486876),(1994,83569393795105),(1995,67102135213099906549415969),(1996,8191327264458147291286),(1997,549708852911251646710138282073),(1998,55314223010125689078906904),(1999,3189344159723688743968114826629234776542019608),(2000,1126029114627285131),(2001,9224430485583827255443),(2002,9150553435094935224454),(2003,86867928793121),(2004,76473782462581677969612954),(2005,1035914782559707169),(2006,76471457997153916479946886),(2007,1139539913509257386),(2008,9335169515515353694236),(2009,9150427321111833264248),(2010,15705358400),(2011,569519520354170065343698706462),(2012,8634112140178782658651),(2013,8191178614880561479833),(2014,1876192),(2015,38884584360812489055747311971706036256)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457617,get4 s2457617 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457617 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x162c6eb85370015 0x33dc7df860d0472 0x217a67bca091f6e 0x33dc6ebc8850b4a) (w 0x16842d2886899ef 0x388671088a89f6f 0x108267bce2319ed 0x8d47a24e23879e)) (q (w 0x22a27a2c60d1f46 0x15d462585b50a8a 0x1bdc37c896f0e92 0x129c2df83cf09fe) (w 0x2e0a7dfcb831ed6 0x3efe7df8fc1887a 0x19846bd87b50001 0x2df418980e9054e))) (q (q (w 0x7c73c8f9105e2 0x312c09e81350272 0x1adc4b78ac71e86 0x1c0437b86df079e) (w 0xa3427f8b831eea 0x3efc7da86091f72 0x3efc7d68cf71e8a 0x3d147e08cf71e8a)) (q (w 0x129c323400199ee 0x215c5a0401f9ed6 0x16fc2ba8501113a 0x260449a8f6b094e) (w 0x3ed418b86af0d6a 0x1114225842d0796 0x40c2f1801f086a 0x3e944c38f81054e)))) (q (q (q (w 0x33dc7a280010bc6 0x33dc7a28f768003 0x4247cf40018002 0x4e668f8a5e81d3) (w 0xcea2bac2b7062d 0x169441187e3028e 0x31dc1c287688677 0x2704071833b105e)) (q (w 0x3b2c62480c91336 0x1bec4b786e71192 0x22c21e8f290dee 0x67a022c56f008a) (w 0x1c04547867b1ee2 0x3c5219dcf291382 0x3f419d88bb0b4a 0x178c7c581390192))) (q (q (w 0x35e411b8a33008a 0x2400084f91412 0x22ec2d0878c808b 0x198617c8ba28c8f) (w 0x2a3e45688bb8b7e 0x1f7c3ed88bb129d 0x2e8e2a085ea9177 0x1bec4b788c91896)) (q (w 0x16fc25384ff0dee 0x31de21e882f106a 0x21b452c86611071 0x10f467bc5a50cc3) (w 0x347e000808b18ee 0x10f468f8a8f1089 0x2a3e000808b18ee 0x165c2c48c450701))))) (q (q (q (q (w 0x12847114d1f8c0a 0x165c2c483711a3e 0x10f46bc8a8f0c0a 0x282402280010116) (w 0x14f41538c28951f 0x1d2446485eb0bde 0x16fc27f86f70df6 0x14f64178835094e)) (q (w 0x33dc422846d1159 0x14f427f86f91302 0x33dc456446d8206 0x40c29e846d094e) (w 0x178c6068fb688db 0x42368c0d1c42 0x2a3c0228fa50bc6 0x3c5c15e8cea88db))) (q (q (w 0x16fc17c89f48a7b 0x20e44368c29894e 0x30a44564cf7854e 0xa9c67b85a5108a) (w 0x33de70d8e409853 0x30a46068647057a 0x3e6c05689610a7a 0x3e94081846d089a)) (q (w 0x427c8a8f0bc6 0x9e43154001808a 0x375a022c26904fa 0x31f47c840018002) (w 0x3d141bf8b0a88db 0x370c29ec60f1f46 0x3a52547c0011f6a 0xbbc1278dcd0536)))) (q (q (q (w 0x24585806100ce 0x91c14e40678c1e 0x29c62682ef054e 0x2a3c24c8e7904c6) (w 0x4307846d05e2 0xa6c25086448537 0x4307846d05e2 0x14f400080671ed6)) (q (w 0x1684720429b8002 0x2c2e3228f6a951f 0x8cc177825d19ed 0x12641ee8fa51853) (w 0x11b41788b0b0942 0x2e3c14d80010c1e 0x27ea14dc29b0bc6 0x183c61449fb8b7e))) (q (q (w 0x26562f189949853 0x2e0c4ca8c291f49 0xa6c21e84350002 0x3d1411a8e548537) (w 0x43078a090536 0x126c62283828537 0xbc42508a889853 0x14f468080671852)) (q (w 0x11b418289a70bc6 0x3f04000860f0536 0xa6c4d385e30a7a 0x128463440678002) (w 0xa6e2c4849b0b26 0x1d5a236c5a51071 0x1694411453d877e 0x2e8c2074c29905e)))))) (q (q (q (q (q (w 0x1ab4358896f1192 0x1f941ee808b17e2 0x8b25d1c3cb0b4a 0x1c1c3868215141a) (w 0xf6c199835118f6 0x215444c889b0dca 0x19142df83cb1746 0x19146b08c2905f2)) (q (w 0xa6c1bf8c2905f2 0x2824379856f0b7e 0xa6e7b689d31af2 0xa6c1a8c60b1af1) (w 0x3e8214dc00100ce 0xd443194a0d8c16 0xa6c21e808b0bc6 0x1c4214dc0670002))) (q (q (w 0x28e45a3435184fa 0x181c24c8d79184a 0x3dd2388c0010536 0x13547da8e1916d6) (w 0x9240de4b478942 0xbdc16a4b6b9e0a 0x2e8e41c8ce50f42 0x21144e489dd05a9)) (q (w 0x30a45b58ba30b4a 0x2d1c5198a0d045e 0x135427f87010c96 0x22c21e87110942) (w 0x19c14d89a70bc6 0x20e2000c0011412 0xc047ba40679a1e 0x350c5858f6b1f6a)))) (q (q (q (w 0x3dda14dc00102b6 0x7c7bb47119f7e 0x1c447d28f81054e 0x25043be401f8536) (w 0x1e147908d210537 0x3f042f1842d01fa 0x10d400084f902b6 0x3e62585c01f089a)) (q (w 0x4585871119a2 0x7c226843d086a 0x3dac4a08f748e23 0x35ac0ad8fb51eee) (w 0x113438880ab07ca 0x7e000801f087a 0x375c7b584a71d15 0x184448c801f0116))) (q (q (w 0x19c479e4711803e 0x4e407480fd1617 0x10f448c808a81d3 0x7e00f86110e22) (w 0x39e2388c8bb0fd9 0x1e7245dc16b02da 0x3dd25a3c84b0972 0x5747b58fb5190a)) (q (w 0x16fc4e38ba496d7 0x3dac70c8fb51eea 0x22ec5b58e7902b2 0x7cc1538e9696d7) (w 0x16fc17c84b913ea 0x38647da8f750c8e 0x13e40b3815d1ed6 0x10d421e808b089a))))) (q (q (q (q (w 0x10f404589951cf2 0x7c45d8b6b086a 0x178c5c7401f8002 0x24a41e78d3e82bb) (w 0x222a323c7ed129e 0x164c17884850e2e 0x16442c58a3d06e2 0x1be43738981046a)) (q (w 0x55c6a184ff0dee 0x1834514812f0c8e 0x25043d146479412 0x10f44378e5d1076) (w 0x13e40ae86471ee6 0x19120aec001003e 0xc0425c8647887a 0x3e944a787df1252))) (q (q (w 0x5740af816b0dea 0x2824000860d1452 0x302c456415d803e 0x31dc33085a5108a) (w 0x19860ae808b1bae 0x42407e833b1bad 0x57433081390192 0x282400f8a2b0012)) (q (w 0x3a4045433b8002 0x28ac19d843d089a 0x7c50480010012 0x178c52f40e982ba) (w 0x1c4405580a30cc2 0xcee000815d01d2 0x33447cd80ab1f49 0xcec21e844d0116)))) (q (q (q (w 0x3a60ae800101d2 0xcee37285a50fc9 0x2d1c330c2fd0c89 0x1c4640f884b0f3a) (w 0x1e8238bc3011749 0x1c5c45dc7ad0b4a 0x5643888f6d0b7e 0x28243058a290676)) (q (w 0x3e6c10284928e23 0x11340458cd1132a 0x28a43888435087a 0x7c0ae80e90c16) (w 0x2e0a00fca090002 0x18cc25485e31d16 0x18240ad8f771eea 0x3a600f80011cf2))) (q (q (w 0x18245198a290409 0x282400080e902bb 0xf3c5c140e9803e 0x18cc25485e3158e) (w 0x124e3048f771eea 0x28cc16e840319fd 0x100e3048a090b2e 0x13e407481570926)) (q (w 0x3a600f8001025e 0x7c30489191705 0x100a074c0e9087a 0x3a4504815d02ae) (w 0x3a600f800109f2 0x5ac0b6815d1cf1 0x7c504800101d2 0x5760fa8e2881d3))))))) (q (q (q (q (q (q (w 0x162468f839d161d 0x35e430285971452 0x100e00f8a090002 0x124e2058167132d) (w 0x28e431481590615 0x28a42c4848f040a 0x181c6bc85971466 0x282400f80e90806)) (q (w 0x7943a540018002 0x3e5c07a801f83ce 0x27040e989d281d3 0x6fc07481b68807) (w 0x77c0f28f9c81d3 0x6fc02e81d90376 0x1c463038fa883b3 0x4074846d1f55))) (q (q (w 0x11b40e989c088db 0x1d62074c00101d2 0x11b676f879d03ba 0x100c0ec8f89029e) (w 0x22aa000c00101d2 0xb4a074c86b0b4a 0x1ad435383130ffe 0x100e00080e883b3)) (q (w 0x182c5eb80291439 0x18cc00280030c1e 0x1ffe5118cb68e2f 0x2f5a48cc27f0539) (w 0x1e02015c02b0052 0x181c62249958396 0x288e0028d40932f 0xbba52fc1db0de9)))) (q (q (q (w 0x1d244c44b6b8466 0xa9407a82ca9707 0x84410182071d6a 0x14d429b85b09747) (w 0x178c0818ca4974b 0x31de1ee8a4898d3 0x287a4f9c9f30c2d 0x177c6064c7d854e)) (q (w 0x1cae6ef872a994b 0x1ae2668c1db0e95 0x110c3c046b9842a 0x75c0f0874c99ef) (w 0x3346668877099ff 0x10aa687c30113e1 0x7840074d1f868a 0x84c16289de9a43))) (q (q (w 0x35060f685189a7f 0x2c6058825304e9 0x4940958281018d 0x9d667f8cd084a7) (w 0x33463bd81d70f35 0x1d326b0ca5d100d 0x7143a64d6b80f2 0x51c2414dc3839e)) (q (w 0x386e03c876e9c33 0x388646086e91c31 0x211a711cfa710c1 0x1d7272ac89303a6) (w 0x3976430883903ce 0x39e63b081e71079 0x1e92745c6b717e1 0x1ef274bc7c5038a))))) (q (q (q (q (w 0x7063ce877d0382 0x20f2765c1cb0ee1 0xacc50d4cb39966 0x32640f5893a9437) (w 0x3cf606888b89e53 0x1396193832909c9 0x7c3c381e10ec5 0x38d671a8886803f)) (q (w 0x3dae1df893d163d 0x15b27bac5a51109 0x36fa1d0c3a1074e 0x13d45e94f778582) (w 0x3b2e0e28eca97a7 0x20e43e081cf0eb9 0xd161a288f69f03 0x49247bc9650335))) (q (q (w 0x30aa4b2c0b701e2 0x76c3b04c2b864e 0x7c7ca883e9f13 0x3e5622c89549f23) (w 0xc5a779cef31071 0x75c3c94f979912 0x7060e08ecb0ee6 0x1e12741ce8310d9)) (q (w 0x4d460a4ecb8572 0x3e7607d8bac9f33 0x54c4f5c4f513d5 0x3e860ab82089f3f) (w 0x3e961a482210ab9 0x1f927d0c15b1f41 0x267a7d3c15b02ae 0x2bba1d3c3a7073a)))) (q (q (q (w 0x2c7a7d4c3f707fa 0x1e43ab4fad839e 0x1e741f988469f6b 0x1e4c0ed874e9f6f) (w 0x3bce77988609f73 0x26142cb8b5d0ad9 0x3efe0fb81b6930b 0x2b427dccdc31f71)) (q (w 0x21aa7d4caef1f52 0x168c4584a5994b2 0x289c38c4fc190da 0x37145e24a279b56) (w 0xeac46d4fc39932 0xebc28048db8766 0x1b9c33d86f7033a 0x236e46d84850dde))) (q (q (w 0xa9469c81030409 0x9445004fc58bc6 0x87c5dc82a5054e 0x373468982a09403) (w 0x93a73fc62f1cfe 0x98c14c82070052 0x37ae0148dea84c7 0x1ee27d4ca611f51)) (q (w 0x1e72395ce3b0e56 0xbf44d14e3b83d6 0x25ae4b584149347 0x21dc3e68ce9102d) (w 0x1eb417e882e9f8f 0x20c41f9879a9f93 0x3f1a1f9c8271046 0x3f1e40b882f04ae)))))) (q (q (q (q (q (w 0x17fa7e5c94718d9 0x38da287c6310a1e 0x3afa71bc19b1182 0x1e40cf4ea79d4e) (w 0x2cd659a86729d7f 0x1752511c0291445 0x17565238ecd0506 0x3f0a7e6c6091245)) (q (w 0xa0c1624fc38996 0xf461e283d09f9f 0x23e47e8c8b717dd 0xafc6b485fe9fa7) (w 0x4cc31d8cb69fab 0x258612f89608c77 0x18042ff856b0d91 0x39b61dd8e6c8d93))) (q (q (w 0x3752634c4f118d1 0x35a45594dd582be 0x240864d69857e 0x26435d4fd78006) (w 0x23435d409987d2 0x172452343e987e2 0x464046819a87e3 0x614092408d8196)) (q (w 0x183464840cb8a32 0xe8c2c7418582ca 0x23245b285f08747 0x19ec0cf46bb8d62) (w 0x10ac2ef834e96cb 0x312441e4c9196ea 0x3f6e0e4877c9fb3 0x27b27eec5e10ab9)))) (q (q (q (w 0x3f7e307816b014e 0x29ca7f0c10b0fbd 0x3f8e6f285bf12e2 0x38ea7f2c5251fb9) (w 0x2c0271dc83f095e 0x18346454fe78c1a 0x38ee2538e3a9917 0x18341378baf1915)) (q (w 0x1b744d784809fd3 0x3fb610f8fdc9fd7 0x1f7a6a4cd490379 0x28227f7c1070202) (w 0x13da7f8cd3d1246 0x6827f9c16102d6 0x345420a4ff592d6 0x18c434d8969052a))) (q (q (w 0xcf42ad88909a2b 0x25ca7fbc631066a 0x189a7fcc2570266 0x310c20a4ffb84fe) (w 0x3ff64d78d649887 0x121a1c3c4eb070d 0x2c6452346e98dd2 0x175c5f14fff8ace)) (q (w 0xe741c050018ace 0xe762ed8c188703 0x306600580071b59 0x29aa6d6c2c31c1d) (w 0x36440350038012 0x90416a50058efa 0x32246b042438486 0x401e2648bca9ac3))))) (q (q (q (q (w 0x1f7a804c4db1889 0x7ac28c500b8146 0x24ec722500d89be 0x176456883de9c8b) (w 0x14e45024ad187be 0x144c5e6500f9636 0x2d52289c4c912aa 0x165c5a950118bae)) (q (w 0x51c37488f896a7 0x291c1f8900ea027 0x40562e58e10a01f 0x25ec7055017948e) (w 0x20a438e87a69c17 0x38dc4135019907e 0x165c5ae4e379e5a 0x16241cd8b0e96bb))) (q (q (w 0x3c6e2ed8f1a9e5b 0x282280dc6051af1 0x15ac301501da02e 0xe047088b531ca2) (w 0x165c2c48865184a 0x40745198237202a 0x2d4e80b901b1af2 0x155280acd130bfd)) (q (w 0x20e21aecaff06ba 0x110c59c50179dd6 0x1484664824e9673 0xde43668230a037) (w 0x121c11e80570712 0x1bb416b82d31c32 0x16ec39387250c96 0x72c549423d828e)))) (q (q (q (w 0x40760e287a08d9b 0x407e3b880d31d7d 0x3cc2810ca091a79 0x154c2fe8977127e) (w 0x20ec504821f0a96 0x164c1b88752a047 0x12bc811858b0b22 0xc14177887d025e)) (q (w 0x30646898abb04f2 0x8d417888750496 0x408e0ed875e8ea7 0x58417782790df9) (w 0x1f0c53c80811252 0xc5435686711686 0x1d4c12780732046 0x1d4e41d823505e2))) (q (q (w 0x24a61518a870c01 0x12f41ac825914a9 0x17b42db85b50976 0x36dc3a98f31189a) (w 0x21f443d884f10e6 0x1abc4c086ad0e92 0xbc418886b11192 0xc0c18287a303b6)) (q (w 0x20ec290823505d2 0x20ea12cc6fd0ebe 0x12ee3af887103ce 0x12f66ba8c991ead) (w 0x1e0c3d187c309de 0x20ec0f081db039e 0x21d40df875f0976 0x1d4e25384fe8977)))))))) (q (q (q (q (q (q (q (w 0x31a3afc8c70339 0x9fc6d140c7880a 0x17ec7e7860090e7 0x2a1e056826694ab) (w 0x166e2cd837b133d 0x18241828abb1bb9 0x3cc611a8a329b47 0x291a7e7c2191cd2)) (q (w 0x159c29d8a1317c6 0x2fa45aa502390f6 0x14ec509887b0bf2 0x17e45f18ecc8bf3) (w 0x14ec5098fcf2046 0x34f22fcc87b0ace 0x9bc3d18a2902be 0x260430b82f10602))) (q (q (w 0x20ec4bb83170d5e 0x162c2c985e70976 0x39a410c860d046a 0x7bc25e4b5590fa) (w 0x17e46db8b54897b 0x9622fcc9d51f9e 0x20ec4bb83170e3e 0x1834290880d0976)) (q (w 0x2acc43d8db70432 0x1bf43068d131576 0x17e429282351412 0x165c6d142598432) (w 0x149437e823504b2 0x233210cc2190bf2 0x17e62d882598abe 0x1a4a38fc15f0939)))) (q (q (q (w 0x12e432246938d7a 0x207440d881112fa 0xf3c6da46bd8f32 0x2036407880b1032) (w 0x338450f85e9198d 0x25a4377869f01ca 0x17a61e786eb0e46 0x1b12466c8f11079)) (q (w 0x2a22478c4370876 0x20443aa880703ce 0x189425084c905e2 0x168c40c8597184a) (w 0x175c40d49778c0e 0xbc63a4b55902e 0x203a6dac8eb1916 0x20744b784c91892))) (q (q (w 0xbdc38e8c4d0d5a 0x7ac4038d610f32 0x201a6dbc1bf1036 0x13fc38086b71f2e) (w 0x8640df8db71022 0x175c2ef81b91936 0x35e27e7c4a10c62 0x169440b50238bbe)) (q (w 0x864813c5df204b 0x40ae3168ca6a053 0x10fc594cb290a05 0x1ffe17b87fea05b) (w 0x8942a9854f1cc5 0x1c72112c80b049e 0x153e0df81ed1ac2 0x391440d8dab1039))))) (q (q (q (q (w 0x1cfc40b85d70a9e 0x1a8401d85a50d5a 0x4fc112822f05aa 0x18c440a880505ee) (w 0x203c40380091016 0x153e6da8e62844b 0x18c41128549037a 0x4092112c0091016)) (q (w 0x3246da88051f9e 0x106466781bd13da 0x2411281630c6e 0x896405862d0c62) (w 0x398a20cc63115cd 0x18c12785531456 0x202c65085df0832 0x202a112c22512ea))) (q (q (w 0x207220cc0030a9e 0x383c53a8db71472 0x175c40d8c9b1ac2 0x202c40a85a5102e) (w 0x232410c81ed0ef2 0x201450e8cb70d62 0x201c3aa824f0832 0x6f40648107005e)) (q (w 0x89400186310372 0x201417b8bea8833 0x398a2a7c12f0f32 0x75c2a7863791d6) (w 0x1de420c880b100e 0xbc127822f01e6 0x36320ebc799044a 0x13242a7c5971472)))) (q (q (q (w 0x393c1274a1d8c5a 0x2b9e11090249457 0x398c50e881d1456 0xc405880502ea) (w 0x10640978225000a 0x18c40dd81bf0f32 0x202a0ebc1d7100e 0x8940eb863715ce)) (q (w 0x8620ebc7991016 0x175c2ef8c9315da 0x146428e8817135a 0x202c318803b0b4a) (w 0x203c40281a50f32 0x1fc4ba816102c6 0x2de20d2c1d70102 0x31b425085190b2e))) (q (q (w 0xf3c3168631101a 0x26c46f24225901e 0x4fc23d881b044a 0xf3c683881c844b) (w 0x24ea112c81b044a 0x203c4898a610076 0x3243168815044a 0x398a112c631036e)) (q (w 0x202c11288051916 0x8a43bc8c750f32 0x18c40db81010432 0x20403f8975034a) (w 0x175c812422583ae 0x3092112c80b044a 0x20742d188190a26 0x35844ac8c4d0b7a)))))) (q (q (q (q (q (w 0x40942eb881b1936 0x7b40df880b102a 0x202c813880705ee 0x358418c87268833) (w 0x34f42908a410b76 0xc66128847b079e 0x203c24c84c91861 0x322c17880ad0632)) (q (w 0x18b43188c7304de 0x86440381ed037e 0x89420c88051946 0x2044ba81a50f32) (w 0x360a0d2c1d700fe 0xec79441d78c5a 0x8960d28631102a 0x29ac28d83a50319))) (q (q (w 0x25d404e82250c62 0x6e44c581b70102 0x8960d281eb0c62 0x10546f2833d16a9) (w 0xec28c4319879e 0x1b744d784830942 0x41c10c83cf0632 0x203c0dd87790192)) (q (w 0x32040aa808119e2 0x202c3188225025e 0xc5a0d2c1a503d6 0x175c4038d6103ca) (w 0x69440885a5102e 0x1de418c86e30d6e 0x6fc65642259016 0x108218ccc4912fe)))) (q (q (q (w 0xcf63cc84a90762 0x128431382f116f5 0x207454d85bd0902 0x33c53a85c114e6) (w 0x1f5440987791ac2 0x201c40d83cf0c5a 0x10640f4833c8833 0x205c19b833f0bae)) (q (w 0x1b9c4648bbf1896 0x1bdc37d86b712de 0xc641e781bf0e02 0x409218cc1bf195a) (w 0x202c18c833d8afa 0x202a18cc1a51022 0x1af219ec1a5067a 0x12640c4861f12ee))) (q (q (w 0x322c1788baf015a 0x18b4318816904de 0x168c40c81bf034a 0x46c4f7426f9016) (w 0x2534403411b9036 0x46c40e87110f32 0x18b431884990942 0x106628186f91302)) (q (w 0x46c40e85970125 0x260431684a10916 0x204420c85030df2 0x18b45cb4093834a) (w 0x46c4c6822c8afb 0x24c2be881d1926 0x6f4040893107b6 0x104420780c9066e))))) (q (q (q (q (w 0x202440984190796 0x1be44c0896f0c62 0x206440d86fb1192 0x175c13788050b46) (w 0x140c37b85a5102e 0x69440883bf037e 0xc64407833d1016 0x32dc40340938816)) (q (w 0x201404981550f32 0x169440b85d704de 0xefc28187010d6e 0x102c0d288111016) (w 0xcf418c880f037e 0x25642de89768127 0x206c3cc82f70d7a 0x9be7ef8bc88237))) (q (q (w 0x5a44c78ca71b6a 0x46a18cc62d0c62 0x1d5208dc8071ac2 0x102c08d40938126) (w 0x6942d288170bae 0x3e0c53c411b9016 0x33cc678893112ea 0x29c498457d8c62)) (q (w 0x2b340db84190102 0x175c2be811b02aa 0x16942d188171032 0x24c3aa83bf0c62) (w 0x46e0d288111016 0x33cc67889311599 0x78c0ee87790f32 0x78e0d288110c62)))) (q (q (q (w 0x33c44988cbf12e9 0x46c474877919e6 0x2044318875503c6 0x13f208dc093034a) (w 0x26cc37383ad0dee 0x32043cc84a91572 0x6da0f1c3cf025e 0x33c40f1898b0452)) (q (w 0x694408880b0c62 0x24c08d880f067a 0x6dc04081e28833 0x106411280c90376) (w 0x18c408d880f067a 0x24c0d288111016 0x322c522880e8237 0x24c40648c75044a))) (q (q (w 0x15240dc898b036e 0x2014049862d0c62 0x89440741a58236 0x2040dd83190192) (w 0x24c2058631034a 0x262a0d2c11b100a 0x69467887d70a92 0x18c4049811b100a)) (q (w 0x46e0408cb48127 0x24e40580932051 0x6961e083c30fd1 0x2bcc22d85d91f51) (w 0x17844bc41e389da 0xc6645c8312844b 0xa64127805d04c5 0xa661e788e684c7))))))) (q (q (q (q (q (q (w 0x3faa19ece971079 0x1eba20ccc4b079e 0x1f1227ec8b1095e 0x152662584131d9e) (w 0x15f641982b1103d 0x187e413833d1199 0x3b3231bcf0f107d 0x2abc16847d78bae)) (q (w 0x1562406c6a31302 0x16cc2084347868e 0x19d446489690bde 0x110c0688973182a) (w 0x23367268f989173 0x287a473c9491ef9 0x244e20988e992c6 0x25de221893181b2))) (q (q (w 0xf567be813307a9 0x28ba4bccc3516a5 0x1fcc49a86ad0a06 0xed4209497f8d3a) (w 0x263e0728414931b 0x4a24d6c0a3183d 0x7ac54049b1807e 0x8a615882289367)) (q (w 0x287615780d1139d 0x162a4a5c0f91295 0x72c62e4a2b9482 0xdb45334a45855e) (w 0x203a533c123024e 0xc1c39e4a818562 0x8e611c8cfc8e7b 0x2f12557c2bd1e25)))) (q (q (q (w 0x25ac6174acd88c2 0x72c31b4ae781ca 0x18de78887870f8e 0x23c2576c43f0e95) (w 0x3f6441d4af38c82 0xe6e1cd83a296ab 0xa5c2ed89df1b99 0xd342138fdc852f)) (q (w 0x31046b785fe8747 0x2c2658487c696f7 0xcbc1b383231749 0xc8e2ed8dcd0656) (w 0x227c5d7c2351bc1 0x2f1627a885c977f 0x20d43d98c1d0fa5 0xf3c2538e20982b))) (q (q (w 0x31062d18830983f 0x10fc651c0d90825 0x32d65378600995b 0x2862473c8e71585) (w 0xb4c65fce190b66 0x19cc35189af1302 0x333e25388f9028e 0x1f0214bc2970545)) (q (w 0x29cc3be4995932a 0x232435683131092 0x2f2a679c6750ce2 0xd441334cfd87f2) (w 0x13245348d5c9adf 0x36d61108baa9b1b 0xa5e2ed8297053d 0x2e0619483d71701))))) (q (q (q (q (w 0x6f24c1c5d91305 0x10f44574db7935a 0x1ef40e187589bc3 0x303a726cfb90f3a) (w 0x13cc4d54c0f865a 0x393e07c8ee29357 0x3e92731c1651f25 0x18145714e978bbe)) (q (w 0x1cf6304873c95c7 0x31da11cc60d0471 0x18346a64c7789e2 0x2ab63078aac9a9b) (w 0x265a54ac2bd1529 0x18347d144d189a2 0x31a60028c68932f 0x3562766c4f51245))) (q (q (w 0x13ac7b14d598c16 0x26ce27789b29dc7 0x17521a2c3270689 0x176c7ea45d58bae) (w 0x3c460048fde9e1f 0x37526b4c5db1ad1 0x72c50e4dd58c1e 0x2e061988b80943b)) (q (w 0x13122b6cba50ad9 0x87438b44c58992 0x3ca60e88f6a8e2f 0xe82058c2fb0161) (w 0x181459b42fb864e 0x2cde3188e7e8743 0x36123f0c1fd0fc1 0x71431d4d8589da)))) (q (q (q (w 0x25de15989768c77 0xe8a131c2e104c5 0x3dc64843a38c62 0x26618f80989923) (w 0x3632205c40b0a91 0x181c803454989da 0x24a62ed89289b1b 0x1b6273fc4ef2019)) (q (w 0x179c00046d98c16 0xd1619583448003 0x2c25c0c4f11701 0xcbc17d40b18556) (w 0xbee30289848557 0x2d724c2c4f51921 0x13ac6c64b5d8c0a 0x36362768fa89923))) (q (q (w 0x672500c5e11401 0x13461748bf917e 0x3cc62a4f63829a 0x13cc0aa89e898ab) (w 0x3dae34f8b0c93d3 0x372a7c1c43d11a5 0x5b45b54f93860a 0x3e660f9812c96d7)) (q (w 0x357251dca3b0f71 0xf5c2a44fa389d6 0x3e9609f87a68a93 0xf141fa8c35178d) (w 0x13ac3038967177a 0x28242a643f59dc6 0x38fc03c8a76978f 0x1c6c08682a49dc7)))))) (q (q (q (q (q (w 0x4360068dcf000e 0x36566ca8d970015 0x37f63e28dfd0fa1 0x36ea6cac62f1b29) (w 0x8bc57e4dbb9c2a 0x386e70d87d295fb 0x1e6a7d4c5a51121 0x128425c849b1286)) (q (w 0x3b2c444494388f6 0x3f3e09a88da9d97 0x30a27eac3510e35 0x3f6609781471916) (w 0x7027efce0f073d 0x6527f5c1bf031e 0x5c60bb817100b6 0x401e3bd82b91065))) (q (q (w 0x1f0442f81471045 0x5de02e8176a01b 0x409e00280090105 0x2012814ca3b0fa1) (w 0x3f7c1d0457d8afa 0x5be317816e9fbf 0x1d8a817c2b117dd 0x20d2818ce3d1d7e)) (q (w 0x271e4e3879b0602 0x40ce02c81770325 0x217a0b8c171031d 0xbe456f4f1f9e3e) (w 0x40d60f7851e95bf 0x40de2b684590a2d 0x40e60b381630fbd 0x95c243894705ad)))) (q (q (q (w 0x258c20a503b879e 0x3094425503d852a 0x89281fc4a1094e 0x28242dd904184a2) (w 0x23b475a50438a42 0x411631882bd152a 0x411e2c382470be5 0x317e1fe88b518bd)) (q (w 0x1e9c41f81db0ec5 0xef4729446d88da 0x1f42824c4ff0a06 0x424825c7730572) (w 0x178c15382a11b7e 0x37be0848dee9b7f 0x12fa826c15f1b05 0x9ec0c544bf872a))) (q (q (w 0x1e4c0e08aa8a09f 0x317c5f350518f7a 0x1f2c4aa90538ace 0x1dcc15c9050a0ab) (w 0x3f45dc50518f7a 0x854349825aa0af 0x12042da80970aee 0xf3c6fe8d070906)) (q (w 0x1f0a04bc7d10f8a 0xa9c15a809720ae 0x1d24373828d0a76 0xc043e889ef0e7e) (w 0x1adc82883110f7a 0xc0450589ef0e8e 0x1f443e987930f7a 0x255453084a120aa))))) (q (q (q (q (w 0x289a04bc7cb1932 0xc443de425b84ae 0x12844f787470d6e 0x25543e990530fa2) (w 0xf3c39646938f96 0x1a4c18087bc9bfb 0x1f4c04b90532052 0x1f2c64c879312aa)) (q (w 0xb0473540979382 0x28241d046938bb6 0x41561e78562a0a3 0x35e282cc5a50f01) (w 0x414626484db20a2 0x211c40c8a31115d 0x417617b87aea0b7 0x3b3a6a0c4ef1a81))) (q (q (w 0x385c0cf80c91d56 0x13b427787c509be 0x5ba82fc4eb1106 0x2f3c09680a10172) (w 0xdbc4888e34a0c3 0x209c15382f120c2 0x1e431d8317062a 0x217c3d2883d067a)) (q (w 0x417c33886ad0f8a 0x142c28484d700f2 0xcf442f87c50a0e 0x220c4aa84ef09be) (w 0xcf6275876109d6 0x417e09582810249 0x12843c98d570f75 0x3a541c34d578dce)))) (q (q (q (w 0x3a4a1c3c4ed0c62 0x168c3d74e938dce 0x3a4c3d0838720c7 0x1e82832c4df0942) (w 0x419419e5067a0c6 0x41ae5e689c4a0d3 0xc5a836c9ad02dd 0x3a544aa506f838a)) (q (w 0x1e45e68fb6a0e3 0x128427587591072 0x137c2778e4d0a12 0x2b8c1f94fb792aa) (w 0x4b45e790610512 0xc5415382f105ee 0x2d0c33886ad20de 0x41847da8822a0e7))) (q (q (w 0xc5415382f105ee 0x66c33886ad20de 0x41cc60c905f0192 0x128427581351f6e) (w 0xcf4283850b09ae 0x2e9426f84ef1c9a 0xdd43d74fb58a12 0xa24064879b15c6)) (q (w 0x4b40958bcf20c2 0xc5c18a82a705e2 0x13b483487a286eb 0x1ab41ba47a389be) (w 0x3ed43d0879d0f46 0x142c26b84a109d6 0x13bc726833d0a0e 0x1ab465b437589be))))))))) (q (q (q (q (q (q (q (q (w 0x1e4c3dd8d570f47 0xa148304fb58f7a 0x29da5e7c12d179e 0x18bc836506184ee) (w 0x41866f3906120d3 0x417c1298e0f1479 0x3ed45e78de720c2 0x2e941ba87c30e9e)) (q (w 0x13ac27684ef0c5e 0x142c28484d709be 0x38421bac33d0a0e 0x36545d2ce0d0b46) (w 0x41426f3c2bd179f 0x44409680a11be6 0xdd481382530052 0x137c26b850b0a0e))) (q (q (w 0x4446f384ed09de 0xdd481382530052 0x135c26f84eb09da 0x94e27785070a16) (w 0x355c1bac6ad0e39 0x355e3c987bd0f76 0xfce03c8c0907e5 0x379e09a8e330f35)) (q (w 0x208c3ab807920a9 0xdd68328374a0c3 0x41b626f87ab12a9 0x1d5a837c82d12a9) (w 0x1eec837836f07e6 0x1284275882d1046 0x94c27784d709be 0x244431d87ae87e7)))) (q (q (q (w 0x4152291c0790a46 0x137c2778e330942 0x3940ec8754a0ab 0x121454b86ed0192) (w 0xbdc82a83b30c62 0x142425085230e9a 0x137c277833d1c66 0x1ab2291c25306de)) (q (w 0x1e843ae8cb720ca 0x148e19e84df0a46 0x13bc2918fb50e9d 0x13b4045833d09be) (w 0x13b4318907107e6 0x148e7db87bc87e7 0xcf427783f31086 0x2a5e26f8e4c87e7))) (q (q (w 0x38ce27686311d29 0x8447534fb592aa 0x3ed41958ea69f6f 0x13ac26f8a9707e6) (w 0x2ed282ac62f09de 0x86409382a720ca 0xc1454a80b9135a 0x18c43178fb720aa)) (q (w 0x142c26f84eb09da 0x2a5c1f9833d0a0e 0x3ed401f832b09de 0x44453349ad84a6) (w 0x5bc0508dcd04ee 0x26b40048ea7060a 0x137c27584ed0c5e 0xfcc28584db09ae))))) (q (q (q (q (w 0xfc19584ef152e 0x1f3a01fc2531f6a 0xcac26b85a31812 0xfc27787c106de) (w 0xcac29182531f6a 0xfe277833d1f6a 0x28670a8de7104d 0x38da0b7c5a31c19)) (q (w 0x13b40458de71a3a 0xfc27781c10942 0x66a129c4eb09be 0x4d4777433d9646) (w 0x3c221b7c3cf067a 0x13b4129836f10ea 0xfc27781c10942 0x3c24045436f89be))) (q (q (w 0x137c27784ed10ea 0x168c5e6878c87e7 0x34c3c4878112aa 0xfc284836f07e6) (w 0x41ac04b436f89d6 0x13bc28484eb06de 0x25545e68e3486df 0x13ac284836f1106)) (q (w 0xfce18b877c86df 0xf3c19e813520cd 0x8643958e35138a 0x89482845238382) (w 0x13b4291825d20d2 0xfc27784a109d6 0xe1c1b7830509be 0x148e6ab87c4870f)))) (q (q (q (w 0x1e944078ff9104d 0x1cac153852304a6 0x13ac3188f1b18ae 0xfc27781c10a0e) (w 0xe1c045836f09be 0x22e4407436f89da 0x94c3d287851112 0x1cac6b085230142)) (q (w 0xfc27781c109d6 0x13b41c3808b09be 0x22dc30f47cf86de 0x70427582531c6e) (w 0xe1c26f803f09de 0x1df41ba87708c3f 0x187c0698e390f0a 0xfc27781c109d6))) (q (q (w 0x13b41c3808b09be 0x187e37681d886eb 0x1dc41e7848305ee 0x34c71c87850efa) (w 0x28404581c10192 0x94c765883c9173 0x13bc31883751172 0xfc26f84a109da)) (q (w 0x1f3c1b784eb070e 0x1f4415c852284a7 0x94c0e087730f7a 0xfc1c3808b06de) (w 0x13ac27684ef09be 0xec45a9886a807f 0x37942438415086a 0xc52129c3cf1892)))))) (q (q (q (q (q (w 0x94c3d2882705ee 0x25a433989af01a6 0x2a4c33886ad0cea 0x13ac05084ed0116) (w 0x94a1b7c4ef0382 0x25a433989af01a6 0x13b40458a930cea 0xe1e51c8fde86eb)) (q (w 0x2841b783751079 0x70627781c109d6 0x1e042d1854f0f19 0x70601f862f0382) (w 0x168c1b7c5971c19 0x3844317803f0c52 0x35e46f9880a8a47 0x13ac42f8a3913ca))) (q (q (w 0x1f3e01f862f06a2 0x35e44f28df31031 0x1f3c2d18597110e 0x13ac29183510506) (w 0x189c2de84ed0116 0xd46317803f0c52 0x168c51c905d160d 0x1e8417b88388a47)) (q (w 0x168c291836e8f9f 0x13ac05083510f9e 0x13bc317803f0c52 0x168c2cb883086a3) (w 0xfc31483511046 0x15e456543518c5e 0xe2407180dd009e 0x38dc70b82d5090e)))) (q (q (q (w 0x19c435086e71d26 0xf3c3d081c50fc6 0x28241c3404f90be 0x1f5a1b7c9671af2) (w 0x13c72d438788de 0x13b404587a1038a 0x13e27784eb0142 0x1a921c4ca390615)) (q (w 0x3944d282571a2a 0x280407c834c8a47 0x148c0e28819043e 0x149471a83cf0f5e) (w 0x18c4317836f0712 0x13c2d182f10116 0x13ac05084ed007e 0xd4417881c109de))) (q (q (w 0x168c1c48830809f 0xd4401f804f1046 0x13c1c48b06809f 0x2712027c03f06a2) (w 0xfc277862f0a9e 0x28dc663404f809e 0x70639086a3134a 0x22c27582531c69)) (q (w 0x25a433989af09da 0x28e478943518cea 0x22c27582530713 0x25a433989af09da) (w 0x94e1a8803f0cea 0x94c0a383891c69 0x1d82129c4eb007e 0x51c41e81cb1d7e))))) (q (q (q (q (w 0xd4627784eb201a 0x5c40c78ded100d 0xc2431382830512 0x6fc4b38fd51a02) (w 0x94c1a886cd0336 0xfc27586310c5e 0x13c27784ed0116 0x23040e7874a84a7)) (q (w 0x10521a8c77d0f0a 0x26bc4b484870762 0xd441c4c6730cea 0x1e043c28147079e) (w 0x13b404584eb04a6 0x28e48218fde84a7 0x259c39285a30f1a 0xec462543518f02))) (q (q (w 0x1bc426183ed0a47 0x38641b983770c6a 0xd4437086ed090e 0x1dd43bf8147079e) (w 0x34c06e87810f0a 0x94c064872b01c6 0xfc31784f90c26 0x13ac027817909de)) (q (w 0x3652129c4ed0116 0x13ac12989c51472 0x1d62129c4ef007e 0x1a621a8c1cb0392) (w 0x1e140a38a1f0382 0xed44bb88888383 0x95c4b98c5d028e 0xdd21a8c4eb06a2)))) (q (q (q (w 0x217c41c900d0396 0xfc31781c106a2 0x13b40458ddf14ba 0x70627784eb04a6) (w 0x1f444e284651bf9 0x13ac0e087c50ee6 0x13b40458253007e 0xa3416241c189de)) (q (w 0x17244b38bec86a3 0x18bc01f86290382 0x1e14157883c86eb 0x14948088d7888cb) (w 0xdd60e084ed06ea 0xdd4193856b1969 0xfc4b3863106a2 0x7042e582530c5e))) (q (q (w 0xf44537900e86eb 0x13ac1ba861d06de 0x704317803f12ce 0xd44559836e86eb) (w 0x18bc1ba86270612 0x94c02781c1007e 0x30d480741c189d6 0x168c41883d10b2e)) (q (w 0x18bc01f89671852 0x3122129c1c11046 0x320c41990071676 0x18bc40f81cb04a6) (w 0x1eec3bd808b007e 0x70471c84eb104e 0xea20e0c4ef09da 0x7040f7862f007e))))))) (q (q (q (q (q (q (w 0x73c3aa4253809e 0x73c3b04351900e 0x36540b74375907a 0x130e2758bce8753) (w 0x70418480bd04a5 0xba2027c4c3009e 0x3b047ea8e0f1d3a 0x2fdc166862f12ce)) (q (w 0x13c01f84eb09de 0xccc1238baa8383 0x189c17485250b9e 0x3f545e783051472) (w 0x13ac3188c4506de 0x13c317803f12ce 0x294c3c2403f8382 0x13e437883d1112))) (q (q (w 0x7065a18c2f0f31 0x94e3e884430ee5 0x3f722a7c5e11cad 0x265441c45798b0a) (w 0x153e160854e8b93 0x187631782831ff5 0x25a420983ad11b1 0x18d633886f70cea)) (q (w 0xbdc0998a0101d1 0x3243d888331092 0x1ec441981330336 0x222425488da8de3) (w 0x13b4278886b112a 0x1bc440d8af70116 0x1bc63d888330266 0x1dd644a81e70ed9)))) (q (q (q (w 0x25bc3f98c2d0821 0x20fc31d882890df 0x1df245cc7a70f8e 0x23663b8878703be) (w 0x26560398e89103d 0x1a7c48388c10526 0x301c42549ad8cf6 0x140c3a985f10772)) (q (w 0x11344d687010e72 0x13e471e8d611092 0x26b63be880701a2 0x287c00d804d0299) (w 0x241c0cd808d0526 0x1ce433d86670d3e 0x212c2df8ce70bde 0x20dc28183b91222))) (q (q (w 0x13e471e844d0fba 0x287c4ca401b81a2 0x19ec34f89070526 0x157c00d414d81a2) (w 0x53438087390be2 0x201c424844d135a 0x1f7a00dc77d1ac2 0x29b20a6c0f101f6)) (q (w 0x178c5d846679932 0x26562ef89d2920f 0x36624d6c60d160d 0x340c4d682ef1246) (w 0x6f423d89951446 0x23c24cace8d09ea 0x2da41d049ad8e86 0x1c6a51bc6050b2e))))) (q (q (q (q (w 0x210c15d8c8b0606 0x6dc0a787de94a7 0xd461a887b894bb 0x210c3ac84bd1fb5) (w 0x1d2c3b384bc94cf 0x299e53381cb039e 0x2442536c5bf198d 0x6c3de4a9796ba)) (q (w 0x2b2e0a384868037 0x2c8e25084a71b71 0x1f3443b86cd0f15 0x2cee4b38fd48d9b) (w 0x16ec2db83cf19b1 0x2d765c785249687 0x3e0a5b4c43d081d 0xdd43e24bed8b7e))) (q (q (w 0x22ac61f8890980f 0x37341524c0990ee 0x374c3e84c2d8a6a 0x21ee43d88890f1e) (w 0x31163c781cb0fa1 0x315e5f788b71181 0x2a4a66cc0051a51 0x34763c887d318c6)) (q (w 0x1f344e48c9d0f59 0x2c766718b1c9393 0x32766458c310575 0x2e0a671c5a30f41) (w 0x103634b86ad081a 0x14025c1c0f919b1 0x53c37f491f923e 0x24dc5f74d2982a2)))) (q (q (q (w 0x373c6e58b2a9aaf 0x2f5c17182a49b33 0x15e41a680050062 0x22422c2c62d0b0a) (w 0x35245ed4db99e5e 0x3fb41a6802d0062 0x27c2016c5e1043e 0x3f8a6e9c81b1912)) (q (w 0x13bc6ce4ddf8572 0x13bc0dc4de783d6 0x7b46cf4ded83d6 0x20a468487569c2b) (w 0x6d2684c1bf03da 0x1fee04080f30ff6 0x1da697c4f51a5d 0x28e47304037806e))) (q (q (w 0x3d546c240778942 0x29847ab4e179782 0x298271ec4eb1aea 0x13ac1f384c7150a) (w 0x2a160aa89ea898f 0x395e017802911d5 0xe6a744c2b30525 0xe6e2cc8b1b048e)) (q (w 0x8d46898abb0bf9 0x2fe2746c6310c5e 0x252460e4bf98c1a 0x1a3c38a4e939efa) (w 0x15cc118c2310b2a 0x186c11f804900d6 0x110c651404982fe 0x8d43068aba80d7)))))) (q (q (q (q (q (w 0xb042ed82a08ae7 0x1a3e3178c588b2b 0xaec1768525188d 0xaea38ac6310c5e) (w 0x9dc1124c598606 0x3a7607a8bb89947 0x2ff610f85e117f9 0x3a9e10e821f0001)) (q (w 0x3b0618181530575 0x140a765c3ad15b1 0x2a2449a84b1034a 0x6965f882f90d6a) (w 0x1f5a2acc5ab0ab1 0x3c2622d8fff0506 0x3912797c0791fa5 0x18146029009186a))) (q (q (w 0x15c1c582309eaf 0x1b9c56f84850482 0x340202bcbf10d5a 0x210c6e68df31a26) (w 0x3df67008df28463 0x8c611a860d0461 0x3f5a7dac05d2015 0xaf44de8633084e)) (q (w 0x17842c78d010b56 0x26fc0308df3044a 0x40cc7e181f4884f 0x28b41408fd70316) (w 0x87c2f08843057a 0x1646818df3044a 0x2604592879d1a02 0x68433986a3135e)))) (q (q (q (w 0x182c425883d028e 0x1ef4213862f0c0a 0x8c440f8d030fbe 0x26fc7da80730192) (w 0x3fc0414427844a 0x8944df84270012 0x18dc46e8e90884f 0x127c25084eb107e)) (q (w 0x380c2c38849093a 0x3246f985e1069a 0x29c10f8fc51076 0x1ef43ef80ef0146) (w 0x89421382371e0a 0x20f419a8732814f 0x181430585791096 0x12847f588c0893b))) (q (q (w 0x51c3718af90cf6 0x110c3de883d16aa 0x1d6224fc83b0efa 0x127c053883900f2) (w 0x28b44248443093a 0x1ef43be8e0f057e 0x20ec05180ef013a 0x8dc7e287df1e0a)) (q (w 0x87c2f08843084e 0x8940648231103e 0x67a04ecdf3054e 0x104c1da87590392) (w 0x1ce4397867b12de 0x20e442484430be2 0x1df441d855f1c06 0x34e42ad8fdd0f7a))))) (q (q (q (q (w 0x274018810501f2 0x8946f980c9054e 0x366a04ec21f0bc2 0x13ac4dd85eb075a) (w 0x18cc03c81c90b7e 0x65c57187591096 0x35dc41e855f01a6 0x16142ad8fdd0a42)) (q (w 0x9e40188deb1072 0x275c1348bd70fbe 0x274128821f0bc2 0x29e41d80d30462) (w 0x178412f82cb1ae1 0x44c04e8231043e 0x2f5c7eb80a6884f 0x87c2f08197084e))) (q (q (w 0x29e2f381130462 0x29e466b82770595 0x17842f380a70f7a 0x29e089809d043e) (w 0x210c213c25f0e35 0x35a4134449d813a 0x87c0538849093a 0x1c6a053c231013a)) (q (w 0x10d422188491e1e 0x27410f8843014e 0x6fc75f40a79076 0x1e74393818b0cf6) (w 0x14842df83d50b6e 0x1643ac88491096 0x20e41a680731f6a 0x1ef44df8d6915c6)))) (q (q (q (w 0x9ec06480f5046e 0x9a45eb820704f2 0x207c10f849d13ae 0x1df45c1809d04a2) (w 0x29e2f08231014e 0x84403085ab0b19 0x245474b871b04be 0x1864df809d1086)) (q (w 0x212c0cf85bf1c3d 0x2b8c3ac81c91092 0x32407e877d1ad2 0x9e46828bd70f7a) (w 0x210c38d825f04fa 0x274128821f0bc2 0x18429080730462 0x3f845eb4061937e))) (q (q (w 0x18411b8e0f04be 0x8c410f85e11086 0x18658380a7013a 0x66a04ec13f0f39) (w 0x1e2450240a79ec6 0x9a66078e2c8463 0x1df417c8dc10ef5 0x2e243c085a30f1a)) (q (w 0x1cc44c086150b26 0x10d4134855f0bd6 0x8c43c48a6908b2 0x166481b423188a6) (w 0x116c2768a050556 0x9a6229878914d2 0x1df2155c60d1245 0x1adc155877b17e2)))))))) (q (q (q (q (q (q (q (w 0x1e442df85eb0e72 0x13b45e081bf1846 0x116c3c78459086a 0x114c5348c0f0abe) (w 0x27ba134c2690f12 0x17ac39889810462 0x12844aa87910b7e 0x10d4607855f04d2)) (q (w 0x1e3c3c48a6908b2 0x8c63c08e9b08b6 0x1e2a134c2f113b5 0x2aa43be4459a0b2) (w 0x248a24ec1bf0d6e 0x10a41fb8b7f098a 0x10a627685170bbe 0x1e3a24fc1bf0535))) (q (q (w 0x1dc43c28be70536 0x10a41a18c9914c2 0x1e2428b851d037e 0x8c422c879109da) (w 0x1e4424f878e8537 0x127e1288df28853 0x3cbc1538d611532 0x1e34155877b028e)) (q (w 0x1df43b980790b46 0x6fc214877103d6 0x1d2c22c878109da 0x76c56144298f22) (w 0x1de433d80611bde 0x3246d5825b0e8e 0xbf45c7877a8af3 0x2376155877a9077)))) (q (q (q (w 0x10b42d1878d0af2 0x2f0426c83f70ee2 0x177c276878f0852 0x281411884590f02) (w 0x1e4414d874b0f12 0x127441d8efa8537 0x3cbc46e43f7895e 0x1dc40f5877d0ee6)) (q (w 0x11643c085df07ee 0x14640df87910e96 0x16f474d84ed0462 0x1f5c5238be7054e) (w 0x11643c087890536 0x2e84716429b8462 0x1164276829b0f0a 0x168c606878c8537))) (q (q (w 0x1e04276829b0bbe 0x137c28c429b88b2 0xbe45ab8bee87ef 0x2ecc54184768853) (w 0x81223bc6050b2e 0x1dda24ec151029e 0x12943f44579829e 0x182c5b3483b8946)) (q (w 0x1d163a2875491bb 0x155a4dece770ed9 0x21bc37b49db8bae 0x2222541c8d70a06) (w 0x10541e787850886 0x3646d94aa98826 0x3e545e04af98f0e 0x39125abc03f1c8a))))) (q (q (q (q (w 0xfd6264803f07ea 0xa6a5b3c5391da5 0x316c2164b7f81a2 0x51c7808ef49713) (w 0x18c42154c2381ca 0x2dfc712442b885e 0x2dfe0b3898a885f 0x183411a8c9f1b5d)) (q (w 0x366e4518dcc98b7 0xc0444a81ef0f61 0x1ab421a83150e0a 0x1e3c33881290246) (w 0x22cc0e78a45033a 0x37a413d8ae31092 0x366c40d8bf9172a 0x94411a886b0c1a))) (q (q (w 0x843b687d11cae 0xb6c05486ff0102 0x316c02e812f00e6 0x21240e788be8153) (w 0x22fe0408fb285b7 0x4bc03982db0ed9 0x8d405482e905e2 0x316c45f87d10c1a)) (q (w 0xb6e27989ec8153 0x212245fc0a91c5d 0x407441c4a4584b6 0x25bc4c68c2e97f3) (w 0x39438086f70cf6 0x366e11a8c9e931b 0x39aa6d9c01f0ef9 0x4426e0c2c30b9a)))) (q (q (q (w 0x49409680290582 0x101c60c90271e82 0x18c46e085af0bf6 0x3a9428884ed09de) (w 0x3a9450241118a1a 0x1946c9412d8a1a 0x446088812c880f 0x4b627686311eb9)) (q (w 0xb126c9c5af0bf5 0x13b42778631021a 0xea627583a8821b 0x4442868ea50219) (w 0x4341418d92821b 0x1802086c50d0c62 0x434318850d0b5e 0x44617c8e5a821b))) (q (q (w 0x9fc0ca83a51c51 0x8c0934dc18502 0x8e6c380bd06d2 0x361e3a781cb0e95) (w 0x361c0f081cf0ee5 0x37be7198a049b0f 0x1ee270fc3b11fe9 0x1dcc13c8dfd1be6)) (q (w 0x30c6e080231c52 0xf3c6838a770f26 0x1f143dd89c11416 0xfc27587d10fa6) (w 0x1444286850909de 0xcb4276808b021a 0x2ac80140239bde 0x38a4143840907ca)))))) (q (q (q (q (q (w 0xea41f2c32d0186 0x1434284840989d6 0x37062768def0a22 0x39403c8e1f1ac9) (w 0x341c3cc874d0bd2 0xf5270fc3cf028e 0x1ec44de80e504ae 0x4346e08e1f1036)) (q (w 0x370601184ed0116 0x405c41c8fd10335 0x370440580e51f02 0x22c08684ef028e) (w 0x1e926e0c02309da 0x3c4c1f2825707aa 0x1d844078ecf00f2 0x13b42758dc110be))) (q (q (w 0x37bc288850d0a12 0x148468a43d58046 0x19d41e782571846 0x318c07280790342) (w 0x2074436876f1116 0xfc27583d51eda 0xf5601184ed0116 0x1e6c7a981c320c1)) (q (w 0x1d5c67583e50142 0x14242778835104e 0x13b404585110a1a 0x8c6f784eb007e) (w 0x3241c48e369a2b 0x2f3c1f28e4d1402 0x1434284806105f2 0x8c0a383d50a22)))) (q (q (q (w 0x13b404583cf1a2a 0x370627784eb1bde 0x1eb415383e51d6d 0x274c68381cf1e5e) (w 0x13ac6e080e90ed2 0x434288850d0a12 0xf540118def0662 0x22c1e785a51a2a)) (q (w 0x18ec3d2433189da 0x20f403c8f1307ca 0x142427683310ec2 0x37bc27585110a1a) (w 0x3842198cd150046 0xf3c68387a107ca 0x22c288850d0a12 0x217c086886b09da))) (q (q (w 0x37bc68a84eb0662 0x30415e8ed68663 0xea459987911706 0x1dbc4458079079e) (w 0xf5419888b310da 0xfc27586311a2a 0x22c08685110a1a 0x8c6f7832909da)) (q (w 0xf94343874c8047 0x1d646a38e3f079e 0x1dbc3b0874f140a 0xfc275876d0ece) (w 0x1444286850909de 0xcc62768219021a 0x327c2d68407133d 0xf5611a84eb0c5e))))) (q (q (q (q (w 0x8c1f2c4eb179e 0xac44638c2e880f 0x101c40c8847039e 0x13b419880790432) (w 0xf5460c43318b46 0x168c19888bf115e 0x43427686311d2a 0xf5478943318046)) (q (w 0x101c4e2476789d6 0xd72198c4ef0662 0x13b431885250b5e 0xf54708435d9af2) (w 0xcc61ae83310046 0x142405f8ee91c51 0x28141e280230a22 0x377a1aec17910ca))) (q (q (w 0xf3c34343d581a6 0x1f043d08a59133f 0x217c01f886d09de 0x20e4276885d09d6) (w 0x20e41ea878106ba 0x21b442f885d10d6 0xfc27584ef0f82 0x158a1aec10d09da)) (q (w 0x26f43d88dd1026a 0x1a1c20387ae8ac7 0x13ac72685630b7e 0x13bc2d183cf021a) (w 0x13b4204410d86ba 0xd74288850d0a12 0x436719810d140a 0x4342d184071161)))) (q (q (q (w 0x38d2086c35d007e 0x13ac011810d0ece 0x168c2038878821b 0x436276835d021a) (w 0x4341aec06113a5 0x231c75f410d8662 0x10264718a74880f 0x43427783e51389)) (q (w 0xbe416940238046 0xbe416a410d828e 0x8bc11a8c29028e 0xf962d185a51152) (w 0x28e426a8a09146d 0x39040e78bf11eda 0x22a40cb89c90ed2 0x142661485a30b4a))) (q (q (w 0x19cc35183e5178d 0x13b401f86cd1eda 0x97c7ec8197108a 0x2a5444285a31152) (w 0x3db21f2c5a50c62 0x236c25084a706de 0x97c7ec83e51e96 0x168c45488851c82)) (q (w 0x18bc2d2821d0406 0xed41d78ab084bf 0x10fc1b7c635033e 0x411472043e581a6) (w 0x3d2c1f2878b0a1b 0x97c63484eb13aa 0x169410e8203108a 0x3a4213859484bf))))))) (q (q (w 0x80c12f800101de 0x97e2d2889b043a 0x3dc461488fb0a11 0x373418182e8884f) (w 0x183411a889b1c82 0xefc77887ad084e 0x169445487691ee2 0x1adc28444278b46)) (q (w 0x302414e870104ba 0x1da472083bf057a 0x319c455800101f2 0x22a421388850c16) (w 0x3d2c1f2878b0b46 0x1434213c5a513aa 0x3d2c1f2878b04be 0x12fc5a513aa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486502173637977514081),(3,15302295687),(5,15302295691),(6,15302295699),(7,80273610948624),(10,1188999232510689289),(13,74962071605563656122409024),(15,123155503390753),(17,15101321425),(21,9076635854410903314567),(22,8523413697629752058015),(27,82209907568648541834452999),(29,14564114486),(30,1135035764461805769),(31,16980386015),(34,9335115471767855325330),(35,2535548817783202240660741470543901),(36,63144090313623758366330402801736433681),(39,113648177610738079072419930),(43,2535563671553438754935985439768602),(47,1126029114626662539),(48,15503646784),(51,126458199072832),(52,547230554390646771201988477067),(53,12618117929805699014681),(58,1115169304938632429110081844723050369817632774),(59,74962071767705884943982685),(69,14362820694),(70,708186330525489717430808944659),(73,135801901146166),(75,1013431425616298014),(76,2028471242300489109506482273075206),(78,702611573944311835),(80,8043618172539943247899),(83,26125345419253054536899987026500122338348176130054),(84,1117021912754675832),(88,126034796605192810220724249),(98,4503239689706928515274841466798220),(99,995394484165582994),(101,4564091871487704361947860422541448),(116,16644882552),(117,118477903405421912725274630),(134,94905288935630121780789279),(136,1855551770315939872),(141,999917325514956935),(150,1040456873349472436),(152,8296213655892576140887563882962958),(156,609136020754371208081289920646),(166,968358042658750528),(174,554663636047047513434815135892),(183,15704948815),(184,4462669911486872350414054800654482),(185,125903880405126),(187,8043618172539877081231),(193,8228243255208392794269),(194,1058448728715944075),(195,9076847545038497456278),(200,262474119589653374185372729350),(210,64470093344386203849763575853694058513),(214,85222285762590),(224,708156714351824009264122552334),(235,74659582089931286513950874),(236,8681480432176133911903036615426074),(241,75264118800228997047910600),(252,80273610948643),(257,91819019944070),(258,94018043199622),(259,98416089710726),(260,124804368777350),(263,14905419600110310195234),(264,99515601338502),(266,194620672491619),(268,14362787926),(269,1324114368224616471),(274,127005875388566),(275,9261387045016817623193),(276,48060446713487482973331513),(278,113652309244507546731610184),(280,1013429227599626264),(284,1058449279075737739),(285,128655344099466),(286,262472910368757936162890727455),(289,1414190210337841178),(297,9150296712869919252510),(300,8596727737679599829024),(301,4612231004014038671389),(303,4665508870661767527124844794871839),(305,842273747645980823),(306,102266796671155),(307,100067639189650),(308,1139540462861721661),(309,102266796662930),(311,5071181823954766790344804521926794),(313,114859759342597481028821024),(314,85772108046369),(331,1121499123901980838),(332,10588976083897812246553),(333,123709487775768),(341,1058472920925003963),(349,129205234262170),(365,75566497788544597275918474),(377,1878034033922203674),(381,9335169523212673941692),(383,4611978784841578840090),(396,19647258430245742634549270),(401,1121518915312607411),(402,14794739153262386675778),(408,123710025113782),(413,126453636219014),(414,27808651527870649867649046),(416,1013412731167154318),(418,9076798001593365766279),(419,8560329705973458714759),(422,9076838540038198575238),(424,100066161770529),(429,9076811512392046551190),(430,1499200),(432,74357535124988017478656210),(435,136905708314840),(439,240186967199484584104573526038),(442,119852807495711),(444,12175328513094859710474),(446,8302021236950171861131),(448,121510666264714),(450,29319808829436374502596625),(451,1121523315909263513),(452,86743785256629311283347478),(457,3579082725450198745120),(461,9224493562370111152295),(462,1121530462130856089),(463,1126029114627170474),(464,1139539913509388492),(465,69823805015469484915482758),(467,129207449002171),(468,123710024876111),(488,1139547610426384589),(490,37783396384898398629912601),(498,29319661214943689786515481),(499,9187505493132355272864),(500,16617236399593237087901235419493253126),(501,112443752373287389384572978),(504,1139547610426310869),(505,1441235447400628248),(506,1139536065151590560),(507,9335065933273478987933),(511,138555110105305),(513,9150621010532305518689),(515,23878683266337681841504273),(516,37783396366871904888553497),(517,103371201177208931308200006),(518,436943330768311068062866956005191537016864),(524,3394610785512998912070),(525,4612122917624928198735),(528,29319845736440270149992480),(531,38219848688277611046473613834316939295),(532,63144820787425168969048615455581233184),(533,972895731106496662),(535,1013393482733314071),(540,122408203798455938494070850),(552,75264044999740254462410909),(555,1026940026482163865),(556,15436283928),(562,981868287690743863),(564,75263491412736369298186390),(565,139104932315166),(566,15033663521),(571,9335169523211801641112),(572,1589820702147141702),(575,1058472920925036727),(582,14832787611),(585,8080642278820653785222),(590,770202957992124550),(591,127005942538291),(605,14362001441),(606,1026944424998051993),(607,2211030263823540322784191168659484),(608,2515266406971510306941989988876316),(609,15101321396),(610,9261305981875544367323),(611,1121521666642108576),(614,9335052420825195438237),(615,1026942225773822109),(616,139104865706189),(617,616563959642325039907743432736),(624,1139536064882999453),(626,1135030266232520905),(627,1139539913844965559),(638,9298212941231439978587),(642,309521583406471136706843377689),(647,9187577550726460014753),(649,9335110972568892055713),(657,12617982822367774761035),(658,1917155),(659,16577749207),(660,26296350451642499535708185),(670,837722862441324602),(675,37782510941183411804045382),(676,76472970819353233967440076),(678,8670987650769452613770),(679,1121523313090437255),(680,12215287862),(684,1067480120448041126),(688,2454431560583041301546289728946210),(690,1621353597059530792),(694,1117022465396703432),(697,134705946517685),(698,1441218405574451232),(700,48060594305462168882036760),(702,1116994974383554617),(706,9261305974176143990950),(714,1121496924475826326),(717,1139539913039519931),(719,1135035764528775371),(723,213862125977678),(736,1693419986251063352),(739,4611978784842518552618),(740,86871619780641),(744,138555110105300),(745,74962477717695242857513110),(746,1135044010798940371),(750,1121523315238174873),(756,104878779373510317423648799),(761,1040455772763898022),(762,9187514500331140169928),(763,106394770402113081544810528),(764,71334297747797115429912608),(782,1139533316036698293),(783,7038605254280348607563309261258778),(785,9335174027362191507637),(794,710606902247952746125117874198),(795,123155906756641),(796,14499438098204019736582),(797,2398342459004633096206),(798,503638508511075218679651362702857299361826),(799,14942159955973048975366),(800,15089733908562725388294),(801,1012665177679282912195445588002),(802,37783396411922746716946464),(803,37783396411922746649837600),(804,1932097572630560800),(805,3547451),(806,1445687919737495574),(809,3481873),(810,3547409),(812,3219733),(813,1035927981263011974),(814,3318037),(815,1108012513067032647),(816,309521583406471141105158324253),(817,3449113),(818,3514649),(819,68917073752780512165093533),(820,188022327369750),(821,3416349),(822,3514653),(823,3547421),(824,3383583),(828,3514655),(829,3547423),(830,32947139636544433371283490),(831,14499591248083033849922),(832,222108463185998),(833,1004406083547349131),(834,3186983),(835,37783211917454912755327005),(837,136901614051406),(839,9335174020214560358581),(840,8671005642622873198726),(841,1121530462734835865),(842,3187043),(843,37781330205429911982964758),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(852,135797739798606),(853,80273610948675),(859,3547457),(860,7505368117057443985594019069214804),(861,11843872659190921756728),(862,5111781306087448420074736876699680),(863,3579078221850571399197),(864,14942313105852063088706),(865,711649014735487006),(866,15052993570294320398402),(867,1666400589724794962),(868,75264709096034407682769080),(869,3187019),(871,3383631),(872,3481935),(874,1139547610694795447),(876,129207314784426),(877,188570606698528),(879,29319845736440270485192726),(880,3514711),(882,1035908187906162790),(883,3383643),(884,1292583126337929242),(886,3514715),(888,708176664100139236426242064415),(889,129207784661197),(890,702641815480746012),(894,14362771542),(895,1116972981198831736),(897,1053922586415644778),(898,3579064710499651502097),(900,1010270902270517678032560750642),(903,1932094273827299398),(904,9335052420824926757018),(905,1819514179955556396),(906,8560329704323319029914),(907,1108007568822165639),(908,11585118278274758623261),(909,15302295731),(910,11806208973589243494429),(911,75565981279710536294424733),(912,3416435),(913,3449203),(917,963870386419859479),(918,4464634531228745654297),(921,37783396384898949862441016),(922,1950089428668399638),(925,29319808829440772280672285),(926,1139513522008613021),(928,1445724207983591484),(929,8296213655892576140887563882840074),(930,100059182260239),(932,3383667),(937,12987070831177367224352),(943,2398328948755641090062),(954,1117015860943790113),(955,684627416971264024),(971,16617114724944771795730637837180223498),(977,1855518784564207633),(987,1022417731398590602),(999,85767141957691),(1003,136904701575352),(1005,837749804301860922),(1007,80273610948672),(1008,32040223802813787805122570),(1010,80273610948686),(1011,117570471175457090184601610),(1012,14315123807345938333762),(1014,981864992377716826),(1016,1008886590141939808),(1017,3383607),(1019,71334297747781722267123744),(1021,65893320078456071998611591),(1023,2398342465051947122705),(1025,16912908412),(1030,126035128903319903525101618),(1042,9150593984536695742522),(1053,117269494288334069109948482),(1079,124825907809688310046449686),(1081,1121531562716274869),(1085,846825948315760488369074667608),(1114,125359158403281),(1115,2629919),(1116,67706708798869163210842126),(1117,15436316700),(1118,1117015865104793657),(1119,136351992373368),(1120,10551947470165694996502),(1121,5801383230797183359292692140400662),(1122,238048629948448),(1123,157784281120800),(1124,3449209),(1125,3088705),(1126,37782289539703984942719001),(1127,194068164870176),(1128,26599578134303431016497166),(1129,36574286124867380446691360),(1130,29319808829438021958082586),(1131,36574286124865180886564896),(1132,1008892088638775320),(1133,29319845736435318991872026),(1134,9261373537518819524774),(1135,1697889498870243350),(1136,2892091),(1138,4464634531777360625696),(1139,37781108803955435071840278),(1140,1544767111539646486),(1141,129205166981262),(1142,1004403884255551623),(1143,86441553801713007995387935),(1144,123314123386405015691821122),(1145,1058439931279917086),(1146,4989928379744481791789851662876703),(1147,16926990787607296603275286),(1148,10551947470165694996494),(1150,15033679905),(1151,871575682010008341325995057232),(1152,968374535870169230),(1153,11437526296992653131814),(1154,1441220604597854264),(1155,75566977385863471569256594),(1156,2629947),(1157,1445688469694595114),(1158,309514328670813196232205615135),(1159,995363693812990016),(1160,139103993397456),(1161,26599578080275080573018134),(1162,127558852821175),(1163,1121523864993988761),(1164,6973693518111768363158),(1165,1139548160450642122),(1166,2398346963154150539278),(1167,1715924790516776992),(1168,1139513522008596634),(1169,137454457438423),(1170,968361891486449817),(1171,968361891486441614),(1172,75264192524140601371189414),(1173,2398346977999168208922),(1174,8302003194510626160776),(1175,9297875165764312416380),(1176,26599578080275080573018137),(1177,1670904189352116284),(1178,3514721),(1179,2892097),(1180,1445708812874547232),(1181,1013431976446206112),(1182,1292586425543950368),(1183,209461327659064),(1184,4612231004014441136157),(1185,41542878105489426522757532598693240890),(1186,2892123),(1187,2842939),(1188,2580767),(1189,824242854582894678),(1190,3579082725450198769693),(1191,1134987379708313724),(1192,6862904954082770862138),(1193,2028448957264014187371642338213922),(1194,1139536065151606984),(1195,36574286156372784414244886),(1196,36574286084320138514333728),(1197,238048629981216),(1198,2629943),(1199,2398328961400494620694),(1200,968375087236817043),(1201,2810167),(1202,65289927079803932852248712),(1203,139105000005852),(1204,3449175),(1205,1292580927314640918),(1206,26599578080260235488083990),(1207,3383639),(1208,3088727),(1209,26296202859679909463449626),(1210,819735405792378934),(1211,4464503917492159569945),(1212,9335174026812167127118),(1213,1139536064883155144),(1214,9150593984536427307062),(1215,11474883668547752886304),(1216,3416445),(1217,1121530462063755417),(1218,65289927305007554123473030),(1219,139104731513019),(1220,1666400589724663858),(1221,999887088878043275),(1222,106690950599804599530684447),(1223,12617964804669589348383),(1224,1004406083547447435),(1225,8264983612170240573536),(1226,64986662602726898727084096),(1227,1058448729051447443),(1228,842260551895662682),(1229,999886538786652299),(1230,999901932284985483),(1231,37783211917457661534396445),(1232,18136064262251954405949466),(1233,309502843506551433487194472470),(1234,1414163272303042586),(1235,139104731513051),(1236,986406526632845459),(1237,986388934446801043),(1238,3189142692455342283396361881810283811928391690),(1239,3416411),(1240,65289410679054060817121415),(1241,1013430875927601309),(1242,1135044010932404326),(1243,1558296054712688666),(1244,12987052816778924777545),(1245,26599578080260235488075790),(1246,136347495161871),(1247,127005875323022),(1248,15436333086),(1249,1035947767908458579),(1250,15704768542),(1251,1135009371148263485),(1253,1130506316646342720),(1254,9298212941231439749181),(1255,2398328948755641057294),(1256,136904835317790),(1257,1884224),(1258,15436791894),(1259,134702658117778),(1260,8265123215508995563547),(1261,1121523866068074662),(1262,8486340030308973068315),(1263,136905708314808),(1264,9076640358562769608851),(1265,1135030266030686301),(1266,35062206468091818094813210),(1267,3039553),(1268,986375740105891990),(1269,968361341596418201),(1270,75566497802060347382907018),(1271,1711436585998450748),(1272,37783396389389903294038048),(1273,37783211994006760236449824),(1274,37783211921949166198521888),(1275,309520072027714081350872203293),(1276,3039543),(1277,4612231004565338030130),(1278,1126002723596443802),(1279,1445688469694636058),(1280,571983612040409045366091284506),(1281,27505460738705563997962269),(1282,125359426797777),(1283,1693481561117065272),(1284,1884387),(1285,1135043456143368222),(1286,129207784661131),(1287,19647258443769185766162449),(1288,6789122479188201341062),(1289,135797739929686),(1290,1117021357562339383),(1291,828762947891413043),(1292,14020088509750865256508),(1293,4990044759108075033841701679734806),(1294,292764214429425678),(1295,1396148323836420118),(1296,1116976274834137143),(1297,9076798003243572650119),(1298,6863008486290155315225),(1299,4612231004014038630429),(1300,1126029114626760843),(1301,9224493568967516709034),(1302,1107989424464371878),(1303,1441275032503779360),(1304,1441218405574565920),(1305,139103993348266),(1306,9529810983),(1307,1139539913509413082),(1308,139103993299125),(1309,819742001720664094),(1310,1126003273486385299),(1311,1666385743700254775),(1312,16712130787),(1313,16577749175),(1314,74958012911988190642364445),(1315,136905574113496),(1316,8191345281055680061587),(1317,1139548160517701813),(1318,1053944578527420558),(1319,134704537428114),(1320,129757875929289),(1321,1058448727306616896),(1322,9187586561773535674520),(1323,1693488158186602552),(1324,138555109056590),(1325,1040455769877454919),(1326,549693740342265190275968188480),(1327,47153494035810481221148689),(1328,1026944424931451080),(1329,702630265642000443),(1330,609133602755144489046102917255),(1331,1013431972485406751),(1332,1026944424662982860),(1333,66498447071048940483936394),(1334,111830250545357214578073655),(1335,1121521666642092236),(1336,1135044011805515977),(1337,13872496542762007986201),(1338,13872514559909296537625),(1339,12080889886),(1340,129203757637771),(1341,9298280544712330510548),(1342,1013431976446238880),(1343,100060793102387),(1344,8043600137796039745593),(1345,2454411749009051610380375347691542),(1346,986406526565720217),(1347,116010692018355),(1348,3579082729848245288992),(1349,1139544861244612796),(1350,170978420654112),(1351,15436513387),(1352,5071174398127919812001342900322442),(1353,10551929440923711389721),(1354,1107986125795041427),(1355,9335110974768116465852),(1356,309504657042854804172140847118),(1357,2028466290842674116885172300431366),(1358,1108015266209013926),(1359,1292566082363932698),(1360,247615513981987629636415406086),(1361,75264709082526907604025494),(1362,75566497802060897743159500),(1363,16926990841650492131688462),(1364,103372308143979641864503318),(1365,819690869933482009),(1366,986391685037965471),(1367,981886435874512986),(1369,136905574113464),(1370,1026944424662892697),(1371,9224371956933029609619),(1372,12765583798204147130397),(1373,1126034609567867050),(1374,1292586425275514912),(1375,29319698112917294823981070),(1376,1711498158918238300),(1377,10551803340134145040406),(1378,68916704768357243251392650),(1379,29319845736440270149648410),(1380,4280086028447740739658),(1381,12765556771658043711519),(1382,8523395681032286576793),(1383,11806461178467179749408),(1384,616563660990083490284601761992),(1385,1126002722589589565),(1386,16926990841650492131721238),(1387,29319698112917294823981078),(1388,26599578080272879938953242),(1389,12987052816778052313120),(1390,65289853400927223210492040),(1391,4612172457769041354784),(1392,309517654397557380915957006361),(1393,139104597401788),(1394,1589839395724034140),(1395,26297162157928485549760526),(1396,4612122915974116999197),(1397,9076798002144061571207),(1398,684600475647664144),(1399,74357424408491479600349384),(1400,12987485177736650776608),(1401,16617317561422626556905373725637033990),(1402,1562802403186180128),(1403,10551929453568162258970),(1404,6937138747480824195413878281789495),(1405,41542878105489425341999258353432526870),(1406,1126029114626105387),(1407,9076843046387410714824),(1408,137455665471710),(1409,1058469622188785869),(1410,1711502556964552764),(1411,1916992),(1412,9298167939323516395550),(1413,86749725833375357455835168),(1414,11437373169657520209951),(1415,9224435015574619898060),(1416,1697892797673570336),(1417,1126029664987136075),(1418,614086269754220192650973413528),(1419,1139540462862303419),(1420,9187537022178440257753),(1421,136905037242576),(1422,4543789635498434097596882393235481),(1423,10551893412126692425745),(1424,1004403884255756423),(1425,8670784919508599136320),(1426,114860719424487787185266717),(1427,1540340479806816278),(1428,29319808829440773958402070),(1429,1121531562649469094),(1430,9335178535359059812509),(1431,4612231004014441111569),(1432,12618009843415447429145),(1433,36573216146123571549315086),(1434,157787704016978),(1435,8412719703145078669462),(1436,12618117929806504124441),(1437,139104999932083),(1438,137454457438391),(1439,32947139672586426409041964),(1440,63140865388218089759925032312006836290),(1441,111834936455217594071965746),(1442,931024605758134528723592339478),(1443,1134992874514653248),(1444,1855549571292463129),(1445,1292599617871151129),(1446,1013428124329910414),(1447,309521584107429388863228280864),(1448,37783396371375504717447200),(1449,139104932790350),(1450,12618554848789750349846),(1451,1139536065151557792),(1452,74357129247075501365436566),(1453,12765709898993713274909),(1454,135255165747387),(1455,9335178537559157080276),(1456,1126003273486254131),(1457,3039579),(1458,1950076232918024206),(1459,2007219),(1460,12618117935304398225478),(1461,1126020315916681355),(1462,12986944727638820380743),(1463,29319845736440270485602383),(1464,137455464013983),(1465,123155906789409),(1466,9076770979996205572249),(1467,203424885522482),(1468,9335178537559157080281),(1469,9187586554076618752146),(1470,11806461196059701379097),(1471,999919524538212491),(1472,1139531116678127770),(1473,1107987775196700807),(1474,1108012517094400198),(1475,127008761372873),(1476,609140554226185755743856517270),(1477,2398346977999235465258),(1478,9039909001651069100186),(1479,135255702618299),(1480,15839338695),(1481,9076843046386672410790),(1482,134702389682322),(1483,9335178537559089971412),(1484,137455464046807),(1485,135255702593751),(1486,129208120205527),(1487,135255702618331),(1488,1058472920925036759),(1489,74962477438437426713411718),(1490,1917108),(1491,299610809352780439751368302624),(1492,123159329726664),(1493,1108012517094400166),(1494,8523395679932774531207),(1495,129758144512187),(1496,9224214310052061986962),(1497,139103993274569),(1498,226503757856800),(1499,1126003273486278795),(1500,127005942538390),(1501,74357129089431368774181011),(1502,8412728729588270268576),(1503,1062975421308952682),(1504,1026944424864309408),(1505,9076798003243573190857),(1506,122606217510990),(1508,619040749994478367959797612682),(1509,619040749994482874312231125196),(1510,1139539912972435657),(1511,14967062708),(1512,137455464046751),(1513,1040450275608092807),(1514,37782916796570231252451357),(1515,9076635854412245549202),(1516,74357461139831894129655943),(1517,1040433780786192519),(1518,175934276116512),(1519,1013431976714698841),(1520,1121521666105204940),(1521,9076843046387410739414),(1522,1121521666105114777),(1523,9298280536465724907736),(1524,1135044011805573321),(1525,2398346977998295793690),(1526,37783396411922746649804832),(1527,11806479192865622130720),(1528,1441220604597854240),(1529,139104597401693),(1530,9335178535359059812533),(1531,1139547609687875765),(1532,85767141728287),(1533,1121524412534538294),(1534,1040434330541932691),(1535,9187482970185811812533),(1536,8228090130622240235674),(1537,138554908508349),(1538,1139547610694869214),(1539,119857371365409),(1541,37782510941183410327478304),(1542,139104731619550),(1543,129208187363533),(1544,1860037229746470986),(1545,616563959642325039907743424544),(1546,708177871660773688811612012558),(1547,1932097572362125344),(1548,15302295694),(1549,619037123143232549430729793738),(1550,10551803340134145040398),(1551,309514329630169990502728065046),(1552,1121523865061097589),(1553,29622040279825436784189454),(1554,139104597401820),(1555,9335169523212271427798),(1556,15436562490),(1557,1008927827197239452),(1558,9076847525794896199830),(1559,10551929453568162258958),(1560,138551150141596),(1561,144296673199045706213600313230392679481376),(1562,1139539913643598028),(1563,1067482319941329108),(1564,1117015867454570701),(1565,1338782651207984607975840436797446),(1566,203421664428114),(1567,12987052816778589241376),(1568,128655343345722),(1569,1670883296013762582),(1570,9150296712871999447073),(1571,1108013067185963179),(1572,1540281106246066198),(1573,1540281106246066246),(1574,37783396371375504784556064),(1575,27506309415020548453507086),(1576,999887088878067851),(1577,27808651550416138681237526),(1578,999886538786676871),(1579,309512515282083774287235506198),(1580,1058448728917254298),(1581,1117021912754765944),(1582,16926990841650492131713038),(1583,1044960472708358344),(1584,1130540411171651782),(1585,9298140900131283918875),(1586,76473782584179418134610125),(1587,137455665397943),(1588,1035948325248360595),(1589,8191178615430451503246),(1590,12765561280206010277917),(1591,1121523865061097655),(1592,116009685147786),(1593,15704965174),(1594,98416425255046),(1595,990912328974688403),(1596,3579064711051689263136),(1597,122408351372412926619615298),(1598,1396217593270296598),(1599,1589806406549372957),(1600,6715331001493094449206),(1601,9150422813659485626426),(1602,563003285641371677),(1603,29319845736440270485192730),(1604,1116992773347090489),(1605,129205167079578),(1606,37782510941179012280967200),(1607,14020088505352482938909),(1608,76473192180282118414958796),(1609,1116992771535577142),(1610,4464548965583463874585),(1611,123615100291544634567647238),(1612,1026944424931295389),(1613,9150548930945954291766),(1614,1135036311264264346),(1615,1126002723327918234),(1616,15436529718),(1617,1040433231030558870),(1618,1139539913844965591),(1619,1126002723394896011),(1620,55009703857176128644177946),(1621,80273879416966),(1622,12618009843414642122777),(1623,2398324448454615703574),(1624,1396148323836420134),(1625,981868288160776225),(1626,75264709114055404201541816),(1627,1441187618846122001),(1628,968376734960574611),(1629,9076838535089524097190),(1630,968361341193633816),(1631,63145347823020697107979014712485896223),(1632,9261233907786281304210),(1633,626473226745148367570164220060),(1634,5071152112789360977328657788190762),(1635,13651113082135461191735),(1636,8523413698179507732623),(1637,986391685037899935),(1638,229254751731762),(1639,309514329630048393312789061646),(1640,6862891440529069260833),(1641,75566055066689030155616402),(1642,963870386017198219),(1643,9076626847212990881930),(1644,1107987775196676231),(1645,6973707030560253272199),(1646,1562817798295224380),(1647,569517102982069618609310728327),(1648,12617969311018801094687),(1649,10469859356),(1650,837756402579128347),(1651,12987070831177165439005),(1652,26296202859679909463449614),(1653,12483723322),(1654,986391134678106271),(1655,999887088878010503),(1656,999887088878035079),(1657,710652541558957048598190555168),(1658,3039585),(1659,684613669787197518),(1660,56826413423925238221193362),(1661,102815814008966),(1662,5071209062262519235058376061378764),(1663,85766269313049),(1664,1474624),(1665,87420973473856),(1666,99516473819279),(1667,4612231004015582208029),(1668,871566008648087541979649007674),(1669,842260551895662656),(1670,8191340768108727459987),(1671,37783396389389903025405981),(1672,74659840357858569117581450),(1673,1126002723596443818),(1675,74357129084918423297974419),(1676,8227950487142316875806),(1677,1013397337601654926),(1678,5801393134317497642352485331558432),(1679,67103352950441143818174599),(1680,5387070839943407607833),(1681,9150566928848098377817),(1682,986380138286637190),(1683,9076631350813624942742),(1684,9150301219222755262584),(1685,1130531065322496166),(1686,8265123232005697019962),(1687,968361891486474387),(1688,87420973473808),(1689,999917325447807111),(1690,118208171556999),(1691,7932924197847889428614),(1692,118209782366343),(1693,12986944725439192760337),(1694,1058470171877269642),(1695,1121531562514890904),(1696,1013430876934234265),(1697,1135026963334570077),(1698,136347495702609),(1699,138546586230800),(1700,74357129102932821740273806),(1701,5866753749205552054410),(1702,129207784521915),(1703,1108012517295931606),(1704,135255434240214),(1705,76170628670473784838586524),(1706,9150404801458388541468),(1707,13023964301730452537376),(1708,8670969634721742692491),(1709,37783211921949165929889821),(1710,8412728729588270301396),(1711,1117015867252736089),(1712,136351656902713),(1713,5829855740962542395422),(1714,1558295504688332826),(1715,963853889651286094),(1716,1121523313090666662),(1717,702604974659698703),(1718,4612208495364367941682),(1719,9335178522162370076818),(1720,9076635854963142459558),(1721,14026875014),(1722,1013431975439237273),(1723,3615971714397513334806),(1724,1917158),(1725,842274297670262931),(1726,103371644061157803948630038),(1727,6899834472126720589958),(1728,340323245022710026786766466266583658594438),(1729,75566276454642258394980506),(1730,8412728725739174199456),(1731,86871619674145),(1732,9335156008563756302517),(1733,138546787393617),(1734,609136020975763665466160767176),(1735,85768417189916),(1736,9076825006147491848339),(1737,1121531563521802449),(1738,129207583326388),(1739,137454725931226),(1740,1121531562649485492),(1741,1126029112009728154),(1742,8191178615430451536019),(1743,8191178615430451511449),(1744,9076626847212521013386),(1745,1139540460647653546),(1746,56221839838157080735432850),(1747,66497856869815823421874316),(1748,1121523862846480534),(1749,14020088512499241410589),(1750,1121521663957360793),(1751,16644472952),(1752,9076852053585859756166),(1753,123155503128600),(1754,1108012517094400135),(1755,619037121962496781635378372750),(1756,8486511163792654278743),(1757,8043618171432042995739),(1758,86871821639814),(1759,74961333740315296645193758),(1761,85766269313055),(1762,8412728729038313152669),(1763,37783396384898396348194841),(1764,138555109572725),(1765,1859764),(1766,125356876423347),(1767,15302295719),(1768,9150566931049000927325),(1769,5030488237823707389300221499850784),(1770,8412701688746569187485),(1771,15436824666),(1772,8523422685585540046998),(1773,74357350463871603470295175),(1774,1139544861982556347),(1776,9150638961153368858711),(1777,1126002723126591549),(1778,12618117932005862875158),(1779,1013410532143898771),(1780,9224218816401475289258),(1781,100616723685511),(1782,1013397337870123150),(1784,1040454121818611890),(1785,127005942538418),(1786,564568668182832009301160812755),(1787,1035914781552861214),(1788,1040449723772100767),(1789,9076838540038198714502),(1790,4464634533428104454169),(1791,75868729297493650933473439),(1792,1126024713963249834),(1793,136904432885943),(1794,1139513522210095258),(1795,4612231004564197179424),(1796,12080840728),(1797,9335151504965135564988),(1798,15704948842),(1799,15302295723),(1800,1474638),(1801,9076626847213997572243),(1802,8302034732902559989913),(1803,8412728727938667217056),(1804,12765561280206010277919),(1805,1134993975838105615),(1806,3039519),(1808,27808651527885493341773846),(1809,123155906150433),(1810,963853886832238615),(1811,15033860192),(1812,8117486230121018007700),(1813,15704997946),(1814,15704719384),(1815,16644915320),(1816,15705309280),(1818,15705260122),(1819,86446239720617418101612566),(1820,7896044219949998620695),(1821,5940567732800946135104),(1822,1026944424796749977),(1823,1474576),(1824,15436513382),(1825,11843201539279130247199),(1826,9335079445722031653024),(1827,716158662683549838),(1828,94911671576630870917136428),(1829,968367938397724810),(1830,10604478497),(1831,824242854582894622),(1832,1139548160517415093),(1833,123315045737123898500644930),(1834,1053965465220816927),(1835,129205166858375),(1836,9224218816401206624403),(1838,15033024545),(1839,9076635854963142344851),(1840,9298276025712023183453),(1841,842260551895662620),(1842,1670868451063119914),(1843,86441406191729420733243409),(1844,15705227350),(1845,9187586568371209437337),(1846,12986944727088460570656),(1847,851283146125320246),(1848,106394770402078992993280032),(1849,9224385467731911786650),(1850,1666395639909113906),(1852,119853277724705),(1853,12987642803173852905504),(1854,5276061572044207415318),(1855,1139534415279677597),(1856,1441187618577784864),(1857,1134992873239355453),(1858,1135009921911193679),(1859,1004388484850630684),(1860,11437526291493953937430),(1861,1950127362490720288),(1862,9187537022178104402101),(1863,12765709898994048819229),(1864,12987052816778924843040),(1865,37781108803955435071840270),(1866,16510656726),(1867,127008761372807),(1868,616568497505045712391198146712),(1869,128653061644312),(1870,1040432681274564761),(1871,103372308143962049745707030),(1872,139103590383803),(1873,9335174020214291865753),(1875,999899733798363233),(1876,1139547061072363626),(1877,8412719703145078530198),(1878,12654858277971051143182),(1879,1062978719978348724),(1880,1116992767508553744),(1881,9224435015574149742731),(1882,9076626847211648532614),(1883,1026943322936500404),(1884,9335083948771970334876),(1885,1135026959375114256),(1886,123160135082184),(1887,10551893412126692392977),(1888,1058448728917270685),(1889,708157923351723369901733822496),(1890,71331087865690260811218976),(1891,1121524414950457434),(1892,981870485908709403),(1893,217903744039531901117022855194),(1894,137454457381023),(1895,8043744286519219970071),(1896,981871590655615111),(1898,981886983952621703),(1900,76472675473257231524511897),(1901,122601586933790),(1902,1004402778501988382),(1903,85768417058849),(1904,6678437511146383753354),(1905,98966650347535),(1906,851283144514707486),(1907,1058471271724384415),(1908,103916398821404),(1909,1116992768381034553),(1910,1116992775226138681),(1911,12080873500),(1913,123155771932705),(1914,13651032017342168522807),(1915,13651612981694099316791),(1916,9298212975316300472413),(1918,2213875032013177929754),(1919,122407096840672632358789126),(1921,1126029114895097995),(1922,824252750724522122),(1923,10551974491763392094230),(1924,75264303281182182964125877),(1925,1062978719844098218),(1926,42041906585667374903234593635350020248),(1927,1121515066753458342),(1928,8634076146022420242579),(1929,14631207002),(1930,1116976276981882958),(1931,9150422813660022513722),(1932,12987624804168506245152),(1933,1139547609419407541),(1934,1666466558409105458),(1935,1135026959375114318),(1936,9298275989428407902297),(1937,981871590654828571),(1938,9298275991627162722397),(1939,1134992874514653262),(1940,3579082724898160984081),(1941,106389051186294267465375761),(1942,9224435015574619898065),(1944,139103993348283),(1945,27506309415035391927640086),(1946,1058470721901519031),(1947,1058472920924774583),(1948,1134992874514653265),(1949,7708172398804647650912582131736605),(1950,11843057410895304146969),(1951,8191075032089131925643),(1952,14026924169),(1953,1540348726412509251),(1954,8670811988389457379462),(1955,29319808829438023770046493),(1956,1139537714217705655),(1957,15436873824),(1958,11585046203638290464813),(1959,1121525514731217079),(1960,9150548933144977547322),(1961,8043618171438351753274),(1962,1026944424931451089),(1963,76473229100796812138889376),(1964,188030850195478),(1965,9076838541138515902644),(1967,8634040080387332194393),(1968,8486484144393913065499),(1970,842273747645841542),(1971,8486466127797655748697),(1972,7896012694752607789190),(1973,15975272211790069907487),(1974,16913318012),(1975,15435685904),(1976,126449139048463),(1977,9298167937122211668057),(1978,126458467663951),(1979,1121514516997619865),(1980,8486484127351483146333),(1981,11584825526706189361181),(1982,75566387144096309264662698),(1983,1117015867252965465),(1984,10603839521),(1985,36574286124867380379582496),(1986,53330609184793),(1987,716152614698098721),(1988,981834201152364573),(1989,968374535870169227),(1990,9076748446053338235030),(1991,29319808829440770737152022),(1992,15033630753),(1993,139103456174267),(1995,11807033199947460124704),(1996,554662426383223026768657154184),(1997,549708852911251646710138282073),(1998,8523395679932774555783),(1999,968376734893449369),(2000,1022419930287661190),(2001,8412728728488691564756),(2002,8264843959346414444571),(2003,842259452384034894),(2004,126458870366287),(2005,1035914782559707169),(2006,10551893430268634284049),(2007,1139539913509257386),(2008,9335169515515353694236),(2009,9150427321111833264248),(2012,86871888109601),(2013,8191178614880561479833),(2014,1876192),(2015,67708036968946073819349142),(2016,16913350780),(2017,69823878811474423176683677),(2018,7932924208294927843466),(2019,4665484103398464278813431497490446),(2020,8486340029207381065789),(2021,11621863147636018077725),(2022,1139537714217672891),(2023,29319845736435318991872029),(2025,309512515282083774287235506190),(2026,1139548159980830899),(2027,963857191877664907),(2030,1040455772025577638),(2031,76473782521133422001995956),(2033,37783396384898398025883670),(2034,1053969319686758566),(2035,1121525515335483579),(2036,1058448728984338578),(2037,66497856766229733121884193),(2038,127008761233591),(2039,968361341193633856),(2040,75566534695547945382011018),(2041,8265145765399077544083),(2043,574471886302310373981977960519),(2046,1878051078231638042),(2048,1121523315976642774),(2050,819738700904136727),(2051,9150422813657874776121),(2052,1139548161323049165),(2054,981886983951990811),(2056,1121523315976618184),(2057,27506087995559712257204238),(2058,619045284351858229449672007850),(2059,136351656296505),(2060,96722330548270654896406560),(2061,8523400182429870506083),(2063,5801155429879026014521381324292113),(2064,1058472370900525194),(2065,16577806551),(2066,126456051654710),(2067,10604404879),(2068,1116992773749678110),(2069,1112491924512784523),(2070,29319808824933322819051542),(2071,96718677800160054364004384),(2072,86446460676180004888059926),(2074,8302025743848535466137),(2076,986375739971518528),(2077,27506272463000450896314394),(2078,26297162157928486757777430),(2079,9003069507215249072192),(2080,127005875159091),(2081,1666456668978987090),(2082,1004403334365520010),(2083,8671010161070001668267),(2084,8276094665860160089353458796740640),(2085,9150296712868308394014),(2086,75566276454642260206944413),(2087,56826192049474558835769484),(2088,139103657795805),(2089,9298280536465724907720),(2091,1040449723772100761),(2093,11807033228536776048672),(2095,7969808679346279465096),(2097,128653330079772),(2099,15704752156),(2102,1139534415615557660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457617 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109c127862f1e05 0x168c454825f046e 0x282450644278b4a 0x168c454819709ee) (w 0x333a12fc5a504be 0x2e7c7b6888505f2 0x3d3c2ed8c29181a 0x109c12f8ea701d2)) (q (w 0x168c2d288a91ee2 0x24f475f425f9e96 0x3c7c4694427877e 0x16f4571450994b2) (w 0x14466b187d08a1b 0x147a2b1ceb10eb1 0xa7a198c5190662 0x1b36318828316ce))) (q (q (w 0x1c6c6e585350aad 0x118c5c447678c62 0x176c4c18f7701fa 0x3e12471c62f0582) (w 0xcc66041e583ca 0x1427a86331a92 0x35e2019c081020e 0xcc2ef85271a7a)) (q (w 0x13d469981690006 0x149e2d187e48067 0x5a469e88fb8e06 0x59401981610412) (w 0x149e0198526927b 0xcc2938fe90e05 0x30c2293c28d127a 0x6241558a091466)))) (q (q (q (w 0x13d465c8ff118ee 0x149c49e82ef147a 0x13d44918d789307 0x27224c1c9831393) (w 0x343a4c1c983046a 0x92c69549c98562 0x24f427a8101037a 0x7ac2fb88929563)) (q (w 0x24d418989cd1f3e 0x17b439c87370d6e 0x6fc45f82b10b7e 0x157c2b388b1108e) (w 0x18343048d791562 0x6f465c89830c1e 0x24f4293810109ea 0x2e262b38d789307))) (q (q (w 0x29642f64bc78ade 0x20f2604c8391dd6 0x38c24cac60f132a 0x3a0c7cf81eb0bee) (w 0x1cdc35b89350626 0xac42d18c090e72 0x6fc2af8bc7117e 0x15bc27a81bd1972)) (q (w 0x4044ca86090c1e 0x35e24cac93d051a 0x18cc4ca856f1562 0x408c29384f51306) (w 0x25d2293c9830ade 0x183463949839a6e 0x35e24cac09316e2 0x4044ca8bfd132e))))) (q (q (q (q (w 0x24f401985271306 0x24f47c58ca68a4f 0x32bc71649838a4e 0x267407b80c9160e) (w 0x183427a898b037e 0x260c1278217127a 0x265e293807f0466 0x204425384d31ba5)) (q (w 0x265c403880f103a 0x262c0df899d01ee 0x8cc03f865b09ea 0x24f47c586090066) (w 0x265e29389830c1e 0x116c558cbfb14a9 0x20743cc89411036 0x2c1a5b8c807101e))) (q (q (w 0x37b414d8b71195e 0x3dc064902b132e 0x13d44c581bf133a 0x14ec30786090c1a) (w 0xcc49e8f8b0cb6 0x8cc4c1824f042e 0x26524cbc52700fe 0x2656293893d1f16)) (q (w 0x1ab45838ab31f2d 0x9dc4ca82950fe6 0xb9c67c8251172a 0x93c10b899705e2) (w 0x6fc4c1860d0cb6 0x3e2c4c580c901ee 0x24119807f133a 0x13d4019893d0a4e)))) (q (q (q (w 0x182c1ee8a908067 0x14143be416382c6 0x2dda282c849107e 0xdc2ab80391542) (w 0x14142b3824b010e 0xedc3ce89eb0efa 0x1b9c3a48981164a 0x1be432a864b0d9e)) (q (w 0x13fc1df87010dee 0x20e43ee8841107e 0x1d640db8e3b00e6 0x10d42198335037a) (w 0x95c2ef84f5085a 0x1e7201bc033103e 0xdc0f5845b148a 0xcc40f884b085a))) (q (q (w 0xde27a81b70bbe 0x18ca01ccfcb0e31 0x2124523841718c2 0x16ec4c485bd0a42) (w 0x140437b87490b72 0x1e740f5883f077e 0xdc1e582570072 0x13d40db8e3b0eb2)) (q (w 0x177c019881f1096 0x1d4c41f40379072 0x1a9c42489351546 0x10b438c825b086a) (w 0x53c055879d04ae 0x13d40b1883d006e 0xcc40f884b1086 0x10a01bcfef0bbe)))))) (q (q (q (q (q (w 0xd42ad836b023e 0x8841a48bd30376 0x3fbc01b87df1a06 0x2aca01bc5df09ea) (w 0x2124153873f160a 0x1c6412d89a10d42 0x20f43ce8e3b05fa 0x6ec097816702a2)) (q (w 0x95c03f84f51336 0x20f208fc033103e 0x13d43ce87191742 0x105e019881f1096) (w 0x182c1bf80690935 0x14041df883880d3 0x20fc034883d1c76 0x68c20b81eb0eb2))) (q (q (w 0x8dc03f884b09ea 0x4bc4d1879c882f 0x1a8c20b898b18a2 0xa5434e8699126a) (w 0x13d412b811f0192 0x85c019881f1096 0xde583803714f2 0x47e001807f0d21)) (q (w 0x266a20bc03713a5 0x117414d443382a2 0x1e74236842d03aa 0x340c3ac8d2f0156) (w 0x6fc27a81b70376 0x7560ea87588a0b 0x196e3be85278f3a 0x14147f780f718a2)))) (q (q (q (w 0x105c0df89d30bbe 0xa6c46c441789ea 0x32f2282c0f719fe 0x41c2828c511a42) (w 0x14160df84f50202 0x7843f884bd0eed 0x34bc6988f8702e6 0x20403f81bf09ea)) (q (w 0x2ac52f8d308d23 0x33fc14d845d085a 0x1fc040869108da 0x6fc28281b70376) (w 0x37d2282c5df09ea 0x2ac0b9817514c2 0x2040db8343085a 0x7b41ad845d00fe))) (q (q (w 0x177c019829b169a 0xefc4a6417389ea 0x12e44678d0886b7 0x1a4641488351046) (w 0xabc2be84630ef5 0x1dea467c43515d2 0x2b1c15783cb16ea 0x1a440dd48d995d2)) (q (w 0x1a4601984f501ee 0x236434884d31e2d 0x20d43cd8827119e 0x271c28285df1052) (w 0x105e4f18033082e 0x268417b90630f9d 0x266c10144d384ae 0x17e2348c4f51a66))))) (q (q (q (q (w 0x16ac34b88330b7e 0x155c7e08b890b5e 0x85c4af48cf94f2 0x13d44cd80c9119e) (w 0x233e28285df0066 0x20c44198f091831 0x105c3cd85a31282 0x20b44118835104e)) (q (w 0x85c35687f31962 0x18c4e3824f0626 0x233c097816702a2 0xa3403f80330a0a) (w 0x18c7d78c40919f 0x32441181bd00ca 0x1ab43f982931962 0xcc27a807f062e))) (q (q (w 0x134a46cc217119e 0x1940318cd11f5e 0x6e462880f7025e 0x13d446c81bf0376) (w 0x85c467807f0066 0x233e3268e2a89a7 0x266c0df80c9062e 0x29e412780631316)) (q (w 0x1fc01984f509a6 0x5444e3831489a7 0x108c3eb8d6091b3 0x108e153828d01ee) (w 0x24f67d789171c5d 0x271c20b89ff11b1 0x18c0df81f7127a 0x5cc097816700ca)))) (q (q (q (w 0x108c0de81bb0866 0x155415382b1055e 0x177c03f84f509a6 0x1ddc2b38033051a) (w 0x40474b82af1ac2 0x1a5a032c10901ee 0x1c0c606894f0a0a 0x134c3ed87e50b46)) (q (w 0x3a5c2ef84f500ca 0x19601981010192 0x17840b9c2371b61 0x1fc00189bf043e) (w 0x105e11b8c7283ef 0xb542da82f10a19 0x1bbc375864b0e46 0x13843cc813f1572))) (q (q (w 0x28dc2908a09153a 0x28e4402803f1022 0x24c11a8c0d0b2e 0x108e23d822f102a) (w 0x18a4313859d1b11 0x87c2c244d38426 0x21fc21e88888a1b 0x18bc5688aee8e07)) (q (w 0x16046bc48d98c5a 0x253605d8192927b 0x18b44afc5ab0aad 0x18b41238b2a9307) (w 0x265e2d19016932b 0x266e2d5862d188d 0x266a061c0c30325 0x16062c0893d0a4a))))))) (q (q (q (q (q (q (w 0x1ec42548c7f0a01 0x24f641988951092 0x12a421e84791d21 0xa6614c8a9288f3) (w 0x12524cdc4db1871 0x7b46b049a19836 0x27bc25f86169347 0xe9406244bf8b7e)) (q (w 0x335453549ff8666 0x27fc19684530802 0x132c4d9851b036e 0x29160f584ef02aa) (w 0x1e6440381db0ea9 0xb1e13f82c694bf 0x201c0f384bd1021 0x297e3aa8a5f102a))) (q (q (w 0x201c40881e70ea9 0x29ac277835094d7 0x18b4515435194be 0x14741e38c989457) (w 0x1de252fc4ef0a32 0x297a1a8c3511556 0xd444034a5f902a 0xec0f58a5e86a3)) (q (w 0xa9c5f7881c94bf 0x3e5c1a887d707e2 0x203a1f8c80706a2 0x3afc47c80c916b2) (w 0x20141f886ad0ce2 0x3f0c2ef82ab1aba 0x2064650803b06a2 0x1ee43a287550b46)))) (q (q (q (w 0x205440584bd14be 0xc5c7f38d6094d7 0x357440383f1100a 0x2064650803b06a2) (w 0xfc640a84bd0b46 0x2f9c4078c9b189d 0x1ab41f884df0996 0x8643958ebf0ce2)) (q (w 0x205425e877914d6 0x1d54650803b06a2 0x297c3dc880b0e8a 0x29446498ac087e3) (w 0x20542508c9917ce 0x20740118ca10076 0x206a535c3f1007e 0x201c3bc8b491562))) (q (q (w 0x1cfc535833103de 0x18c429d803b06a2 0x2012198c3f11942 0x2c7c47c812f1b36) (w 0x203c5e783310ce2 0x1d141f8862f09d6 0x202c2d188190eaa 0xcc652f87b906a2)) (q (w 0xfc671a84a920cd 0x33ca52fc5bd0bd9 0x1dd44244a6b9ac2 0x136e26d83328eeb) (w 0x2e12548d06d0c55 0x17c47174aa19722 0x280c4184aa38e72 0x221e44387af108e))))) (q (q (q (q (w 0x21fa04ec09d1079 0x2c442f64a039f4a 0x405c43588391557 0x2b061588aaa9563) (w 0x1ca41bc857707d5 0x2cc32b865d0d96 0x23c1e682b1055e 0x1c741c6804b04e2)) (q (w 0x5fc0be8c6d090a 0x19b437687230d5a 0xb4c35386a50d42 0x12e12b813f05ee) (w 0x23e148821b051d 0x388c4e285a31ca9 0x5f61af8cba8167 0x20fa10dc4df003d))) (q (q (w 0x137c6d9821b03ca 0x86c13a865b0437 0x9c60b28ca68437 0x340471f81db1ddd) (w 0x84c6ba84da86f3 0x11b401f837909ae 0x1ec210dc1bf0436 0x2fba1c6c76d03b6)) (q (w 0x244427243eb854e 0x135e45a8c5f1632 0x3aec25381e71095 0x3e1c3f844db9cf2) (w 0x992272c07f0102 0x1f5c614465784f2 0xa4c12b82a70afa 0x16fc396465d852a)))) (q (q (q (w 0x362c0ee85008d97 0x1d520eec8970ede 0x269416a83510092 0x1bdc39f81dd05fa) (w 0x1bbc373866f0c96 0x19be1e78c6d027e 0x1e4445989771069 0x2b8c4184729903a)) (q (w 0x33ac13f82830b46 0x304439748b59046 0x16fc39985ef0762 0x22c1e78833104a) (w 0x33aa4bbc829094e 0x22d441a89770586 0x13bc41388230ef6 0x22d627a82a709e6))) (q (q (w 0x25a437b8b6d1895 0x151a375c6eb0dce 0x1bac24083ab0762 0x39c54d43ab879e) (w 0x1b9c50f848101be 0x228435683cf0fe6 0x10dc4be87fd120a 0x13d41d5843d0876)) (q (w 0x10f41d5454789de 0x151e2a38849120b 0x225412b82f913f5 0xb0c2a38811107e) (w 0xf3c15384ef057a 0x87c3b382248a8f 0x27e477a497781ea 0x13cc6ca49f99962)))))) (q (q (q (q (q (w 0x22c2a385a31c1a 0x10f45b7454789ea 0xf3c40182c31166 0x25de15e897693f7) (w 0x204440e84a70a8d 0x2792568c97709de 0x22540c785bf025e 0x389c161827f0502)) (q (w 0x278c41f81e905f2 0x13cc2a384a1094e 0x2b4427784f50116 0x1a9c1d8870e8a8f) (w 0x93c11782d72076 0x53c0d882110442 0x63c21e805b025e 0x9fc14088b3032a))) (q (q (w 0x7a425082570586 0x13bc44b89fb1a86 0x2b442a3880309e6 0x313202dc4f50116) (w 0xb0c444843d1cf2 0x222c17c8e351dce 0x16c441887f107a 0x13d404582a709e6)) (q (w 0x24cc536405b89de 0x654345886a832b 0x202c4368f1f05f2 0x16c42f88611072) (w 0x22c27784f312ee 0x304c6af405b89ea 0x1e043c284a70756 0x36cc3be87910f0e)))) (q (q (q (w 0x22c27984ef00b6 0x365202dc8b509ea 0x168c3c685971ca2 0x372c6a742818c5e) (w 0x18c414082c31b32 0x151e02d84f509e6 0x38c440c843d1225 0x417c06485a31c5e)) (q (w 0xcd4615836303d2 0x14942aa8aff17c6 0xa0c7288ae30b56 0x2f3c15e827f0c3a) (w 0x13cc27a86310c5e 0x221a489c4ef054e 0x6fc0f484170b46 0x13cc11d824d036a))) (q (q (w 0x13d4489808a882f 0x22d427985470502 0xb3c2dd428180b6 0x15dc35b87490626) (w 0x30cc21087010dee 0x10f41e78e91158e 0xa9c29d84a11cba 0x21343f184f310be)) (q (w 0x151e277883910c2 0x21ac2a3861d1c21 0x1e0434584f50116 0x16e45a805b0502) (w 0x10f477988d50f41 0x27f4435812f02a6 0x1e041e78e110586 0x18bc42f8861178a))))) (q (q (q (q (w 0xa0602d84f309de 0x151e250861d13c5 0x394461585ab15fd 0x8d429286310c3a) (w 0x266230ec62f1a26 0x264c7d9894f120a 0x22d627a84ef1fe6 0x417c21a846d190d)) (q (w 0x157471a80271c62 0x151c30e88b50442 0x54c0d782350a4a 0x8644c8812f034e) (w 0x9fc13b89fd1a26 0x18c431782bd0586 0x187627784f309ea 0xb8611282e1137d))) (q (q (w 0x37a20b7c23502dd 0x30620b7c16f061e 0x6c4170816f1d72 0x13cc3178153035e) (w 0x320b7c61d09de 0x18c41338dcb1a9e 0x5bc177861d09ea 0x87c3b342678c5e)) (q (w 0x187431782ef04ce 0x353c707416f82de 0x18c430e816f1b96 0x291c6af416f89ea) (w 0x54c2a38ac7086a 0x18bc14189fd025e 0x382427984ef09ea 0x1e1c3c28783079e)))) (q (q (q (w 0x16c140816f1b66 0x16e27984ef09ea 0x106c21a87d71abd 0x1e0c3c287870f22) (w 0x3c342e58e0882df 0x1dc2133c6310c5e 0xbac39e812f11aa 0x1adc6b083f28503)) (q (w 0x13fc06487011bb2 0x3f52170c7890dbe 0x357c14082e10942 0x1e243c3862f04ce) (w 0x5bc3c18785079e 0x13bc02d8db30f02 0x3822133c4f309ea 0x1e040b78267060a))) (q (q (w 0x16c27984ef09ea 0x1bdc4b7852282df 0x99e1e784ff0842 0x40042928e8d1b29) (w 0x13d427987d70ace 0xb8674685248503 0x15dc70287491879 0x13fc210812f0dee)) (q (w 0x2b8c2508869158e 0xfc21f9c3050c4e 0x2d9c2b988d30e7a 0x142470883f30b7a) (w 0x405c43583cf087a 0x13bc317885f10c2 0x148e27a821909e6 0x48c093836d08e5)))))))) (q (q (q (q (q (q (q (w 0x173c70281a7035e 0x13bc27a8b670512 0xa2c2028cc2835f 0x189c27784f30e7a) (w 0x106a202c3050c5e 0x1bfc3f8894f087a 0x30423945478fda 0x22ba060c1230256)) (q (w 0x1ebc42388191392 0x7a44f185a31162 0x36d42ae80270182 0x13d431880f30442) (w 0x13bc74e84f30a4a 0x3fcc1238c9e8183 0x18c4060834d0a8e 0x18bc138821909e6))) (q (q (w 0x13bc74e82810a46 0x257a060c52509ea 0x101413082110442 0x30418281af1bba) (w 0x18bc74e82710c62 0x353c7ad85250502 0x30627a86310a4a 0x32ac095c22111d5)) (q (w 0x365464f81b11fe6 0x13d427980c1046a 0x18bc2778e9d04e2 0x6be47585248183) (w 0x13cc6ca8ec108d9 0x327c006428189de 0x101623681531762 0x9842728ee10369)))) (q (q (q (w 0x2e3405e83030516 0x11b40df84ef02a6 0x14946a784051c1e 0x3a7413880c10502) (w 0x13d4318862f02de 0x11b2060c05b09de 0x91c1a6416f89de 0x18c4292823b0006)) (q (w 0x79c3ef428189ea 0x391c202c00f0fe2 0x48a239c221049a 0x15fc0768a9d0082) (w 0x8dc27a834d040a 0x1bac24145238c62 0x136e26d8e79079e 0x20fc45e86bb0621))) (q (q (w 0xffc14582f109b6 0x159c2d78775184e 0x10d42ae855b0afe 0x48c093812f004e) (w 0x204079826b036a 0x8dc2398523000a 0x5bc05e8e5d0502 0x22c2798631037e)) (q (w 0x13bc060805b1d3a 0x37c0c8402789ea 0x1c8c20a8ef501ce 0x1a941bb83b10dc2) (w 0xf3c16b903b0d4e 0x9240da416f84ae 0x3b40d98d4a8323 0x4bc50181e90322))))) (q (q (q (q (w 0x2184414881102de 0x13cc3f7885310fe 0x15bc11784f50116 0x812135c4ef046e) (w 0x81611b80ed01e6 0x1f9437a813f02dd 0x1f6c0fc87ed0d56 0x192439241f992ea)) (q (w 0x28e477a84a10503 0x32341a687b30a42 0x4fc04e8d8f048e 0x312c0738af286ef) (w 0x12041b983b1082a 0x342437b896f0dce 0x1f643cd8d2d027a 0xf3c1bb882b1042))) (q (q (w 0x224013826b0c62 0x15bc11b81e903f2 0x16c2778e9d045e 0x13cc06084f50116) (w 0x1f5c44440898a76 0x24d428188ff086a 0xefc17b82d10d4e 0x209c3b087a504ae)) (q (w 0x8bc2798089107a 0x3a7427a826b004e 0x7a429d805b0182 0x201409f87988113) (w 0x3040cb80891dba 0x2260f4805b1d3a 0x28e40948c2b0081 0x12a47a3866f086a)))) (q (q (q (w 0x5bc3cc413d879e 0x15bc09e87950f3e 0x120c4a28d0886e7 0x13cc1e783731a5a) (w 0x7a427784f50116 0x1d843ff87a486e7 0x2241b9883d104e 0x2e4013820504d6)) (q (w 0x15bc11b81e903f2 0x22c02d8e9d045e 0x14ec27980c109ea 0x208c09e87a08113) (w 0x7e405c808910be 0x8bc279819103d2 0x14ec13582370ade 0x13bc74e8027040a))) (q (q (w 0x13d4060808b00b6 0x3b243ff87a0804f 0x5ba09ec8390eba 0x108c3eb87fd10b2) (w 0x3d1c3378435087a 0x6fc2b784a9027e 0x3a74001823b04d6 0x4f41e7853b00b6)) (q (w 0x8bc277822103d2 0x13cc27a80c10116 0x140467a8ef486e7 0x28e438384a1042a) (w 0x32340b787b31dfe 0x1e543cf87991b1e 0x13cc09e83730f3a 0x4411784f50116)))))) (q (q (q (q (q (w 0x9ac0f481bf0ade 0x30474e80030476 0x212008c53b00b6 0x1204241817b0766) (w 0x1adc32a86e7062a 0x34241df87010dee 0x208c3cd8d2d0eae 0x13cc1e78011103e)) (q (w 0x7a40df84f50116 0x3a74001823b04d6 0x14ec02d80c109de 0xbdc4858cb68023) (w 0x209c3b087a504ae 0x7a4008880f107a 0x16c74e80c109e6 0x23842814011845e))) (q (q (w 0x49c097843505ae 0x4f604080f3036a 0x44c27980271c69 0x2f409e849d004f) (w 0x3044138257045e 0x44c02d8e9d101e 0x3b6c3b083bf1cf2 0x13bc279887f032e)) (q (w 0x5ee6ca8e34827b 0x7e40c8809f1421 0x8dc09e82050ff6 0x14ec2d18e3502f6) (w 0x22c02d8e9d045e 0x3b6c27a81130182 0x18f209ec4f3032e 0xc545f8843d05ea)))) (q (q (q (w 0x1c8435685031d02 0x1a7434c87f3126a 0xe6c5f2419184ae 0x64448188890fae) (w 0x18bc29d824f042e 0x20f444087eb1106 0x39e4407882704ae 0x38d42d18761077e)) (q (w 0x22c43f817b04da 0x44c02d8e9d0182 0x13d427781971db6 0x2e450841f989e6) (w 0x7e404081b31a0a 0x44c02d817b027a 0x44013413d89e6 0x4f40d581a703f2))) (q (q (w 0x9e08984f302f6 0x149444390011429 0x3a74279803b0112 0x6fc27a80c100b6) (w 0x4f6089801103d2 0x206450a84170699 0x18c404487d70a4a 0x30402d8e9d09ea)) (q (w 0x44c00881a9034e 0x12a008c5a3027a 0x1e8412b84a90072 0x4441c88231016) (w 0x9c1e7805b1d3a 0x13d408980c10116 0x5ba008c1e9037e 0x20a44088a030b46))))) (q (q (q (q (w 0x12e3f7885310c2 0xb5412b82f7100d 0x2ae4377864b05ae 0x36543d74089827e) (w 0x33aa09ec7a10b46 0x22c1e7813d0112 0x8bc0258011045e 0x13bc74e84f30a76)) (q (w 0x304045802700b6 0x460f484f50226 0x152c3d884d70c01 0x6445198a391206) (w 0x4f42d1826d0f5e 0x363c12b8c8d0f66 0x1ea43ce87950f32 0x14ec3d587a10f36))) (q (q (w 0x12e10b808b0c62 0x3d1c21083b11045 0x12a41e78479087a 0x6466a2893c8113) (w 0x10d47a382671045 0xf3c04481910fae 0x13cc025c04b0952 0x304045805b1d3a)) (q (w 0x6fc01384f50226 0x6ac008824f03d2 0xbdc507401189de 0x1d8c0c8c7a71406) (w 0x4441f88291022 0x3a7406084f303d2 0x46089805b09de 0x1ab455988bd0621)))) (q (q (q (w 0x26944f286a10b7a 0x63a0d3c811107e 0x159c3eb828709ae 0x389c71880bd1566) (w 0x85c80d418f911e 0x1fcc3a489031dea 0x225445e83110d5a 0x95c0d3812f031e)) (q (w 0x20fc40887630322 0x6a65198e30834f 0x6cc05e8c27024d 0x27e410b824f1c4e) (w 0x1d8c0c885210a4a 0x69c17c88971022 0x13d404580270022 0x20fc060882909e6))) (q (q (w 0x16c2778e9d117a 0xbe444b81a90226 0x3a7441f8011034e 0x22c013882900b6) (w 0x13d427781130182 0x8843f841a789e6 0x6c40a8814f049e 0x1d8c0c881a7031e)) (q (w 0x13cc41f88291022 0x30402d84ef1d3a 0x1f5a0c7c0110226 0x1a743708c49086a) (w 0x6d40c8c0c9052a 0x85c110820302a2 0x22c02d824f1c8e 0x9c27a81130182))))))) (q (q (q (q (q (q (w 0x9f455941a78022 0x11a41ef41a984ca 0x13cc07680b7015e 0x8241a641ab89ea) (w 0x18c4040807f0496 0x85c0c841f989ea 0x6ac0fc824f036a 0x4401384f50116)) (q (w 0x16c0608e9d0352 0x6c40d341918226 0x12c12741918322 0x3a7427a808b09e6) (w 0x9c08980c100b6 0x12e277846d031e 0x3a04281864311e1 0x363c1368e6d062a))) (q (q (w 0x1ea43ce87950f3e 0x24d455c813d0f42 0x1c9c39286b70dda 0x92c1a685211dea) (w 0x18c423687fb0096 0x9c1e784ef09e6 0x13d408980c10116 0x102025c18f0022)) (q (w 0x2dc093812302fa 0x2040d9824b03f2 0xefc4bf40b78c62 0x10f4158890303ce) (w 0x34a400787e50fbe 0x16ac2c5413d82a2 0x1484717855502fb 0x1c846248ef5087a)))) (q (q (q (w 0x1a7434c83350dc2 0x6d40648295207a 0x391c10b8221027a 0x12c0c880b7049e) (w 0x13bc318862f04ae 0x22c01383cf00b6 0x4427a81130182 0x25f4594404b831e)) (q (w 0x6d406487d706a2 0x2dc12782211902 0x9c27a80c10116 0x202c1df803b0022) (w 0x16c2778e9d0eaa 0x1e6209ec18f0226 0x1d541df813d0d7e 0x3a74025880b100e))) (q (q (w 0x63c013811300b6 0x1f5c21a82668097 0x1e6c6968089127a 0x1d5c0f38823077e) (w 0x1f5c4124089903e 0x79c04586df086a 0x373a09ec81f0eae 0x128425388351db2)) (q (w 0x5440da80c9027a 0x93c72382210406 0x12c4168089016e 0x13d404584f3031e) (w 0x44c060805b09de 0x32aa025c011004e 0x292c70740b782e6 0x129c41a85970c5e))))) (q (q (q (q (w 0xc11d882d0942 0x4f457a8482827b 0x2dc07981b5025e 0x2241df81e71c8e) (w 0x207c41188290eae 0xf3c02d84f30c62 0x44c060808b004e 0x924123801109ea)) (q (w 0x383a044c4ef0096 0x16ea09ec127017a 0x1b8c3938c4b0cbe 0xec12b82d70c96) (w 0x5d20b9c3cf086a 0x5cc093809f027a 0x4bc031823b1b2e 0x13cc318862f036a))) (q (q (w 0x304045805b1d3a 0x8bc01384f50226 0x2da013c249048e 0x22401380ed01e6) (w 0x18c402582470492 0x38ba008c01109ea 0x93a013ce31087a 0x1b6a025c0810442)) (q (w 0x20fc4088af9055e 0x2182031c2191f22 0x2bb43b140899ace 0x18e03187868183) (w 0x1f5c52382831b31 0x13bc21a8d5f024f 0x4431884f51aa2 0x5ce5ee8bb8827b)))) (q (q (q (w 0xfcc5718bdb1b61 0x1b3443582b90a12 0x18bc10f8d69145a 0x13cc42f84f50c62) (w 0x1e0441c84ef10c2 0x1b6c598418f8022 0xf3c0c7880b055e 0x218441c87811c22)) (q (w 0x447c884f310be 0x1d820c7c13d09de 0x140c1df83ad1896 0x1ab435a896f126a) (w 0x106c3c84191862e 0x11946cc85cb055e 0x35843eb8ab30076 0x40b20d3c191054e))) (q (q (w 0x1df43ac9005077e 0x354403181a7107a 0x7dc66b41a79f22 0x6a6318821f09ea) (w 0x2b8c44a8a75112d 0x35a451686cd1192 0x2f3c0c886b11c62 0x6a4153805b062e)) (q (w 0x63c0d38061043e 0x3e4427984f50c62 0x16e09e84ef0022 0x28b411289911e09) (w 0x87c0d48dcd1a26 0x16c10c808b0dfa 0x18c427a8d510c5e 0x4f61e78b3080b7)))))) (q (q (q (q (q (w 0x3d6a0c7ce611129 0x69e6a882bf1c06 0x6a6304805b1679 0x6ae304805b0c65) (w 0x58451e824d1b6d 0x6ce1828ba48363 0x182413882030362 0x58464f8dce83ef)) (q (w 0x8d45d782030a6e 0x16c110855303ee 0x7de0d4860904e2 0x182451e8f931465) (w 0x33b469e41f9846a 0x12c0fc82070412 0x6a43048271046a 0xbac13088fa83f3))) (q (q (w 0x23ea102c3050c12 0x8145d2423b82c2 0x182413880810476 0x7e40d9424d8352) (w 0x9967508c188367 0x81431280310ab1 0x16c0de82eb04fa 0xd1a102c5250c12)) (q (w 0x128431484d30b56 0x1ab41e786e70906 0x2c1c15883171c6a 0x81409781690476) (w 0x6cc13285250c12 0x7e4126860904e2 0x6a410c81f70126 0x2c1c07982748367)))) (q (q (q (w 0x6e40dd81530476 0x6a4138805b037e 0x6cc71741a98c12 0x175c0fc824d0352) (w 0xcb42e841a98356 0x6ce2d1889e8357 0x398c4978b2f1a61 0x22fc0fbcd0b1332)) (q (w 0x18b42eb82ed147a 0x58415d41f98102 0x7e41a685250412 0x1fc04081a90492) (w 0x16c5ae834c83f3 0x294c5d242058102 0x126403185090322 0x7a40c48d5f1ac2))) (q (q (w 0x2940db81bf03d6 0xbbc5d8830f150e 0x7da031c219193e 0x175c45f806302c2) (w 0x16c102862d0bc2 0x18e0fc80810352 0x18a052c5bf140d 0x12bc67140638492)) (q (w 0x18a0c4cfc109fa 0x12c6bf40638496 0x8d44758185193a 0x12c6554191960e) (w 0x7de0b0816505ba 0x38d43078b6b04dd 0x1abc4c089ef0312 0x322c7178fc1062a))))) (q (q (q (q (w 0xbc418182790322 0x7dc0dc81bf037a 0x2c743c4419180b6 0x34046e48daf1832) (w 0x644187834103d2 0xbc40fb81b9037e 0x2ab471a419180b6 0x16dc2da8251079e)) (q (w 0x81635b831083f3 0x15c40fc82098e4e 0x38bc7e085bf160e 0x185a0fcc5a3202e) (w 0x168c80b81f9127e 0x38bc7e085bf160e 0x10d46a0802683f3 0x16fc53a85ef0f1a))) (q (q (w 0x81439c424b9c5e 0x27ba125c4a10496 0x206450a824b127e 0x38bc7e08b0703f2) (w 0x6c4025820283f3 0x183411a88eb0472 0x12c0fc82188097 0xb9a0d8c05b0322)) (q (w 0x8ec1018261048e 0x7e6110805b0096 0x38d471880270dbd 0x6fc0f481ed13c6) (w 0x262c66a8ccb0192 0x7e4119899d02ca 0x7e602d804b0432 0x232420a8a5b0bd9)))) (q (q (q (w 0xc5c35686b112de 0x8a61148d608473 0xf3c71a860f05b5 0x6fc0d182390796) (w 0x168c74141a38a4a 0x3240d14239939a 0x54c0de81b90452 0x3f0458385bf0472)) (q (w 0x7e412782331c5e 0x2e9402d804b0432 0x18c0c8804b0362 0x2fa20c8c05b0352) (w 0x68e2eb90112002 0x12c6e781f7193d 0x16c306823511d6 0x12c29281a28097))) (q (q (w 0x6a40c885d71aa2 0x6bc016404b80c6 0x16c031804b043e 0x271c531884a8097) (w 0x219458781b280c7 0x6a629b832f0a66 0x39040d7c5a510c9 0x3d0406541b18426)) (q (w 0x7de26489668197 0x6c20fcc5d70361 0x171c41642298bc2 0x3bb42c58baf045e) (w 0x20542d18d01113e 0x7e431685330452 0x219429b82131006 0x8ee0d988648453))))))))) (q (q (q (q (q (q (q (q (w 0x18b411481f70351 0x8ec3168d968353 0x1894109830b09aa 0x18b44b385370a72) (w 0x84c2eb8a8e83ef 0x16842ef889a8453 0xbc440a8ba710ea 0x1eac0ef89670942)) (q (w 0x14dc29c8625060e 0x34040d4888f0c5a 0x8a4451821303ee 0x8a42f08a8e8453) (w 0x14cc0fb8bbf0426 0x3bb442141f78a6e 0x3dfc2f08dc911ae 0x14d42d883b90426))) (q (q (w 0x6a444788a30a6e 0x7dc0fc81b10bbe 0x34040f38e3e83ef 0x7dc10981a9111e) (w 0xbdc54888a68353 0x14e419582f105f2 0x24540d841f78a6e 0x3bf20d8c5350a66)) (q (w 0x2ebc41681f7028e 0x7e644185370a66 0x84c15389df1dd9 0x11bc1b342298352) (w 0x6ca11dc1a91a7e 0x3404114886503f2 0x6ce0d888150426 0x14cc0d785571135)))) (q (q (q (w 0x85c0fcc1a90a6a 0x11745ba41b38366 0x84c2828d008497 0x6cc3e581af1136) (w 0x2b3a0d4c1a91d2a 0x20b40fb8cb112ba 0x8a440a819103ef 0x8ec45182131a02)) (q (w 0x7e410b81b30f96 0x6a40d881af1136 0x64401981f68323 0x1f2c0fc82170352) (w 0x8a411d88a30366 0x84c68081b1102a 0x91c7858ba48323 0x14dc299821303f2))) (q (q (w 0x33620c8cfbd0322 0x25c42f841a98216 0x63472641af8822 0x51c374418d837e) (w 0x1640c641b19182 0x3dcc459418d80ba 0x18c4e3881e8367 0x7de461884880c7)) (q (w 0x121a0fcc2af0d2d 0x84e0a389a5128e 0x8a644581b11069 0x93a11dc6b717dd) (w 0x7a4628424d842e 0x17c42df81b284cb 0x64419942678bda 0x9be0c8895484d7))))) (q (q (q (q (w 0x25ea138c19108ad 0x64453442798322 0xb6e0c88ac4852b 0x29ba16ec1911409) (w 0x64455a43118322 0x360c8800c8657 0x1a005c1910015 0x6445f340078322)) (q (w 0xcce0c88be0865f 0x2f021a0c1911869 0x6445de43678322 0xdde0c884ce86e7) (w 0x2c621efc19117c9 0x64427043f38322 0x105e0c8871a87ff 0x3442211c1911ab9))) (q (q (w 0x6446e644578322 0x11ce0c88d9088d3 0x3aba23cc1911bb5 0x64470744838322) (w 0x133e0c88eb6893b 0x2982262c1910989 0x6446e244d78322 0x13860c88c9889b7)) (q (w 0x36b2282c1911831 0x64470545238322 0x14d60c88b368a67 0x391229bc1911b19) (w 0x6446ea45398322 0x144e0c885128a8f 0x12f22a5c1910d91 0x6446c244bd8322)))) (q (q (q (w 0x75e0c881d68ab3 0x3d520f1c19103c5 0x6444bc45778322 0x16860c88dce8aff) (w 0x3e8a2d7c1911b05 0x6442a445c78322 0x173e0c88eaa8a93 0x317a2e8c1912099)) (q (w 0x64465a461d8322 0x190e0c88fde8c7b 0x2a5a324c19120a5 0x6446cc465f8322) (w 0x199e0c886668cdf 0x131a35dc1911c79 0x64470b44c78322 0xf9e0c883e68d7f))) (q (q (w 0x4b2364c19116ad 0x6441fa412d8322 0x1ba60c88f5687eb 0x58a228c19108a1) (w 0x6444ff41638322 0x1c6e0c88a448dd7 0x3a22093c191024d 0x22f4586419181b2)) (q (w 0x1cf62ec8b988e47 0x176c15f8479052d 0xc7c19086c688f3 0x1e262d1884c8d8f) (w 0x21423d5c1d3106d 0x18a425084d51592 0xc7457185970b7a 0x1f2e317831f0642)))))) (q (q (q (q (q (w 0x1e41df86cf076d 0xc6c18a875b0d5a 0x1eac42682f9063a 0x215c3e5885b106e) (w 0x129c42847db8f12 0x4bc0af875b1e52 0x216c3ed88210576 0x21343c488570f96)) (q (w 0x1f6e1818d948f97 0x11ec3ed82131041 0x1e2442b831f063a 0x84e42987cb05e2) (w 0x1f2e57380790eb5 0x214427887ed909e 0xc7c18d87ab0426 0x1f2a109c853109a))) (q (q (w 0x3f3a3e5c31f0636 0x213c27888510952 0x84c3cf81c70f96 0x2082109c853109a) (w 0x4bc0a38d9518b2 0x12bc4d7879f090e 0x3943348c530dba 0x13ac42d884f10a2)) (q (w 0xc6c109803f09da 0x1e2442b831f063a 0x404c5cf88508427 0x213c2ef82ab1042) (w 0x1e40e487cb95ce 0xc6c25e877f0eb6 0x1e2442b831f063a 0x70c3e547fb8426)))) (q (q (q (w 0xc7c18e831b00f2 0x1fec3cf875b10ae 0x20da0e1c2130f12 0x16ec39386b717e2) (w 0x208418f832104ae 0x84c3c488570556 0x1f2c606885a8f97 0x177c109878910ae)) (q (w 0xc7c1908a3e8427 0x1eac10987ec8f97 0xc7c18d81c310a6 0xc7456541c3909a) (w 0x12846364213863e 0x1aec6a0879f10a2 0x1eae18f81ed097a 0x214c21e8b0110b1))) (q (q (w 0x10d406c877f0f56 0xc7c18d840f0cd2 0x1b840e187bf00b6 0x19a63e587250dda) (w 0x1efc3348ecd109d 0x10d47a146698386 0x214c0f583670a32 0x12043cf84a1094e)) (q (w 0x182c42d88510e32 0x1b8437686690c0a 0x1f2c39387250c96 0x215c18f831d04ae) (w 0x70c3df805b0f12 0xd044cd8b788cd3 0x1c84363885b0b2e 0xc6c21a840f0dba))))) (q (q (q (q (w 0x1eae4278859063e 0x28c43cf81df10a5 0x214435b84cd0992 0xc6c20784190dc6) (w 0x3f9c42c831f063a 0x16c4918837109e 0x208430681c30f7e 0x12843c488570cd2)) (q (w 0x214c0f686e88833 0x16c221843d0efe 0x30943978a56899b 0x1334207841912de) (w 0xc7c18d88370562 0x248c4278fe710b2 0x18340e187bf00b6 0x1e2442b86691042))) (q (q (w 0x1aec24088508833 0x214c6a081ed0942 0x1b84376840f087a 0x1b1c36587250efe) (w 0x213c3d5841910b6 0x18347f3892310b2 0xc7418d86691042 0x16c3c48857063e)) (q (w 0x20da0e1c1c30f7e 0x103c37186b7062e 0x106618f831b087a 0x297a240c5a51099) (w 0x120442a44cd8abe 0x2da20e1c1c30cd3 0x1e7a365c31f0636 0x1efc097813f1bda)))) (q (q (q (w 0xc7c18e8213090e 0x13245d98422890f 0x10a2374c32909d6 0x2994355442995e2) (w 0x54c0a8814f17ae 0x42427a85e302aa 0x20820a9c1c31012 0x1b4c42d82a70476)) (q (w 0xedc6068df90066 0x168c1df885510ae 0x6fc3ad884d0b4a 0x54c48081b700e6) (w 0xc6c2f184f50212 0x70c4048837063a 0x345c0df841882a7 0x1edc1538bd710b2))) (q (q (w 0x29e466b804b1c06 0x178402d821f005a 0x16942d1885510ae 0x213442781c31012) (w 0x54e42981530477 0x70c40481090449 0x120442a88530476 0xc761608bb88477)) (q (w 0x32421f88590efe 0x213c7ac840f0d96 0x70c404831f0636 0xc6c08481728637) (w 0x19a40e18809106e 0x1c9c39286b70dc2 0x77c11d82510b76 0xc7c19081530f3e))))))) (q (q (q (q (q (q (w 0x3dea0a9c853106e 0x3afc3ad417385ee 0x1efc0e98bb90192 0x70c404883702a6) (w 0x105a0efc66910a6 0x21340ef823b84ee 0x9442dd87270cf6 0x273a0efc31f0642)) (q (w 0x1aac11b89bf00e6 0x1b8c18d8d390206 0x37cc06482a7118a 0x1efc0e981df044a) (w 0x2024429883702a6 0x1e2442b86690386 0x3cdc292802c8207 0x70c40484ef0066))) (q (q (w 0x1e2442b41538206 0x70c4048f3703bf 0x1f6c174431b8cd2 0x1a1c11a879f08d2) (w 0x216c2d185bf10ae 0x13ac01f8851109a 0x54c3df831b0c5e 0x21640818837063e)) (q (w 0x54e33481c31012 0x216c1098b630d8d 0x13ac01f87bf10a2 0x345a18dc10300b6) (w 0x2043cf86ab03d6 0x121c68387bf00fe 0x70c404831f0426 0x1b1c39286ed0206)))) (q (q (q (w 0x214430581de8427 0x202410f85e10426 0x77a109c31b0386 0x18cc109885b181a) (w 0x17840a988210636 0x70c40488590cd2 0x159c1f9812682a7 0x16942d1885510ae)) (q (w 0x70c40485db0206 0x80a081c84d02a6 0x8745068f4502d6 0xb4418a881e82a7) (w 0x19cc33886a30d5a 0x142c0c584e88387 0x1ec0a2819c8317 0x77e1818e58828b))) (q (q (w 0x1da2109c60d0a49 0x2b4a18dc8671f5a 0xa7c151831504c6 0x1d7c33882a70d5a) (w 0x8d44758073033a 0x98e2f0821f00c2 0x9aa18fc91905d1 0x15a42ad43218b9a)) (q (w 0xd245d68c7105b6 0x9aa16dc5df15d6 0x123c525434987ae 0x8d464f8504881f) (w 0xd161a2826a8833 0xb347918a9f1c6d 0x121e54f819a8903 0x72c43f84ef0f89))))) (q (q (q (q (w 0x13a641e87851966 0x1df43ac81c90f79 0x51c243450b9b0e 0xc5c512877a890f) (w 0x1d4c38086b71816 0x129c57287528cd3 0x16be0aa85ae8d57 0x1b1e3e981c90edd)) (q (w 0xbb467d81df082d 0x28dc51c41df85d6 0x1b2e2798b9e85db 0x254a016c05b0059) (w 0xb44736826d05ea 0x192c49a849d1d02 0x79c39387250d6e 0x17fc2de87690b72))) (q (q (w 0x8bc417852304ae 0x22ac08f854d1a7a 0x1e2c44c87f51152 0x28241e78631108a) (w 0x13d410c84f300b6 0x10f421a85a50206 0x168c21b843f0876 0x16c81284f50432)) (q (w 0x1b4e02d8f4a8b73 0x2222dcc4ef0b72 0x218421e886b0d16 0x1d6e27a821909de) (w 0x95c66382f91cc9 0x34f42a68823045e 0x202c4368d79023e 0x16c50484f50432)))) (q (q (q (w 0x3a8c708454d89e6 0x1d6c2ff85bd0a9a 0x20e4430843d10d6 0x18c421a85b90112) (w 0x153627a821909de 0x13cc42f805b1ee9 0x36e443b454d8a9a 0x1f1c03c88b88b73)) (q (w 0x13ac430876309e6 0x277421e8abe8eb7 0x120a3bfc5a51156 0x168c0138ea91472) (w 0x1284792848389d6 0x1db40998f290e0a 0x22c41987d10f62 0x1e263ad84f309e2))) (q (q (w 0x1d3c3cfccb70f79 0x1c0435b87bb0f26 0x13ac2798b730a06 0x1d6c278808b087a) (w 0x89415e87668f57 0x1e643b3c21f1772 0x30743b388048f6f 0x3afc3bf80c90f6e)) (q (w 0x13c404584f300f2 0x32417b8a008ecf 0x3c1c099877f80c2 0x1d5c3a687690eaa) (w 0x16943d5898d0ece 0x2dcc28187010cf6 0x1d6c21e84eb09e6 0x1d9e278808b0f12)))))) (q (q (q (q (q (w 0x2b644b6877f0ea9 0x4cc2d283ad0ed2 0x363c1df87570e9e 0x1e2421e87670eff) (w 0x13cc5b984f10116 0x3a423b3c75b09d6 0x19e449a8c1d00ea 0x202c41c87cf03b2)) (q (w 0x32407280e301ba 0x218c278808b0c62 0x208c23d8edb0fc6 0x40c2798ce50f42) (w 0x35e451c8e1080eb 0x16cc17882d28f13 0x14ec11685bd0c4e 0x12cc360870d0f12))) (q (q (w 0x10447388e910942 0x1a8c46489690dee 0x66c33986750ce2 0x18bc1e083c300ea) (w 0x3b6c43184eb16e6 0x33943d0882308f6 0x21ac21e875d09e6 0x13c4045875b0ece)) (q (w 0x1f3c0ec40758206 0x324072880b1072 0x1d42818ad7126a 0x208c672886b087a) (w 0x11ec31887671db6 0x13cc5b984f10116 0x20e203ac75b09d6 0x202c2ca825102e6)))) (q (q (q (w 0x192c7838af70192 0x2d4c79341d98cf6 0x8b62818501086a 0x11c2de839d14fd) (w 0x2d4c0ee82fd0c32 0x1f8c431843509f6 0x31941ef42fd8206 0x13fc43684a116a6)) (q (w 0x8b41dc82fd19ce 0x1c043a387a10c5e 0x208c3d08ce503b2 0x13c4045847b1db6) (w 0x1d6c27584f316e6 0x35ac68c41d980ea 0x3db2116ce1b0972 0x1eb217ec631024e))) (q (q (w 0x18c417e84b9024e 0x3ce42d28503086a 0x390431881268787 0x1dfc28144b39d46) (w 0x22c2d284b3086a 0x13ac2798b7309e2 0xf0c0ec80750eb6 0x76427584f316e6)) (q (w 0x38fa1e1c75b00ea 0x2c6c7b744b39d46 0x12cc0ee8c8f0b26 0xee46c783bf0eae) (w 0xf0c27f8501086a 0x13ac2798b730e8e 0x7760ec80750eb6 0x2bdc06485950e89))))) (q (q (q (q (w 0x4cc7838c1d04a2 0x1d3c3a88765008e 0x363c1df8d8b0eae 0x26b428143c38206) (w 0x1e6c3ca819d0286 0x12e468c84b50f52 0xf0c280822d182a 0x13cc5b984f10116)) (q (w 0x76403a875b09d6 0x8b608181dd0cf6 0x130403c83970109 0x11ec74387a90e9a) (w 0x184c0ee865503b2 0x10dc21d8501045a 0x13ac2798b730a06 0x40c278808b0eb6))) (q (q (w 0x1d443b28af28787 0x2c7c07180dd00f6 0x40c0998f07183a 0x23c403c813081bb) (w 0x37441587570fb2 0x1e7c3dd40dd8206 0x12dc06e874f09e6 0x22c28185010786)) (q (w 0x13ac2798b7309e2 0x19ec35b81d90eb6 0x9e463240dd83ba 0xefc259847107be) (w 0x18bc11680dd0772 0x3760ec80750eb6 0x16543ac825102e5 0x307457b80c90e8a)))) (q (q (q (w 0x1d3c3a681331e0e 0xc744ee41318eae 0x30742d280c9100a 0x1e458f8ebf185e) (w 0x1eec279879e83bb 0x1adc0ec81dd045b 0x1c0433d864b0262 0x2dcc3ad807501ba)) (q (w 0x13cc278808b09d6 0x32418e879883bb 0x3afc61785a513ba 0x7747438079163e) (w 0x1c0433d864b0262 0x1d6c03a81d901ba 0x2dcc278808b08f6 0x3a1a03ac4eb09e6))) (q (q (w 0x307471c40dda03e 0x1e7a098c0791d7e 0x10fc28187010d6e 0x1f1c3dd8773077e) (w 0x11ec76180dd0262 0x1d45b984f10116 0x140a0ecc4f309d6 0x3cac3b941dd887e)) (q (w 0x22e218ec7c71db6 0xf0e045807903ba 0x20fc21bc6710f45 0x1bdc1e183bf1052) (w 0x49c2dc43c38ce2 0xefc28185a5086a 0xc7431883c30f0e 0x1d40ec86710dee)))))))) (q (q (q (q (q (w 0x13ac278808b16e6 0x20e21e1c47b09e6 0xf0c4118437886e 0x7743b843c383b2) (w 0x1bdc1e187a71b1e 0x13c404581d90ce2 0x1d427584f316e6 0x20fc15c901883b3)) (q (w 0x40c444a86710d5a 0x34c0ec81dd10c2 0x13ac5b98075063a 0x13c4045847b09e6) (w 0x10ee1d6896c8787 0x218441487a70266 0x3b0a21fc08b01a6 0xefc6c78823086e))) (q (q (w 0x11ec18e83c3087e 0x357c2798b730116 0x13c4275807503b2 0xf0e25c8660863b) (w 0x3b0c06e81310459 0x11ec38086b70cf6 0x1d42798b730116 0x1e0206ec4f109d6)) (q (w 0x37418e87871a76 0x2dcc27881d91abe 0x37603a84eb09e6 0x34c56b843b0115) (w 0x1d5c3a7874d0266 0x1d8c3ae80c10e96 0x13cc5b9807501ba 0x1d6278808b09d6)))) (q (q (q (w 0x18bc69e8a29194d 0x3765048d790183 0xeaa098c2ed0c85 0x129c27a88770a9a) (w 0x18bc6bc81311eda 0x236a0ecc8851412 0x7643e681471f56 0x20bc0988f6d094e)) (q (w 0x28243178d7901ba 0x40c3cb41d9910a 0x1cc0978418845b 0x2e4a18ecc2f15ee) (w 0x1c4a0c3c5df030e 0xe2c02882450c7e 0x5fc30d80950032 0x26040cd8b5b090a))) (q (q (w 0x1abc33886e70cd6 0x6608184af0d5a 0x1a5a028c2f91239 0x25615780d10396) (w 0xa7c1c5c2a70631 0x3c1c4a481728757 0xebc7568412886f 0x193438e443b875a)) (q (w 0x26141b1842a887f 0x2fba1b1c45d125a 0x30ba215c4a71272 0x1062259cacf116e) (w 0x183418e44198c1a 0x12de36d8c48863b 0x10e2078c0f10859 0x40c31f44398206))))) (q (q (q (q (w 0x13ee08186408983 0xc922d9c1030e85 0x40c36043258206 0x18fe08187e88c37) (w 0x19fa320c1030d89 0x40c31c46438206 0x19360818c968c73 0x2cfa2b0c1030ac1)) (q (w 0x40c63d46558206 0x19fe0818e528cc3 0x1f9a023c103008d 0x40c5a046c18206) (w 0x1c4e0818efe8d8b 0x41221f4c10307d1 0x40c61d47438206 0x69608181a48e9b))) (q (q (w 0x20ea053c103014d 0x40c25f475b8206 0x40e081816e897f 0x36ea0b7c2cd0115) (w 0x175c595476782f2 0x2860cb80a08ee3 0x38023bfc4ef1c29 0xfc29c42138426)) (q (w 0x1e263048b2c8a73 0x246a337c5d70cdd 0x17645cd47958c0a 0x1e7e31688dc8f2f) (w 0x49a213c1d1084d 0x71c7e741278bae 0x174630785d0838f 0xf9a333c4ef0ccd)))) (w 0x45188a2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486502173637977514081),(3,1474695),(5,1474699),(6,1474707),(7,80273610948624),(8,127008559587481),(10,1188999232510689289),(12,436943330464079867606855939024829863378959),(13,74962071605563656122409024),(15,123155503390753),(17,15101321425),(19,1117021365481447511),(21,9076635854410903314567),(22,1040455773099319455),(25,14429937823),(27,76170849999845027173818400),(28,37782326473739374294351901),(29,14564114486),(30,1135035764461805769),(31,16980386015),(34,9335115471767855325330),(35,309515236545769524621889232925),(36,63144090313623758366330402801736433681),(37,127007955837087),(39,113648177610738079072419930),(40,37781330205416716232736782),(43,2535563671553438754935985439768602),(45,15503974559),(47,1126029114626662539),(48,15503646784),(49,138550948626493),(50,69823804979427492749647927),(51,126458199072832),(52,4766915968430546500521529831440523),(53,12618117929805699014681),(58,122610244862108),(59,74962071767705884943982685),(68,1008923974476439630),(69,14362820694),(70,708186330525489717430808944659),(71,93702598165047054264844328),(73,135801901146166),(74,4611978784842451247129),(75,1013431425616298014),(76,2028471242300489109506482273075206),(78,981870484969185307),(80,981886983817388059),(82,1693481561385541688),(83,3189129079498501617188107814150684140422447110),(84,1117021912754675832),(88,126034796605192810220724249),(89,128657894129697),(91,609136322690466510438441009286),(96,8670987650769452753078),(97,66498779238556251163148428),(98,4503239689706928515274841466798220),(99,995394484165582994),(101,37389040611236039583161360689208148111),(110,1035950524472975542),(116,16644882552),(117,118477903405421912725274630),(120,74357129233564152391475347),(129,17614339975261091987725820648048836634),(134,94905288935630121780789279),(136,1855551770315939872),(141,999917325514956935),(143,1058472368484376715),(147,16711999704),(149,1058472918575595655),(150,127008694329524),(152,1139548160450642138),(156,609136020754371208081289920646),(158,12618009845614806229017),(162,10551947481160811274251),(166,968358042658750528),(169,8670987648568349089959),(174,554663636047047513434815135892),(177,581901642010853739663337873546),(183,14362001467),(184,4462669911486872350414054800654482),(185,11584848044704326213661),(187,8043618172539877081231),(189,122610177704026),(190,1126029115097104554),(193,8228243255208392794269),(194,1058448728715944075),(195,8523395679382079324310),(196,1135035759427559515),(197,343042014917211998935973173808766475468940),(198,8117279042546785411105),(199,9298276029017134923869),(200,11437526309087280939033),(202,309521583221999196218746953783),(209,1135044010799022294),(210,7869884441453394024628792596889617),(211,9187586561223645667511),(212,1108003718316875911),(213,138555110105293),(214,85222285762590),(215,36573843362474465589395478),(216,27506087995559712257204246),(217,9298276029016866521177),(224,708156714351824009264122552334),(225,10589268800828678160416),(227,3579082731498452017181),(234,35186586918937),(235,9113705002735938805914),(236,69521462857582833176420431),(238,12986944724889504055321),(239,9224218816399596011654),(241,9187514500331140153544),(242,6509830169),(251,708176663915671796788658708502),(252,37781330205429360683589654),(257,91819019944070),(258,238048629981240),(259,98416089710726),(260,203963769520184),(263,14905419600110310195234),(264,99515601338502),(265,124807120625834),(266,194620672491619),(268,14362787926),(269,139103053250593),(274,127005875388566),(275,9261387045016817623193),(276,5111707018196975146580953457221654),(278,2028456387322359838346022978994186),(280,1013429227599626264),(284,1135035759427330109),(285,1515699),(286,262472910368757936162890727455),(289,1414190210337841178),(293,9076811512392851906713),(294,11409670183),(297,9150296712869919252510),(300,8596727737679599829024),(301,4612231004014038671389),(303,569520125813204011401949216799),(305,619041052557830532705168908314),(306,999886538988003467),(307,931007081019835672894481694776),(308,1139540462861721661),(309,14228750536),(311,139103322218696),(312,119311441690777),(313,114859759342597481028821024),(314,85772108046369),(316,139103053766856),(320,1670888794243072032),(330,123709622509772),(331,1121499123901980838),(332,36573363742594709521121305),(333,123709487775768),(341,1058472920925003963),(349,129205234262170),(355,136352126935222),(365,571995401502796124848812802183),(366,15101231313),(368,9187523508630443221173),(374,1139539913509388469),(377,1878034033922203674),(381,9335169523212673941692),(382,1135044010262069372),(383,4611978784841578840090),(392,136904298930380),(396,19647258430245742634549270),(397,10552573494155614085146),(398,86446866914381592246091807),(399,619026543677080701741674315926),(400,1121531011081502901),(401,1121518915312607411),(402,1805998431794724936),(405,123709622419609),(407,1135044010798981336),(408,123707273224246),(409,136903762043084),(413,126453636219014),(414,27808651527870649867649046),(416,139103993274572),(418,74357129229058903094009991),(419,8560329705973458714759),(420,986406530055766216),(422,9076838540038198575238),(424,12214255649),(429,29319845682384428693954577),(430,1499200),(432,74357535124988017478656210),(433,557138005189574077444217012358),(435,123709823836320),(439,240186967199484584104573526038),(441,1013431976714731680),(442,119852807495711),(443,121510733349021),(444,12080873505),(446,8302021236950171861131),(448,121510666264714),(450,29319808829436374502596625),(451,1121523315909263513),(452,86743785256629311283347478),(453,55915217504139753480732694),(454,1116978477548445729),(457,3579082725450198745120),(461,9224493562370111152295),(462,1121530462130856089),(463,1126029114627170474),(464,1139539913509388492),(465,69823805015469484915482758),(467,129207449002171),(468,123710024876111),(469,40877472992100458152935997579595038742),(481,37783396411920545747304477),(488,1139547610426384589),(490,37783396384898398629912601),(495,136903761952921),(498,29319661214943689786515481),(499,1121520017173348512),(500,2028471240184721180087657007497222),(501,11806749441829015871520),(504,1053962170041901149),(505,1121525515402617049),(506,139103322202272),(507,9335065933273478987933),(511,139103053611165),(513,9150621010532305518689),(514,1008886590141939745),(515,23878683266337681841504273),(516,37783396366871904888553497),(517,103371201177208931308200006),(518,436943330768311068062866956005191537016864),(519,76473782525632072283234459),(523,1474739),(524,129205166882958),(525,4612122917624928198735),(528,29319845736440270149992480),(529,1013431976714764500),(531,3579082724898160951313),(532,4237620758467613838740568924691081802153418784),(533,309514329630138468605683499040),(535,1013393482733314071),(537,999886538987978891),(539,29318849468124207614500886),(540,14942407690241203429452),(541,217903744039531901117022855190),(543,19647221536770239666298902),(552,1121520017172856989),(555,9113750038184000307338),(556,15436283928),(562,981868287690743863),(564,12550856883),(565,139104932315166),(566,15033663521),(569,1107986675685122195),(571,9335169523211801641112),(572,1121499123834855559),(575,1058472920925036727),(576,4421956529798799172582221770121238),(577,5132063715389090163137308298764367),(579,27505276271257128777539606),(582,14832787611),(585,8080642278820653785222),(590,1474731),(591,127005942538291),(601,299607786041985620508739362830),(603,27506309415038692073144342),(605,14362001441),(606,123709957578905),(607,63140865400595676616466453327700787228),(608,1823976541990764550),(609,15101321396),(610,1130530515164307675),(611,136904298946720),(614,1693488165703065656),(615,122607896027316),(616,139104865706189),(617,9335178522163578110133),(619,123709890977992),(621,1013431426757615773),(624,123709890822301),(626,1008893737504464929),(627,1139539913844965559),(628,1004422573872332833),(637,1841990940500246534),(638,9298212941231439978587),(642,1474702),(644,5111781304270628213411732624179232),(645,10604445729),(646,1130530514425798827),(647,9187577550726460014753),(648,9150296712870456139806),(649,1139539913442304161),(657,136901614198937),(658,1917155),(659,85766202204185),(660,26296350451642499535708185),(665,1139544860841803964),(666,1004405533523132566),(667,74357424422005027328680136),(668,139103322177696),(670,837722862441324602),(675,986391135013650589),(676,9335065931624144855244),(677,9187586552977107288248),(678,122607761612889),(679,1121523313090437255),(680,12215287862),(684,1013428127618662560),(688,299613227610234533879222730786),(689,136351656124432),(690,1621353597059530792),(694,1117022465396703432),(697,134705946517685),(698,1441218405574451232),(699,123709890978001),(700,48060594305462168882036760),(702,1116994974383554617),(703,1139547610694647886),(704,16846266539),(706,9261305974176143990950),(714,1121496924475826326),(717,1139539913039519931),(719,1135035764528775371),(720,1474727),(723,213862125977678),(727,9224385467178196131997),(729,1012721393541430119660534218762),(732,8486511197880870289497),(736,1693419986251063352),(739,1013430877136027860),(740,86871619780641),(743,1004405533522993302),(744,1013430325232271517),(745,74962477717695242857513110),(746,1135044010798940371),(750,1121523315238174873),(756,104878779373510317423648799),(761,1040455772763898022),(762,9187514500331140169928),(763,106394770402113081544810528),(764,71334297747797115429912608),(781,1824012830304206920),(782,127558181658824),(783,7038605254280348607563309261258778),(785,9335174027362191507637),(794,710606902247952746125117874198),(795,123155906756641),(796,1769933346462318598),(797,2398342459004633096206),(798,9187586561774139834552),(799,1747451636638908488),(800,1837523629186318408),(801,1769969634775760968),(802,37783396411922746716946464),(803,37783396411922746649837600),(804,1135044010798981320),(805,3547451),(806,15089702383366206349318),(809,3481873),(810,4021867635813772754988),(811,103916332564659),(812,3219733),(813,85772108038177),(814,93699720851343193506365462),(815,1139539913911894204),(816,14942425704640249831496),(817,3449113),(818,3514649),(819,1013424278790725789),(820,3772978842397303845547785587269664),(821,3416349),(822,3514653),(823,16711999668),(824,3383583),(828,3514655),(829,3547423),(830,32947139636544433371283490),(831,15053106169082507141192),(832,222108463185998),(833,1004406083547349131),(834,3186983),(835,37783211917454912755327005),(837,136901614051406),(839,9335174020214560358581),(840,7932852140254388469906),(841,1121530462734835865),(842,3187043),(843,37781330205429911982964758),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(852,135797739798606),(853,37783211994024354503131168),(859,3547457),(860,7505368117057443985594019069214804),(861,123709756276889),(862,5111781306087448420074736876699680),(863,1013430327111680160),(864,14351814606019314769930),(865,711649014735487006),(866,7707625169460216035147098670899272),(867,1134993975837728793),(868,139103322169504),(869,135255702593695),(870,1103504516534673574),(871,3383631),(872,3481935),(873,123160268890208),(874,1139547610694795447),(876,129207314784426),(877,188570606698528),(879,29319845736440270485192726),(880,3514711),(882,1035908187906162790),(883,3383643),(884,1139539913442287817),(885,36890539538093969251068308095581241496),(886,3514715),(888,708176664100139236426242064415),(889,129207784661197),(890,702641815480746012),(894,14362771542),(895,1116972981198831736),(897,9150593986729276547159),(898,3579064710499651502097),(900,1010270902270517678032560750642),(903,1932094273827299398),(904,9335052420824926757018),(905,14942272559708702466054),(906,8560329704323319029914),(907,1108007568822165639),(908,11585118278274758623261),(909,68010158004608361229951128),(910,11806208973589243494429),(911,75565981279710536294424733),(912,3416435),(913,6288161063098064325695458599387167),(916,623996740063656299681330946118),(917,963870386419859479),(918,4464634531228745654297),(921,37783396384898949862441016),(922,1950089428668399638),(925,29319808829440772280672285),(926,137455665373399),(928,1445724207983591484),(929,1010265462141132823407404638240),(930,100059182260239),(932,3383667),(934,143617366974359995321851920390),(937,12987070831177367224352),(941,14315123814493904920648),(943,2398328948755641090062),(947,981886975428763675),(952,136904701657254),(954,136354475212833),(955,684627416971264024),(959,1013410532143874201),(964,1139544860908806301),(970,139103993348298),(971,136904970035415),(975,1130530514761466022),(999,85767141957691),(1003,136904701575352),(1007,80273610948672),(1008,32040223802813787805122570),(1010,80273610948686),(1016,1008886590141939808),(1017,3383607),(1019,71334297747781722267123744),(1025,16912908412),(1030,126035128903319903525101618),(1042,9150593984536695742522),(1079,124825907809688310046449686),(1081,1121531562716274869),(1085,846825948315760488369074667608),(1091,579421831705618381182509441056),(1115,2629919),(1116,67706708798869163210842126),(1117,15436316700),(1118,1117015865104793657),(1119,136351992373368),(1120,10551947470165694996502),(1122,238048629948448),(1123,157784281120800),(1124,3449209),(1125,3088705),(1126,37782289539703984942719001),(1127,11843863639892676763670),(1128,26599578134303431016497166),(1129,36574286124867380446691360),(1131,36574286124865180886564896),(1132,621521163840016086052332273864),(1133,29319845736435318991872026),(1135,1697889498870243350),(1137,9261387039519393898649),(1138,4464634531777360625696),(1139,37781108803955435071840278),(1140,1544767111539646486),(1141,129205166981262),(1142,1004403884255551623),(1143,86441553801713007995387935),(1145,1058439931279917086),(1146,4989928379744481791789851662876703),(1147,16926990787607296603275286),(1148,10551947470165694996494),(1150,15033679905),(1153,11437526296992653131814),(1155,75566977385863471569256594),(1156,2629947),(1157,1445688469694595114),(1158,309514328670813196232205615135),(1159,995363693812990016),(1160,139103993397456),(1162,127558852821175),(1163,1121523864993988761),(1166,2398346963154150539278),(1167,1715924790516776992),(1168,1139513522008596634),(1169,137454457438423),(1170,968361891486449817),(1171,968361891486441614),(1172,75264192524140601371189414),(1173,2398346977999168208922),(1175,9297875165764312416380),(1176,26599578080275080573018137),(1178,3514721),(1179,2892097),(1180,1445708812874547232),(1181,1013431976446206112),(1184,4612231004014441136157),(1185,41542878105489426522757532598693240890),(1187,2842939),(1188,2580767),(1189,824242854582894678),(1190,66497856869814173953056908),(1191,1134987379708313724),(1192,6862904954082770862138),(1195,36574286156372784414244886),(1196,36574286084320138514333728),(1197,238048629981216),(1200,968375087236817043),(1201,2810167),(1202,65289927079803932852248712),(1204,3449175),(1205,1292580927314640918),(1207,3383639),(1209,26296202859679909463449626),(1214,9150593984536427307062),(1216,3416445),(1217,1130533814101885094),(1219,139104731513019),(1220,1666400589724663858),(1222,106690950599804599530684447),(1223,12617964804669589348383),(1224,1004406083547447435),(1226,1130540411171651755),(1227,136351656534073),(1231,37783211917457661534396445),(1232,75566055071195379569180874),(1233,9150598470542459920441),(1234,1414163272303042586),(1235,139104731513051),(1236,986406526632845459),(1237,986388934446801043),(1239,3416411),(1240,65289410679054060817121415),(1241,1013430875927601309),(1242,1135044010932404326),(1243,1558296054712688666),(1244,12987052816778924777545),(1245,26599578080260235488075790),(1246,136347495161871),(1247,127005875323022),(1248,15436333086),(1249,1035947767908458579),(1250,15704768542),(1251,1135009371148263485),(1252,37783396389389902958297117),(1253,1130506316646342720),(1255,2398328948755641057294),(1256,136904835317790),(1257,1884224),(1258,15436791894),(1259,134702658117778),(1260,8265123215508995563547),(1261,1121523866068074662),(1262,8486340030308973068315),(1264,9076640358562769608851),(1265,1135030266030686301),(1266,35062206468091818094813210),(1267,3039553),(1268,986375740105891990),(1269,968361341596418201),(1270,75566497802060347382907018),(1271,1711436585998450748),(1272,37783396389389903294038048),(1273,37783211994006760236449824),(1274,37783211921949166198521888),(1275,309520072027714081350872203293),(1278,1126002723596443802),(1280,571983612040409045366091284506),(1284,1884387),(1285,1135043456143368222),(1286,129207784661131),(1288,6789122479188201341062),(1289,135797739929686),(1290,1117021357562339383),(1291,828762947891413043),(1292,14020088509750865256508),(1293,4990044759108075033841701679734806),(1294,292764214429425678),(1295,1396148323836420118),(1296,1116976274834137143),(1297,9076798003243572650119),(1299,4612231004014038630429),(1300,1126029114626760843),(1301,1121532112740901034),(1302,1107989424464371878),(1303,1441275032503779360),(1304,1441218405574565920),(1305,139103993348266),(1306,9529810983),(1308,139103993299125),(1309,819742001720664094),(1310,1126003273486385299),(1312,16712130787),(1313,16577749175),(1315,136905574113496),(1316,8191345281055680061587),(1317,1139548160517701813),(1318,1053944578527420558),(1319,134704537428114),(1320,129757875929289),(1322,9187586561773535674520),(1324,138555109056590),(1326,549693740342265190275968188480),(1331,1013431972485406751),(1333,710652542665923838552079564832),(1334,111830250545357214578073655),(1336,1135044011805515977),(1337,13872496542762007986201),(1338,13872514559909296537625),(1339,12080889886),(1340,129203757637771),(1341,9298280544712330510548),(1342,1013431976446238880),(1344,8043600137796039745593),(1345,2454411749009051610380375347691542),(1346,986406526565720217),(1347,116010692018355),(1348,3579082729848245288992),(1349,1139544861244612796),(1350,170978420654112),(1353,10551929440923711389721),(1354,1107986125795041427),(1356,309504657042854804172140847118),(1357,2028466290842674116885172300431366),(1360,1108015266209218761),(1361,15939103901042480971832),(1362,75566497802060897743159500),(1363,16926990841650492131688462),(1364,103372308143979641864503318),(1365,36574286156377732552261664),(1367,981886435874512986),(1368,74960115953424575723175968),(1369,136905574113464),(1371,9224371956933029609619),(1373,1126034609567867050),(1374,1292586425275514912),(1376,36574286156377732552253472),(1377,10551803340134145040406),(1382,8523395681032286576793),(1383,11806461178467179749408),(1386,16926990841650492131721238),(1387,29319698112917294823981078),(1389,12987052816778052313120),(1390,65289853400927223210492040),(1391,4612172457769041354784),(1392,309517654397557380915957006361),(1393,139104597401788),(1395,26297162157928485549760526),(1396,4612122915974116999197),(1399,74357424408491479600349384),(1403,10551929453568162258970),(1405,41542878105489425341999258353432526870),(1406,1126029114626105387),(1407,9076843046387410714824),(1408,137455665471710),(1409,1058469622188785869),(1411,1916992),(1412,9298167939323516395550),(1413,86749725833375357455835168),(1414,11437373169657520209951),(1415,9224435015574619898060),(1417,1126029664987136075),(1418,614086269754220192650973413528),(1419,1139540462862303419),(1421,136905037242576),(1422,4543789635498434097596882393235481),(1424,1004403884255756423),(1425,8670784919508599136320),(1426,114860719424487787185266717),(1427,1540340479806816278),(1432,12618009843415447429145),(1433,36573216146123571549315086),(1434,157787704016978),(1436,12618117929806504124441),(1437,139104999932083),(1438,137454457438391),(1441,111834936455217594071965746),(1442,931024605758134528723592339478),(1443,1134992874514653248),(1444,1855549571292463129),(1445,1292599617871151129),(1446,1013428124329910414),(1447,309521584107429388863228280864),(1448,37783396371375504717447200),(1450,12618554848789750349846),(1455,9335178537559157080276),(1456,1126003273486254131),(1458,1950076232918024206),(1459,2007219),(1461,1126020315916681355),(1466,9076770979996205572249),(1467,203424885522482),(1469,9187586554076618752146),(1470,11806461196059701379097),(1471,999919524538212491),(1472,1139531116678127770),(1473,1107987775196700807),(1475,127008761372873),(1476,16712024297),(1477,2398346977999235465258),(1479,135255702618299),(1480,15839338695),(1482,134702389682322),(1483,9335178537559089971412),(1486,129208120205527),(1487,135255702618331),(1489,74962477438437426713411718),(1490,1917108),(1492,123159329726664),(1493,1108012517094400166),(1494,8523395679932774531207),(1495,129758144512187),(1496,9224214310052061986962),(1497,139103993274569),(1498,226503757856800),(1499,1126003273486278795),(1500,127005942538390),(1501,74357129089431368774181011),(1505,9076798003243573190857),(1508,619040749994478367959797612682),(1509,619040749994482874312231125196),(1510,1139539912972435657),(1511,14967062708),(1512,137455464046751),(1514,37782916796570231252451357),(1515,9076635854412245549202),(1516,74357461139831894129655943),(1517,1040433780786192519),(1519,1013431976714698841),(1524,1135044011805573321),(1525,2398346977998295793690),(1526,37783396411922746649804832),(1527,11806479192865622130720),(1528,1441220604597854240),(1529,139104597401693),(1530,9335178535359059812533),(1531,1139547609687875765),(1532,85767141728287),(1533,1121524412534538294),(1535,9187482970185811812533),(1536,8228090130622240235674),(1537,138554908508349),(1538,1139547610694869214),(1539,119857371365409),(1540,113648325319781063303430222),(1542,139104731619550),(1543,129208187363533),(1545,616563959642325039907743424544),(1547,1932097572362125344),(1550,10551803340134145040398),(1551,309514329630169990502728065046),(1552,1121523865061097589),(1553,29622040279825436784189454),(1554,139104597401820),(1556,15436562490),(1558,9076847525794896199830),(1559,10551929453568162258958),(1560,138551150141596),(1563,1067482319941329108),(1567,12987052816778589241376),(1569,1670883296013762582),(1570,9150296712871999447073),(1572,1540281106246066198),(1573,1540281106246066246),(1574,37783396371375504784556064),(1575,27506309415020548453507086),(1576,999887088878067851),(1578,999886538786676871),(1579,309512515282083774287235506198),(1581,1117021912754765944),(1582,16926990841650492131713038),(1585,9298140900131283918875),(1587,137455665397943),(1588,1035948325248360595),(1589,8191178615430451503246),(1591,1121523865061097655),(1593,15704965174),(1594,98416425255046),(1596,3579064711051689263136),(1598,1396217593270296598),(1601,9150422813659485626426),(1602,563003285641371677),(1604,1116992773347090489),(1605,129205167079578),(1607,14020088505352482938909),(1608,76473192180282118414958796),(1609,1116992771535577142),(1610,4464548965583463874585),(1613,9150548930945954291766),(1615,1126002723327918234),(1616,15436529718),(1617,1040433231030558870),(1618,1139539913844965591),(1619,1126002723394896011),(1620,55009703857176128644177946),(1621,80273879416966),(1622,12618009843414642122777),(1624,1396148323836420134),(1630,968361341193633816),(1631,63145347823020697107979014712485896223),(1634,5071152112789360977328657788190762),(1636,8523413698179507732623),(1638,229254751731762),(1641,75566055066689030155616402),(1644,1107987775196676231),(1645,6973707030560253272199),(1646,1562817798295224380),(1647,569517102982069618609310728327),(1648,12617969311018801094687),(1650,837756402579128347),(1651,12987070831177165439005),(1652,26296202859679909463449614),(1653,12483723322),(1655,999887088878010503),(1656,999887088878035079),(1659,684613669787197518),(1661,102815814008966),(1662,5071209062262519235058376061378764),(1664,1474624),(1666,99516473819279),(1667,4612231004015582208029),(1670,8191340768108727459987),(1673,1126002723596443818),(1675,74357129084918423297974419),(1677,1013397337601654926),(1678,5801393134317497642352485331558432),(1679,67103352950441143818174599),(1680,5387070839943407607833),(1681,9150566928848098377817),(1682,986380138286637190),(1683,9076631350813624942742),(1684,9150301219222755262584),(1685,1130531065322496166),(1687,968361891486474387),(1688,87420973473808),(1690,118208171556999),(1692,118209782366343),(1694,1058470171877269642),(1696,1013430876934234265),(1699,138546586230800),(1702,129207784521915),(1705,76170628670473784838586524),(1706,9150404801458388541468),(1707,13023964301730452537376),(1708,8670969634721742692491),(1709,37783211921949165929889821),(1711,1117015867252736089),(1712,136351656902713),(1714,1558295504688332826),(1716,1121523313090666662),(1718,4612208495364367941682),(1719,9335178522162370076818),(1720,9076635854963142459558),(1721,14026875014),(1722,1013431975439237273),(1723,3615971714397513334806),(1724,1917158),(1725,842274297670262931),(1726,103371644061157803948630038),(1728,340323245022710026786766466266583658594438),(1731,86871619674145),(1733,138546787393617),(1735,85768417189916),(1737,1121531563521802449),(1738,129207583326388),(1742,8191178615430451536019),(1743,8191178615430451511449),(1744,9076626847212521013386),(1745,1139540460647653546),(1746,56221839838157080735432850),(1747,66497856869815823421874316),(1748,1121523862846480534),(1749,14020088512499241410589),(1751,16644472952),(1753,123155503128600),(1758,86871821639814),(1759,74961333740315296645193758),(1761,85766269313055),(1763,37783396384898396348194841),(1765,1859764),(1768,9150566931049000927325),(1771,15436824666),(1776,9150638961153368858711),(1777,1126002723126591549),(1778,12618117932005862875158),(1779,1013410532143898771),(1780,9224218816401475289258),(1781,100616723685511),(1784,1040454121818611890),(1785,127005942538418),(1787,1035914781552861214),(1788,1040449723772100767),(1789,9076838540038198714502),(1790,4464634533428104454169),(1791,75868729297493650933473439),(1793,136904432885943),(1794,1139513522210095258),(1795,4612231004564197179424),(1796,12080840728),(1798,15704948842),(1800,1474638),(1801,9076626847213997572243),(1804,12765561280206010277919),(1805,1134993975838105615),(1806,3039519),(1808,27808651527885493341773846),(1809,123155906150433),(1810,963853886832238615),(1811,15033860192),(1812,8117486230121018007700),(1813,15704997946),(1814,15704719384),(1815,16644915320),(1816,15705309280),(1818,15705260122),(1819,86446239720617418101612566),(1823,1474576),(1824,15436513382),(1825,11843201539279130247199),(1828,94911671576630870917136428),(1829,968367938397724810),(1830,10604478497),(1831,824242854582894622),(1832,1139548160517415093),(1835,129205166858375),(1838,15033024545),(1839,9076635854963142344851),(1843,86441406191729420733243409),(1844,15705227350),(1845,9187586568371209437337),(1846,12986944727088460570656),(1847,851283146125320246),(1848,106394770402078992993280032),(1849,9224385467731911786650),(1850,1666395639909113906),(1853,12987642803173852905504),(1854,5276061572044207415318),(1855,1139534415279677597),(1857,1134992873239355453),(1858,1135009921911193679),(1861,1950127362490720288),(1862,9187537022178104402101),(1863,12765709898994048819229),(1864,12987052816778924843040),(1865,37781108803955435071840270),(1867,127008761372807),(1868,616568497505045712391198146712),(1869,128653061644312),(1870,1040432681274564761),(1871,103372308143962049745707030),(1875,999899733798363233),(1881,9224435015574149742731),(1882,9076626847211648532614),(1886,123160135082184),(1887,10551893412126692392977),(1890,71331087865690260811218976),(1891,1121524414950457434),(1892,981870485908709403),(1893,217903744039531901117022855194),(1894,137454457381023),(1895,8043744286519219970071),(1896,981871590655615111),(1898,981886983952621703),(1901,122601586933790),(1903,85768417058849),(1905,98966650347535),(1906,851283144514707486),(1908,103916398821404),(1909,1116992768381034553),(1913,123155771932705),(1914,13651032017342168522807),(1915,13651612981694099316791),(1916,9298212975316300472413),(1921,1126029114895097995),(1922,824252750724522122),(1925,1062978719844098218),(1927,1121515066753458342),(1928,8634076146022420242579),(1929,14631207002),(1930,1116976276981882958),(1931,9150422813660022513722),(1932,12987624804168506245152),(1933,1139547609419407541),(1934,1666466558409105458),(1935,1135026959375114318),(1936,9298275989428407902297),(1938,9298275991627162722397),(1939,1134992874514653262),(1940,3579082724898160984081),(1942,9224435015574619898065),(1944,139103993348283),(1945,27506309415035391927640086),(1946,1058470721901519031),(1949,7708172398804647650912582131736605),(1950,11843057410895304146969),(1951,8191075032089131925643),(1956,1139537714217705655),(1957,15436873824),(1958,11585046203638290464813),(1959,1121525514731217079),(1960,9150548933144977547322),(1961,8043618171438351753274),(1967,8634040080387332194393),(1968,8486484144393913065499),(1970,842273747645841542),(1971,8486466127797655748697),(1972,7896012694752607789190),(1973,15975272211790069907487),(1974,16913318012),(1976,126449139048463),(1977,9298167937122211668057),(1978,126458467663951),(1980,8486484127351483146333),(1982,75566387144096309264662698),(1984,10603839521),(1985,36574286124867380379582496),(1988,981834201152364573),(1990,9076748446053338235030),(1991,29319808829440770737152022),(1992,15033630753),(1993,139103456174267),(1995,11807033199947460124704),(1996,554662426383223026768657154184),(1997,549708852911251646710138282073),(1998,8523395679932774555783),(2000,1022419930287661190),(2003,842259452384034894),(2004,126458870366287),(2005,1035914782559707169),(2008,9335169515515353694236),(2012,86871888109601),(2013,8191178614880561479833),(2015,67708036968946073819349142),(2016,16913350780),(2018,7932924208294927843466),(2019,4665484103398464278813431497490446),(2020,8486340029207381065789),(2022,1139537714217672891),(2025,309512515282083774287235506190),(2027,963857191877664907),(2030,1040455772025577638),(2033,37783396384898398025883670),(2034,1053969319686758566),(2035,1121525515335483579),(2037,66497856766229733121884193),(2038,127008761233591),(2043,574471886302310373981977960519),(2046,1878051078231638042),(2048,1121523315976642774),(2050,819738700904136727),(2051,9150422813657874776121),(2052,1139548161323049165),(2054,981886983951990811),(2056,1121523315976618184),(2057,27506087995559712257204238),(2058,619045284351858229449672007850),(2059,136351656296505),(2064,1058472370900525194),(2066,126456051654710),(2067,10604404879),(2068,1116992773749678110),(2071,96718677800160054364004384),(2074,8302025743848535466137),(2076,986375739971518528),(2079,9003069507215249072192),(2080,127005875159091),(2081,1666456668978987090),(2082,1004403334365520010),(2083,8671010161070001668267),(2085,9150296712868308394014),(2087,56826192049474558835769484),(2088,139103657795805),(2091,1040449723772100761),(2093,11807033228536776048672),(2095,7969808679346279465096),(2097,128653330079772)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457617 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x58a1f2c1cd07c9 0x181409841638012 0x69e2ed81a68263 0x2f620e4c1c9096d) (w 0x299c72644b78bc2 0x25ac57b47a391fa 0x12e44fa47a981ca 0xc4c14888068f57)) (q (w 0x105437186b70d3e 0x2ee407780b68f6f 0xb044df821f0a9e 0x207205bc4f10c62) (w 0x67a077c87d131a 0x2dc5dc80730192 0x19ec0778f6d0582 0x13c443685030e02))) (q (q (w 0x13ac44b84f30fa6 0x80c1918b6a816f 0x18c4317829713c2 0x2da077c2c111da) (w 0xf943c882fd086a 0x13c443e8d8b1096 0x225c43684f30fa6 0x7443b740b789d6)) (q (w 0x1f4c2758897016e 0x3afc3b740b789e6 0x8ec5dc41d18192 0x1bdc73d423b844a) (w 0x74c43681d10ce2 0x1f4c7b6823b1096 0x2dc0d9889709e6 0x225a17ec4eb09e2)))) (q (q (q (w 0xac454184eb1b16 0x6cc459889703a6 0x207407284eb016e 0x21f427987d305fa) (w 0x212a05bc84b09e2 0x35a20d9c76f039e 0x133c7b682fd843e 0xc8c15f88028647)) (q (w 0x133e1588b448647 0x153e6c581e718f1 0xaa35dc1ed0d75 0x2cca015c631000a) (w 0x3e43c8876f1c36 0x1f4c45984b7079e 0x13bc01f800510da 0xbfa3dfc4ed0116))) (q (q (w 0x141411790450a16 0x88c0018061049e 0x1f2e01584ef028e 0x94c825850b12b1) (w 0xbe42df84b71c9e 0x1efc3e587bd0fa2 0x22c27780050006 0x7243bd47bf89da)) (q (w 0x3243ab90071906 0x18c400284b71706 0x1eec40f84ed0116 0x24720e4c4ef0f7e) (w 0x1d8403c84b70192 0x1f1442f82f906ea 0x7244458827107a 0x13bc275803f000a))))) (q (q (q (q (w 0x274c17f8f6c8393 0x8bc24e90450a16 0x375c0a3821d049e 0xfc27584ef0006) (w 0x13bc4e081c90056 0x7260e48c290392 0xb0434989d71641 0x33623dfc1c9000a)) (q (w 0x18c24047cb8c62 0x5c47f588270f8a 0x141c128827b1aee 0x3c3c590850f086a) (w 0x8bc7018a2d0d9a 0x3f74290824f0a0a 0x3b5401f8631000a 0x13b404584ef09d6))) (q (q (w 0x3243df81c90056 0x12063e5802f0062 0x18c0e18e371381 0x94413d81711fd6) (w 0x3c3c2878b210a0e 0x1451686cd057e 0x13ac76a803f0c62 0x1c3df81c909de)) (q (w 0x324015824f045e 0xae3e58481005e 0x39a472b82350a69 0xc472b8fe482e3) (w 0x11a415241c98446 0x88c01586310392 0x7248108d790393 0xae00184eb0056)))) (q (q (q (w 0xac0018f351a79 0x2f5c12484568393 0x72410e80050006 0x169467241c98052) (w 0xa9c50b422393ba 0xbea152c31305a6 0xa9417880630dd2 0x19cc33886a30d5a)) (q (w 0x30a44e08223033a 0x9245198f6c88af 0x1ab4152448185f2 0x67433986710d46) (w 0xc3413f8cda854b 0x293c1fd8c250326 0xa940978e7307c2 0x1e8c22b84cb0902))) (q (q (w 0x1c430589c11852 0xc0e48a090de6 0x2f5c2ed85e313a6 0x1401484b7043a) (w 0xe01580730102 0x874234831f000d 0x7243058003046a 0x16b479640038052)) (q (w 0xdb41af80348053 0x72628e8b150327 0x9fe6148adf1ed9 0x108c25082a593a6) (w 0xca458785930326 0xa40e481bf064e 0x178c25b8a090c5a 0x23ac0028bd70bb6)))))) (q (q (q (q (q (w 0xa6015821d0006 0x12dc014804319bd 0x23ac0028bd70bc6 0x2faa014c21d0006) (w 0x64e4e98c290446 0x346c186ce4d00c6 0x12dc1178029097a 0x874127800511d6)) (q (w 0x1414176802b0006 0x23ac00284b71412 0x28e2014c21d0006 0xdac2d842ed8992) (w 0x145c4d085830ada 0x12f435d830c863f 0xf1c1a580350086 0x12dc127822f063e))) (q (q (w 0x2f5c2f185db0c5a 0x14282802905da 0xac10e800311d6 0xa7413d89b0806b) (w 0x10e10e82bd0656 0x123c2c485930549 0x7240f881bf037a 0x15dc26b84cb0086)) (q (w 0x2c0c17680350942 0x18b42ed85e30052 0x141425b8bd71412 0xc475802b000a) (w 0x16146144029843a 0xd601585db0c66 0xd480384091065 0x22c10e877b106a)))) (q (q (q (w 0x3a42c38fdc806b 0x4bc444860b19a6 0x39ca021c0c90336 0x1ecc1e5860b0996) (w 0x72653a8b391a3a 0x31342d28fdd1ecd 0x334c17c87810b0e 0x7243c287910c16)) (q (w 0x66c561812f0086 0x72604580c91182 0x1dcc3e88a750fa5 0x40320e4c08b0392) (w 0x3c3c17f84351afa 0x18cc2828d1d0b0a 0x23240e485db0e2e 0x1ab4358867112de))) (q (q (w 0x8bc0158005062e 0x3e404580350062 0xa406481050216 0x87400188eb049e) (w 0xbe44858bf08393 0x18cc12885851eda 0x8bc01585db053e 0x9446f98458861b)) (q (w 0x1a8402182d10572 0x2fc424386ad0ce2 0xa9c064822f05f2 0x1e4415c88b28087) (w 0xa9c186904b0086 0xac00280350392 0x42c07c8031049e 0xc4758029020a))))) (q (q (q (q (w 0x414285835d043a 0x1412014c02901f2 0xa427390511472 0xb4a001c0030056) (w 0x93a014c2d100a6 0x5c053403580e6 0x1b8408e808d0826 0x2c3434e86650cf2)) (q (w 0x12941f4401781a2 0x13fc28183570026 0x199449a811d0232 0xa4456a804d0d3a) (w 0x4e06881cd18ba 0x10e43582b30f01 0x6da026c4eb0a35 0x3c076814f0022))) (q (q (w 0x236008826480a7 0x234029801119e1 0x6fc72e85a50ed2 0x310a029c46d11fa) (w 0x29e2908ef5079e 0x13e40f280531b65 0x42e6788a5c80a7 0x23f40df808d0022)) (q (w 0x2343ef401188da 0x274c00880f301da 0x23f4236805303ce 0x460f284f91b66) (w 0x39405383b51845 0x251c4db40538a42 0x10f455e408d85aa 0x182c11b8eb2814f)))) (q (q (q (w 0x476080816281e7 0x58e25086291611 0x2ee46b480fd2095 0xa9c4e0821f14ee) (w 0x72627a87bd062e 0xabc81485dd0ee5 0x27043de8317054e 0x1c0435b81c90f72)) (q (w 0xefc3a741c989ea 0x1f040e48501061b 0x72627684f50f8e 0x58c18fc5971389) (w 0x13c431781c91612 0x29da0b1c4f509da 0x12a43c981630612 0x13c43e281c91612))) (q (q (w 0x58e27684f50f8e 0x2b520e4c53f0b6d 0x16947bc40d181a2 0x28e4193cf1f1eda) (w 0x11a4150434b9af2 0x1adc18b82af0076 0x118c27f87810e02 0xd5e3188435083e)) (q (w 0x49c2ff85731af1 0x13c45e7863106ae 0x3cf43c043579072 0xafc16183171016) (w 0x2f3c41c8357054e 0x58c46d816309e2 0x2f3c4fe835686d7 0x1c521abc62f09e2))))))) (q (q (q (q (q (q (w 0x418c5c48d790606 0x2f3c1ab8c9f046a 0x18bc1b5812f026a 0x156a1abc16309e2) (w 0xdae20e83330736 0x18bc0a38e2b024e 0x21b21b6c5670c62 0x18744398c130d1e)) (q (w 0x49c5e7883908be 0x208c2b384f10c62 0xd5c0b1836d11b6 0x20e402b82fe86db) (w 0x4c40a38f6d11b6 0x35e45048c290ade 0x58c278835706da 0x49c2b3836a85ff))) (q (q (w 0x38d442f85a5110a 0xd5e27886310c5e 0x156c2aa839b0a49 0x18bc093841d0666) (w 0x2f3a1b5c5670c62 0xbfc250836b0696 0x3d2a17fc4f106ae 0xbfe27682ff06d6)) (q (w 0x22f2068c2b301a1 0x327c097875f04c6 0x1e1a1a5c83f046a 0xa9c15c88bd20ae) (w 0xd2c41481470ebe 0x2f3c41f876300f2 0x2254430887f1e96 0x13b4278862f1c62)))) (q (q (q (w 0x66a1a5c2ff02c6 0x13c406480fd1616 0xd5e1a582ff02c6 0x1c021b5cca31771) (w 0xd5c2fb8c631d16 0x1b34571836b01fa 0x18c4030821f145a 0xd2c17f816309e2)) (q (w 0x542814357859a 0x194c49a8903010e 0x1acc35a864f0fe6 0x2a9c18b86c10d5a) (w 0x1e41588a1d04ae 0x20f43b0880f077e 0x40340a187eb1112 0xb5a00ac2cd028e))) (q (q (w 0x1d1412b8903146a 0x1a840ce8073137a 0x207216bc6710fe6 0x1dc51c836d8562) (w 0x3bac2b18f290942 0xb5c3568bf1062e 0x20f459188da878f 0x5600a83c71072)) (q (w 0x3db45f882f90e81 0x3a44e98131064e 0x13c400a83571412 0xd2c17f816309ea) (w 0x87c1d1836a802b 0xc5c4cb905a86af 0x51c1ab82d70d5a 0x38d46bc8b071d2e))))) (q (q (q (q (w 0x13c45e780150a4a 0x2ed200ac2ff02c6 0xb5e41c901705ae 0xa9c4df80730ebd) (w 0xe8e10f8d71093a 0x236a068c25701a1 0x28244428131064e 0x242456743c78b4a)) (q (w 0x1b043ad43e1934a 0x19e449a814515b6 0xfa62538801114a 0x3ba43d08fa705d5) (w 0x10765678b0687f7 0xc1427e81c70f5d 0x67a20fc5a30606 0x140431f83af0d82))) (q (q (w 0x115e33c89351cda 0x20d2240c6b5062d 0x12de25084a71472 0xdac35b857d062d) (w 0x109c28080c90e02 0x207c3ab84b7077e 0x208c6148e2b179e 0x3a5c0ef44fd904e)) (q (w 0x8d42929063083e 0x71c3178bcf193e 0x5427e88db025e 0x13c40b182ff0696) (w 0x169427881d903bf 0x30043d645078696 0x4bc28381df179e 0x13f42d288db038e)))) (q (q (q (w 0x58c17f834b002a 0x91c7e241c789e2 0x21b418282e91322 0x11a469c83fb1282) (w 0x5427e862f179e 0x21ac27881630696 0x77e0e3883905fe 0x304340853b1411)) (q (w 0x9ec7cc45078ade 0x327c68982e91f4e 0x60c58b8c088a1f 0x4942af85ab03e6) (w 0x392c2ab82610172 0x143c123823319f6 0x13b427a86310c5e 0x3a5c5c3804110d6))) (q (q (w 0xc144f7886c8173 0x14946bc80b905e2 0x11141e0861b0a0e 0x140478c84350896) (w 0x2604464893509fe 0xc5c35786b10d6a 0x2f3c3ae90171072 0x58c1a5801509fa)) (q (w 0x71c435886309e2 0x3ca205cc1df05fe 0x3c4c3b08c9f025e 0x2e471a885f046a) (w 0xd2c00a84fd0c5e 0x2e6278816305fe 0x4bc1318a810ebd 0x1d8441e8c9f00f2)))))) (q (q (q (q (q (w 0x169444282351e26 0x60e71a885f1112 0x4bc131836d0ebd 0x327c81f8f6d1c36) (w 0x8d403b85731472 0x134a0e3c4a70942 0x35e420f8ef9170e 0x13d45e781c70a4a)) (q (w 0x13f40c180b90942 0x58c17f834b002a 0x71e2d1862f09e2 0x14946bc8e9707f5) (w 0xc1c58b85971676 0x12a40e38f1f0f42 0x13f405c84a10306 0x18bc17f834b002a))) (q (q (w 0x3baa00ac16309e2 0xffc26940b9a08a 0x349c15141638612 0x300441941838c62) (w 0x207a0e3c12f028e 0x3aa0efc83d028e 0x23e4460807d0c72 0x13d447e40eb828a)) (q (w 0x288a00ac01509da 0x312131c0150bbe 0x31600a845309b6 0x6ea151c2410cf9) (w 0x41c04081bf002a 0xbfe13a8526820f 0x6fc00a851d11f9 0x3eac4484307820e)))) (q (q (q (w 0x41c22e88fc8697 0xc1e083850b060e 0x393422e84e10a31 0x6fc00a850b11fa) (w 0xc1e1838369020e 0x93a1b4c1070a15 0xf8c68f436d893a 0x2fc28c84cb09c2)) (q (w 0x3ec0928005002a 0xc1c0df836908ba 0x2fc0638518817f 0x3ec22e905f024a) (w 0x140df801506d2 0x2fe08388fd060e 0x541ee8159092d 0x6fc22e8518818f))) (q (q (w 0x142c47e80150996 0x540db40fb9c9a 0x132c38d8518820f 0x5453e86be824b) (w 0x9d43ef4159837e 0x2fc0ac829506fa 0x5408481251352 0x41e0df810701ee)) (q (w 0x40e437a81db001d 0x2fc083816702aa 0xd9a083c1bf1352 0x49608381bf091a) (w 0x5660df892504e9 0x1e7449281d50535 0x199a0acc1bf02b2 0x249426589b30dd6))))) (q (q (q (q (w 0x41c1eb812502b2 0x3e42083c1bf002a 0x11b407d8107150a 0x34ba07dc0fb020e) (w 0x3cfc05f8405037e 0x3e4407b81bf002a 0x2f0c270410788da 0x49600a82950a32)) (q (w 0x15620acc2ff0535 0x1bc06241d5837e 0x1f7a037c45d02a2 0x1174118806f1a42) (w 0x6fc26e8d2f0a3e 0xbfc118406f817e 0x6fc00a851d08ba 0x31403781d4818b))) (q (q (w 0x27ac0658b4c80df 0x78414d8cbd08ba 0x543ef800f0422 0x31440df8d2f017e) (w 0x1be03781bf002a 0x5d4055809f06c5 0x3dc5a681b700ba 0x6fc00a806f02b2)) (q (w 0x1be08380fb017e 0x2fc0df8d7312c9 0x73c3ef40ab88ba 0x3932007c6c3001e) (w 0x1bc00a850b097a 0x32e00a8ca4818b 0x1be03780c511f9 0xd2a062cc451091)))) (q (q (q (w 0x20fa07dce230b4a 0x1846b041078022 0x2ac28e41598572 0x5422e8e4d001e) (w 0x142c47e80bf037e 0x2ae089850a801f 0x1744092862d120d 0x24119851d14fa)) (q (w 0x39340ad801508ba 0x3c47e80ab0536 0x40a2007c1bf00de 0x3a055c563039e) (w 0xb52007c06f0066 0x378443c40498092 0x10b2037c5df0bae 0x77205fc3dd0202))) (q (q (w 0x4961dc8101926a 0x7741d683af1375 0x18245fa41d5931a 0x8ac2a185648463) (w 0x383411888311962 0xe3c458861b0e1a 0x140c2de85bf06aa 0x24d42f785f10b82)) (q (w 0x1ac435a87f31192 0x44250889d0d5a 0x179c146905a8463 0x105a118c0110462) (w 0xa5611a8c8b193e 0x1e8400b815f16c1 0xabc34b8ae91046 0x73423d862f0fc6)))))))) (q (q (q (q (q (q (q (w 0x217406984eb10c2 0x2e418b4017802a 0x208c35b8ee9176e 0x128430a8adf0e8e) (w 0x18bc607832b0a3e 0x16c42c9803f10da 0x13bc0118f811072 0x2bfa05cc7a103de)) (q (w 0x18c42928d79007a 0x1e020e6c03f002a 0x20e434380b907aa 0xf3c27787c110da) (w 0x5442e84eb10be 0x384401f8a5910d6 0xa0c2fd40b9839a 0x303c05c83110c7a))) (q (q (w 0x2e63188e11039a 0x18c42fd85cd14f5 0x38a42508ade83df 0x20e40fa882300ea) (w 0x1aac42f84f31d1a 0x2184436878103ca 0x7bc21a88730172 0x18c453885b10b26)) (q (w 0x222c642887e83eb 0x16e2141c7a5107a 0xafc6c042d58b4a 0x54318862f050e) (w 0xafc23c825d0bfe 0x26446d042878c62 0xa1c6bd85ff1806 0xafc78d8bff04ba)))) (q (q (q (w 0x5404582190c62 0x169409385b885ff 0x546af84350112 0x22240e386f0860f) (w 0x5404584431526 0x6c41d88aa8838f 0x22244358969079e 0x71c22180d30cea)) (q (w 0x22c1298f5109d6 0x71e18384ef002a 0x3247eb8c750755 0xbe43c58a01043e) (w 0x1e043be81470b4a 0xac0e387850f22 0x3d44275803f0c62 0x13bc00a808b04a6))) (q (q (w 0xec43d441c7860e 0x21ac1e781470362 0x3874536434b9112 0x110c3c2879111de) (w 0x71c64d872b0696 0x13ac7a8808b04a6 0x5418384ef007e 0xd5c11a8f7c838f)) (q (w 0x18bc73489d506c7 0x3a21b4c25d002a 0x9743178e2f06c6 0x1e2c1b18f5e86fb) (w 0x110c3c085a50b46 0xac12e836906fa 0xd8e18380150c5e 0x316c054812b1f41))))) (q (q (q (q (w 0xf3c46687b10182 0x22244598e2f01d2 0x2a600a82190886 0x30418e85211669) (w 0xf3c2df85a31ebe 0x1e3c3c287910f02 0x326c10c82530152 0x13bc01f81c706c6)) (q (w 0x2a600a830709d6 0x2a605484c3060d 0xc1c21a82ff0985 0xbe447a412b8152) (w 0x87c4228c29038f 0xfc31885a5136a 0x208c0e3883885ff 0xfc31882ff10da))) (q (q (w 0x217c3eb8f74838f 0x7bc15f8f0f038e 0x38aa0e3c03f09d6 0x2a4a17fc1471b2a) (w 0xf3c06982ff0712 0x71e0e384c285ff 0x27443e081ef0751 0xa1a1b1c4ef007e)) (q (w 0x2f3c18384ef086a 0x13ac21a8363038e 0x30a20e3c0a9060e 0x3ff2143c1470ace) (w 0x2a4c3d486730762 0x2fec76383cf050e 0x151411e42878b4a 0xf3c12b88670f52)))) (q (q (q (w 0x217c411880b0ace 0x2e242b78287201a 0x5ea11ec4eb09de 0x8f405c81ef05fe) (w 0x19ba11ec03f09d6 0xa1e4e889c103de 0x18bc11a85732029 0xbfe0f78b890c62)) (q (w 0x3742b382c50c01 0xa1c11e82ff0c62 0x4ac0e384eb09de 0x10d4183803f0152) (w 0x1694093878a81bb 0x10d405480dd0f02 0x2a618384ef0a16 0x376549812f18b5))) (q (q (w 0x13da00dc01b107d 0x3df41a6412b802a 0x87c0b8823508d2 0x18bc0458e6913aa) (w 0x3a20e3c0150c62 0x94478e423d80b6 0x63c3d889210f12 0x3e3c0fb812f0942)) (q (w 0x19ec54987210dbe 0x1f4437186dd01a6 0x2254444823d10f6 0x7de05481c7002a) (w 0xc9c7b682f91929 0x35e461489d30262 0x7dc095805b1412 0x34f42348184858b)))))) (q (q (q (q (q (w 0x4ac02d8a091af2 0x1b6c2084185858a 0x20fc1e780d30572 0x61443f86d30f8e) (w 0x61605481c703ee 0x212443583e50fa1 0x35e419a8fec83ef 0x25bc2cb84130a4a)) (q (w 0xb1615c8b490fee 0xbc431384d500e9 0x1c042de86b716fa 0xb141dc81dd11ae) (w 0x208a03ac2b90c5e 0x313417c87bb07ca 0xae42798075016e 0x122423482ea80eb))) (q (q (w 0x1adc5be82f10c4e 0x77446b87010b7a 0xae431782c50772 0x1d627981f700ea) (w 0x1d40eec409016d 0x1d627981f70572 0x34c4e0836b14ed 0x61427980750192)) (q (w 0x3fda03ac0a9038e 0x1ce420985f10abe 0xae410f88c50dc6 0x22544308f4b01a6) (w 0x13cc1ae80750f8e 0x1d605481c7030a 0x24841288d610025 0x2bdc460812f1066)))) (q (q (q (w 0x1b7c33d87b1031e 0x1f4406c86e30e76 0x1ff440d823d10f6 0x86405488891142) (w 0x2d22009c01500ea 0x77c14c418592de 0x23a462441c7907a 0x7662d281d883ef)) (q (w 0x328409882b30a12 0x4ac02d8a091af2 0x4e03a80a90026 0x21bc11ec6ad145d) (w 0x20446fe872b0566 0x4c43f86d3112a 0x5403a82190152 0x1f440ea886a8027))) (q (q (w 0x1d46b042c59036 0x1fdc09286b485ff 0x32b2092c5971462 0x35e20c2c335030a) (w 0x49429281851436 0xbc400b41858c62 0x202c0c280b7189a 0x13cc162872b07ca)) (q (w 0x5403a82190026 0x20e20c2c2ff0152 0x2a40c2880703aa 0x61600a80750432) (w 0x287c1d681010d39 0x4940ee41019262 0x6143dc89c50f7a 0x86405482c505fe))))) (q (q (q (q (w 0x1d400a801309e6 0x95c1da8aa6824b 0x19c411e41859262 0xacc0c28829063a) (w 0x22544088e3110c2 0x13cc39581250f8e 0x2a403a82190026 0x1b4c31b4013802a)) (q (w 0x1d4a009c01303ca 0xda426140759aae 0x5410c802b0116 0x230406e8832824b) (w 0x1f4437180d30cf6 0x1ef206ec88910f6 0xd746b041c7838e 0x20746e3879883bb))) (q (q (w 0x8f6198880f0f72 0x222a0eec2b903b9 0x1b8c39c8c4914ea 0xbe47f18826858b) (w 0x71e0e383131a3a 0xb1435b831706b9 0x49406e803f03ba 0x2a400984eb09de)) (q (w 0x412c20442ff802a 0xbfc06987d30f7a 0x13ac00a80dd047a 0x4c09284ef007e) (w 0xc743de423d8152 0xacc06c81c7062e 0xacc16286b70cf6 0xfc275801501ba)))) (q (q (q (w 0x49411e80d909de 0x31206ec0a90026 0x3f8a062c01309de 0x410c7f641c783ba) (w 0x77639783350e92 0x34c53a87330f9a 0x1b1c0e380c9022a 0x13a42e483cf0b4a)) (q (w 0x12ec277803f0152 0x31400984eb002a 0x13a40e386c6822b 0x31425d803f09d6) (w 0x13bc00a81150e56 0x3f02062c0dd0026 0x3767178e35038e 0x13ac06e80d31389))) (q (q (w 0x31409284ef007e 0x37cc64440138026 0x26242f78251054e 0x1b744b787210e5e) (w 0x1e2c1e78c490b7e 0x3163c2878f0b4a 0xa9c39981dd0bdd 0x16942df878b1772)) (q (w 0x1e0c3c780a9079e 0x1cac0098791002a 0x1e443c080c50192 0x2a43c2812b007e) (w 0x4c3be80150f06 0x18d475f874a818b 0x1e1c00a87830152 0x140a06ec013003e))))))) (q (q (q (q (q (q (w 0x18d44c6819f075e 0x25a42678410822b 0x1dca0e3c8c90d36 0x4c275878101ba) (w 0x376009877d018a 0x3243b98bb904bd 0x54275801f0e56 0xb2a0eec0130f02)) (q (w 0x18bc2cb81dd1ca2 0x374009877d018a 0x97c1538bb883bb 0x2a42df88e5002a) (w 0x2dc009801f0f1e 0x374064872b03ba 0x1dcc06284eb0f02 0x316009877d002a))) (q (q (w 0x1e042d2805b0f15 0x31600980c501bb 0x1fdc35a83b9182d 0x31474d41dd9462) (w 0x4e00987810026 0x172c24489fd1d31 0x54318862f17ee 0x37ca062c4eb0026)) (q (w 0x4aa11ec36b1ed2 0x3ccc6eb412b832e 0x2f3c15f823d1852 0x4c054812b0056) (w 0x5404580d3032e 0xb165d9865e847b 0x207c35b82af062d 0x312479986e3100a)))) (q (q (q (w 0x2a3450f42ff81a6 0x20f44078827055e 0xa4a17fc0d305fe 0x8f417f4307842e) (w 0x8f605480150116 0x11a400a81a71be5 0x3f5c15041a78026 0x35e45e782bf1a7a)) (q (w 0x18c423481a71412 0x8f40cb8013002a 0x15cc6898ab2834f 0x73217fc62f046a) (w 0xbfe17f835d9712 0x5ec62780730a09 0x86411e80a905fe 0x4c0958015034e))) (q (q (w 0xbfc50480c085ff 0x4c0d3812b06ba 0xbf4009412b847a 0x5e00b8838834f) (w 0x75441f81f91051 0xb1401d80b7002e 0x18c42b3887314aa 0x4ac27580130152)) (q (w 0x5e00a808b01a6 0x5c52a85252001 0x4c31881a70ace 0x5e009866f002a) (w 0x542b382e10345 0x31600980c503ab 0x4a0fcc8c70639 0x4ac00b80c50cde))))) (q (q (q (q (w 0x10041fe815c802f 0x28b2062c01317fe 0x14a43d080c5048e 0xbe40cb8631045e) (w 0x2824379857f016e 0x13ac7a583e51af2 0x5c4e9801513aa 0x9ac0be80130256)) (q (w 0x2824379862f0ad6 0x4c09580171af2 0x17340fa8474818b 0x7bc2fe85bd0512) (w 0x15fc31882bf018a 0x35e40098a090de6 0x27542758f4b07ca 0x4ac00b89d3002a))) (q (q (w 0x30a404a880b1c22 0x2824379857f016e 0x3d2c1f28d790026 0x274c00a89d509d6) (w 0x3532062c12b002e 0x35e406282950922 0x4ac31780171412 0x1cac1578100802f)) (q (w 0xbf43e387bb0f72 0x11ac0f783f303aa 0x4c05489c513a2 0x16c3e080150f86) (w 0x16c3de805b14ee 0x106c44240c5802e 0xb3c18a412b8b4a 0x151402a85bb0e9a)))) (q (q (q (w 0x26dc59880cf01ae 0xf3c6248c4b0842 0x4ac3f18edb10ce 0x1b9c3a4898104e6) (w 0x1bdc37c86b712de 0xc9c7b684ff0e02 0x13bc27986d30262 0x27044ea8d7913a6)) (q (w 0x31450480170152 0x16c31b4017802a 0x27441f94055802e 0xd74277803f050e) (w 0x154277850a818b 0x72c4e94055802e 0x7947a584ef1382 0x1caa00bc01700aa))) (q (q (w 0x4c00a80c91b52 0x4540d3877880ab 0x4c054856700aa 0x1dcc00a87830efa) (w 0x15600b878101ba 0x1e1c02a80171c11 0x5c22c80171b66 0x2a61f9812680ab)) (q (w 0x168c3c680130ace 0x1543c085a50f16 0x8841014013802e 0x316c475816b02da) (w 0xc743a24017917e 0x13043444055833e 0x35e18687c0819f 0x32431a8ebf0ead)))))) (q (q (q (q (q (w 0x20944118ceb06d6 0x37603080150116 0x540b883690df9 0x9c21e801682bb) (w 0x37c20b8c15d002f 0x5f6009825d057a 0x16c31a8ee3033d 0x5740b880611c22)) (q (w 0x5427b80dd02fa 0x3242e7415d80b6 0x37600980dd02ba 0x93c05b807300a1) (w 0x28b4064823715c6 0x4c1b590450d9a 0x14946e58631043e 0x18c41668b83069a))) (q (q (w 0x14610f8013002a 0x8d466484691ef9 0x374718882911d6 0x18bc030821f00a2) (w 0x37602d801509ee 0x2ec20aec12f1951 0x5740b8c419204e 0x576405862f046a)) (q (w 0x130410782f50629 0x19ec2ba819f01c6 0x5040a187010d6e 0x1d541df87050a06) (w 0x202c3ea88130e8a 0x154400a821904da 0x31cc403815d100a 0x16c40d881112fa)))) (q (q (q (w 0x207a071c01501ba 0x3944128823022a 0x71c358831682bb 0x39408a886b202e) (w 0x69e00a819f8432 0x30fc4b483ad0825 0x2c1c02a898d0cea 0x5c0d388491072)) (q (w 0x38c072805b09ee 0x5e00a80dd0432 0x120c0d3cbf1016d 0x109c33884a10d5a) (w 0x3944de876d185e 0x10f4424843d10d6 0x5c0ae805b09ee 0x38c00a80dd0432))) (q (q (w 0x263421d8c3e802f 0x67c424883903ab 0x86407180e5002e 0x15200bc01501ba) (w 0x15600a8219118e 0x1fcc0f2c6ad1461 0x38c402a8829143e 0x5c44a883f117a)) (q (w 0x37410c80e301ca 0xbf46b84017802a 0x18c4160821f052e 0x10d409340558026) (w 0x207c072836f01bb 0x5410c88051046 0x1e841e5871e81c7 0x25a437b8ce70822))))) (q (q (q (q (w 0xdec33a8671016e 0x18bc18e859b074e 0x7d6292901083df 0xec08a83df03de) (w 0x4c093843508e2 0x49a0f7c0150432 0x8d436c420f8076 0x49c0f78b0707be)) (q (w 0x864071820f01ca 0x156009801500aa 0x5427b805100c1 0xefc3ac405180b6) (w 0x39408a898d0a06 0x1540b780dd041e 0x69405b40e3802a 0x169c708875d1496))) (q (q (w 0x218c29d862f0b32 0x37400983df0ade 0x10dc3d0847106ee 0x49c0b780e504ae) (w 0x4c02d801509ee 0x202c093847103ea 0x15402880e31072 0x16c00a84f70026)) (q (w 0x95c0e14051802e 0x2dc4088c2f05f2 0x148c49480791052 0x8bc11a849d1496) (w 0x1b642cc855b0ec6 0x11c41ef861d0736 0x21847188567024e 0x5c0288871107e)))) (q (q (q (w 0x13dc00986310c5e 0x29da00bc05b002a 0x2fcc505405182fa 0x24d42f78e910b7a) (w 0xc5c35886b51192 0x10f43de80512052 0x16c00a87c30fa2 0x2dc17c8d6c80a3)) (q (w 0x2b8c2c982511416 0x1b3451680f31be6 0x29dc2909045057a 0x18c410f8b83069a) (w 0x16c3dd80150026 0x10f418f81dc80ab 0x2da071c0150f86 0x1ee40718a0b169e))) (q (q (w 0x1443dd80552052 0x27143de87d1087a 0x14600a805b0f86 0x23cc35b8a39034d) (w 0x187436c870114ee 0x10d423883df0a06 0x14406b89d1024e 0x5c3de89c50f8e)) (q (w 0x16c009801509ee 0x22c4a585ce802f 0xcf2028c013002a 0x71c74f4055826a) (w 0x25a45aa80b792d2 0x38e51c8a7681af 0x5e00b805b11f9 0x14600a80510431))))))))) (q (q (q (q (q (q (q (q (w 0x173c6f5808311d5 0x4114675823502a6 0x5c202dca0d0026 0x18bc11a8d4d0922) (w 0x65c5048c29026b 0x54e504819700b6 0x20c00990450a09 0x283400986311706)) (q (w 0x10f40cf8ca082df 0xb340b789d301d2 0x13dc506805102a6 0x5c5048015032e) (w 0x16e02d813480a3 0x14600b80511e95 0x4d20a9c56b0641 0x3be504801301de))) (q (q (w 0x4d640b8e670ed1 0x18042ff81531c81 0x16947e382a707be 0x5400986311ee2) (w 0xc847084153832e 0x15fc1ef85ff17d2 0x5c600986310d16 0x1bcc077816f02a6)) (q (w 0x540cb84f700a2 0xa92028c0171412 0x6d42c981e913c6 0x1fc11b8a290b16) (w 0x5427b80130c5e 0x365454a81830406 0x282427b813101ea 0x18c45c18015002e)))) (q (q (q (w 0x13cc0b740ef8026 0x3be00b8a0901de 0x76443590170a11 0x5427b854d0262) (w 0x3d2c00b8a0901de 0x13cc4e040ef802e 0x14400b80ef02a7 0x1f9411b839e81df)) (q (w 0x3ea20b7c62f02e2 0xe7421a816f0256 0xa846ca847304fa 0xb045c180f50646) (w 0x13dc04580130c62 0x4ae5048131002a 0xf3c2cc8b130841 0x76442f81711e3e))) (q (q (w 0x22c50481310c5e 0x4ac2a68f4b002a 0x3bc00a801709ee 0x14600b805102a6) (w 0x13dc06080f50b9d 0x16a077c013002a 0x14407784f3059a 0x3cca028c0171412)) (q (w 0x5c6bc405b81ca 0x5c7a5801100a2 0x11a45148c8a802f 0x146275862f1a7a) (w 0x3be15383872051 0x222c40e88ef1069 0x1e62095c81d063a 0x54e198880f1d1e))))) (q (q (q (q (w 0x5be237832f0a3d 0x19ca092c125002d 0x7442908251199a 0xaf41b58357053e) (w 0x4c318802b043e 0x5c01f886d1006 0x4bc7428c9e82e3 0x10541d88d650452)) (q (w 0x19cc33a89af12d2 0x5c440e812b01ca 0xfc317886d1006 0x4941e7801709d6) (w 0x1cc5b287268257 0x8dc12889bf0b76 0x411429080c9053e 0x4b41a68183057a))) (q (q (w 0x4c00a8631043e 0x4941e780170056 0x3744072805482e3 0x263a0bec81b0f62) (w 0x1bb40e08153076a 0x1c9c392867b0dc2 0xf3c0be85bf0b6a 0xec40978ffc82a7)) (q (w 0x3afc5738c5b0ce6 0xf3c3b689bd1066 0xed420a418381ca 0x1c9433d86e1185e) (w 0x16fc2da81a58e4e 0xcc407280530306 0x5c275852102a6 0x5c40958125079e)))) (q (q (q (w 0x10e402d87988307 0x16e25684af1ea6 0x1c1c02d8cdd136d 0x284031852b042a) (w 0x16e1e7817d02a6 0x54e072834b1065 0x1d5a0bec0e50349 0x207c2be81a5880e)) (q (w 0x3940a9817d14da 0x60c060805b0662 0xf3c00b84eb007e 0x4ac2b7853b024a) (w 0x11bc093412b82e2 0x4ae00b80130256 0x10d474184d92069 0x17e40d78ab1186e))) (q (q (w 0x39480b8a5910d6 0x2e4405855f0ace 0x8c009812b1072 0x4941e78017007e) (w 0xac6fd40b982e2 0x17e2015c0150c62 0xac63982b10b56 0x2c1c71781cd0b7e)) (q (w 0x2e4292835d1f82 0x2e600b803f0046 0xbe46ca82bd11e9 0x4c31880511852) (w 0x274c01f8f6d1412 0x5c05c84eb1af2 0x4ae198879880a3 0x54e17c8d0707c2)))))) (q (q (q (q (q (w 0x16f434389e50255 0x3a46ca82c31cd6 0x30a40a382f902a6 0x3db44e980510182) (w 0xf3c05c8a091af2 0xfc27580130c62 0x2fc2028c125002e 0x209c2db80b993ce)) (q (w 0x222434182510b7e 0x41146f98a2d0a42 0x2abc10f802b05fa 0x222c41e80130c62) (w 0x1694442817b007e 0x4ae00b84eb10be 0x5c634b81f9104d 0xa9c15883871111))) (q (q (w 0x4ac4078ecf02e2 0x217c44585a5110a 0x54028883d1c6a 0x5c01f84eb0026) (w 0xfc0d94015824a 0x136426e818a80a3 0x370c0c6817700b2 0x8dc341827b137e)) (q (w 0x2a548228a2d1be6 0x4c3188dcb057a 0x87c277803f09d6 0x5c00a80610056) (w 0x4ac292802a8257 0x16947c0412b802e 0x4ac4e981cf0ed2 0x4ae00a801709de)))) (q (q (q (w 0xba439382511ed5 0x1db46a383030b6a 0x1d5c11a8dc30156 0xd44277852100a6) (w 0x5bc09283cf0256 0x4c011803f037e 0x73c00b862f025a 0x351c4f240ab802a)) (q (w 0x1d5c0a382f90eda 0x8c0df816f039e 0x4ac1a880510026 0x5c01f8125002a) (w 0x5c27580ab0182 0xed40d040ab8256 0x1b8464f8415025e 0x1c9c39282350cf6))) (q (q (w 0x148402985b5103e 0x4ac1a880e50c5e 0x5c609283cf002a 0x40c2f48afd1ac9) (w 0x5c4060881f03be 0x2ac3ee88490b7e 0x14ec0958351024a 0x6fc0b780510ade)) (q (w 0x4c011803f002a 0x5c275862f025a 0x5400b84ef1f02 0x25bc593855c80a3) (w 0x17b44ab872f042e 0x7342df82b10abe 0xd747e08b071c5e 0xfc31880510a4a))))) (q (q (q (q (w 0x4ac1a880e5002e 0x14609283cf002a 0x3a434d8c7d1cd5 0x26942de85bf0d4a) (w 0x30a40a382f913ca 0x35e47b689d30182 0x4c31880511412 0x39400b803f09d6)) (q (w 0x49400a812b06a2 0x13bc2758015180e 0x3a2c3dd4015802e 0x28b42da86830e4e) (w 0x4114015821f0a42 0x1f4c3de80130c62 0x282c09287c5079e 0x13ac096803f018a))) (q (q (w 0x5c27780151382 0x1eec4798de28057 0x2624536861704a2 0x1ab435787491302) (w 0x3bc2fc8593062e 0x4c317802b0f72 0x27143de89c10046 0x4943e283cf0fa6)) (q (w 0x13ac0628a0b0fa2 0x5c2778015007e 0x6b402c904e8057 0x28b41278df31c9a) (w 0x87c15e836b046e 0x6fc0098631208a 0x1b8421a840a80a3 0x5240a5851f045a)))) (q (q (q (w 0x128425684ab0e4a 0xbe40ca8a6d13ca 0x93c010812280b3 0x2f47d082211cae) (w 0x3ee40608213193e 0xd4402c87bb11e6 0x4b401581bf00a2 0x1f4c06287d11416)) (q (w 0x1ef44e287c50f82 0x544e087c90f6a 0x8c01f84ef024a 0x4c317801709d6) (w 0x561608e9c8027 0x1db200bc1f31421 0x8e41987d11532 0xae1df80a71d7d))) (q (q (w 0xfe10f836b06d9 0x2692028ca4b1b95 0x212440d88b305f2 0x29e25e842e80b3) (w 0x17b2055c0c91401 0x2ac71b40c184d2 0x409c5eb40a18142 0x3be06480c5807e)) (q (w 0x17840cb8757084e 0x303441a84a7043e 0x4c2f088291062 0x16ec07e90408207) (w 0x1134045847d0f1a 0xe1403c802b076e 0x1b443398721077e 0x18fc34a82150cee))))))) (q (q (q (q (q (q (w 0x230433886f715b6 0x236c252889d0946 0xae2d1853b028e 0x324092cf8d1f35) (w 0xcd43b583850056 0x14947188e2f1fba 0x40c10f85e1181a 0x236a015c0130b46)) (q (w 0x492095c895031e 0xe147b9812581fa 0x4ac44b876f0bee 0x127a096c013028e) (w 0x1a8c62b810d054e 0x4b40a4c8c10ce6 0x178446086710dee 0x40c015821f00c2))) (q (q (w 0xa9c3af402b8b46 0x32401f8bb900e6 0x40c0a380610056 0x3be446d402b8b46) (w 0x111422b41039c62 0x24d427f89b9028a 0x1ab435a84b70ce2 0x1f644158a3119d6)) (q (w 0x20cc40285a31062 0x36ba096c829103e 0x225471788db00ee 0x236c250805080ef) (w 0x58a028c5970c0a 0x372c04587a7159a 0x34402982f70f0e 0x4c4028881107c2)))) (q (q (q (w 0x14600981470c0a 0x1b041e5807b2025 0x1bc54d875b085a 0x38404584350896) (w 0x25cc11880c901b6 0x95c15884a315aa 0x1fe444e8c7311b6 0x51c2d180511c62)) (q (w 0x128452540518026 0x236c30285971a02 0x1dc028883f160e 0x146015812d028e) (w 0xac456a83e90901 0x236c253881d04ae 0xbe41f04053828e 0x14c44b881100df))) (q (q (w 0x129c46d4053828e 0x14c41f884b00ef 0x4b40a380510256 0x4c0cb87a30056) (w 0x87c2f080ee8057 0x1d5c3388ebe80a3 0x1440d240538d5a 0x1e6a028c197200e)) (q (w 0x20d402884bd1282 0x4c419883109ce 0x1ee060831880a3 0x37cc6b88e130089) (w 0x1ea022c21f0bc2 0x18aa03dc8c50e72 0xdac1a682f10ba6 0x1ec0648cd91402))))) (q (q (q (q (w 0x157c1378045054e 0x38bc48a8bab1306 0x87c31984e70a4a 0x522022c0130bc2) (w 0x1ee0a382f90156 0x94425e806305a5 0xa9c15c8df30f22 0x1d7c33986a30026)) (q (w 0x1ec4598e1b11f2 0x1840288147008a 0x11601585a3032e 0x14651c85130a71) (w 0x4c48048dcb0682 0x10bc0d240ab8c0a 0x2722060c013097a 0x20d4060879b1ea6))) (q (q (w 0x20c4402857d0156 0xac2d1881f1066 0x2ac71740c1808a 0x221c25e878c81b7) (w 0x2ac6398a1501a2 0x36e00985a301b6 0x23e46e883b30909 0x1e3c33c86ed097a)) (q (w 0x22cc02c80950d4e 0x4c0a388491036 0x1d1c33d80ea81df 0x16c0a98dab07a6) (w 0xcc43ea881d0f32 0x51c2d182b90562 0x1e6400c8fd280b7 0xf8418987d5103a)))) (q (q (q (w 0x2b5200cc14700c6 0x641988257014e 0x3bc0a385a300b6 0x12f43ce40198026) (w 0x212c068825b0efa 0x36c0778019100e 0x14ec02280c1028e 0x65c3d180130056)) (q (w 0x57404540198026 0x168c081402b9052 0x348c15c8c4c808b 0x247202dc8890f0a) (w 0x81c0648237006a 0x2e0c6f98bb91cbe 0xd610f85e1155e 0x260425f81790141))) (q (q (w 0x1abc22784490ce2 0xae45f789590d5a 0xbe401a878500b6 0x1784606888b0b7e) (w 0x4c44488271102 0x1e940c38162806b 0x5cc0648ecf042e 0x1fcc3508a1f1962)) (q (w 0x18145188dcb0d5a 0x203c15882570262 0x19fc25f405b8026 0xfb44c087670c9a) (w 0x1abc07083e106b2 0xbe4560895913ea 0x222c2df902f0d2e 0xd440782b100b6)))))) (q (q (q (q (q (w 0x222441388810fd6 0xd641e8e3506ea 0x4c27340198032 0x202c817886c80b7) (w 0x28641c882310d6 0x4c43581251e29 0xe8c07e836a814f 0x178447c8b4b0f02)) (q (w 0x2d2c3c040c19046 0xfc06480fd1182 0x21ac41180c100e6 0x14346f58cd8807f) (w 0x87c59e803f069a 0x20e42f0805b0a4a 0x4c00c8197201a 0x16e0098c0c807f))) (q (q (w 0x65c411900d05ad 0x202a01fc03f0032 0x21b417c807b07c2 0x20e4411900d10d6) (w 0xfe00c803f032e 0x157c5f888cb0bd5 0x1d1a03dc5bf0b62 0x1ec2c986171d16)) (q (w 0xd203dc5bf05f2 0x12f45fc4035807e 0x4c0cb85c91c46 0x6601a8019007f) (w 0x31201ac0131679 0x11fa060c21f0bc2 0x12d428040c58026 0x2e045af40d18776)))) (q (q (q (w 0x2b6c326867e81b7 0x14043a887650336 0x1f403c8671126a 0x247435686b5075e) (w 0x62075c2f917e2 0x128428040c5818a 0x1ad467589351472 0xdc44a140ef9462)) (q (w 0x24d419a8501076e 0x1ad45d684310d9e 0x273c18b80c90d5a 0xac21a80130bbe) (w 0x6441a85bf11ae 0x1e42be88051066 0x3bc4148823077e 0x20144148757077e))) (q (q (w 0x6430588231066 0x3ec451c402b818a 0x1db44de8daf0c76 0x363c49c8a3081df) (w 0x18a425084d50f32 0x165c30582f105ee 0x29440b18e3e8207 0x4961dc83bf1b1e)) (q (w 0x30fc25080db0115 0x307409781250a02 0x66414840db833a 0x1d1412b82b107c2) (w 0x4ae07084c0824b 0x50c3f186811016 0x24740ce80db0122 0x19c43f98935024a))))) (q (q (q (q (w 0x40c18a86ad0d6a 0x165c305856f0a76 0x135451c40db81de 0x1d8c71380791172) (w 0x3140cb80db10c2 0x1b206dc0190056 0x2140688651047e 0x194c49a86c105a2)) (q (w 0x1acc35a81430d42 0x2fc4011891d0d5a 0x95c1df863b05f2 0x206c3b689bd1166) (w 0x1402011c1970ffa 0x24d43208085072e 0x112c222864d0ca6 0x153c07086b30d6a))) (q (q (w 0xac43af89cf062e 0x2004452876f1b16 0x1c1c35c406d903a 0x186c10586d70b66) (w 0x14bc32a83250c82 0x34456d81430962 0x24d40ce89ef0c2e 0x1ad433887491302)) (q (w 0x16fc5f886ad0d5e 0x3aa036c06d05f2 0x1d1470d806f0332 0x8e0cb802300da) (w 0x1a8401481410255 0x1bc34b82f90d02 0x405c43686ad04ae 0x1f8c43580a11016)))) (q (q (q (w 0x6423d853b0046 0x36c01580c50ade 0xd644c084be8047 0x27d456086af07da) (w 0x95c8178e93189a 0x22f403c82f90b7e 0x21843b188971022 0x36c011888d112a)) (q (w 0x31400c847b0056 0xef419c83b68047 0x1c1c260866100fa 0xf2c1b885bb042a) (w 0x15bc25084990936 0x1952015c0130c16 0x14041f78241077a 0xac544861915be))) (q (q (w 0x260449a82d101a2 0x50435086cf0e92 0x1abc35a812f0286 0x15bc5f8892b0d5a) (w 0x19fa015c2f904ae 0x384225852d09f6 0x27d40a1814103fa 0x243434b8c4d1582)) (q (w 0x1b617c85bf00de 0x21ac21e80a70115 0x1f600989a680f3 0x1972042c0e50d2d) (w 0x32410b87270d3e 0x1484218855b0b6e 0x15a42308b870686 0x16fc023879d06ee)))))))) (q (q (q (q (w 0x21043ee807d1096 0x177c40f880704ae 0xd143ef40a78026 0x1e741178d590db2) (w 0x212c2df8047198a 0x2adc24a83d7172e 0x6430585df014e 0x95c42488410fba)) (q (w 0x11e009881f100e 0x2bec0978ecb15ad 0x11c045843d01ca 0x65c03088070036) (w 0x20fc42480190c16 0x11e00980231072 0xb6c21683dd0fbd 0x4c2ef8271029a))) (q (q (w 0x10f407281d4814f 0x201c00d80a70116 0x11c1bd837f00c2 0x20fc4248019032e) (w 0x6200dc0231072 0x26f47494023973a 0x132c26487b11166 0x1ecc09983e0808f)) (q (w 0x26044f78835103a 0x132403183150d5e 0x36ba053c4a10996 0x12f43d840d19472) (w 0x22cc04a88e70f1e 0x39412b804701a2 0x4c04588331036 0x3940298a30808f)))) (q (w 0x11c0458823100a 0x6400d80c5173a 0x39cc0c0830a80a7 0x309451c862907f2) (w 0x182c1fa8597172e 0x355404287b281a3 0x858f32 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8486502173637977514081),(1,129207717257351),(3,1474695),(5,1474699),(6,1474707),(7,1761313),(8,794657),(9,223),(10,1121523313090486425),(11,554652754017426409053639311494),(12,1117019715812147231),(13,74962071826276324028448799),(15,123155503390753),(17,9150643533480392605727),(19,1117021365481447511),(20,1414163272303001611),(21,21468247400055008860247253162209775131864961646623),(22,1040455773099319455),(25,14429937823),(26,16779108535),(27,76170849999845027173818400),(28,37782326473739374294351901),(29,14564114486),(30,1135035764461805769),(31,5234761759),(33,1116976275706552375),(34,5111746643766495593509730210013210),(35,337599158622031580902661359752435198066719),(36,517281375679174862666744349348436142931985),(37,127007955837087),(38,1013430877135962272),(39,113648177610738079072419930),(40,1139539913442263221),(41,614089292400684443136503840799),(42,27808651527870649867673622),(43,2535563671553438754935985439768602),(44,94909975115754311028006938),(45,16980558059),(47,1126029114626662539),(48,15503646784),(49,138550948626493),(50,69823804979427492749647927),(51,126458199072832),(52,4766915968430546500521529831440523),(53,12618117929805699014681),(54,20771641845881367209143826505590374431),(55,37783396267789414484410394),(58,309514329630174497402702463008),(59,37782510941178460310331418),(60,614092615286467961461947441230),(61,62868754850963082258636832),(62,16980558043),(66,41875712355463881227604687157226364956),(68,1008923974476439630),(69,14362820694),(70,27808651550404043046469658),(71,93702598165047054264844328),(73,135801901146166),(74,4611978784842451247129),(75,1013431425616298014),(76,2028471242300489109506482273075206),(78,981870484969185307),(80,96723363845178457974226976),(82,1693481561385541688),(83,4564089396514541615887661217873951),(84,1121525515402666209),(85,1139547060939006170),(88,126034796605192810220724249),(89,128657894129697),(91,1042420474522283079211585822742),(92,1670904185593749536),(95,74357129247075501364994195),(96,1040433780786184342),(97,66498779238556251163148428),(98,9150643533478446424095),(99,8117553798961654112403),(101,139103993389271),(103,1328580582980009990),(104,76473708734155477493702842),(107,1042420474522850533315866714134),(110,16711999577),(113,1139539913106243614),(116,16644882552),(119,626472621950174595044732264479),(120,74357129233564152391475347),(121,129758144454795),(125,126458870874145),(128,16118674516362671603517557238237700118),(129,42041602275227570419470502658472108064),(131,15032909857),(133,549693740342265191926040969280),(134,94905288935630121780789279),(136,1855551770315939872),(138,1967611635298177712997310776205334),(141,999917325514956935),(142,8671010166568364794003),(143,1058472368484376715),(147,16711999704),(152,139103993348314),(154,708171222420939616246170910751),(156,609136020754371208081289920646),(158,12618009845614806229017),(172,9150625475644864536601),(177,1139548158101463197),(194,14623272718881952226481212117575999510),(196,1135035759427559515),(200,11437526309087280939033),(201,69520097528291104557187104),(202,309521583221999196218746953783),(207,5030567475052132265065007274000415),(209,1135044010799022294),(212,1108003718316875911),(213,138555110105293),(216,27506087995559712257204246),(228,13651113089833116254247),(235,9113705002735938805914),(239,981886977643372571),(241,9187514500331140153544),(242,1855549571292651552),(251,27506309415035393538449430),(257,91819019944070),(258,238048629981240),(260,203963769520184),(263,136904701296694),(264,99515601338502),(265,124807120625834),(266,194620672491619),(268,14362787926),(269,139103053250593),(273,1035930179481075739),(274,127005875388566),(275,9261387045016817623193),(284,1135035759427330109),(285,15503646870),(289,1414190210337841178),(293,9076811512392851906713),(294,11409670183),(297,9150296712869919252510),(300,8596727737679599829024),(301,4612231004014038671389),(303,569520125813204011401949216799),(305,1040451375119589511),(306,999886538988003467),(307,931007081019835672894481694776),(309,14228750536),(311,139103322218696),(314,85772108046369),(316,139103053766856),(319,76170812975724454893592608),(320,1670888794243072032),(321,9298167939323382153304),(332,36573363742594709521121305),(333,123709487775768),(337,32947139636544433304174626),(341,1058472920925003963),(349,129205234262170),(355,136352126935222),(362,8486511197880870182991),(366,15101231313),(374,1139539913442287797),(377,1878034033922203674),(381,9335169523212673941692),(382,136904701305013),(387,1396207697464320022),(392,136904298930380),(397,10552573494155614085146),(398,86446866914381592246091807),(399,139104127008798),(403,1135033564565086301),(405,123709622419609),(407,1135044010798981336),(408,123707273224246),(409,136903762043084),(413,126453636219014),(414,27808651527870649867649046),(416,139103993274572),(419,8560329705973458714759),(420,986406530055766216),(422,9076838540038198575238),(424,12214255649),(429,29319845682384428693954577),(432,74357535124988017478656210),(435,123709823836320),(437,127005875413142),(441,1013431976714731680),(443,121510733349021),(444,12080873505),(448,121510666264714),(453,55915217504139753480732694),(454,1116978477548445729),(457,3579082725450198745120),(464,1139539913509388492),(481,37783396411920545747304477),(483,581901339741973879114210467866),(488,1139547610426384589),(495,136903761952921),(496,36572404390320531703070746),(499,1121520017173348512),(501,11806749441829015871520),(504,1053962170041901149),(506,139103322202272),(507,9335065933273478987933),(513,9150621010532305518689),(518,436943330768311068062866956005191537016864),(519,76473782525632072283234459),(523,1474739),(524,129205166882958),(525,4612122917624928198735),(526,11806970116011398193184),(529,1013431976714764500),(532,4237620758467613838740568924691081802153418784),(533,309514329630138468605683499040),(535,1013393482733314071),(537,999886538987978891),(543,19647221536770239666298902),(552,1121520017172856989),(556,15436283928),(562,981868287690743863),(564,12550856883),(566,15033663521),(571,9335169523211801641112),(579,27505276271257128777539606),(585,8080642278820653785222),(590,1474731),(601,299607786041985620508739362830),(605,14362001441),(606,123709957578905),(607,63140865400595676616466453327700787228),(608,1823976541990764550),(610,1130530515164307675),(611,136904298946720),(614,1693488165703065656),(616,139104865706189),(617,9335178522163578110133),(619,123709890977992),(621,1013431426757615773),(624,123709890822301),(626,1008893737504464929),(637,1841990940500246534),(642,1474702),(645,10604445729),(648,9150296712870456139806),(649,1139539913442304161),(658,1917155),(665,1139544860841803964),(667,74357424422005027328680136),(668,139103322177696),(670,837722862441324602),(675,986391135013650589),(676,9335065931624144855244),(677,9187586552977107288248),(679,76166901865149464704385041),(688,299613227610234533879222730786),(690,1621353597059530792),(700,48060594305462168882036760),(702,1116994974383554617),(703,1139547610694647886),(704,16846266539),(714,1121496924475826326),(719,1135035764528775371),(720,1474727),(727,9224385467178196131997),(736,1693419986251063352),(739,1013430877136027860),(746,1135044010798940371),(761,1040455772763898022),(762,9187514500331140169928),(763,106394770402113081544810528),(764,71334297747797115429912608),(782,127558181658824),(783,7038605254280348607563309261258778),(785,9335174027362191507637),(797,2398342459004633096206),(799,1747451636638908488),(800,1837523629186318408),(801,1769969634775760968),(802,37783396411922746716946464),(803,37783396411922746649837600),(804,1135044010798981320),(805,3547451),(809,3481873),(810,4021867635813772754988),(811,103916332564659),(812,3219733),(813,85772108038177),(817,3449113),(820,3772978842397303845547785587269664),(821,3416349),(822,3514653),(823,16711999668),(824,3383583),(828,3514655),(829,3547423),(834,3186983),(837,136901614051406),(840,7932852140254388469906),(841,1121530462734835865),(843,37781330205429911982964758),(845,3449143),(847,3547447),(848,3383611),(849,3416379),(852,135797739798606),(859,3547457),(861,123709756268697),(862,5111781306087448420074736876699680),(865,711649014735487006),(866,7707625169460216035147098670899272),(868,139103322169504),(869,135255702593695),(874,1139547610694795447),(876,129207314784426),(880,3514711),(882,1035908187906162790),(883,3383643),(884,1139539913442287817),(889,129207784661197),(890,702641815480746012),(895,1116972981198831736),(897,9150593986729276547159),(898,3579064710499651502097),(900,1010270902270517678032560750642),(903,1932094273827299398),(904,9335052420824926757018),(905,14942272559708702466054),(907,1108007568822165639),(908,11585118278274758623261),(909,68010158004608361229951128),(910,11806208973589243494429),(912,3416435),(913,6288161063098064325695458599387167),(916,623996740063656299681330946118),(917,963870386419859479),(918,4464634531228745654297),(922,1950089428668399638),(926,137455665373399),(929,1010265462141132823407404638240),(930,100059182260239),(932,3383667),(943,2398328948755641090062),(952,136904701657254),(954,136354475212833),(955,684627416971264024),(959,1013410532143874201),(970,139103993348298),(971,136904970035415),(975,1130530514761466022),(977,122056394154015),(980,26297162157928485549760538),(981,309520072249075010235386822685),(987,3691613974217001789843216923885590),(999,85767141957691),(1003,136904701575352),(1007,80273610948672),(1008,32040223802813787805122570),(1010,80273610948686),(1016,1008886590141939808),(1017,3383607),(1030,126035128903319903525101618),(1042,9150593984536695742522),(1079,124825907809688310046449686),(1081,1121531562716274869),(1091,579421831705618381182509441056),(1115,2629919),(1117,15436316700),(1119,136351992373368),(1122,238048629948448),(1124,3449209),(1127,11843863639892676763670),(1128,26599578134303431016497166),(1129,36574286124867380446691360),(1131,36574286124865180886564896),(1132,621521163840016086052332273864),(1135,1697889498870243350),(1137,9261387039519393898649),(1139,37781108803955435071840278),(1140,1544767111539646486),(1141,129205166981262),(1143,86441553801713007995387935),(1147,16926990787607296603275286),(1150,15033679905),(1153,11437526296992653131814),(1159,995363693812990016),(1160,139103993397456),(1162,127558852821175),(1163,1121523864993988761),(1167,1715924790516776992),(1169,137454457438423),(1171,968361891486441614),(1175,9297875165764312416380),(1176,26599578080275080573018137),(1178,3514721),(1179,2892097),(1181,1013431976446206112),(1184,4612231004014441136157),(1188,2580767),(1190,66497856869814173953056908),(1191,1134987379708313724),(1192,6862904954082770862138),(1196,36574286084320138514333728),(1197,238048629981216),(1200,968375087236817043),(1201,2810167),(1207,3383639),(1209,26296202859679909463449626),(1216,3416445),(1217,1130533814101885094),(1219,139104731513019),(1220,1666400589724663858),(1226,1130540411171651755),(1231,37783211917457661534396445),(1233,9150598470542459920441),(1234,1414163272303042586),(1235,139104731513051),(1237,986388934446801043),(1239,3416411),(1240,65289410679054060817121415),(1243,1558296054712688666),(1246,136347495161871),(1247,127005875323022),(1248,15436333086),(1249,1035947767908458579),(1250,15704768542),(1251,1135009371148263485),(1252,37783396389389902958297117),(1253,1130506316646342720),(1255,2398328948755641057294),(1257,1884224),(1260,8265123215508995563547),(1261,1121523866068074662),(1265,1135030266030686301),(1268,986375740105891990),(1269,968361341596418201),(1270,75566497802060347382907018),(1271,1711436585998450748),(1272,37783396389389903294038048),(1273,37783211994006760236449824),(1274,37783211921949166198521888),(1275,309520072027714081350872203293),(1280,571983612040409045366091284506),(1284,1884387),(1285,1135043456143368222),(1289,135797739929686),(1292,14020088509750865256508),(1295,1396148323836420118),(1296,1116976274834137143),(1299,4612231004014038630429),(1300,1126029114626760843),(1301,1121532112740901034),(1304,1441218405574565920),(1305,139103993348266),(1308,139103993299125),(1309,819742001720664094),(1310,1126003273486385299),(1312,16712130787),(1313,16577749175),(1315,136905574113496),(1316,8191345281055680061587),(1318,1053944578527420558),(1322,9187586561773535674520),(1333,710652542665923838552079564832),(1334,111830250545357214578073655),(1336,1135044011805515977),(1337,13872496542762007986201),(1338,13872514559909296537625),(1340,129203757637771),(1341,9298280544712330510548),(1347,116010692018355),(1348,3579082729848245288992),(1349,1139544861244612796),(1350,170978420654112),(1360,1108015266209218761),(1361,15939103901042480971832),(1362,75566497802060897743159500),(1364,103372308143979641864503318),(1365,36574286156377732552261664),(1368,74960115953424575723175968),(1369,136905574113464),(1373,1126034609567867050),(1376,36574286156377732552253472),(1383,11806461178467179749408),(1390,65289853400927223210492040),(1392,309517654397557380915957006361),(1393,139104597401788),(1399,74357424408491479600349384),(1403,10551929453568162258970),(1407,9076843046387410714824),(1408,137455665471710),(1411,1916992),(1412,9298167939323516395550),(1421,136905037242576),(1422,4543789635498434097596882393235481),(1426,114860719424487787185266717),(1437,139104999932083),(1441,111834936455217594071965746),(1443,1134992874514653248),(1448,37783396371375504717447200),(1459,2007219),(1466,9076770979996205572249),(1467,203424885522482),(1469,9187586554076618752146),(1471,999919524538212491),(1475,127008761372873),(1477,2398346977999235465258),(1479,135255702618299),(1480,15839338695),(1482,134702389682322),(1483,9335178537559089971412),(1486,129208120205527),(1487,135255702618331),(1489,74962477438437426713411718),(1490,1917108),(1492,123159329726664),(1493,1108012517094400166),(1495,129758144512187),(1496,9224214310052061986962),(1500,127005942538390),(1501,74357129089431368774181011),(1508,619040749994478367959797612682),(1509,619040749994482874312231125196),(1510,1139539912972435657),(1512,137455464046751),(1514,37782916796570231252451357),(1515,9076635854412245549202),(1517,1040433780786192519),(1519,1013431976714698841),(1524,1135044011805573321),(1525,2398346977998295793690),(1526,37783396411922746649804832),(1527,11806479192865622130720),(1528,1441220604597854240),(1538,1139547610694869214),(1542,139104731619550),(1545,616563959642325039907743424544),(1551,309514329630169990502728065046),(1552,1121523865061097589),(1554,139104597401820),(1556,15436562490),(1558,9076847525794896199830),(1560,138551150141596),(1567,12987052816778589241376),(1574,37783396371375504784556064),(1576,999887088878067851),(1578,999886538786676871),(1579,309512515282083774287235506198),(1585,9298140900131283918875),(1587,137455665397943),(1588,1035948325248360595),(1589,8191178615430451503246),(1591,1121523865061097655),(1593,15704965174),(1602,563003285641371677),(1605,129205167079578),(1607,14020088505352482938909),(1608,76473192180282118414958796),(1609,1116992771535577142),(1615,1126002723327918234),(1616,15436529718),(1619,1126002723394896011),(1621,80273879416966),(1622,12618009843414642122777),(1624,1396148323836420134),(1631,63145347823020697107979014712485896223),(1641,75566055066689030155616402),(1644,1107987775196676231),(1648,12617969311018801094687),(1650,837756402579128347),(1652,26296202859679909463449614),(1653,12483723322),(1655,999887088878010503),(1656,999887088878035079),(1659,684613669787197518),(1661,102815814008966),(1662,5071209062262519235058376061378764),(1664,1474624),(1666,99516473819279),(1667,4612231004015582208029),(1670,8191340768108727459987),(1673,1126002723596443818),(1675,74357129084918423297974419),(1682,986380138286637190),(1684,9150301219222755262584),(1685,1130531065322496166),(1687,968361891486474387),(1688,87420973473808),(1690,118208171556999),(1694,1058470171877269642),(1696,1013430876934234265),(1705,76170628670473784838586524),(1709,37783211921949165929889821),(1711,1117015867252736089),(1712,136351656902713),(1719,9335178522162370076818),(1722,1013431975439237273),(1724,1917158),(1731,86871619674145),(1737,1121531563521802449),(1742,8191178615430451536019),(1743,8191178615430451511449),(1744,9076626847212521013386),(1745,1139540460647653546),(1746,56221839838157080735432850),(1747,66497856869815823421874316),(1751,16644472952),(1758,86871821639814),(1759,74961333740315296645193758),(1765,1859764),(1771,15436824666),(1778,12618117932005862875158),(1779,1013410532143898771),(1780,9224218816401475289258),(1785,127005942538418),(1787,1035914781552861214),(1788,1040449723772100767),(1790,4464634533428104454169),(1791,75868729297493650933473439),(1794,1139513522210095258),(1795,4612231004564197179424),(1796,12080840728),(1804,12765561280206010277919),(1808,27808651527885493341773846),(1809,123155906150433),(1810,963853886832238615),(1811,15033860192),(1813,15704997946),(1814,15704719384),(1815,16644915320),(1816,15705309280),(1818,15705260122),(1825,11843201539279130247199),(1828,94911671576630870917136428),(1830,10604478497),(1835,129205166858375),(1847,851283146125320246),(1848,106394770402078992993280032),(1850,1666395639909113906),(1854,5276061572044207415318),(1855,1139534415279677597),(1857,1134992873239355453),(1861,1950127362490720288),(1864,12987052816778924843040),(1867,127008761372807),(1875,999899733798363233),(1882,9076626847211648532614),(1886,123160135082184),(1890,71331087865690260811218976),(1892,981870485908709403),(1894,137454457381023),(1895,8043744286519219970071),(1896,981871590655615111),(1903,85768417058849),(1906,851283144514707486),(1913,123155771932705),(1914,13651032017342168522807),(1915,13651612981694099316791),(1921,1126029114895097995),(1922,824252750724522122),(1925,1062978719844098218),(1928,8634076146022420242579),(1931,9150422813660022513722),(1932,12987624804168506245152),(1936,9298275989428407902297),(1938,9298275991627162722397),(1939,1134992874514653262),(1942,9224435015574619898065),(1944,139103993348283),(1945,27506309415035391927640086),(1949,7708172398804647650912582131736605),(1956,1139537714217705655),(1957,15436873824),(1958,11585046203638290464813),(1959,1121525514731217079),(1960,9150548933144977547322),(1961,8043618171438351753274),(1968,8486484144393913065499),(1970,842273747645841542),(1971,8486466127797655748697),(1974,16913318012),(1985,36574286124867380379582496),(1988,981834201152364573),(1990,9076748446053338235030),(1992,15033630753),(1993,139103456174267),(1995,11807033199947460124704),(1998,8523395679932774555783),(2013,8191178614880561479833),(2015,67708036968946073819349142),(2016,16913350780),(2018,7932924208294927843466),(2020,8486340029207381065789),(2022,1139537714217672891),(2030,1040455772025577638),(2033,37783396384898398025883670),(2035,1121525515335483579),(2038,127008761233591),(2050,819738700904136727),(2052,1139548161323049165),(2059,136351656296505),(2066,126456051654710),(2068,1116992773749678110),(2071,96718677800160054364004384),(2083,8671010161070001668267),(2085,9150296712868308394014),(2088,139103657795805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457617 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf843a2863b0ea9 0x21603180850266 0x33a443683b50e51 0x358471282570d2e) (w 0x34404284bd0662 0x22c02380a700a6 0x31400c801b173a 0x239c3ce40478026)) (q (w 0x11ec265890f00a7 0x110c0c2408589f2 0x394424877d1ac2 0x14c42540a7900e) (w 0x95c04280d1097a 0x29c009881f100e 0x201c011808b01ca 0x207c00d801900c2))) (q (q (w 0x389a00dc0471072 0x65c3d140239472 0x6e00d80478026 0x3f02029c0131e91) (w 0x14c0318e2f1c0e 0x14e250801b0032 0x31cc7188027033d 0xac44f840858116)) (q (w 0x18c6398e2f1f82 0x14940428b8704f2 0x14c00c84a10036 0x14942b4891480a7) (w 0x6c2928b87010a 0x2cc00c805306ee 0x3e32029c01b032e 0xd245524085884a)))) (q (q (q (w 0x2e1c009860709a2 0x3a2c39c40a78a4a 0x1e3407e808a818b 0xa9c15c843d1772) (w 0x168c06285ed0bd6 0x16fc29289150abe 0x37cc128880c818b 0x2d442f582a70e62)) (q (w 0x16fc062886900f2 0x269c2af8fc105f2 0x14942f08915043e 0x1e60098e2b1c5e) (w 0x316045843d033d 0x314053806d1f81 0x1e463982570562 0x647178e311c56))) (q (q (w 0x65c05980530036 0x14e00d8b070036 0x145c21683d705b9 0x1b6009845d01fa) (w 0x1b414d81591555 0x157c26b82f90b7e 0x24545d58fc1069a 0x38ac10f89a70e2e)) (q (w 0x178402980191c5e 0x2c1c009801b0a4a 0xf426b406d8036 0x1b6023806c80f3) (w 0x14c00c84c900f1 0xed43db40798036 0xf8425980e519ca 0x38ac63982570562))))) (q (q (q (q (w 0xfe454582f11c5e 0x2a945e5808b0796 0x65c30384d1014e 0x14c036801b0032) (w 0x1eba059c01300f2 0x16fc3578133101a 0x3f0412b8acf07c2 0x18c7178e2b18e6)) (q (w 0x2ce036801b0166 0x2a92062c8cf0625 0x13440538a8b19fa 0x3f02053c0130c0e) (w 0xbc40538e2b0d2e 0x12f46b0842f018a 0x14c00c80b30662 0x4c03c806d0036))) (q (q (w 0x14e097806e8033 0x11c00c801b160d 0x28240988d788033 0x1f3c5f540478032) (w 0x8bc0cb825f0446 0x282460685e31466 0x1272036c0130032 0x1b403cc4d51472)) (q (w 0x328400c8a091466 0x35e402380191852 0x6461440478032 0x3d2c081819280db) (w 0x11c146819701de 0x2824519822f0262 0x4c403c806d0032 0x35e400c8a091466)))) (q (q (q (w 0x1a1431f40478032 0x29e2f181a880f3 0x282059c0130002 0x1adc04580b3204a) (w 0x19143a382b1087a 0x3a42df89ef13ea 0x3466148f6d05f2 0xf2405e83651361)) (q (w 0x1e0407c807b1b4a 0x3c9c62682a70572 0x14045825f087a 0x3d2c0008ea70166) (w 0x4c6148f6d05f2 0x1fd401588168167 0x240a05ec5a51132 0x1ab412b85430fe6))) (q (q (w 0x284433880b1562 0xc9c37980b3017a 0x3d2c2df82f901a2 0x28246148f6d01d2) (w 0x432023c0470032 0x1a843738981197e 0x28617c86ad0d5e 0x11e00c80471af1)) (q (w 0x1e2a059c01901d1 0x2f600987ad097a 0xbec31486e90701 0x36e11b86050b2e) (w 0xfe479681810e21 0x28e45cb85170616 0x14e406d9051184a 0x28cc3ca90090682)))))) (q (q (q (q (q (w 0x6450486050b2e 0x4a206dc013008e 0x36c7b640e18656 0x646bc40db8032) (w 0xc2c17d40db81b6 0x1162075c6e905da 0x51c25f40ef8572 0x7c432a81790486)) (q (w 0x260446485ed06b2 0x14bc1ca85190d42 0x1abc35884a107da 0x27d44f984350d5a) (w 0x65c0778b5117de 0xbe42df856f09f2 0x2f7c03d40ef8026 0x7f4151407b8026))) (q (q (w 0x185c30c83950326 0x16fc5f886af1302 0x65c15b82b505f2 0x6406d806d0ade) (w 0x4c25e40f98166 0x9542b0831a824b 0xb4c2f6824303fe 0x19c435088c90446)) (q (w 0xfb435686b1072a 0x2d445f789f513e6 0xbe4077812501f2 0x65c05985bf00da) (w 0x35e406d80470032 0x644e940478032 0xd4c3624047808e 0x1952036c50109fe)))) (q (q (q (w 0x2f444840b386a6 0x14c4297861681b7 0xac4812901681df 0x74c00c8f4a81f3) (w 0x169405e4129808e 0x4a40e581c5007e 0x1e4201fc0470032 0x274a023c013097a)) (q (w 0x49a00cc019007e 0x2c6c2cc803f8666 0x1dbc63187048253 0x3012095c89710da) (w 0xafc4b0412d8026 0x50600986d48267 0x50e324845f065d 0x248a0a2c0130c65))) (q (q (w 0x115457741498026 0x2fa20a5c01307ae 0x4c633414d88be 0x5660098b9e82a7) (w 0x1764300854b06c1 0x33dc435415d8026 0x222c2df888882df 0x12bc01c41718b6e)) (q (w 0x46008889282e7 0x5bc2f8854100d5 0x3a443387810086 0xe6412280b28087) (w 0x5fc27f8501191e 0xf3433689350e7e 0x1c6401c86a70d42 0x20bc3d68fc91ec2))))) (q (q (q (q (w 0x22a01cc885094e 0x4c5bf40b396ea 0x59c1bf8cd282df 0x26009860b0012) (w 0x5c20b3c43d0785 0x3c20b8c2571dea 0x3e72078c01307ba 0x2ddc51441778026)) (q (w 0xdfc24a849b0796 0x3c600980f10d86 0x3c208dc0130235 0xacc08040f182ee) (w 0x5de01c88ac8203 0x4f63c8813d1115 0x402044c2d50111 0x1e44459886d01b2))) (q (q (w 0x5ee00984308203 0x14620bec0130a2d 0x4c0dd417f8026 0x60e00981bc8303) (w 0x6da0c2c0130859 0x4c0dc41878026 0x6360098aa48317 0x2c020c7c013130d)) (q (w 0x4c1b941938026 0x66e009893a8333 0x2e3a0cfc0131491 0x4c67841a18026) (w 0x69e0098422834b 0x345a0d4c0131aa5 0x4c4f641ad8026 0x6ce0098bba835f)))) (q (q (q (w 0x35d20dac0131a19 0x4c6ce41b78026 0x600980008373 0x100a09cc0130271) (w 0x4c6cf41bb8026 0x7060098fba837b 0x3d3a0e1c0131f7d 0x4c5e441c58026)) (q (w 0x72e0098fcc838f 0x3f9a0e6c0131e21 0x4c62a41cf8026 0x74e0098c5083a3) (w 0xf9a0eac01318d5 0x4c15541d98026 0x7be009845083bb 0x1a20f9c01304c9))) (q (q (w 0x4c21940698026 0x7e600987a283eb 0x33ba085c0130215 0x4c1fb41ff8026) (w 0x4e00980be840f 0x16fc65881c90bd9 0x3cec45940bf84ae 0x66c27041c99066)) (q (w 0x25a0cdc36709b6 0x7bc0ec84c70352 0x6a600784ba812f 0x61a0ecc5e500b5) (w 0x644e0420b81da 0x27d40ca81a88447 0x1f4c17c87c51612 0xb440818f4a832b))))))) (q (q (q (q (q (q (w 0x8bc51886ad0d42 0x5142f2800f1466 0x2824098828d0c0a 0x3a4614825713a6) (w 0x8a62728caa8207 0x8b621e8ec5187d 0x8a40a7c14f0415 0x6fc00f81a51dbe)) (q (w 0x8c60818f6c803f 0x112c3fa801d0131 0x32c40148989096a 0x1bc5a88697017e) (w 0x1fcc158825701a2 0x232435687490d42 0x1abc4c080ef0d62 0x1da211ec2f9205e))) (q (q (w 0x8f4118423f877e 0x8c608189d31852 0x1fcc3a488c9017d 0x225c81786ad0d62) (w 0xac411888291122 0x7a081c10313a6 0x40c118c9d3023e 0x11b2081c28d0446)) (q (w 0x6943f8823d829e 0x40c7a54243837e 0x86c0bf410381d2 0x11da0bfc1bf040e) (w 0x39fc0f5819b024a 0x28240758130840f 0x9161118103040e 0x69408580ed0fbd)))) (q (q (q (w 0x91e12087e08217 0x66c09290050431 0x1964385425583d6 0x171404d8565016a) (w 0xa4408c822b0b86 0x29cc2f88411066e 0x3d9c03580d90322 0x86402185a50f16)) (q (w 0x2324331819b051a 0x1ab435887f312de 0x7ac0928f6d205e 0x122021c2b102f2) (w 0x1da44428f61095e 0x91a024c7ad0d76 0x27cc56080b10456 0x16fc658802905a2))) (q (q (w 0x1a843f982b104ae 0x1abc4c080ef0d5a 0x1eb4024878b159e 0x1fcc158856f017e) (w 0x19ac35687490d42 0x1ac446486af1302 0x271c0218f6d159e 0x9144e98c290086)) (q (w 0x762021c1030446 0x126021800f051a 0x3c30585e517a1 0x1e84092878080d7) (w 0x16fc12d8dfd0137 0x3db42d28dd71852 0x96c39680da8163 0x22b444289c30b7e))))) (q (q (q (q (w 0x2c627c80b1105e 0x2d63d081db0eb9 0xa340d4806b0161 0x40c11180430092) (w 0x14ac2db404381d2 0x11bc28540498a62 0x79c3ab406b82fe 0x3d32058c829103e)) (q (w 0x308205fc6550d42 0x43206dc6170b56 0x10a2077c8ef1292 0x1a8449a86ad0e7e) (w 0x36439a41038d4e 0x4f43c886e3055e 0xbc42e58ae28233 0x8bc168849d027b))) (q (q (w 0x52c13541799466 0x52e2ec833317d2 0x19e409a87970431 0x15fc0bc85a50d4e) (w 0x90406d41358de6 0xb4411787e11e16 0x44206dc56f0052 0x1d1c06d41118d42)) (q (w 0x218c3c08e8b07be 0xbe412b8a090de6 0x1a5c15482ad054e 0x169444c802a81b7) (w 0x44416881fd01b6 0x864072809505f2 0x4d47b686f30296 0x27041468a0904ae)))) (q (q (q (w 0x10c6148f4b13a6 0x1aa4081402b81f6 0x51c077810d078e 0x27046eb83271eda) (w 0x30a412b89d31e96 0xac09880430bce 0xc52015c0fb1412 0x1a84356849d027a)) (q (w 0x9fa07dca3302f2 0x3c2c4f485931e4e 0xb4406d822f0192 0x95c07d8f6d05f2) (w 0x44c4e980431412 0x3ec7b68f4b0222 0xac4e98a0904ae 0x1a5a06dcc290086))) (q (q (w 0x1e0209ac2af01b2 0x3ec7b6813501b6 0x30a44e98a0904ae 0xa3402187970432) (w 0x2f544f487ac81b7 0x3c2c372859301da 0xb44097822f03a2 0xa3408f8a09134a)) (q (w 0x1da41df811104ae 0x4d406d85a50f16 0x274c07d8f6d05f2 0x86461482571e96) (w 0x2824021828d0f2e 0xf645bd40db8056 0x2dd40a2814d11b2 0x179c10c86a908c6)))))) (q (q (q (q (q (w 0x6940a787e48223 0xf3c0b987a103d2 0x13ea088c68b0222 0xe4408186410052) (w 0xd4c22380cd01aa 0x1a5c2158ae10d52 0x1e04157813500ea 0xa3443187e30222)) (q (w 0x1d617c82570bce 0x7a40d2814f0dc9 0xabc11f842a819b 0x169401c80cd0f16) (w 0x375c1938f6d00ea 0x30a412b8f4b13a6 0x10c2b780db0262 0xa34015811f1412))) (q (q (w 0xe41188f4a8073 0x364a015c28d0056 0x78c2fa81a707f2 0x176422d814d0a6e) (w 0xe6504825701f6 0x1d605e85a50135 0x1aec4e080e511cd 0x1d204dc45900ea)) (q (w 0x26c6eb83cf02e6 0x3db401c8219026a 0x274c614825701f6 0x28240158043051a) (w 0x5cc0f788ba8073 0x3db46eb8257079e 0x3240c3409b9852 0x2824098809a817b)))) (q (q (q (w 0xe40df84c70352 0x42a015c0430056 0x10e0f9803983d2 0x26e30581eb0b5d) (w 0x3640c381ed0f01 0xf8421f812f0192 0x33615887cf0f42 0x2e2a06dc8e91bc9)) (q (w 0x65207dc24f045e 0x8b2085c7d11416 0x47e10c8111926e 0x14443a484a101e1) (w 0x182c35689f5086a 0x42c81782f916a2 0x177c02d87d31416 0x1ef414687d11476))) (q (q (w 0x28c2078c7c704ae 0x2d443e985970222 0x3c410c410b887a 0xa343e88a3b0216) (w 0x3c647e87c70f7a 0x2fa071c4df01c5 0x1ab41f6844f072a 0xbe45a889f313ea)) (q (w 0x38c3e98a0b205e 0x1f442b781250ee6 0x83472440bf84ae 0x1304344868d011e) (w 0x1a84481801d01c7 0x1ab409d81370fe6 0xbdc38e843f07c2 0x14ec2b780bf0f26))))) (q (q (q (q (w 0x2fe12b87b50fa2 0x361c085c1251c99 0x1eec3de80f1017e 0x6c14687d11476) (w 0x32c08f401b8056 0x2fe14685971462 0x7a44f581a512a1 0x235c1df882281e3)) (q (w 0x20a43ab80f11e2e 0x3c6146857d1066 0x209446b853d1045 0x15f4419882901e2) (w 0x1eac3cd40f1851a 0x20d42df80f100c6 0x20cc40f857d017e 0x3c6015828d1052))) (q (q (w 0x128457185bd1f05 0x340410c8a390612 0x4012088c28d0196 0x1a7c0048a1f0072) (w 0x17bc2538739107a 0x8642df843d1f06 0xa3408880371096 0xe40218d608073)) (q (w 0x23a01cc849051a 0xbc41158029019e 0x39c06f8cb10be2 0x1a7c32588c915c6) (w 0x1bdc37d85bd10de 0x128427f8f830e02 0x340410c8a39087a 0x95c29d828d0196)))) (q (q (q (w 0x2fb410c40438fba 0x10c01b884b168e 0x3b40574043851a 0x242c787df0916) (w 0x4bc04e822f03a2 0x195c14282d305a2 0x2e44823400985e2 0x9e43ca8a331222)) (q (w 0x17ac41e85210abe 0x2b8c2de8e750b6e 0x192c3a488c90012 0x13fc38086f70df6) (w 0x86451c843d0942 0x18142cb80cb1a02 0x2612b802b051a 0xdc42581670431))) (q (q (w 0x1e740218d610012 0xa34424883f0072 0x2600d80f10056 0x1d2443f8ef70741) (w 0x1ab410c84d509c6 0x28c406580bf0046 0x253a011c2b1051a 0x27ac08d8d2f00a6)) (q (w 0x1a201cc1e903e6 0x253c497816f046e 0x7d43bb404382aa 0x2d4434b844d0192) (w 0x4740aa8d350086 0x1dba021c0390562 0xac479080538a9e 0x1ad449a85f680d3)))))))) (q (q (q (q (q (q (q (w 0xe40218069205e 0xa404c89888087 0x3543508749072a 0x1ab44f989f5089e) (w 0xbe40378b510d2e 0x223444b902f0b7e 0xe402187870fde 0x253a01cc2b104ae)) (q (w 0x7a40f981a5029e 0x10f45a881010087 0x10345a840698562 0x8640348897205e) (w 0x95c14680230072 0x37c07140238562 0xbdc21f802901ce 0x1fbc3d387f30d42))) (q (q (w 0x32c05f86ad0432 0x14ec2b7828d1462 0x38a01cc2b104ae 0xa40fd801d0122) (w 0x1fcc3508cb1143e 0x1a656783e10d5a 0xac4011803900c6 0x95c015853b0ade)) (q (w 0x8e004801b01e2 0xe841dc82811ded 0x13542718bcd1112 0x284c51c81630942) (w 0x14ec302805b1b5e 0x21c08b878e8073 0x1cc1df81e90e86 0x3ec3b6818709f6)))) (q (q (q (w 0x85c00e812f0122 0x24d4658802900b2 0x3243f986a10ca6 0x21ac35686b30d6a) (w 0x95c1468bef0d2e 0x22cc17c88a10ffa 0x34a410586fe803b 0x28840f481f3034a)) (q (w 0x1c2200ec039003a 0x1a843a4802909f6 0x10fc35680e701be 0xe617b82570626) (w 0x2254043c35b10d5 0x36bc51c84a10eda 0x21c3b640918f62 0x743d880911e4a))) (q (q (w 0x3c40048023112a 0x3e42004c01b0056 0x74c083801f0486 0x6c004846d037e) (w 0x16fc6fe88268013 0x20d43bd809b0432 0x7ac10381250336 0x20cc004801b051a)) (q (w 0x8e2898a38803b 0x40241a0805119d5 0x3d42028c0090c0a 0x10d46a0860b1d9a) (w 0x272462684a11ea6 0x1e6c0288063106a 0x20cc40f857d003a 0x2400d802b051a))))) (q (q (q (q (w 0x1df47f1883c80a3 0x358442482551096 0x222c06c80da810f 0x4bc05e4047808e) (w 0x7ac023806f0d2e 0x22cc09a878e80df 0x26c10c808700de 0x81c092819b1ac2)) (q (w 0x243a037c28d03d6 0x34042218a3903ee 0x184c146877d200a 0x3640118e088123) (w 0x28c435687f3143e 0x14e40f689a30122 0x402406583410432 0x8e27c828d0c0a))) (q (q (w 0x1df480288df14e9 0x86441e86bb1ac2 0x1e74425803704b6 0xac40344091851a) (w 0x15bc01180630122 0x1bc12b802b0a76 0x8e00d800900a2 0x14e413689a30071)) (q (w 0x32c1a08daf0432 0xa3430986052012 0xe63fe853b0ade 0x2f443c780d91425) (w 0x26040e4860b0d76 0x1ab435786a10dce 0xbdc29d8313087e 0x212403787b10072)))) (q (q (q (w 0x6c00480510046 0x284c12540698056 0x5cc1e583cf0432 0x1a451086bb1112) (w 0x21243d880391166 0x14412b806f0046 0x6c015853b051a 0x76c3ab40238012)) (q (w 0x8c40f801d0f36 0x49404d8086803b 0xfd40554039840e 0x20f435d865a80a3) (w 0xe43ce884b04b6 0xe60d4828d1092 0x3640c381ff0af1 0x13a034c1d30192))) (q (q (w 0x358402385bf14da 0xcfc3894047851a 0x85443588890e0e 0x5c402380590402) (w 0x1a8c390872f1552 0x1a7434c87f30dc2 0x358404d8069143e 0x11e2b7828d024a)) (q (w 0x13e3d981db0edd 0x29b202ccf890f49 0x13c02c82b10412 0x18c13a86bb071a) (w 0x740288039008e 0x8c0df800f0352 0xac29d801b0012 0x6e4b182928013)))))) (q (q (q (q (q (w 0x76004812d0055 0xac30581930011 0x2c6c53883c88047 0x46444b40398bae) (w 0x10d42318668808f 0x175c01f832d14f6 0x207c41a88290ace 0x86406e841a807f)) (q (w 0x209c411803f009f 0x741468829106a 0xfe01580090046 0x20f441c81df00ed) (w 0x1463de883f1096 0x1f4c09384350255 0x2400e80230056 0x864767811480b3))) (q (q (w 0x1e14093843508c6 0x1f1443f885f012a 0x129c609406f851a 0x1ab41f5891680ef) (w 0x3bc35087870432 0x1dc3e3810d012a 0xa34028805900de 0xac2b38023003a)) (q (w 0x14601f82570012 0xdc41e804f1071 0xde146883f1096 0x118c3c882af00a5) (w 0x13e44b8127086a 0x10c393806312b5 0x8640d180471dee 0x95c146888b009e)))) (q (q (q (w 0x8c0288037007e 0x10e0158009003a 0x140c23282050e01 0x49c1dc843508c6) (w 0x21cc6d340478252 0x19bc0f483a5009f 0x15ec3c28b1b0072 0x11c10c81a3026a)) (q (w 0x304c03b84a113c6 0x175c0a28567051a 0x118c093404785f2 0x21cc1d2894c80a7) (w 0x19bc09483331a0a 0x4bc1178127049e 0x269416882170f4e 0x1fcc350828f164a))) (q (q (w 0xc4c37787470d5a 0x14c3c382af040a 0x95c2b385d70286 0x2e477b405985f2) (w 0x21fc02c82190346 0x14401b8043008e 0x74015828d007e 0x11b2011c0090046)) (q (w 0x3af41d28f91009e 0x2c6c01c866f14e2 0x3c0d181450af6 0x742eb8023037e) (w 0x76004802b0ace 0xf7c3eb82c30cdd 0x3dc2ea81848047 0x7201bc5d708c6))))) (q (q (q (q (w 0xac00485670152 0x7600c8a0a8013 0x6fc272823d1f21 0x3241838a4c8057) (w 0x2401581810316 0x76c3d74039837e 0x24583403f8ed6 0x13442a4818c8087)) (q (w 0x38aa023c6070992 0x644e2404f8012 0x246bc40518012 0x249c6828ba480b3) (w 0xf82031c1e91a5e 0x221c2d187cf1d92 0x524303806300df 0x23a031c2b10012))) (q (q (w 0x8ac1aa838f00f2 0x1242e084ff187e 0x232449a8aa31206 0x1ad435b87f30e92) (w 0x9c18b86ad0d62 0x38c4158853b04ae 0x24021804f00b2 0xc24266862a80f3)) (q (w 0x12841f889830aae 0x24d44818f19042e 0x1ac435a87f31192 0x181c5d28f970d5a) (w 0x8640a485df00c6 0xa341588e3100f2 0x95c00485250086 0x38bc02c8051009e)))) (q (q (q (w 0x7cc23640798012 0x29340178203021e 0xac0c0818b0146 0x14403c81bf001e) (w 0x7da007c009051a 0x10d471a821900d2 0x7ac73f871b0d92 0x332017c28d024a)) (q (w 0x18c44382190b46 0xac4017828d0d76 0x2403740638012 0x36406240698562) (w 0x134c2d182f10f1a 0x8645d28329019a 0x132426880471922 0xbc03180690c0e))) (q (q (w 0x164004828d0562 0x10c027800f00a2 0x662023c0091c5e 0xbc13a84670436) (w 0x6fc71785390562 0x13c0078051008e 0x2aca007c0430012 0x85c2e58cb1054e)) (q (w 0x159c29289db0cde 0x36400d8cac805f 0x1e1200dc8290ef6 0xbc498869d0e1e) (w 0x167419982190036 0xb0c299861d0c46 0x2acc21a835f054e 0x19bc2e58873148e))))))) (q (q (q (q (q (q (w 0x276c2aa8217066a 0x175c004828d0a4a 0x6e02c800f0ace 0xf44188802314a9) (w 0x6c02c85d70ace 0x7ba007c00f051a 0xac43ba401b83d6 0x2942ab40238072)) (q (w 0x232465882171c5e 0x2fbc35686b10fe6 0xbe004852500b2 0xbc01cc2b11c5d) (w 0xbe00480590bbe 0x27cc1ca84410131 0x16fc4f78b511312 0xa402481fb1c5e))) (q (q (w 0x1d244c08cb1134a 0x1abc07387f30d42 0x245f786970d5a 0x86401c82f904ae) (w 0x3c1468fc1005e 0xa602780430012 0xbe004800f1f81 0x62c34c812f05e5)) (q (w 0xbe44e280230056 0x6fc0588107005e 0x8e00c80090052 0xae01f85a30169) (w 0xbe3b581e10f19 0x168c3ae81e10f01 0x2c1c0158125005e 0x8e01480090046)))) (q (q (q (w 0x2540d180531c59 0x3f0402c80230a4a 0x38ac58389c5001e 0x2ea42cf40298012) (w 0xdc0e18691018e 0x884692834300ca 0x14943b885550346 0x1dc6098e350942)) (q (w 0x3f045838e311c56 0x175c00780090052 0xa602c80230ace 0x388c77981d3003d) (w 0x442d18b071c62 0x460048029037e 0x14940d1845b024d 0x1640118011003f))) (q (q (w 0x512004c009001e 0x124c348400f8126 0x87c09c810918d2 0x178c053810917ae) (w 0x3362011cc690023 0x4140ff4029820a 0x379c0e98ba30057 0x17475a402f83d6)) (q (w 0xb040de81d50366 0xb046d040378bb6 0x3e440dc81c102a2 0xd442ed81bf08da) (w 0x9d432d40398012 0x1ee407e80c0807f 0x2fc43e940438012 0x2714380805b0d6e))))) (q (q (q (q (w 0xefc021808b187e 0x1eec3e881250f8e 0x17843a787c10f7a 0x88c00480190f72) (w 0x11e18b87bc8087 0x1954385820d0ac9 0x27cc256844f0c86 0x27bc5a884ab0bda)) (q (w 0x1f4c00e87c505f2 0x27142d1805b02b2 0x1ef43e487bb0fa2 0x1ee42f0853b0f82) (w 0x260446480090032 0x1dcc02386af0d62 0x88c3de80432096 0x25043e2401d8032))) (q (q (w 0x271402d81590fa6 0x88c2f087bd0fa2 0x643dc801d0f26 0x42c47e40198012) (w 0x6600c850b0032 0x386200ec0091941 0xf3c0a380c90c3e 0xc9c0458c1f05f2)) (q (w 0x5644718f6d1bae 0x742ed81530282 0x274c6bc8c291e96 0x375c4cf808a8087) (w 0x3db40ac88e30b7a 0x5042ed81530d26 0x274c6bc8075003a 0x10e08980190086)))) (q (q (q (w 0x375c19380a117e1 0x5042ed8f6d02b2 0x35e46148f4b003a 0xe2a023c01913a6) (w 0x5ec0a3815d0192 0x78c1a78dd7078a 0x3db45f4815905f2 0x30a400e80030282)) (q (w 0x6422d85d91af2 0x5f2027c9d3008e 0x1284637858d0b52 0x388421a82a706e2) (w 0x3ccc62b822f0362 0xbe46eb8487079e 0x176c5048f6d02b2 0x116400e814101a6))) (q (q (w 0x13c0458d791852 0x274c02380430032 0xbf46e540439382 0x1844034047922a) (w 0x11c107404f8012 0x64023c5670012 0x1ac04b40438086 0x10c0df88fd03f2)) (q (w 0x3447a540198032 0x60a021c9e313a6 0x9247828505081e 0x4c43ca8a3301e6) (w 0x14600c86050b2e 0x3d2c7b681671175 0x27a40458c2901d2 0x14e00e80f50046)))))) (q (q (q (q (q (w 0x34a4000c0010fe1 0x7a40e081a50372 0x14c02180f503ea 0x16fc58e4043803a) (w 0x3a47b6845905f2 0x7401189d31852 0xc9c06840438086 0x14402189d31e96)) (q (w 0x35e400c801d1412 0x24c3658c728087 0x372c01640518012 0x2e8c07f811d06d6) (w 0x645ed85e114f2 0x4841654053843e 0xdac0d6801300b3 0xb408480111bf2))) (q (q (w 0x178410f80530a4a 0x4e021801900a2 0xbe4253891f1431 0x1814639405b9926) (w 0x5141df805b103a 0x202c0498755101e 0x16e00488051022 0x29e45d180ff0475)) (q (w 0x6402ecbdb0bc2 0x1640d64063843e 0x37e4042818506d6 0x3f7401681090022) (w 0x178410f80630a4a 0x64027801300b6 0x75c01740138086 0x274a021c1eb02aa)))) (q (q (q (w 0x31347b6404f809e 0x3ac17b82b90886 0x30a445d84590116 0x10c35d80231af2) (w 0x13c00c801300a2 0x42428a81848047 0x38ac03d8367010a 0x13143cf8dff1f82)) (q (w 0xd410f805300fa 0x14400980230bc2 0x3a2011c04f0032 0x1440118e2f00a6) (w 0x74c19d40238032 0x640f581b90056 0xdac16540438026 0x10c521802c80a3))) (q (q (w 0xcc40f5819b005e 0xb600980190012 0xf2c1e780b31ac1 0x324c2578d071ab6) (w 0x1e640078605103a 0xec4078c730126 0x3e0278009100a 0x9441e78dbf0115)) (q (w 0x12bc5138d071ab6 0x22ec0988f6d0b7e 0x28246bc8c291bae 0xbc10f805c805f) (w 0x640078197009e 0x142021c023005a 0x1b240848df903da 0xd402186111bfe))))) (q (q (q (q (w 0x4c0cb800f005e 0xb402780190046 0x29e407f86fe801f 0x4fc001821f1402) (w 0x38bc074888905ee 0x3c3d888331036 0x64004804f005a 0x1dda007c0230026)) (q (w 0x1f7c698812503c2 0x6e40e98cab0452 0x6400483510056 0x76c6984013837e) (w 0x5bc4d586f51956 0x11b2011c1bf0056 0xaf4091402d8026 0x5d41bc8041013e))) (q (q (w 0x1dfc0db81d500fe 0x8c016827501ea 0x640158013009e 0x240078351037e) (w 0x3e0f480368013 0x7400881330019 0x3600c8009008e 0xbe400680891511)) (q (w 0xa41938f6d001e 0x35e42ed81410d96 0x3d2c0278c29003a 0x6400d8039008e) (w 0x11c00e400f8012 0x217c08182d28023 0x1b2c4f1886d1d92 0x20e43e78d790282)))) (q (q (q (w 0x4e2ed882310c2 0x168c0a086cb02ed 0x4c2ed8d790b4a 0xe407a859504a2) (w 0xb040a98227002a 0x64004800f0022 0xb0411380151e96 0x64004801102a6)) (q (w 0x4fc02b808c8027 0x1b2c7b68dd7095e 0x35e417b856f0282 0x176c02788bb1852) (w 0x64004800f0022 0x3c01f800d0116 0x2600480470026 0x183c5d8848f1add))) (q (q (w 0x18840cf400d8012 0x183c0068a3d015a 0x2a1c0d7400d8012 0x183c64f82ef194e) (w 0x984004400f8012 0x4e18280088023 0x2200ac3030011 0x8d400440198c1a)) (q (w 0x760b680088037 0x22011c16b0011 0x5a4004402982be 0xb60b280088057) (w 0x22017c15b0011 0x584004403585ca 0xe60ab8008806f 0x2201fc2e90011))))))))) (q (q (q (q (q (q (q (w 0x1824004404185d6 0x11e17780088087 0x22027c2e70011 0xb7c00440518c1e) (w 0x15e119800880a7 0x2202cc2e30011 0x272c004405b85b2 0x18e55d800880bb)) (q (w 0x22032c18f0011 0x329c00440698342 0x1be69e800880d7 0x2203ac8eb0011) (w 0x344c00440779a56 0x1ee234800880f3 0x2203ec1b50011 0x84c004407f9c0a))) (q (q (w 0x21e7728008810b 0x22044c1c50011 0xaec004408b9bd2 0x23e6458008811b) (w 0x22048c1cb0011 0x151c0044093839a 0x25e6d18008812b 0x2204cce6f0011)) (q (w 0x3cc4004409d975e 0x2860e78008813f 0x22051cf930011 0x395c00440a5985a) (w 0x2a60ee8008814f 0x22055cc9f0011 0x33ec00440ad917e 0xce0198008815f)))) (q (q (q (w 0x22025c04b0011 0x106400440b19eca 0x2618e80088167 0x35e2009c0130939) (w 0x16fc4f940b58036 0x3a47b689d301f2 0x14401f82f10173 0x282404e8593013e)) (q (w 0x2ae0558416817b 0xc0405c40bf80a2 0xa47b689d31176 0x27c2c980bd017e) (w 0x2d605a8a09013a 0x1ef2051c0a31465 0x19ec18a880715ee 0xac43af40b98d6e))) (q (q (w 0x23f405a8d78817b 0x6c05f808e816b 0xc5445b8008817f 0x1cac20980671bee) (w 0x180c21a803b07be 0x2e403180790dc6 0x6c10c82f1061e 0x274c64288ba8013)) (q (w 0x180c21a8f6d1e96 0x24045803f172a 0x2fc09780290046 0x28ac47e809f0b56) (w 0x290439e801b0db2 0x35e405a8051028a 0x18e03d808e8013 0x844053821d0539))))) (q (q (q (q (w 0xfc051830f00f2 0x18c00e802300f6 0x18e028801b012a 0x4c1c1807d038d) (w 0x19e268805100ae 0x2600480631af1 0x1ba000c0010dfd 0x1ba03ec0191452)) (q (w 0x64504807d00d6 0x1f402f80b280d7 0x640048a0900de 0xbc01c82108013) (w 0x260048d7880bf 0x35e2037c0891af1 0x1a601985e500d2 0x2040c140898012))) (q (q (w 0x35e2045c1bb020a 0x4040821d00ea 0x3d2c045802d006e 0x23a000c0890012) (w 0xac05f402d8156 0x35e40358d790012 0xde0358d788013 0x6000806f0011)) (q (w 0x1e6440e83010629 0x1d12004c8070662 0x7c2037c19d15ee 0x16b40be804d0656) (w 0xa42c8809d091e 0x1d2026c01b0db2 0x142a010c021004a 0x2fc6bc40258216)))) (q (q (q (w 0x2040268d788103 0xdc504800100a2 0x30c2026c069006f 0x23c046809b001a) (w 0x29042c88a2b00d6 0x13401b8001028a 0x1f2006c0190036 0x514520800d0056)) (q (w 0x35e402680370032 0x23c78180b0801b 0x400180190166 0x290c03e4001801a) (w 0x640008063028a 0x1682000cd79001a 0x1c8c4084003802a 0xae2a98144801b))) (q (q (w 0x191a01bc0430155 0x136425883f168e 0x71a031ce430625 0x15c00080af1d2e) (w 0x132034c01b0a4a 0x33844de86e3118a 0x5c6b08d5f11a2 0xbc44e286bd01ca)) (q (w 0x12741428015058e 0x26f200bc2190036 0x1b8c46886b7083a 0x10d401d8ce101ca) (w 0x5c01e84d70b8e 0x24c1ed83dd0432 0x4c1e58069000a 0x271402b8001035e)))))) (q (q (q (q (q (w 0x1272002c01b05e2 0x6244f7401380fe 0x1abc4c08e351f82 0x38bc00bcb07159e) (w 0xbc4002801518e6 0x6c009849d0082 0xa2c0d58070800b 0x49427082c9129a)) (q (w 0x6c7e0403b8176 0x38d42538392807b 0x16fc2fc83b91c62 0x2c1c158803d0036) (w 0x18b42c08aa10076 0x2bc24e805700a6 0x4c00280511d2e 0xee00d80010a4a))) (q (q (w 0x38ba01ec01b18e5 0xee00d803d0076 0x2c1c01ec239002d 0x4c00280510076) (w 0x6c6398e2f0036 0x24d41168e308077 0x2c1c15882670e6e 0xb7403880c28083)) (q (w 0x16fc58385f9078a 0x4942708d611f82 0x1ac0208c7280d7 0xf463940418432) (w 0x38bc0208b0700d7 0x2a8401d8aff0abe 0x18b4028858100a6 0x4009849d000a)))) (q (q (q (w 0x1600d852500ae 0x2762009c569068d 0x23144b987011d22 0x38bc18f8b070562) (w 0x4c137816318e6 0x189425080af0442 0x12745b38b3b0022 0x4048821900ce)) (q (w 0x164128801b0a4a 0x38d201dc00500b6 0xac446287271cea 0x3f042df8b0718e6) (w 0x3a5c10c8e2f04a2 0x12740088069015e 0x1402c80010a4a 0x23f2002c01b0076))) (q (q (w 0x160028011804a 0x960218037008d 0xb600280190059 0x540058083049d) (w 0x5c639400b8006 0x474b82f10016 0x3402005ce2f0a4a 0x54072824f1cfa)) (q (w 0xbc404c8003010e 0x17425780548007 0x144425879d107a 0x18c039824c802f) (w 0x39400b82b10966 0x1e64649899e802f 0x5c403881d101e 0x27dc3c9401780a2))))) (q (q (q (q (w 0x40a43e287d31416 0x5c71740378f7a 0x2c10c8003006e 0x11c027805105e2) (w 0xe0168005004a 0x1854222857100d9 0x24d446980490b6e 0x129c2df87491302)) (q (w 0x3f0435686af0d6a 0xac418b8e311c6a 0x2c1a005cb0718e6 0x35842178291151a) (w 0x38ba00bc1250662 0x944e280170016 0xc002800f04a2 0xf47174003805a))) (q (q (w 0xc005cb0718e6 0x14016800f004a 0x52400040038022 0x2c1a002c003006a) (w 0x19c46398e2f03ca 0x3e10c89c500de 0x8c05780179d2e 0x1494001812f0002)) (q (w 0x26dc38140258036 0x19cc33a80d7135e 0x4a016caf701ca 0xe40b180af0442) (w 0xb2009c0350002 0x8646398e3107e2 0x12842f9817c805b 0xcf421a8217066a)))) (q (q (q (w 0x19d405b88f70f52 0x2bdc07282b1079e 0xb46398e2f1c6a 0x4c0978b070432) (w 0x14940008091093a 0x271401280030036 0x9c05b40138036 0x31cc57b80e50cea)) (q (w 0x2c247c187c6804f 0x3f042df80272052 0xa6471640279c5e 0x86409289c51c6a) (w 0x38bc583802700d6 0x9400980050432 0x4400d8003025e 0x4e0158074800b))) (q (q (w 0x28cc2cb80971b95 0x9e0418caa804b 0x1342df80e114d5 0xbc414283151096) (w 0x25ca015c6710d5a 0x3400480e11ac2 0xac01f825104f6 0x1a6c35686f71ce2)) (q (w 0x1e403786750ce2 0x1f1c56e85c68013 0x128425c843504a6 0x40a44e4830112b2) (w 0x1f4c50587930f7a 0x2a410c80090f72 0x1c1278079015a 0x9c11080a70042))))))) (q (q (q (q (w 0x8c00e86d9004a 0x14001812f0052 0x4a003c0190002 0x1c03e80191b7a) (w 0x1ef2004c0010006 0x19ec03787b91462 0x9445a187270d6e 0x372c10c8015007e)) (q (w 0x3b4412780ad04c6 0x148401280090442 0x4bc00c800700fa 0x1e00080050006) (w 0x8c00e8017004d 0x14940008003025e 0x2440074009800e 0x1c0008003025e))) (q (q (w 0x2b405e8c72801b 0x8841278b0700e6 0x2c01c802f004e 0x1c004800d138a) (w 0x14001812f0002 0x3f141a640038022 0x3fb403d80a50062 0x6c02b85250aae)) (q (w 0x400185e1043e 0x155c5058258800b 0x3241538085139e 0x2b41128df30022) (w 0x144df807b00e6 0x1784032821f00c2 0x64a001c0010006 0x19bc00040058086)))) (q (q (w 0x9f413b8ab2800f 0x27140228e828013 0x23f44f18e311512 0x17c00f8b070506) (w 0x10d4004804f025e 0x8840038873024e 0x14940288077132a 0x175c2b380a1028a)) (q (w 0xe0008003000a 0xc00080330095 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h87 h88 h95 h97 h103 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u86 := (R u120 (R u88 (R u87 Z1212 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 Z1215 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 Z1217 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 Z1218 87) 88) 120)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457617 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4015,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z2158 98),(R Z3122 u128 128)⟩,⟨⟨(R u87 Z343 87),Z4125,(R u87 Z343 87),(R u87 Z343 87)⟩,(R u82 Z1328 82),(R (R Z2297 u47 47) u61 61),Z3495⟩,⟨Z551,Z1516,(R (R Z2459 u47 47) u64 64),Z3764⟩,⟨Z700,(R (R Z1900 u97 97) u103 103),Z2735,(R Z3928 u103 103)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4051,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z962 87),Z2204,Z3223⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1390 u95 95),Z2329,Z3589⟩,⟨Z610,(R u34 (R u1 Z1669 1) 34),Z2488,Z3835⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1942 98),(R u63 (R u55 Z2817 55) 63),(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u84 84),(R Z4071 u96 96),(R (R (R Z190 u66 66) u72 72) u84 84),(R (R (R Z190 u66 66) u72 72) u84 84)⟩,(R u18 Z1083 18),Z2231,Z3327⟩,⟨Z501,Z1430,Z2354,Z3637⟩,⟨Z630,Z1769,(R u55 Z2600 55),Z3874⟩,⟨Z778,Z2026,(R u57 Z2968 57),(R Z3969 u103 103)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4105 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1267,Z2258,Z3427⟩,⟨Z529,Z1490,Z2374,Z3722⟩,⟨Z656,(R u98 Z1828 98),Z2655,(R Z3908 u72 72)⟩,⟨Z794,(R (R Z2114 u97 97) u121 121),(R u127 Z3062 127),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z866 65) 82),Z2166,(R u127 Z3154 127)⟩,⟨⟨Z406,Z4131,Z406,Z406⟩,(R u82 Z1334 82),Z2306,Z3505⟩,⟨Z557,Z1545,Z2463,Z3774⟩,⟨Z713,(R u34 Z1910 34),(R Z2747 u119 119),Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z973 18),Z2217,(R Z3227 u128 128)⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1395,Z2333,Z3596⟩,⟨Z615,(R u98 Z1736 98),(R (R Z2539 u97 97) u121 121),Z3848⟩,⟨Z757,(R u98 Z1950 98),(R u120 Z2897 120),Z3953⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4077 u96 96),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u88 (R u87 Z1158 87) 88),Z2239,Z3337⟩,⟨Z512,(R (R Z1445 u84 84) u96 96),Z2358,Z3651⟩,⟨Z637,Z1792,Z2623,Z3881⟩,⟨Z782,(R (R Z2059 u72 72) u103 103),Z3003,Z3973⟩⟩,⟨⟨⟨Z244,(R Z4109 u103 103),Z244,Z244⟩,(R Z1286 u121 121),Z2265,Z3445⟩,⟨Z533,(R Z1495 u95 95),Z2380,Z3735⟩,⟨Z660,(R u98 Z1838 98),(R u120 Z2679 120),(R Z3912 u72 72)⟩,⟨Z804,(R u34 Z2122 34),Z3087,Z3996⟩⟩⟩,⟨⟨⟨⟨Z88,Z4041,Z88,Z88⟩,(R u82 Z903 82),(R (R Z2193 u47 47) u59 59),(R Z3175 u121 121)⟩,⟨⟨(R u1 Z417 1),Z4135,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1364 u31 31) u59 59),Z2317,Z3553⟩,⟨Z564,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2470,Z3813⟩,⟨Z721,(R u34 Z1917 34),(R Z2752 u119 119),Z3939⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4060,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),Z2221,(R u127 Z3258 127)⟩,⟨⟨Z471,Z4161,Z471,Z471⟩,Z1401,Z2341,Z3616⟩,⟨Z620,(R u98 Z1742 98),(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨Z765,(R u55 Z1970 55),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3959⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4083,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,Z2247,Z3372⟩,⟨Z518,(R (R Z1469 u31 31) u61 61),Z2363,Z3684⟩,⟨Z646,Z1799,Z2634,(R Z3898 u72 72)⟩,⟨Z786,(R u57 Z2080 57),(R Z3012 u121 121),Z3979⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z4115,(R (R (R Z296 u66 66) u72 72) u86 86),(R (R (R Z296 u66 66) u72 72) u86 86)⟩,(R u18 Z1302 18),Z2269,Z3460⟩,⟨Z542,Z1500,(R u127 Z2420 127),Z3742⟩,⟨Z667,Z1852,(R u55 Z2701 55),Z3918⟩,⟨(R (R Z824 u72 72) u96 96),(R u34 Z2135 34),(R (R Z3096 u59 59) u64 64),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4045,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z939 u23 23),Z2199,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4141,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1381,Z2325,Z3574⟩,⟨Z588,(R (R Z1632 u24 24) u64 64),(R Z2484 u128 128),Z3823⟩,⟨Z735,(R u34 Z1924 34),(R u120 Z2782 120),Z3944⟩⟩,⟨⟨⟨Z159,(R (R Z4067 u96 96) u103 103),Z159,Z159⟩,Z1069,Z2226,Z3319⟩,⟨Z488,Z1413,Z2345,Z3620⟩,⟨Z625,Z1753,(R u98 (R u82 Z2587 82) 98),Z3864⟩,⟨(R Z774 u95 95),Z2011,(R (R (R u57 Z2935 57) u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4099,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u57 Z1251 57),Z2254,Z3413⟩,⟨Z522,Z1478,Z2368,Z3706⟩,⟨Z651,(R u34 Z1813 34),(R Z2643 u119 119),(R (R Z3903 u72 72) u96 96)⟩,⟨Z790,Z2094,(R u127 Z3050 127),Z3985⟩⟩,⟨⟨⟨Z309,Z4119,Z309,Z309⟩,(R u82 Z1319 82),Z2275,Z3465⟩,⟨Z546,Z1504,Z2435,Z3759⟩,⟨Z671,Z1875,(R u55 Z2716 55),Z3923⟩,⟨Z830,(R u98 Z2151 98),Z3113,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4016,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z2160 98),(R Z3123 u128 128)⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4126,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3496⟩,⟨Z554,Z1532,(R (R Z2460 u47 47) u64 64),Z3765⟩,⟨Z701,(R (R Z1901 u97 97) u103 103),Z2736,Z3929⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4053 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,Z963,Z2205,(R Z3224 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1392 u95 95),Z2330,Z3591⟩,⟨Z612,(R u34 Z1719 34),(R u57 Z2499 57),Z3837⟩,⟨Z751,(R u98 Z1943 98),(R u63 (R u55 Z2820 55) 63),Z3950⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u84 84),(R Z4072 u96 96),(R (R (R Z193 u66 66) u72 72) u84 84),(R (R (R Z193 u66 66) u72 72) u84 84)⟩,(R u18 Z1094 18),Z2233,Z3328⟩,⟨Z504,Z1436,Z2355,Z3639⟩,⟨Z632,Z1780,(R u55 Z2601 55),Z3875⟩,⟨Z779,Z2029,Z2977,Z3970⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4106 u103 103),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1273,Z2259,Z3434⟩,⟨Z530,Z1491,Z2375,Z3724⟩,⟨Z657,(R u98 Z1829 98),Z2656,(R Z3909 u72 72)⟩,⟨Z795,(R (R Z2115 u97 97) u121 121),(R u127 Z3063 127),(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4038 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z886 18),Z2170,(R u127 Z3164 127)⟩,⟨⟨(R u1 Z408 1),Z4132,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1337,Z2307,Z3521⟩,⟨Z558,(R (R Z1547 u86 86) u96 96),Z2465,Z3794⟩,⟨Z718,(R u34 Z1911 34),(R Z2748 u119 119),Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4057,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),Z2218,(R Z3229 u128 128)⟩,⟨⟨(R u65 Z450 65),Z4156,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1397,Z2335,Z3613⟩,⟨Z616,(R u98 Z1737 98),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z759,(R u55 Z1961 55),(R u120 (R u88 Z2898 88) 120),Z3954⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4078 u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,(R u88 (R u87 Z1161 87) 88),Z2240,Z3339⟩,⟨Z513,(R (R Z1446 u84 84) u96 96),Z2359,Z3661⟩,⟨Z638,(R (R Z1793 u97 97) u103 103),Z2624,(R Z3895 u72 72)⟩,⟨Z783,Z2064,Z3004,Z3974⟩⟩,⟨⟨⟨Z262,(R Z4112 u103 103),Z262,Z262⟩,(R Z1287 u121 121),Z2266,Z3452⟩,⟨Z536,(R Z1496 u95 95),(R u127 Z2411 127),Z3737⟩,⟨Z663,(R u98 Z1839 98),(R u120 Z2690 120),(R Z3913 u72 72)⟩,⟨Z807,(R u34 Z2125 34),(R (R Z3092 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4042,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z914 82),(R (R Z2195 u47 47) u59 59),Z3177⟩,⟨⟨(R u1 Z420 1),Z4136,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1366 u31 31) u59 59),Z2320,Z3559⟩,⟨Z565,(R (R Z1629 u31 31) u64 64),Z2476,Z3816⟩,⟨Z722,(R u34 Z1918 34),Z2753,Z3940⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z1063 87),Z2222,(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨⟨(R Z483 u2 2),Z4167,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1404,Z2342,Z3617⟩,⟨Z621,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z768,(R u55 Z1974 55),(R u57 Z2922 57),Z3960⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2250,Z3395⟩,⟨Z519,(R (R Z1470 u31 31) u61 61),Z2364,Z3688⟩,⟨Z647,(R u34 Z1810 34),Z2635,(R Z3899 u72 72)⟩,⟨Z787,(R u57 Z2083 57),(R Z3015 u121 121),Z3980⟩⟩,⟨⟨⟨Z300,Z4116,Z300,Z300⟩,(R u18 Z1303 18),Z2270,Z3462⟩,⟨Z543,Z1501,(R u127 Z2424 127),Z3745⟩,⟨Z668,Z1854,(R u55 Z2704 55),Z3919⟩,⟨(R (R Z827 u72 72) u96 96),(R u34 Z2137 34),Z3105,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4048,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z940 u23 23),Z2200,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1382,Z2326,Z3575⟩,⟨Z589,(R u34 (R u1 Z1663 1) 34),(R Z2485 u128 128),Z3824⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1932 98),Z2787,Z3945⟩⟩,⟨⟨⟨Z161,(R Z4068 u96 96),Z161,Z161⟩,(R Z1074 u86 86),Z2228,Z3321⟩,⟨Z491,Z1414,Z2348,Z3632⟩,⟨Z626,Z1754,Z2594,Z3866⟩,⟨(R Z775 u95 95),Z2013,(R (R (R u57 Z2938 57) u59 59) u61 61),Z3965⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4101,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1256,Z2255,Z3415⟩,⟨Z524,Z1479,Z2369,Z3716⟩,⟨Z652,(R u34 Z1814 34),(R Z2645 u119 119),(R Z3904 u72 72)⟩,⟨Z791,Z2097,(R u127 Z3051 127),Z3986⟩⟩,⟨⟨⟨Z315,Z4122,Z315,Z315⟩,(R u82 Z1322 82),Z2276,Z3467⟩,⟨Z547,Z1506,Z2446,Z3760⟩,⟨Z679,Z1886,Z2731,Z3924⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2152 98),(R Z3118 u128 128),Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4034,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z2161 98),(R u127 Z3152 127)⟩,⟨⟨(R Z377 u24 24),Z4127,(R Z377 u24 24),(R Z377 u24 24)⟩,(R u82 Z1331 82),(R (R Z2300 u47 47) u61 61),Z3498⟩,⟨Z555,Z1533,(R Z2461 u64 64),Z3771⟩,⟨Z704,Z1905,Z2744,Z3930⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4054,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z967 u84 84),Z2211,(R Z3225 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1393 u95 95),Z2331,Z3593⟩,⟨Z613,(R u34 (R Z1729 u2 2) 34),Z2511,Z3840⟩,⟨Z752,(R u98 Z1944 98),(R u63 (R u55 Z2823 55) 63),Z3951⟩⟩,⟨⟨⟨Z194,(R Z4073 u96 96),Z194,Z194⟩,(R u18 Z1095 18),Z2235,Z3331⟩,⟨(R Z509 u66 66),(R (R Z1441 u84 84) u96 96),Z2356,Z3641⟩,⟨Z633,Z1781,(R u55 Z2606 55),Z3876⟩,⟨Z780,(R u120 Z2051 120),Z2978,Z3971⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4107 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1283 u121 121),Z2261,Z3437⟩,⟨Z531,Z1493,Z2376,Z3730⟩,⟨Z658,(R u98 Z1836 98),(R Z2670 u56 56),(R Z3910 u72 72)⟩,⟨Z796,(R (R Z2116 u97 97) u121 121),(R Z3068 u121 121),(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z890 18),Z2174,(R u127 Z3165 127)⟩,⟨⟨(R u1 Z411 1),Z4133,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1341,Z2309,Z3524⟩,⟨Z560,(R (R Z1548 u86 86) u96 96),Z2466,Z3799⟩,⟨Z719,(R u34 Z1912 34),(R Z2749 u119 119),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4058,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z985 18),Z2219,(R u127 Z3253 127)⟩,⟨⟨(R u65 Z452 65),Z4157,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1399,Z2337,Z3614⟩,⟨Z617,(R u98 Z1739 98),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z761,(R u55 Z1964 55),(R u120 (R u88 Z2901 88) 120),Z3955⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4079 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u87 Z1167 87),Z2242,Z3341⟩,⟨Z515,Z1447,Z2361,Z3670⟩,⟨Z643,(R (R Z1794 u97 97) u103 103),Z2628,(R Z3896 u72 72)⟩,⟨Z784,(R u57 Z2070 57),Z3007,Z3975⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4113 u103 103),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1288,Z2267,Z3456⟩,⟨Z539,(R Z1497 u95 95),(R u127 Z2414 127),Z3739⟩,⟨Z664,(R u98 Z1840 98),(R Z2697 u84 84),(R Z3916 u72 72)⟩,⟨Z810,(R u34 Z2128 34),(R (R Z3093 u59 59) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4043,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),(R (R Z2196 u47 47) u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),Z4139,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1367 u31 31) u59 59),Z2323,Z3564⟩,⟨Z571,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2479,Z3817⟩,⟨Z723,(R u34 Z1922 34),(R Z2776 u56 56),Z3941⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,(R u87 Z1064 87),Z2223,Z3317⟩,⟨(R Z484 u2 2),Z1407,Z2343,Z3618⟩,⟨Z622,Z1746,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨(R Z771 u95 95),(R u55 Z1977 55),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4091,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u57 Z1242 57),Z2252,Z3399⟩,⟨Z520,(R (R Z1471 u31 31) u61 61),Z2365,Z3697⟩,⟨Z648,(R u34 Z1811 34),(R Z2641 u119 119),(R Z3901 u72 72)⟩,⟨Z788,Z2086,(R Z3016 u121 121),Z3983⟩⟩,⟨⟨⟨Z302,Z4117,Z302,Z302⟩,Z1311,Z2271,Z3463⟩,⟨Z544,Z1502,(R u127 Z2427 127),Z3756⟩,⟨Z669,Z1866,Z2706,Z3920⟩,⟨(R (R Z828 u72 72) u96 96),(R u98 Z2145 98),Z3106,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u87 Z960 87),Z2201,Z3221⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1388 u95 95),Z2327,Z3578⟩,⟨Z590,(R u34 (R u1 Z1666 1) 34),(R Z2486 u128 128),Z3830⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1936 98),(R u120 Z2793 120),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4069 u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1081 18),Z2229,Z3323⟩,⟨Z497,Z1423,Z2349,Z3633⟩,⟨Z627,Z1763,(R u55 Z2595 55),Z3868⟩,⟨(R Z776 u95 95),Z2016,Z2965,(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4103 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1262,Z2256,Z3418⟩,⟨Z525,Z1481,Z2370,Z3718⟩,⟨Z653,(R u98 Z1826 98),(R Z2646 u119 119),(R (R Z3906 u72 72) u103 103)⟩,⟨Z792,Z2103,Z3052,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z318,Z4123,Z318,Z318⟩,(R u82 Z1323 82),Z2281,Z3488⟩,⟨Z548,Z1510,(R (R Z2456 u47 47) u64 64),Z3762⟩,⟨Z694,Z1887,Z2732,(R Z3925 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2154 98),(R Z3119 u128 128),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4035 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z2163 98),(R u127 Z3153 127)⟩,⟨⟨(R Z378 u24 24),Z4128,(R Z378 u24 24),(R Z378 u24 24)⟩,(R u82 Z1332 82),(R (R Z2302 u47 47) u61 61),Z3501⟩,⟨Z556,Z1536,Z2462,Z3773⟩,⟨Z712,(R u34 Z1906 34),Z2745,Z3931⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z972 18),Z2214,(R Z3226 u128 128)⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1394,Z2332,Z3595⟩,⟨Z614,(R u98 Z1735 98),(R (R Z2538 u97 97) u121 121),Z3841⟩,⟨Z754,(R u98 Z1948 98),(R (R u55 (R Z2829 u23 23) 55) u56 56),Z3952⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4074 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u88 (R u87 Z1156 87) 88),Z2236,Z3333⟩,⟨(R Z510 u66 66),(R (R Z1442 u84 84) u96 96),Z2357,Z3644⟩,⟨Z634,Z1782,Z2622,Z3879⟩,⟨Z781,(R u120 Z2054 120),Z2991,Z3972⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4108 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1285 u121 121),Z2262,Z3439⟩,⟨Z532,(R Z1494 u95 95),Z2377,Z3733⟩,⟨Z659,(R u98 Z1837 98),(R u120 Z2678 120),(R Z3911 u72 72)⟩,⟨Z797,(R u34 Z2119 34),Z3071,Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4040,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z2191 u47 47) u59 59),(R u127 Z3166 127)⟩,⟨⟨(R u1 Z415 1),Z4134,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1363 u31 31) u59 59),Z2311,Z3525⟩,⟨Z562,(R (R Z1552 u86 86) u96 96),Z2468,Z3810⟩,⟨Z720,(R u34 Z1916 34),(R Z2750 u119 119),Z3938⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4059,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1023,Z2220,(R u127 Z3255 127)⟩,⟨⟨Z455,Z4160,Z455,Z455⟩,Z1400,Z2339,Z3615⟩,⟨Z618,(R u98 Z1740 98),(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨Z763,(R u55 Z1968 55),(R u120 (R u88 Z2904 88) 120),Z3956⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2243,Z3351⟩,⟨Z516,Z1453,Z2362,Z3680⟩,⟨Z645,(R (R Z1795 u97 97) u103 103),Z2630,(R Z3897 u72 72)⟩,⟨Z785,(R u57 Z2076 57),Z3010,Z3976⟩⟩,⟨⟨⟨Z282,Z4114,Z282,Z282⟩,(R u18 Z1293 18),Z2268,Z3458⟩,⟨Z541,(R Z1499 u95 95),(R u127 Z2418 127),Z3741⟩,⟨Z666,(R u98 Z1841 98),Z2700,(R Z3917 u72 72)⟩,⟨Z816,(R u34 Z2131 34),(R (R Z3094 u59 59) u64 64),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,Z917,Z2198,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u1 Z423 1),Z4140,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1370,Z2324,Z3572⟩,⟨Z574,(R (R (R Z1631 u24 24) u31 31) u64 64),(R Z2482 u128 128),Z3818⟩,⟨Z724,(R u34 Z1923 34),(R u120 Z2781 120),Z3942⟩⟩,⟨⟨⟨Z146,(R Z4065 u96 96),Z146,Z146⟩,(R u87 Z1065 87),Z2224,Z3318⟩,⟨Z486,Z1412,Z2344,Z3619⟩,⟨Z624,Z1751,(R u98 (R u82 Z2586 82) 98),Z3863⟩,⟨(R Z773 u95 95),(R Z1980 u47 47),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4093,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u57 Z1248 57),Z2253,Z3412⟩,⟨Z521,(R (R Z1473 u31 31) u61 61),Z2367,Z3703⟩,⟨Z650,(R u34 Z1812 34),(R Z2642 u119 119),(R Z3902 u72 72)⟩,⟨Z789,Z2091,(R u127 Z3049 127),Z3984⟩⟩,⟨⟨⟨Z307,Z4118,Z307,Z307⟩,(R u82 Z1316 82),Z2273,Z3464⟩,⟨Z545,Z1503,(R Z2430 u103 103),Z3758⟩,⟨Z670,Z1867,(R u55 Z2712 55),Z3921⟩,⟨(R (R Z829 u72 72) u96 96),(R u98 Z2148 98),Z3111,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4050 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u87 Z961 87),Z2203,Z3222⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1389 u95 95),Z2328,Z3579⟩,⟨Z609,(R u34 (R u1 Z1668 1) 34),(R Z2487 u128 128),Z3833⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1937 98),(R Z2804 u86 86),Z3947⟩⟩,⟨⟨⟨Z176,(R Z4070 u96 96),Z176,Z176⟩,(R u18 Z1082 18),Z2230,Z3325⟩,⟨Z498,Z1424,Z2351,Z3635⟩,⟨Z628,Z1764,Z2598,Z3873⟩,⟨Z777,Z2020,(R u57 Z2966 57),Z3967⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4104 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1264,Z2257,Z3424⟩,⟨Z528,Z1482,Z2371,Z3719⟩,⟨Z654,(R u98 Z1827 98),Z2647,(R Z3907 u72 72)⟩,⟨Z793,(R (R Z2111 u97 97) u121 121),(R u127 Z3061 127),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R u87 Z340 87),Z4124,(R u87 Z340 87),(R u87 Z340 87)⟩,(R u82 Z1325 82),Z2283,Z3491⟩,⟨Z550,Z1513,(R (R Z2458 u47 47) u64 64),Z3763⟩,⟨Z695,Z1898,Z2733,Z3926⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2157 98),(R Z3120 u128 128),Z4014⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
